import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s13015 : Store4 := (node (node (node (node (node (lf 57349) (lf 1441187619047702584) (lf 7986913395) (lf 16912449632)) (node (lf 112711552835717) (lf 1053954476615417994) (lf 9408965512754617893054) (lf 1130517868027969592)) (node (lf 127005875364007) (lf 2056415) (lf 3539325) (lf 1153055656166457382)) (node (lf 103916265447589) (lf 15638257863) (lf 11543248940) (lf 103916265447589))) (node (node (lf 872488965) (lf 125908377247941) (lf 139104664330421) (lf 9298113886230101524552)) (node (lf 12147925139) (lf 61028331806735) (lf 3375389) (lf 1130531063107223622)) (node (lf 11745468587) (lf 16980353229) (lf 1597518) (lf 11745468587)) (node (lf 9076653869361651925158) (lf 16040943787) (lf 12080119860) (lf 9076653869361651925158))) (node (node (lf 1105927) (lf 44535120453701) (lf 1144050111280365782) (lf 1130494775330652172)) (node (lf 14429905047) (lf 5704818709) (lf 3260741) (lf 140754334580840)) (node (lf 1433647) (lf 1990885) (lf 963877534721294388) (lf 1433647)) (node (lf 1564851) (lf 16980484269) (lf 13422362688) (lf 1564851))) (node (node (lf 13355901063) (lf 114912455614601) (lf 2072827) (lf 1130537656821645332)) (node (lf 1237135) (lf 999917328870719638) (lf 3195245) (lf 8560172030501967134728)) (node (lf 532525) (lf 16443580645) (lf 1144031966183538774) (lf 532525)) (node (lf 12685058221) (lf 140203773452463) (lf 117661435084876) (lf 12685058221)))) (node (node (node (lf 1106053) (lf 1630403) (lf 16577880243) (lf 138546787123228)) (node (lf 112161729912964) (lf 59928820162573) (lf 3195139) (lf 1130537659237564472)) (node (lf 319525) (lf 1126021967398977738) (lf 3506559) (lf 9076861042636729712710)) (node (lf 6936804533563976614036) (lf 16040911015) (lf 117659287601196) (lf 6936804533563976614036))) (node (node (lf 4630618117) (lf 8412670172895966150788) (lf 1103514964915290292) (lf 1130494775062216712)) (node (lf 14295408773) (lf 53331750412365) (lf 3522845) (lf 1130538759688732742)) (node (lf 15772016811) (lf 8523604055) (lf 16912769148) (lf 15772016811)) (node (lf 35737953558581) (lf 68726792233005) (lf 116560312827956) (lf 35737953558581))) (node (node (lf 4764852231) (lf 44535120453641) (lf 1144050110474928310) (lf 1130534357749841932)) (node (lf 1237141) (lf 1098999269653364884) (lf 3227975) (lf 140754334613612)) (node (lf 61026049777679) (lf 1990891) (lf 1135014320695902262) (lf 61026049777679)) (node (lf 2056371) (lf 139104127393965) (lf 14362001472) (lf 2056371))) (node (node (lf 13490004103) (lf 128106595131529) (lf 14020088513050675216444) (lf 1130537656955863062)) (node (lf 1351843) (lf 9076798001593970114710) (lf 3285391) (lf 9076861010750892507148)) (node (lf 12148170899) (lf 15906676933) (lf 12214255644) (lf 12148170899)) (node (lf 1564735) (lf 17248936169) (lf 14227767374) (lf 1564735)))) (node (node (node (lf 1138823) (lf 97926090784102505085681668) (lf 8389566549) (lf 9297969755648862617644)) (node (lf 11745222795) (lf 8707854109071898132676) (lf 3383707) (lf 1130517868833275972)) (node (lf 3825524745) (lf 6510321693) (lf 1597468) (lf 9076897092324469669996)) (node (lf 9002857884217955877012) (lf 1908841) (lf 11677466670) (lf 9002857884217955877012))) (node (node (lf 11074084997) (lf 98531217785703672605851654) (lf 8523800631) (lf 1130517864806744072)) (node (lf 1237139) (lf 14027423944) (lf 3375425) (lf 1130534362313244752)) (node (lf 7315234829) (lf 2089183) (lf 117660831105052) (lf 7315234829)) (node (lf 12416639157) (lf 15906726061) (lf 139650057355316) (lf 12416639157))) (node (node (lf 9597689991) (lf 7047028805) (lf 7986815033) (lf 1130511268139532302)) (node (lf 1220745) (lf 1761367) (lf 3211601) (lf 1130538762775740532)) (node (lf 1071961176664260774) (lf 7315726437) (lf 963882483530252364) (lf 1071961176664260774)) (node (lf 4362575917) (lf 69826438094895) (lf 112163608428616) (lf 4362575917))) (node (node (lf 9597722763) (lf 8560226109437932765320) (lf 9445872513899808129212) (lf 1130531060959739942)) (node (lf 99517413499013) (lf 794709) (lf 3449251) (lf 9002758795676143108132)) (node (lf 1482805) (lf 15369543845) (lf 639004) (lf 1482805)) (node (lf 8523341879) (lf 15906709713) (lf 17046683726) (lf 8523341879)))) (node (node (node (lf 1204363) (lf 125907840344261) (lf 139104664576213) (lf 954858784151945262)) (node (lf 945853788350218387) (lf 8707854107422429315212) (lf 3162383) (lf 1130537660042870852)) (node (lf 860197) (lf 6241755165) (lf 1597504) (lf 860197)) (node (lf 101717107859607) (lf 7449976939) (lf 116559910174766) (lf 101717107859607))) (node (node (lf 13221601413) (lf 1035937878814244998) (lf 140204310323415) (lf 1130537656016338952)) (node (lf 1499287) (lf 16309215443) (lf 3547567) (lf 1130533264412213352)) (node (lf 1062944631225090188) (lf 876647) (lf 1135002774548742190) (lf 1062944631225090188)) (node (lf 1564861) (lf 16980484325) (lf 116560447045686) (lf 1564861))) (node (node (lf 10134610055) (lf 114912455614661) (lf 860217) (lf 140754333843470)) (node (lf 101165137297544) (lf 135804116164807) (lf 3490145) (lf 1153011673687425032)) (node (lf 8781505959233624260750) (lf 7315693637) (lf 139651063988302) (lf 8781505959233624260750)) (node (lf 8389107765) (lf 17114718439) (lf 13422559304) (lf 8389107765))) (node (node (lf 1155085) (lf 5302231115) (lf 141304358953199) (lf 1130538757541249062)) (node (lf 1026915284114751620) (lf 1810635) (lf 3391869) (lf 1153055656032239652)) (node (lf 101716973740197) (lf 7986798663) (lf 16912449564) (lf 101716973740197)) (node (lf 17114325175) (lf 130857723298000) (lf 139652204838996) (lf 17114325175))))) (node (node (node (node (lf 90117) (lf 565315) (lf 16577896691) (lf 17046683744)) (node (lf 94567463469188) (lf 1679437) (lf 17249067261) (lf 1130531062167699512)) (node (lf 819750800901554310) (lf 1728715) (lf 3359103) (lf 9076861034940148318264)) (node (lf 101716973625493) (lf 15638257831) (lf 112161729380396) (lf 101716973625493))) (node (node (lf 1409359877) (lf 117111747289221) (lf 134705544077493) (lf 9298122900026426048596)) (node (lf 14295408787) (lf 61028197523471) (lf 3391773) (lf 1130533262130511942)) (node (lf 11611234443) (lf 138553297895628) (lf 14228676692) (lf 11611234443)) (node (lf 9076653869361651925142) (lf 9224444023324234301610) (lf 109963242962996) (lf 9076653869361651925142))) (node (node (lf 1543577607) (lf 4899528773) (lf 1144050111280365750) (lf 1130504670935449612)) (node (lf 14429642899) (lf 64327135043605) (lf 3293509) (lf 1130534364192292972)) (node (lf 3154436111) (lf 1876131) (lf 98966986031156) (lf 3154436111)) (node (lf 1564843) (lf 15906480301) (lf 13690830912) (lf 1564843))) (node (node (lf 13356032135) (lf 128106595147913) (lf 2089211) (lf 1130511268676403222)) (node (lf 1564815) (lf 1108007568553951382) (lf 3244397) (lf 8560181037701221892104)) (node (lf 1466419) (lf 15638241477) (lf 11543085084) (lf 1466419)) (node (lf 16980091061) (lf 1144045712696983726) (lf 13690994764) (lf 16980091061)))) (node (node (node (lf 1138821) (lf 1663171) (lf 9224480056519836713138) (lf 954875276826345500)) (node (lf 1171471) (lf 59928551661581) (lf 3449251) (lf 1130538758749208632)) (node (lf 466983) (lf 6510321749) (lf 3539327) (lf 9076861048134287851600)) (node (lf 9002857885867424759972) (lf 16577781959) (lf 11543511084) (lf 9002857885867424759972))) (node (node (lf 4630683653) (lf 1630279) (lf 2023543) (lf 1130504670667014152)) (node (lf 14295670933) (lf 53331750412361) (lf 3162407) (lf 140754334302278)) (node (lf 8633859947400709554314) (lf 8523604047) (lf 17046986878) (lf 8633859947400709554314)) (node (lf 4362543159) (lf 13429720636300764741676) (lf 117659824472116) (lf 4362543159))) (node (node (lf 2617434119) (lf 7047028807) (lf 7986913385) (lf 1130537656284774412)) (node (lf 1237129) (lf 1098995421161226388) (lf 3293511) (lf 1130537662861443182)) (node (lf 131403384971407) (lf 1990851) (lf 138549404860480) (lf 131403384971407)) (node (lf 2056363) (lf 9298226494919463764140) (lf 786496) (lf 2056363))) (node (node (lf 13490004101) (lf 128107132035209) (lf 14020088513050138345532) (lf 1130511269750145062)) (node (lf 1368227) (lf 712789) (lf 3309935) (lf 9076861011850404134926)) (node (lf 16308936883) (lf 15906676901) (lf 524316) (lf 16308936883)) (node (lf 4362592311) (lf 16040927441) (lf 14362001486) (lf 4362592311)))) (node (node (node (lf 1204359) (lf 97926681079912863791333380) (lf 8389566517) (lf 7896026214343152943150)) (node (lf 11745222791) (lf 8117504253868195217548) (lf 3178761) (lf 1130531062973005892)) (node (lf 7046750217) (lf 8389369941) (lf 11544059948) (lf 1153056760375722092)) (node (lf 9002857885867424645268) (lf 15638257865) (lf 109962840309806) (lf 9002857885867424645268))) (node (node (lf 13221568645) (lf 98531217821732469624815622) (lf 140204310421719) (lf 1130531058946473992)) (node (lf 12282159251) (lf 14430150867) (lf 3408193) (lf 1130537660848177232)) (node (lf 130303739076749) (lf 1585320401457348688) (lf 810742501865848876) (lf 130303739076749)) (node (lf 12416630964) (lf 139104127639757) (lf 109963377180726) (lf 12416630964))) (node (node (lf 10134560903) (lf 4899512329) (lf 974905) (lf 1130512367651176462)) (node (lf 1515669) (lf 7986667591) (lf 3318163) (lf 140754334679156)) (node (lf 1071952929991475342) (lf 7852597349) (lf 1135019269370642508) (lf 1071952929991475342)) (node (lf 4362575901) (lf 13503516619794991923246) (lf 13422411848) (lf 4362575901))) (node (node (lf 11476787339) (lf 1044945627757707400) (lf 9335178535360133824700) (lf 1130533259983028262)) (node (lf 125906229502117) (lf 794697) (lf 3187075) (lf 1153012775078117412)) (node (lf 64324987412501) (lf 1892455) (lf 14227767324) (lf 64324987412501)) (node (lf 8523341871) (lf 17248919761) (lf 117661971955796) (lf 8523341871)))) (node (node (node (lf 1597579) (lf 112713432342661) (lf 139104664576181) (lf 1135006070465888308)) (node (lf 1220629) (lf 8707854109071898083468) (lf 3211535) (lf 1130538759554515012)) (node (lf 466953) (lf 8389369885) (lf 13423370312) (lf 466953)) (node (lf 135802102669479) (lf 16040960235) (lf 117659421818926) (lf 135802102669479))) (node (node (lf 11074183301) (lf 8486466154191170060422) (lf 140204310323383) (lf 1130538755527983112)) (node (lf 1761431) (lf 14430134419) (lf 3178821) (lf 1130534363923857512)) (node (lf 1062952877763674252) (lf 106994141370981130044981282) (lf 819754099167117364) (lf 1062952877763674252)) (node (lf 1548467) (lf 15906676941) (lf 117659958689846) (lf 1548467))) (node (node (lf 11208351879) (lf 128106595147973) (lf 1693418338862825528) (lf 1130517865612050452)) (node (lf 237595) (lf 135804653068487) (lf 3514795) (lf 9002758780282980319240)) (node (lf 385069) (lf 7852564549) (lf 963886881576763476) (lf 385069)) (node (lf 4094009373) (lf 16040911023) (lf 139651399532616) (lf 4094009373))) (node (node (lf 42334217805837) (lf 15772262603) (lf 9445881521099734106334) (lf 140754334040102)) (node (lf 1026919682161262724) (lf 2056413) (lf 3416479) (lf 8560118003799113007142)) (node (lf 134702591025331) (lf 6912794663) (lf 17046683676) (lf 134702591025331)) (node (lf 1564847) (lf 140753462198480) (lf 14362083414) (lf 1564847))))) (node (node (node (node (lf 90119) (lf 581699) (lf 16443662515) (lf 139654889193596)) (node (lf 112159649513604) (lf 59928820162629) (lf 17249059068) (lf 1130533261190987832)) (node (lf 1035923583015338118) (lf 2056403) (lf 3383707) (lf 8560181070686570725444)) (node (lf 134702591025317) (lf 16577847527) (lf 11543363628) (lf 134702591025317))) (node (node (lf 4630585349) (lf 8412634141899923931268) (lf 1135041812513980628) (lf 9372081013107238862932)) (node (lf 117110136283283) (lf 100948774286038799349235726) (lf 3440925) (lf 1130534361642156102)) (node (lf 15772000427) (lf 6510338127) (lf 14362894422) (lf 15772000427)) (node (lf 9076653868811560468630) (lf 1941613) (lf 112162266251316) (lf 9076653868811560468630))) (node (node (lf 4764803079) (lf 40136939708425) (lf 1144050111280234678) (lf 1130517865075179532)) (node (lf 14429642887) (lf 1098999269653364932) (lf 3162439) (lf 1130537662727225452)) (node (lf 7449468967) (lf 1990887) (lf 1135006073083625524) (lf 7449468967)) (node (lf 2056383) (lf 139104127590605) (lf 639040) (lf 2056383))) (node (node (lf 1122313) (lf 128107132035269) (lf 2056435) (lf 1130531059885998102)) (node (lf 122058542596238) (lf 1108003719927611542) (lf 3309933) (lf 1153049057083326472)) (node (lf 3691421747) (lf 15638241445) (lf 11677319196) (lf 3691421747)) (node (lf 16980091053) (lf 16040960233) (lf 138552156323916) (lf 16980091053)))) (node (node (node (lf 1204357) (lf 1728707) (lf 2007157) (lf 1135019264605519900)) (node (lf 1215997189164187654) (lf 130306155323589) (lf 3514795) (lf 140754334187576)) (node (lf 319497) (lf 6510321741) (lf 116561319460899) (lf 9076861061328427384936)) (node (lf 9002857885867424759956) (lf 16577781927) (lf 139649520484396) (lf 9002857885867424759956))) (node (node (lf 4630814725) (lf 98531217821735768226848834) (lf 7986896983) (lf 1130511267736879112)) (node (lf 117110136283269) (lf 1513254010252525640) (lf 3424565) (lf 1130531063778312272)) (node (lf 1417261) (lf 17114587351) (lf 10939269148) (lf 1417261)) (node (lf 4362543157) (lf 16980484331) (lf 12080382004) (lf 4362543157))) (node (node (lf 4764917767) (lf 4899528713) (lf 974965) (lf 1130538755796418572)) (node (lf 1515671) (lf 9003002017000365523092) (lf 3359055) (lf 1130538762373087342)) (node (lf 131403384938639) (lf 1990819) (lf 109964249645128) (lf 131403384938639)) (node (lf 1126004373065187498) (lf 1957999) (lf 16912449600) (lf 1126004373065187498))) (node (node (lf 109960357789828) (lf 1044949476249747652) (lf 9445872513900345131196) (lf 1130512369261789222)) (node (lf 1400995) (lf 794711) (lf 3252619) (lf 9076861015148939018260)) (node (lf 12282388627) (lf 16443547845) (lf 13422362652) (lf 12282388627)) (node (lf 4362592303) (lf 17248936145) (lf 786510) (lf 4362592303)))) (node (node (node (lf 1335431) (lf 97926681115941660810297348) (lf 7852433461) (lf 9371765740242601426990)) (node (lf 95667109314694) (lf 8707800064226900869260) (lf 3211529) (lf 1130533261996294212)) (node (lf 466981) (lf 6241820701) (lf 11678277678) (lf 466981)) (node (lf 1499191) (lf 15638241481) (lf 112161863598126) (lf 1499191))) (node (node (lf 10000375941) (lf 127008023060679) (lf 140204310421687) (lf 1130533257969762312)) (node (lf 14429642899) (lf 16309199059) (lf 3506497) (lf 1130538760359821392)) (node (lf 846771849111306380) (lf 843877) (lf 1135001675037114412) (lf 846771849111306380)) (node (lf 516147) (lf 139104127639725) (lf 112162400469046) (lf 516147))) (node (node (lf 11208302727) (lf 7047094345) (lf 958569) (lf 1130517865209397262)) (node (lf 12416360585) (lf 5839052823) (lf 3375457) (lf 140754334695542)) (node (lf 1071961176664260750) (lf 7047258181) (lf 116561319460942) (lf 1071961176664260750)) (node (lf 8389140541) (lf 17114718443) (lf 116561655005256) (lf 8389140541))) (node (node (lf 13624270987) (lf 1044949476249747592) (lf 14093884496544902398014) (lf 1130534359494672422)) (node (lf 125906229436549) (lf 1827037) (lf 3219847) (lf 9003056033251550101540)) (node (lf 64325255864341) (lf 7047274567) (lf 14362001436) (lf 64325255864341)) (node (lf 12819292335) (lf 17248886993) (lf 14227865684) (lf 12819292335)))) (node (node (node (lf 7158066364012550996100) (lf 117111478853765) (lf 139104664461525) (lf 7822320306140008218676)) (node (lf 46732801187861) (lf 61028331806791) (lf 3277077) (lf 140754334285892)) (node (lf 860217) (lf 14832804045) (lf 13691805772) (lf 860217)) (node (lf 135801968320663) (lf 15906726091) (lf 11677728814) (lf 135801968320663))) (node (node (lf 13221798021) (lf 1035945575395639430) (lf 140204310192311) (lf 140754333794312)) (node (lf 12282159239) (lf 1744981) (lf 3195205) (lf 1130537662458789992)) (node (lf 8707709974640019669132) (lf 1892581) (lf 98966985769012) (lf 8707709974640019669132)) (node (lf 1548459) (lf 15906676909) (lf 12214599734) (lf 1548459))) (node (node (lf 13355835527) (lf 110514274869385) (lf 1024123) (lf 1130531059751780372)) (node (lf 10478164998020038606868) (lf 135804116066455) (lf 3539297) (lf 1153012773199069192)) (node (lf 4362461229) (lf 6778560549) (lf 1135023667417153620) (lf 4362461229)) (node (lf 8389107757) (lf 17114718383) (lf 13690847308) (lf 8389107757))) (node (node (lf 9887797121270128132100) (lf 13758980235) (lf 9445881521099733975230) (lf 1130511270958104632)) (node (lf 88859811120685952352403462) (lf 1827027) (lf 3441021) (lf 1153049059096592422)) (node (lf 99517816152213) (lf 16040927463) (lf 95669054717996) (lf 99517816152213)) (node (lf 17114325167) (lf 140753462165712) (lf 138552827412566) (lf 17114325167))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1614019) (lf 16577880275) (lf 1135001672419213340)) (node (lf 112161729912970) (lf 44535388872717) (lf 3187075) (lf 1130534360702631992)) (node (lf 1035927981061849222) (lf 2056395) (lf 3408255) (lf 9076861041537218084932)) (node (lf 134702322458773) (lf 16040911047) (lf 116559775957036) (lf 134702322458773))) (node (node (lf 1409392645) (lf 8412670170696942895236) (lf 1135041812513980596) (lf 1130480481410842632)) (node (lf 12147925125) (lf 1712209) (lf 3490077) (lf 1130537660177088582)) (node (lf 11745452171) (lf 8523620447) (lf 1597536) (lf 11745452171)) (node (lf 1515577) (lf 68726792478797) (lf 12080234548) (lf 1515577))) (node (node (lf 1543626759) (lf 5436416071) (lf 1112522164304265398) (lf 1130531059214909452)) (node (lf 14429905047) (lf 990909030104334484) (lf 3211591) (lf 1130538762238869612)) (node (lf 7449468943) (lf 1892547) (lf 1144013272338382900) (lf 7449468943)) (node (lf 1466539) (lf 139104127590573) (lf 14227767360) (lf 1466539))) (node (node (lf 1188989884648439812) (lf 114912455598217) (lf 2056427) (lf 1130534358420930582)) (node (lf 319523) (lf 1108007568553853078) (lf 3244399) (lf 9076861008551869251592)) (node (lf 12282405043) (lf 16443613413) (lf 12080021532) (lf 12282405043)) (node (lf 138551150149804) (lf 17248936173) (lf 139651667968076) (lf 138551150149804)))) (node (node (node (lf 1597573) (lf 97926681115943860034904130) (lf 8389566579) (lf 810742495222071340)) (node (lf 9961593105863866925062) (lf 114912724033677) (lf 3547567) (lf 1130512371275055172)) (node (lf 860199) (lf 8389402717) (lf 1335324) (lf 9076870070726705397868)) (node (lf 9002839869819446395028) (lf 15503777959) (lf 98967723868206) (lf 9002839869819446395028))) (node (node (lf 9463472261) (lf 98530627489893313900199942) (lf 8523800663) (lf 1130512367248523272)) (node (lf 10256777044238822162438) (lf 14027432137) (lf 3359035) (lf 1130533262801600592)) (node (lf 59926403964941) (lf 1827031) (lf 13086867484) (lf 59926403964941)) (node (lf 532537) (lf 15906726093) (lf 138550545711156) (lf 532537))) (node (node (lf 4765048839) (lf 44535120437257) (lf 974953) (lf 140754333827084)) (node (lf 12416376969) (lf 1098999269653250196) (lf 3178833) (lf 140754334629998)) (node (lf 855780147877691534) (lf 8929278100447367282850) (lf 112163272900684) (lf 855780147877691534)) (node (lf 4362575925) (lf 61030076637231) (lf 17046683712) (lf 4362575925))) (node (node (lf 1006739467) (lf 936859236700815496) (lf 9445872513900345000124) (lf 1130517866820010022)) (node (lf 1466531) (lf 712777) (lf 3424633) (lf 9076861016248450646038)) (node (lf 8929043885775664726162) (lf 16443547813) (lf 13690830876) (lf 8929043885775664726162)) (node (lf 8523358271) (lf 17248919785) (lf 16912449614) (lf 8523358271)))) (node (node (node (lf 1597575) (lf 117111747322053) (lf 68727329169461) (lf 900815588220796974)) (node (lf 1543675923) (lf 8707854109071898132620) (lf 3195149) (lf 1130534361507938372)) (node (lf 303113) (lf 8389369933) (lf 1335360) (lf 303113)) (node (lf 65424767508519) (lf 128108541542600) (lf 11677581358) (lf 65424767508519))) (node (node (lf 11074117765) (lf 118210990497927) (lf 135805995245751) (lf 1130534357481406472)) (node (lf 1237127) (lf 14295916691) (lf 3522881) (lf 140754334384208)) (node (lf 1062952877763674276) (lf 876645) (lf 107214061289518) (lf 1062952877763674276)) (node (lf 94905178124558540946620442) (lf 130307900154029) (lf 12214452278) (lf 94905178124558540946620442))) (node (node (lf 13355786375) (lf 7047028745) (lf 958521) (lf 1130534357884059662)) (node (lf 1515657) (lf 65426780905495) (lf 3408225) (lf 9002749773083725561864)) (node (lf 1071961176664227982) (lf 7852630117) (lf 138551552344142) (lf 1071961176664227982)) (node (lf 4094074909) (lf 16040943791) (lf 117661166649416) (lf 4094074909))) (node (node (lf 909820592747806859) (lf 1044949476249731208) (lf 14093884496544365527102) (lf 1130537658029604902)) (node (lf 1026919682631049378) (lf 1810643) (lf 3375485) (lf 9076861023945032040484)) (node (lf 93091568025198314593337364) (lf 7449927751) (lf 786460) (lf 93091568025198314593337364)) (node (lf 1564855) (lf 140753462198504) (lf 138552693194836) (lf 1564855)))) (node (node (node (lf 1089541) (lf 125907571875973) (lf 139104664461493) (lf 918844280381472840)) (node (lf 10182981059645083369476) (lf 44535523106831) (lf 3162391) (lf 1130517868967493702)) (node (lf 860169) (lf 16980353237) (lf 1335374) (lf 860169)) (node (lf 7010591510958326464662) (lf 16040943819) (lf 100067638165556) (lf 7010591510958326464662))) (node (node (lf 7231862348606289805445) (lf 1646665) (lf 135805189939383) (lf 1130484879725854732)) (node (lf 14429642887) (lf 7852433477) (lf 3227973) (lf 1130538761970434152)) (node (lf 1062952877763625100) (lf 1925349) (lf 963869287243235380) (lf 1062952877763625100)) (node (lf 2056381) (lf 16980484301) (lf 139650191573046) (lf 2056381))) (node (node (lf 11208417415) (lf 128107132035271) (lf 1040507) (lf 1130533258775068692)) (node (lf 10478164998020038606860) (lf 1108007568553951430) (lf 3162467) (lf 7305793433487435923464)) (node (lf 532527) (lf 15906709733) (lf 1135024766928781398) (lf 532527)) (node (lf 8389107741) (lf 140203773485231) (lf 116561923440716) (lf 8389107741))) (node (node (lf 112711552835723) (lf 15772246155) (lf 9445881521099197104318) (lf 1130512370469748792)) (node (lf 100617059360903) (lf 1827019) (lf 3506557) (lf 9076861025044543668262)) (node (lf 134702322573461) (lf 16577798375) (lf 98967589650476) (lf 134702322573461)) (node (lf 2089151) (lf 140753327947984) (lf 139652339056726) (lf 2089151))))))
set_option maxRecDepth 524288 in
private def p13015 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12c38683750466131c39d802d0e16099c38381bb0f2d00b637782d5005a1baa025c6ef05aa1bac135870b005b0a7c2f54027800e1ba401786ef00a201b411f80270dfe012c016870905aa0dec11984c70e76042c38180d50dda04243ca86f70e1a08f4134871105ce1c1a016c263021e1c32013c051000e1ba4017807101d6009c3848209071e023400e810503ea05b406b81a2804f01443aa870f000e1ba4017806d047e1bbc363804d05aa0ddc11984c70e761e5438682690f3e1c1c37b835d005a084c1418772800f001c375802700a201b401886f7022a0a6a013c0070dd60144013870904c6098438683f9021e1d5437f40278dde08ac16a82e5004e1e54386402780f209a413587070e160a5414385e0800f1e6c37780d10dda025c013829b00d201ac36381150dee116438682630f3e1c2400386fe8f3f0e0c1b28107020a03ec38f80f88f3b0dc407d479b81ae1c0c08a86f7006201b402a810b0dfd1e661b880f88f2f0344376479581ae1164381429b81ae1c0a14ac29505f20a6a108c02b04211e4e1e183f88eab05343aa479183ee068a279c04d09e51e3e0148287066b0ab426884cf0e761d9c19a478d871a04123c5c129069d0af615e802b0429084616082108f130e1c3a040a5814a02623c3c37f072d0b9e01582e68f0b0154036478386fe0b2a3c0c5a7035a17123bfc2c706060a4a3bac447088207dc3b2c33101c91d6e13e8076866b084c19a82308eab0e240824739871a1dd227ac2070ea908e6103823889b711743ad44d988c21d9206ec0db01b9037e06d80de841f080c10742118406084207ec0e701f908ce102823288eb117c23a44b988ba1ce2234c45d08d108be102822e88d71174235447788be11da0ddc251037512a625c84a889a7136c26c44cb89a6132a24bc4f5092d050e024814285fb093417e41938412064a15ac46505691dbe027876e88e31184238440b88ca102a095c0ed025511ee231847a88fb118c23e447f88c611fa082c0eb02090a06105828081f703a407d40f781d203da07cc0e901f1040e07581028453081c11443a388ce0e8a237c46108dd11b6230846c82df03bc0b7447388c211ca255c1df095508961038224833b017c0ce461b80be186a3aec1f90eb9022623180888e97081c3a5472986421ca23aac28f044904fe058801c827304e40de813e8e8f015c3a341bb805606ea3a2c3870e8d1c7e0fa871e8e87015416d419d81d606743a1450584ee1d1a16dc0eb05b506ee1018355037513ce102877e842b080c10a44f183c607320ccc0eb033113b6075819b09e106660cc84f085b70e343a242d985b60b62273c31d059113861938754895f0e641e9449b89ea138224cc4f30931122627684e6859f04c41ac828b0ef506de28284af036d027e04b82c10056027a165c4030881050e1bb82a30461023607584f080df0b2c17b82ce800f013c073820500de050c003848909ea126c0464227840e089a3bfc2d504651df61a08440893f13cc24f477b87320eaa16cc2d906110bf602282fc820f03ac08344bd897a019a3bcc4cb07a6134c2754753828a0f4a3a2c19b020d13be09481cc897b13bc25e461b87061d4a17ec20506f20b4c11942e784060d6c15f821485cb0b9417e82e68c23018c3a2436d85660b8a11cc40306da0d3a0ddc2c10429001e023806f000d064e02e8238831f064c0dd818e89e3018c278460f81760cbc17141dd8c22186c0ee860e8c2307540e781d10c2111260fa819e888b118c2308484868b11141a284488eef025409180710279021609b813f024602123bac44308820674170477380e2021215ac2b508151dc607681230039005600a834e8edf0dec118c20504611db6102804f04651dae0758389069d1da63b485af082216a23b4c413082a17da277c4f50929131626284f30925101e1a78465080e0c22245c48b09dd084e1018212845b0814116476789e613123b2c42108dd1d8e05d8761865e0392044c33103fe11fa043c087001602223afc31d042e0a4a3aec463065a10f423e441d883a10641a7475b83ba0ea4235475989b2136c25a4471864211c23abc46108de11c42018367069d08f6074803106de061407d406180c208f23aac33308ee0b7628184d4847b082416e838b04791d4e0758199020d1d4618e82968477082412f83810475120623184808e9f081c074803d00391d3615983088e970dc401e82248987134c261474984be0e043a3c20904711d16104838f04711d0e1c681068153028c054801c899b0c741634491864a0c44152849109991d06104823c89d31414266449d89d21272271c4ed09c51cfe20184248e7b1184238473b89ea12f2278c38f020d12b625184d68923124426a8332894b12b427884a48e73104c0ec84688e6f12b427884fc8e6b04840a84733891a13fa398c079074a1caa397c50309ed1c9e0eb87268e5b03b407781cc8e57048409d472988c207941e4847289571174255472788ba0c6c20984688e4b12dc10044fb8966128e27d84a28e47082c10683088e430204078813c8e3f059c38ec12103c2073226fc0db0636037225bc4f9096512ae18d8468891f13cc2554487891e12da19dc48709be0cea38dc2b3059113e627d84f88a071414281471983c204da253c5030a0a12c2246c48d094d1c5e06d831103a6037238ac27b0521) (ReplayFast.packedGroup 6 0x137e04a80e482e713dc25081d709be05cc255481583de204e0d68200865312c4281832890230cbc1b6480f825e06da406c0b90e8d1f66201844283f307e43ec480b87020d3a3f6c009012912960fb87ec8297077c252412b829604aa404c037095d201e06882768f870abc3e1480583ae0c5404e80dc900707ac100480183be0c6c25184f9082e1cc423547ff894603723cec03d0f39129625184f909be05d42554177894a05da3fec03703751e8624187d087bf0f7c3d047fb83c6108418f847281f3034407c47f9844602b426647f7863a0a6418182cc81f303e401881888feb0acc3f9c21709991fc607a818e8f5f1f5c23b44ef81da03ac0a840f983121fc407c414f88ce13ba083c2b3063a085c162405f820e017c0a7438988ca1eba083c155029e0e24083474d863a1d32095c0730255103e207833a8fe306241b7818c8f23059c3c847ef86420efc23947df818e1f7a25bc4b709551fb619780c701c91fae1c684428fd3123428443af87aa0eba3f3c2f5058d1f9618282fb058d0f6e1e083da81ff13ec10040bd817a03fa3f1c4610926022419883850ead0f1e0f0841f078e11b23f0c1df09bd1b9636e810f0dc91f7e0b3819e8f57014c3d547dd80f21f723e7c1df06361f3a315c62b023a18ca3eec48d082d1c760fd871c88bf0ef422f43e183f60f741f087b685130c5c144846a8fb7075423447d9887a12021d7c3af00451d560f0875503111d5e391875687c307f41f08151071a1e8a3d3c4210f4d127e195849e8faf1e5c28540bf817e08dc17247d5815605a405847d381961d1a3ddc0ef0f751f461ee80888f9f11ac3998416827f119c09281cc816f02dc09f47cd80a201b2058c0b10d8d1f2e0b4871c8f8f0c6c0ef87c701b91efe04987be8f9303c4053818e8f8f1ccc25547c581e21dca3e1c21705291f060e381bd0f151efe048801c8f7b028400e440b82d6102a3ddc16900391e1618e82170f0a0b123dcc07500e20a4a3cfc43b0f3d1ede0a887b302a91e2e396878b03991ed602d82da8f67016c08347b1819a1d1a3d7c16b03990d061a0833d088d1eb60e6872d024a0d3a38ac7770e2a01443bb47ab80a21d1a3d4c21705211e9e10b806e8f4b05e40e647a3866207fc24047a187c20d3a09ec17902791e7e21a834e8f370494011479983d61c923cbc48704011e561ef80228f2307dc0e6478f824a0e8a3c2c3030521068e0b380b903451d560e3813c82fb05f409e44e182ce1e4222fc1e101e60f6e090813687af0f5c1ed834e8057117c270402184920082013c02b004d0c660ed8318882f077c3aa43138626105a257c36501f5051e1518377028e12ba387c03d0f310c6618c870e85bb0b7423a4493866207fc23e418b83c2124c0c5476583aa10a23aac31b01bd11c61e1813a87930f24238474783fe1d9200ac01700291d1621e82e88e6f0964397c28d0e9504ce01b81328e3710f40d2413386d604cc07c46198586186238ac05d04e91c4e18d81df08d5050e0318142892f0c6c235407d851a04ea002c287048200a4156878f09a2001424b807c87370e6c3b544e585c61d02261c4e50986084a388c3830209136618f81e309b11c3e03d80de87770ebc1dd834e8e1b083410482e08437119c1cf8308818b0abc10d82768187030c062801c8e170abc1df83210566085c37782c50e2a1072384c2b3058d1c1e103820b05211c0e1dc83ad069d1bfe20d841f069d1bde13b826f07021d0214dc1f1053512b625683328ddf0e4c11a826c8ddb0c0c17f82e282af0174174415382ae070c0a946eb87ba07f423f46218826105431046e9861e12e2081c05b02050a6e193829a89b70c5c26d40ff81fe112227ac3bd07620d3a194c32909e91b9e0f78474882f076420b8468892b076424a84688d8f0adc04c44f5885e11d2278c2b305c113161e0873c893f0f4423b44958e6e05da249c1c7026d10a6189841108d10e8620884aa86bb1cbc234429b886211d2141c38b0e8d03de1b280f684c70d9412dc03101f108ee214842502ce13c2119c05d0e89089e02d875484230dc410840678076019a0c3c03b06de061c07d422586e200f41144007800e08cc38683e90e2504ae1d0812a842300f411340af86c6099401cc03909e9025e1b1822480cf0d94021c18301f50106055818c804709ec1d1401f82ce068a003c70f000e1b9c01182330e1a010c00f86e9006e0102021c23f000e1b9c08681170dfe1bdc1c18365072d007e119870d003e002400386e7021a046c08b86ff0e061bdc1c1861b007a00ec08386ef0e0e1bb40ca8043012e019c24a84930e76127c05782d104221c2c11d82d50e11084600386e700421c243a4870b050e0842112c25b044908ce003811f0dcd050e1c7810480430ddc0228021053a098c1184023800e1b9c0118041822e1bda011c0070dce01043818023021a1bfa020c00702361b9a011c70f000e1b9c08f80230e1a08cc3854023800e1b9c363811f0e1a0d943cf80fb0082018c02d81830e121bac37682490046050c131c4c500cd08ce1fa871283770dbc07d40b585ea0b8a025c1e10e55011e055871a805f02d404c402d86ca03e2013c2c10429001e06580070dd200bc013870900ae1e54386826300d9009e01380070dd200bc11582e5005a011c3c286fe808f042c14d402d847e1bbc16a86eb008e)) (q (ReplayFast.packedGroup 6 0x19ac02683830f6602e43314249828e089c335810d0216093a117c0550d260d940138197015e119c23280e9034208bc1b9837d07061a5c33583990ea508be233846508c20d3c00a8557074e1a741f4869706ee0f4c0a081450e2219aa0d0c61f0a9e06820a3c0550d26009c34880af0ca20a7c1178147099108be024846508c608c4117837306f20b44220869a828f12240a3869707d21a7202ac11d023e043c33e862d0cd6015416d8248849f19f406b862c84931cdc34d424188c61ae43c1800683430e4c1a7402980520a2a0cac3ef0d6d060e09983ef0c9d035614282870cbe04cc31f402783420354349822b004e09cc05782fb08c20c1407e82c50d7a188422b82bf089a187434186bf0306013c32e40d5804e08ac232830108c60c1422a844f01fa18e436881130e7219da067c11f0c69009e07e81a105f60c1416281950d261af401384570d05009e15f835b045602bc1808461060a035432e80270982127406782e10cca0b5404f84130c450656057837506a6115434c819509e619a40678846832b02bc263873b004e198406a811d0d1103f61b78240809f1a4c1ad824f0ce2013c1bd80e7040a0bec2308463060a026c16182e7059a12ec24787670492130c3b7838505a21aec1a2819501fa0f441e7840f0c49093e2328463071a066c221424988ca118c220844305a2066c2618670808700ec02142158d82112c36941a1849211340d0824908560d94120845305fa131c39d80af0d321a2410a8067048b0b043304215842a0fc412242498342092411584650602118c182869b0e7204343354249860a0bec1b28241058a0684115846708ca0c0423180e904920dfc39c834f049e043433b424f857e148a124c3f50da9091e20784ba848b1b1422680068483119423081870fca109211fc10d0cf5068630a803104d6209442a806c815f08fc4258813015e1d2c0d0824107ea1f5a120c2410492091434842418c62090431641a1909608fc057874b04aa204c317824f0d1d02be409884b04aa08fc057821108e2065e18382fb052604cc14840af815e204c01d80ab095d02be40982fb060a0a6440487fd015e0b24409823f06ca0e5c1be837f0706212c12a8301038a0724182818503420b7c12386a9032e19fa123c24d048e18c23fec813053204cc4258255060e0bec148847187ea1ff214cc30705f611c4387829307e20a62238c1cb037e11c2409c85710960954409863290af212c12a8257049618ba425c84b00a221560298853838a0c04072484b806208fc0364255847e212c02b82549097212c30982570d26214630980e906e220d4427c10d0ce11cde228844b0cfa1fb434c46cb8d9a112c3654255909618b411f86130c660954318870f06e2072c0df8737007300e409d484d821e18a2425c2510c26094c319823f00ad184e07483650c2521261f686aa908f116422a8688908b1dac1fc4505854e0e3c0318504906b119c23282091069210e1f6863c90830e3422986be907f1194231838d088119e61048467060e0c0417d80e9089e19e4203836f107b115433b483b88aa18e241cc4550d4d20de22586b490531a9c22586a88fdb119423087ec904f017404a47ed830a1fb2409c24d0d41093e127869f10170fd4355461587ea18f2309c46708ca0824405428b8516084a0cbc1cb038a0544231866d0d4a065c0a28613085e18523fec6ab0faf1a74122863c8d170b841a2435788ce1194074820706e20d3a107c357057e0a14107435588b2113c345435386aa0d4c34c476d80aa20a2000c241050a0d641188001042507d60fa88268afb06ac4014215804a0d6410a4511830a1ff2261c37b0ed90b3e145802909860b3a1d9c7d70dcd0c36193857d0dcd0c2e18182f905890b7619382dc827b07840e3813c856f0c4418585730a1e144415b830d05e60bb42b6870b0ae9008e1d980228f4f073c409479583ae0372399c0ab0f4d02c605180b089b704a43ca449f83e6127a19ac2410669029610e80a5003903fe0e980ff01bd00be050802e81071ccc26d4011802200240414835871e0d3a419c30305f20b22418c1e308e515f62be850885bb0b74199482f864e1b9a3dec0e90f791f160f081370f8a04ea081c1ef0055016e02d8102856f0c3c1888578814b0adc052430d86220c342b7482d8712110a3fdc3c10ff518ae315811b023e1a0a415c1d301bd1ef6076813685770dac1e5402f857600ba081c1030f1a007a305c311061a0c2c305416983c61bfc23940a582d20292017c169005d1d960c187648c1b0c3c188830d0c191eb60f087ac806b00d43de460783a607440ea860680af015c414c03100d9209e3cf8480904b00c43e647a583021e92070c0e101b1208e0e381bd0321062e0f080f306c204dc0c581c701a6064240fc0bb05c11d963a5818500dd15f62698332892f0bc417985d480b3016402880d8888f1d940ea87248697057c0b0857c868f0d2c1a38446882b077c25184f9082e125c03c881e82ef10540bb47ed86de109a204c00b0fd905be204816e90430c7c162416582ca05da203c38b080d0f260f283c88fc707940e6417783ae05dc402472d80ea0a021dac1ff08c61cb41da873c802700640098094876b0ed43f1481f874a04e240ec43d06d9206e04081348f5f07bc3d74819839e205240bc8050e660c4a0bbc09d02ed) (q (ReplayFast.packedGroup 6 0x214a013c0010f3a00f410381c9060a03a401340298002097402b402780a201c43a780b7006a0262012c001000e0d5c1b9803d015e0c040e2861306fa0e0c012826900da209402980e4804b18bc31b862907320a740a287790edd003e18081c508c6072418280cb033e1a2a003c3a5054e00041ab80070c260e1c1fc400780020d5c057800706fa0e0c1c985d3001e0a7400ac10d0cd9003e0868674800f00041538357015e0fe41c2811f06020c1416f8065054e09d435086bf05a6175a002c1cb037e04ea001c0430591000600080070c26000c03285050009001e00180010c26213c089867880030004003800300021a3c0128005015e00543518359050a084c25f84e3001e04b43bd80290d49003e000868f000a00543518285000600940578359042612ec1b2820308ce119407480f7005a003c1a78383009a19b43538111030a19fa001c005054e065c00080af08ce072c23281bf01d2000c1b286130d1e18bc13180150d4604ec14280290d4a068402a802680530fa435540158002184c1f786aa8007000c00a40278542194a00ac001000f1a84003811d0cfd001e00087ed1071000e003801504120014153819708ca03a407e8455089e1b143688003071613d200ac00704120014153819708ce072c23281c501d21ae4349813306d6191c41a834f050e19c41c386bb02a205142ca400784120014057846708ca03a40038015004e1a4c35d8387069e0dbc35e820f0982127406580d101ae199432e868302ea027a013c02701ae116433e402781d2009c41a836f000a0a14153819705f60c14162845501a209142ef4027800a0e9410482a708ce119407483f9070e0d3c1b7810f10790056003820908ce119407486330c6e0e1c1a7836f1075001e1d283cd000a0a9c1fc40058002001400380150052009c35040298c2618bc13583eb00521a9200ac007000a000400a80490d4101361b9837d06fe0e0c35286a90cda0e6420080e706750126000880a802b001c30980650c5604340248670800f0054002811f0002013400388430c6d013642486a4805300c41e680af039607143b687cd0cda194c0ac81490b2500560028029000e005408f862c80930c04182838f011a018c0cc819b09c900560028029002a0d4405782cf008a047c31385110c72112c31d810f09da18a2022c3910c5500a6000811d021e047c33f866d0c5e1d0c11e8828802b000400a86a307e61aaa00ac0e90c26005435c836b106a19c40868027800e18ca00ac0e9002a20d41b5861104c2033a00ac10f023e18a4003c26100ad0016000869f0c261ab400380010d3e184c356820908ce0c1c18082fb01d20dbc20387ed0d6a1144340400388ce118415d40018002009c00186ad000a001e359811f023a043c31886810cde1d0c41b4005823e0474318823d0d01000e0138001032a0d94000804d004e065c0578467039611940e282fb060a03a435780030d620ddc1cc8005069e0dfc1c186b50cde001c3228151028a043408586310d02015411e80670caa1acc32d82cd05461862003c0e706b2081401484bb0ece0cec21684c2800b003c0168001004e1abc00186b107320ddc0268359032e081405781cb037e0bec23083050276001434080670a22196c16686b305860b9c2ae850d048d001600b81cb038a046c08586310cde01540aa87108007000401383e90d6d000602680af000a000c1f283e9000e0a140008659044e08fc33d863d0216035c346400787d21b22001c04d002a0a1414380030d7204cc3234003800a013400a8287000604cc1f3864e8007013400a8285019e047408786850ce61d0c11e800708961b12000c35900920a7c156833509a2133c001849b0e761d9c24c8001011e0ce40ad83aa802b0054013844507fd005600283e7004e065c1b58005002a19ec086867b021e18cc057810f02161a0c11e80430d7a085432e804f0d7d005623282270736153c14f8658800b0134013819708ce11840748015008a1b0c099836b079619240968287000a0a7c32b80d50c6e03ec35d811d021e1a1c33a823d0e861b2a07dc3ef0d9d0356115846506020c1408f811b021a1aec34386750c360e0c3da82e90cce13d436682d70aa1011600a804d015e0d6414280d50c6e011401284bd042503560268285074a0054013819707f202bc23381cb08ca06fc074836504c6068414f8657027601560188772802b009c0cb804d0456005414e80af08ce119417d8461060a03a402a813306d60f2c09680fb020a13d42a6854f04e20a1c08e8643008608f416680d50c960b0c2aa4105809a0a740998027032e119c230836b079604b407d8105050e047408f810f0c86189c320823d071a192c225864c820b0a740138197045602bc136861e81f700143234055804e065c02683f9002b0a741bb80af08ce119423180e906ca01541a780150ab2153c14282870306051c082814101f608b4168842f107e001a07dc285001e03ec057846508c2131c264873b09120f4c19b822f0d8a061c21282bd01a908be2308557015e0b9c20880d5015615520a3c1cb038a19cc0a881450a6d015614e838306ca02bc23381cb08ca0714074839303420a1414381830ce605440a28616809b0154349804d0d2a0fbc34e404d804e1a441248697053a092434b8377028e015434980af045e13ac265876f0462) (ReplayFast.packedGroup 6 0x32a05bc053016d0266029809880a3014c028401d803a014e0298516831302ac0c3c15b06061fca08bc1170db905a608686d880a70584029403b8e1e00ec037411381e2044a060c32d0181056e18e8186808b093402240c1818220720a8c48302d104760fe815a81d3070c074410f876e1e6a07ec4610ead03be1af818a800300043d240ed83ca0ed2074c1cb01f901c6196813708f9014e08e851301da03a402987bd02721c640f2807901de01c40c4854a80e303bc03c815f00e103ae0d680fe80e3143c0a8853880a704740388052811f11843f1407182be1452029c51300a60f0403c83a50a961f3c29640538a2603b407481350a2607942a581e10a7a0d0c075834d01d2109c209807100a60fbc06b808f021d047608e8516831314b40a8c31b082e12a428084b8823b144c07580ed01d204c408e85290a5607bc0fd81510a3e0f3419584770a0e1054287411d81d603b408e413183ca0f6a077c0ef0a7904760fe818881df151428780ef034614ec0f5813081df143c2a180eb01de07dc05c81a50856067c08e81950962151c281882e833f0bb429f411d81d603bc0ca81f7018e151c08e819e830707dc3ef404f862a013a098c31b03a603a41008197000e03fc2598131082a060a0d1c1ad035614ea0d0c09b0ffd06660d481d50f3211a20cbc4b7040106560fb80eb01de031c38d418987ba05420c3c2af0f5101c607580e900e1014e0c38052821f03ac07486f5021e1bc20c3c11702121b6a0c1c533082614d20b4c3ad02d211fc17a82ff0e7a06f41d141698372070c39e82f9074504b621c812c82cb06a40b2415b87ba1202023c421008d056630184310b79052602286de828f0554277810a828b059c0d8818c804704a4011414186c21cfa09bc43908660142099c4a70059013e0e9804f005904b6196847a823b069c016411b80d601a400e4015802a07d2052c0150149046600a87ac822b00540b44113802a1eea088c01507bd042e00a87be820b00543c540fd802a1f0207dc0150f3d039e00a84f481bb00541eb40c3802a030a054c0150151035600a8702819f005438540cb802a0eea05bc0150dfd027e00a87708133005420e4051802a0d3a00ec0150039010e24380278352200a00bc1c7037a062200ac527013e009c00b851903a60054176809908c20c7c02180510e46108404d832f0a821c5c24684b5102a158204cc209041a00942af40278a4e026401340af83a615f200fc1f7017206c400f4017802e149a016c1d30059023e08a811902121bea013c2f1004d01f6256831880af076c09880de806b00040e581bf026d006e0fe8056802f005c04f80150036154c28c81d3002a0bb42af807d065a15f425984a30e2e026c1768207041a0bc426680348037146404f81d3002a0c44176801700fa15f425a84d3011e006a04fc09905da14c204cc209041a009200bc483002d023e192808385520cca03ec209041a157c2a4832d01821d1200bc493002e02ec05c8346803714bc00a8556802f005c00d833103fe1e8426f40718df20424380406d83ee068a033c1e5078211b2032c1e50989018e0d6841303aa12e424a8501036a1e5a02bc3dd02a901560f781cf06522052029c6f1021a1b5a028c207041a0c7c163404f89f60372026c24d04ae094c3824049865a0c22022c24304961b82021c207041a2082020c2510dc5005600a8526807b020c18c403983621f7a00ac2f3002900d6104820d103e156a00ac0150a4e077c18d82070a420c9419984d7094613e43f084ab0852026c206806f0a45005600a851a805b07bc10040158a4e00541768524804f0bb42ad4015854e081c104826f004e005417a80cb0e1900a60ef84a309f20a2420b40278a420aa428e4025865e207a010c40d01361f1a00ac20b040e1c1c14983a5001f01e43e7400585661f9c2784003871608e2000c003000a00041ab879d002a1a040c286b308aa1134007401588a61164007c6b506fe1ab2002c00106e21c3c0e581bf001e000413282670f3a00140c2862a801f1cbc01c400580021c3c007837100860bec18282c9044a0a3c1468004801f000438781cb037e003c112828f00f9003e000879d037e07240204003800600041ab8021071a0e2c00780148043000c1aa8020800f077c39287128007001c00a800106e20bec182823d0005001e0008371044a0084003870f08ca1184212845507861b12010c015000e00041b8870f05f60c1401082690d72009411e804305920f0c1124025802a00040108269004a0d5a010c0150052001c00083570f3a1c3c3a58211004202ac0df830103920c140c6802506fe0b7c1e1824108a61a12012c683021621043384021800208443a5801506e20c1411e804309cd00560008021004a009c428800106ae1a841c18014804f047c012c0010f3a00940c280210c5e18e430984550c650096010800106e203a4012862f0c2620d44268632804b0084000804510a2046c33f402184560a9c000835706e2081c233846500420e0c3b5827500021c3c15387930e950086057800106ae0094013802106fa213a010c007021a19cc33a813300421902013c1cb038a18a4319837d02a218dc14e81450726185a012c11f1099001e00083a5040e0dc40038025004e18cc153846708ca043c4228628804f000438783a5039606fc09d80270196)))) (q (q (ReplayFast.packedGroup 6 0x120c23e8089078e0f5409b402586420452010c10f026d005601b82b7002a16842b585c503ae0bc42e382b30042135426b84e9094613e43ca80df013601e43fa85c304f20aa439385cd063e0b2418f81e501760754036809880430c9404185c30042033c2e64015802a009407e831f03ca07d2012c06300e200d400a82b3056e00dc0ab84d509ae137427484a3090e1c5c01381b50136022c3fa80250456056c0aa85e482b70c9413c82a90549055e19282b3010605542f283c3063a1fd43e180a300fe009411b81ca82ab073c01081ad082606640cb85b503de03042f3406380e200d401b801500c615e40aa84dd090e009c40c8569018215ea0aac325056e020c067856e80c70c9415b84b900c613fc04d84d30fea020c2b740718ace00d400a82b7006e01c42d780fd0b62033c2d282150052163a07ec15b002901c619280210b4a020c26e8487015e01c42cf80c10b6100d63c085710b4e005415982b7065e00d42f7846103ca0c7c18480250c1e0e2c21580fd090617c40aa81ba806b073c2098199032e183c2db81ef087a17c200ac035064a0824109815703da135c26e84a3090e201410888190bf200543ae41ed864a0adc04181c507920bc400ac1cf035a00a42418599002a17e20abc2b702ae12cc013820505e20cbc40c87a7041e07b40fc83dd0b31084e178857284130bc42d440358ae217a42d38805094612cc3c080350f4d075615981db01160754115802483eb02ec1e08029013211ca07ec20901f9056e18f848301d9008608380210fe900de15b815b0b8216842b585c505560c9419984d7094613e440285c70dd200dc2e6415b83ea089c1978213004e0894155815b0b6607e43d383dd03da164a112c1bb0b6e1e9c2f881ed03f20f742cb4213845a0a9c15b84b3094620ac38b80790136089415482ab0ba2084c1e182950ea202ec0dc8811106609ec001422d8ada0aac2b842278b460aac2d341f583ea089c01b8496844f0adc11283250666135c26e8157090e0acc01381c9036b076c25281b50b7d089617985d283eb0bcc2d14131865a07d201bc3c1063e07940328473090602ec04c802983ca07ec014813100da00dc3b14223879a0fda0e4c0bb065e183c0e482e084370bcc2e04037806e1dca107c20f0bf1069e10e827282af128c27c81a702ae15e42fb88050b5d084e2b685d5100a168a108c5c70ae602bc2dc420f8af616c440b86048103020403f801c82eb039c02880f30ea9055e3b487da82770b943d182330e8d04e61cf872c8247089c0ba40c3827604e409180f301e20144061809f01ca0ae40ab405383fe0ec41de813700a60f9c3d1420d87aa0e8a102c2f10b71080619382f1053608142f441c585e2177a0ddc8190b4d06d640c859e834f171c2e683130b41069619285f083470bc42fc40b585ee02d20c3c2f10bed05f617885c682ef071c0be417582ce0692040c0810039056e2e085a31032176a0aac4a7105d051e0b3843f0231045e114822506c60da438a40eb83f6068a04cc461065e0acc40881b908320c241c584430132129413f8826811f086c0874081813e1d6a013c1cf004d01b61e0872a8087045c3794035836a05da008c7c302b6061c00881c480531ca409881e5077e1cac01b8029037500b60e78042805307ec1e181e10242117c0258389006a020406e87cb028d003e00785fb064a17aa007c00f0bf500561e887ae801f00a400784830bfe003c15b85750b9207bc00a82f10be60bcc2f585d7010617841df87330f8616ac03c80ea802b07bc0e984d509ba140c243829b0dce080440c85bb0856069c03685aa801f00542c485fd056e15d42e485eb001e178404184d702be128c27c859b082e1c4c3938212801f00b42e485fd056e15d4108800e802b17f401685eb0b9215d401e85e1056e0574007c59b07ba003c19884d709ba128c27c84870fc2105c2558713074202bc04d8079081a0e942f985bb09b61fdc1108014805b1214014c20f005217f41e481e50782019c108859b024207ec098872b011e0dbc01b8773080a03740aa4029805217fc10887d10b3500a62ba820f056e1724014833302be135c26e859b094613e424388010fc212ac01681e102ea16aa014c5c90aea08342f08029096601c210ac2a907a2040a106c5750b9208343ac8070841f083c2c4400f86660bc415382ab001d084e03c83a5009616aa108c15f0b91083e0b085c880af0c6c25084f700ae1c4a007c5d7001e17ca106c31b064e0bc419985f305e60a9c00785d6841704841f0406187161d04030805d0e8d08261ce873c82a30f540a8420785660cc417140e5865e030c07242058a12134c04142038e8e06e402e807502160252096c3d9025907d621e811c83b707fc3b141d5864a0a920e5c0a9003a088c16341c98716064a0c5c21d0e11003e10b818b081a1e1418583a5001e1d7a0e2c27d015106e619784f0835312943ba41a3821603920cfc5e5055217ba0cac71308d60c5c2b7418b863a1f1c255809b09fe1f743bf407183de0754187820108a6115c1ae882e80a7014c038411b80a6046a09bc053026d000e0298002802b014c00a40a580a6029208ac0530229044602981108217014c08540fb80a603ea07ec05301f9039e02980e681bb014c06e40c380a6030a054c0530151035602980d4819f014c06740cb80a6) (q (ReplayFast.packedGroup 6 0x9cc17585d48027000400f87470192004c0028019068207ec0ce805f00ee100c0888152803f0244049808301c100660b380b9036202f43a380e10122020a00bc01707c10016198811c8003000400c802502ce06c407c81bf037a034405c84490202007c2428005031e00c412d802f0ef900160688167036202e42248101003e07ec20182cb035200bc0118193029a00cc002823b0282025a012c00103620264009c0bb013e00ba000c051004a033406b80d301320064043848503f61d8c0178001007e004c159821d0391004e00c81c5014a028a000c093065e07ec00080f5025204ac1e583fb07ee004c158402580a607ec053809901761d8c01181c905660092029c099005f00bc02c4051813200d401cc0a302c205f201ac7d501560162012c497004701ac06c401988c2078c0118167017206c405e87910892049c08080830031008e04c80390046009401b81610145009601c860b040a068c0f88052804700e405d81e30fde00941df841b01ba008c028808107f20dfc01a4081855e125a026c70f104501160fe8479086602b2012c33d067e0092020c081009a011402040ad81d21eda014c0290dc900660fd814f016e0632009c0190e92004c17040ab85661fe2052c213007a061a001c0030ad6173401e858081470bc42c3409f814e0362013c027013e1642013c027013e1682045c0610f121e8a015c48309b1009e04f80270132076c04580bb005e0cc4231840902fa06e4101822b0e9a00dc2b585c5092209e42e14027813e173c2b58311013207cc2e283d105e6170401582f1006e009c2e3401583fe129400a843d018e048a050c3270349027e034834a81330bb4007406985da01a202bc31b08ba015c003880f01fd025e1b383f6811b079c0e64089868a1f641c581b8810b05b405186c6804b0f14012405b890604b402d40838142029c00e4081809a052203fc413035a018a010c7a3056a0f640104077838e06f40c6407183a2073c2bf406f884602b43f8406d863e062a034c003001d018e0e9819680b7120c0a881e300b602dc17b846d0772035409b840a80b7078c05b846e80a710c416e4049843a00fa023c5dd0752161201bc5c305521712004c60700120772014c11f021a1bf2010c3d500a1004e00982e48037118c0244019846a0dfc1724015865a07e2009c2b90885003600c800d00260392004c1d903ae1822001c015008e000c00485c30036005402384d90b9a15ac0ef82b703c2171401083250106173c26a84d70a06128c27c849f082e0654398859080430cbc023801b0dd600a200dc015006e011c22f87fb090a0cb408e80210242014c00d4059865e02ec075405380a61f1201bc015008e1fec2428015006e011e004817c80730c7c023402781561fd2005c2f30bb5002600580150242078405d802f065e03ac078881b0011002e00483c3004e005400180bb065e002c24b82af00720b8417b8303060a0ae414880590432018a01cc02f03c20e2c0a1823700b6038c2048039013e20b2031c1f7028d002e00480150006125c05d80b50dda0f0c15780bf052e002c02dc02f03c21d8c04081c30e410166215806d03560812013c0150012000c0ed805b00a6009c24b8059026d016e09283ae80b30abc0f080f304320e543bb87ab04ed009e02980bb027602d437680bf055e0a5c005c07f0129002605d8015005e0cbc01382b301560db4170838b00b207ec0758763001600240c9811b014a036403787e502f61c7202cc0bb065e009c15982e106da005405581e100521fec242814300b2018c0d8818280b302ec197836d05660b841c581c9050612943b180d90fb207043b28190805300dc00a402781760054017832f03c2009c090845f03f603ac01487630712029c3e280dd084a014c39a8145011a1fac1724027856e005401382a700b2016c038842b061a068c231805300d101c615380bb0926183c17282b904be08d407382b70346088c081405b802a016401382a701760adc22283f307da016c2158069061a068a036c213034604cc417406983c2076c0ff8433087210243e28085038e03cc08c405b8f4602d437682e5090a20c411a878f016d0166158802781760adc00a8059092e009c04b806d03ee129402d8182804f00540f0846303b6009c04484930812045c19183d5027204dc16c839504d9016605d8015088a125c02c8485078201c404b806900ed023e2f382a90be101a605d841b083e023c035806904521e3437781830885023e20d81e101b2023c0bf8443016e07dc09f4077885602ec017832f056e07843e4883105ee0be41708237028608d404f801d0306110c1c480e300ee01e410981a310561fa44174097856e06c4036408f87160dfc13a407187820adc0f080b505ca20c411a80b7024a1e44036c1c5040a08040d14059805e07840ed81ff00a610243b981170dde01b4219807100b20cfc1ca880702e90166219847903c204dc08c812502ee04d41d1805900ea044a038c0d7027a09dc077811880db014c0ff832f03c21e8c1ea80c2804311e40104003863a0acc00140638716078422187d9069205ac0c8806f07c603c404b825907f900de159860f017606e41c5802f03c2076c0298433081201743bb809f040603cc106805080070cbc04782b3015602ec30784cd09ce000c0dc403587020b92013c32f03fe) (ReplayFast.packedGroup 5 0xbc004c32b00310016015805b003e0bac0074003812604c4045800f003600442318091005a0014215843b086a0bac00f800302160024006871f036201bc00e80fb01d200f41d7802280130bac00f84130e4e13f4177848b002a116c08d8008805300a407b8043021205a201bc00f0856204201ac02300f6006a019c00b003e00cc00d809d001900ce01680170036013c00f4031801600960af8024805f07bc1d9402d835e002a000c00102b1009e00085bc804b00042ce40238002178a00fc0010be90076000858a803700042bb4019800217b200bc0010c05005600085d88027002c00081610b1500460008600801b00042d6400b8b960006034800080130e440d3400381660212000c009000607fc19884630072000404c81db0176030415982e1001a1024103805d040605bc04a801b00e60c7c0464009800600e40048091012602a404c80bb01820acc0e480110046007400580b0802300040d9400b838e0f82004c00303b60262001c01100720bb400780130c1a0004004832f01760db4215800b0006067c01b81ef105e141c28184f908d6011c15485830b4a15bc06d814b02e6015a001c01100720bb40078013065e02ec1b6842b0016183418680030b85004e01c831f05da003c159832f01760b841b6838b08560044005832700020adc00b8761094a00540f481fb0fb200dc23a82c900e2004c0d08506802f0cbc05d836d05660b8418f846105b20e2c0e4805d00ea0a04054834900da110c042801c802300e4176800f0022009c19780bb06da10ac0058327056e00643b084a5002a07a40448475020e142c10d802d002d006600882b3065e02ec170831d0392017404a8217055e1ee200ac0bb0ec207a416e401185660cbc05d82e103f61d8c0e4805d01220052005c58d0af6002c04780a10031002e01c82ed001e0acc19780bb05c20db41c5800b094a10dc0e480cb0021002e19780bb06da0224083800a80330c4403e85e6802f16dc15585b2802b02a43f940138ac605742b2400182e2009c00080130fa6000400987ab01ae02440418099002a00bc0188016802700043d0800100261ec400980910126020c00c87d50216007c04c80350566021c02481c8803f061401d40198126024404180130002001400c8463003e00bc2198439006600fc0a08024807f00042318013003e00bc0028433087200cc04980910106006424b800508721f440628087007e087c022403383f606040bc80f50209007e00087d101260244041800500320d0439f801f0f0e0fd437b804d07c1007e000800500320d0439f80930122020c00f802590460f8200fc001000a003c030870f0082))) (q (ReplayFast.packedGroup 3 0x3400f840d074a01e404d80770026007401a8189075e1fdc00a82210021004e00d800b004e02bc25984a3000a105c03c81eb005a001c1d2807f001a012c012401181b604bc0db8163004204dc177800e8003006c00581d3005a0044000801100160584018820b003900460d8801300461d7424980d7001e066c00882eb003e0c7c0768028804702e40114013836202e40098023802e0024006801b0016074c016803300aa00dc017401389060046406800300610016008800b005a0014241801b03a60002002c0130032019418f801f00ce103400d800b004e00140b2800c8033002c00d81d3005a000600580170002) (q (ReplayFast.packedGroup 1 0x74c0168017001200bc215842f001e031c2708023000b000400d800b03a600b401381eb003202bc25884b30946001422e807f088e018c00384170fc2) (ReplayFast.packedGroup 0 0x28031000220343d0800280030014000801b0016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13015 : (runProg 6 (evenMask 217) (s13015,get4 s13015 0) p13015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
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
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h64 h76 h79 h80 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u76 Z804 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s13015 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1629 u16 16) u64 64),(R u49 Z2895 49),(R (R (R Z4896 u8 8) u72 72) u112 112)⟩,⟨Z292,(R Z1920 u103 103),Z3263,Z6504⟩,⟨Z980,(R u109 Z2320 109),Z3879,(R Z7631 u64 64)⟩,⟨Z1344,(R u113 Z2604 113),(R (R (R Z4802 u8 8) u72 72) u96 96),Z1344⟩⟩,⟨⟨(R u1 Z36 1),Z1755,Z2991,Z5772⟩,⟨(R u76 Z488 76),Z1987,Z3451,Z6580⟩,⟨(R u93 Z1070 93),(R u109 Z2363 109),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u93 Z1070 93)⟩,⟨Z1408,(R u113 Z2720 113),(R (R (R Z4827 u8 8) u72 72) u96 96),Z1408⟩⟩,⟨⟨Z88,Z1819,(R Z3046 u124 124),Z6052⟩,⟨(R u76 Z548 76),(R u44 Z2151 44),Z3637,(R Z6672 u64 64)⟩,⟨Z1148,(R u113 Z2508 113),Z4448,Z1148⟩,⟨(R u93 Z1489 93),(R u120 Z2775 120),(R (R (R Z4849 u8 8) u72 72) u96 96),(R u93 Z1489 93)⟩⟩,⟨⟨(R u65 Z129 65),Z1851,(R u109 (R u93 Z3141 93) 109),Z6224⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z2237 u108 108),Z3811,Z6842⟩,⟨(R u24 (R u20 Z1212 20) 24),(R u113 Z2550 113),Z4692,(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u93 Z1531 93),Z2831,(R (R Z4870 u8 8) u72 72),(R u93 Z1531 93)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u113 (R u65 Z1701 65) 113),(R u113 Z2934 113),(R (R Z5146 u78 78) u96 96)⟩,⟨(R (R Z299 u72 72) u78 78),Z1940,Z3319,Z6524⟩,⟨(R u24 (R u20 Z990 20) 24),(R u109 (R Z2328 u77 77) 109),Z3885,Z7789⟩,⟨Z1354,(R u113 Z2614 113),(R (R Z4807 u8 8) u72 72),Z1354⟩⟩,⟨⟨(R u1 Z42 1),Z1763,(R Z2996 u124 124),Z5980⟩,⟨(R u76 Z500 76),Z2032,Z3458,Z6596⟩,⟨(R u93 Z1083 93),(R u45 Z2394 45),(R (R Z4042 u8 8) u72 72),(R u93 Z1083 93)⟩,⟨Z1414,Z2754,(R (R Z4831 u8 8) u72 72),Z1414⟩⟩,⟨⟨(R u1 Z101 1),Z1825,(R Z3050 u124 124),Z6088⟩,⟨(R u80 (R u76 Z592 76) 80),(R Z2185 u108 108),Z3645,(R Z6688 u64 64)⟩,⟨Z1167,(R u113 Z2515 113),Z4508,Z1167⟩,⟨(R u93 Z1495 93),Z2780,(R (R (R Z4853 u8 8) u72 72) u96 96),(R u93 Z1495 93)⟩⟩,⟨⟨(R u76 Z176 76),Z1860,(R Z3181 u64 64),Z6284⟩,⟨(R u113 (R u65 Z866 65) 113),Z2241,Z3823,Z7029⟩,⟨(R u93 Z1286 93),(R u113 Z2554 113),(R (R (R Z4756 u8 8) u72 72) u78 78),(R u93 Z1286 93)⟩,⟨Z1553,(R u120 Z2871 120),(R (R (R Z4876 u8 8) u72 72) u103 103),Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1734,(R u60 Z2958 60),Z5441⟩,⟨(R u79 Z340 79),Z1971,Z3341,Z6540⟩,⟨(R u20 Z997 20),(R u45 Z2333 45),(R (R (R Z3980 u8 8) u72 72) u78 78),Z7846⟩,⟨Z1358,Z2628,(R (R (R Z4815 u8 8) u72 72) u96 96),Z1358⟩⟩,⟨⟨(R u65 Z64 65),Z1788,(R u60 Z3006 60),Z6000⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z2078 u72 72) u103 103) u112 112),Z3614,Z6616⟩,⟨(R u24 Z1111 24),(R u109 (R u79 Z2424 79) 109),(R Z4168 u78 78),(R u24 Z1111 24)⟩,⟨(R u76 Z1442 76),(R u120 Z2764 120),(R (R Z4837 u8 8) u72 72),(R u76 Z1442 76)⟩⟩,⟨⟨(R u65 Z115 65),(R u44 Z1832 44),(R u60 Z3061 60),Z6132⟩,⟨(R u80 (R u76 Z602 76) 80),Z2189,Z3690,Z6704⟩,⟨(R Z1196 u88 88),(R u49 Z2523 49),Z4600,(R Z1196 u88 88)⟩,⟨(R u29 Z1502 29),Z2807,(R (R Z4859 u8 8) u72 72),(R u29 Z1502 29)⟩⟩,⟨⟨(R u65 Z221 65),Z1867,Z3208,Z6428⟩,⟨Z926,(R u60 (R u44 Z2254 44) 60),Z3861,Z7498⟩,⟨Z1307,(R u113 Z2558 113),(R (R (R (R Z4760 u8 8) u72 72) u78 78) u103 103),Z1307⟩,⟨(R u29 Z1566 29),(R u120 Z2878 120),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u29 Z1566 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1750,Z2978,(R Z5559 u103 103)⟩,⟨(R Z455 u77 77),Z1975,Z3382,Z6560⟩,⟨(R u24 (R u20 Z1002 20) 24),(R u45 Z2338 45),(R (R (R Z4008 u8 8) u72 72) u96 96),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1394,(R u49 Z2682 49),(R (R Z4819 u8 8) u72 72),Z1394⟩⟩,⟨⟨(R u65 Z68 65),(R Z1814 u103 103),Z3042,Z6020⟩,⟨(R u79 (R u76 Z544 76) 79),(R u109 Z2121 109),Z3620,Z6656⟩,⟨(R Z1144 u88 88),(R u49 Z2495 49),Z4414,(R Z1144 u88 88)⟩,⟨(R u93 Z1484 93),(R u120 Z2771 120),(R (R Z4842 u8 8) u72 72),(R u93 Z1484 93)⟩⟩,⟨⟨(R u65 Z125 65),Z1845,(R u60 (R u44 Z3072 44) 60),(R Z6168 u64 64)⟩,⟨(R (R u76 Z615 76) u108 108),Z2229,Z3762,(R Z6805 u64 64)⟩,⟨Z1200,(R u49 Z2528 49),(R Z4648 u103 103),Z1200⟩,⟨(R u29 Z1507 29),(R u120 Z2818 120),(R (R (R Z4863 u8 8) u72 72) u112 112),(R u29 Z1507 29)⟩⟩,⟨⟨Z247,(R u45 Z1873 45),Z3242,Z6444⟩,⟨(R Z932 u84 84),(R u109 Z2315 109),Z3874,(R Z7565 u64 64)⟩,⟨Z1335,(R u49 Z2589 49),(R (R (R Z4766 u8 8) u72 72) u78 78),Z1335⟩,⟨(R u93 Z1592 93),(R u120 (R Z2889 u88 88) 120),(R (R Z4888 u8 8) u72 72),(R u93 Z1592 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u49 (R u1 Z1669 1) 49),(R u113 Z2921 113),(R (R (R Z4897 u8 8) u72 72) u112 112)⟩,⟨(R (R Z294 u72 72) u78 78),Z1924,(R u120 Z3292 120),Z6512⟩,⟨(R Z983 u84 84),(R u109 Z2322 109),Z3880,Z7725⟩,⟨Z1347,(R u113 Z2605 113),(R (R Z4804 u8 8) u72 72),Z1347⟩⟩,⟨⟨(R u1 Z37 1),Z1756,Z2992,Z5841⟩,⟨(R u76 Z489 76),Z1996,Z3452,Z6584⟩,⟨(R u93 Z1076 93),(R (R Z2381 u78 78) u112 112),(R (R Z4024 u8 8) u72 72),(R u93 Z1076 93)⟩,⟨Z1409,Z2731,(R (R Z4828 u8 8) u72 72),Z1409⟩⟩,⟨⟨(R u1 Z90 1),(R u44 Z1820 44),(R Z3047 u124 124),Z6060⟩,⟨(R u79 Z551 79),Z2156,Z3639,Z6676⟩,⟨(R u24 Z1154 24),(R u113 Z2510 113),(R Z4450 u112 112),(R u24 Z1154 24)⟩,⟨(R u93 Z1490 93),(R u120 Z2776 120),(R (R (R Z4850 u8 8) u72 72) u96 96),(R u93 Z1490 93)⟩⟩,⟨⟨(R u65 Z130 65),Z1854,(R u109 (R u93 Z3147 93) 109),Z6256⟩,⟨(R u80 (R u79 Z758 79) 80),(R Z2238 u108 108),Z3813,Z6850⟩,⟨Z1254,(R u113 Z2551 113),(R (R (R Z4753 u8 8) u72 72) u78 78),Z1254⟩,⟨(R u93 Z1533 93),(R Z2839 u103 103),(R (R (R Z4871 u8 8) u72 72) u112 112),(R u93 Z1533 93)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u113 (R u65 Z1704 65) 113),Z2942,(R Z5158 u78 78)⟩,⟨Z300,Z1943,Z3333,Z6528⟩,⟨(R u24 (R u20 Z994 20) 24),(R u45 Z2330 45),Z3886,Z7810⟩,⟨Z1355,(R u113 Z2615 113),(R (R (R Z4808 u8 8) u72 72) u112 112),Z1355⟩⟩,⟨⟨(R u1 Z44 1),Z1765,Z2999,Z5988⟩,⟨(R u76 Z501 76),Z2035,Z3498,(R Z6600 u64 64)⟩,⟨Z1091,(R u45 Z2396 45),(R (R Z4046 u8 8) u72 72),Z1091⟩,⟨(R u60 Z1420 60),(R Z2757 u56 56),(R (R Z4832 u8 8) u72 72),(R u60 Z1420 60)⟩⟩,⟨⟨(R u1 Z102 1),(R u44 Z1826 44),(R u60 Z3054 60),Z6092⟩,⟨(R u80 (R u76 Z596 76) 80),(R Z2186 u108 108),Z3649,Z6692⟩,⟨Z1190,(R u113 Z2518 113),(R Z4546 u96 96),Z1190⟩,⟨(R u93 Z1497 93),Z2785,(R (R (R (R Z4854 u8 8) u72 72) u96 96) u112 112),(R u93 Z1497 93)⟩⟩,⟨⟨(R u76 Z182 76),Z1863,(R Z3182 u64 64),Z6412⟩,⟨(R u113 (R u65 Z872 65) 113),(R u60 (R u44 Z2245 44) 60),Z3824,Z7165⟩,⟨(R u93 Z1287 93),(R u113 Z2555 113),(R (R (R (R Z4757 u8 8) u72 72) u78 78) u96 96),(R u93 Z1287 93)⟩,⟨(R u29 Z1554 29),(R u120 Z2872 120),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u29 Z1554 29)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1735,(R u60 Z2959 60),Z5526⟩,⟨(R u79 Z343 79),Z1972,Z3351,Z6548⟩,⟨(R u20 Z999 20),(R u45 Z2335 45),(R (R Z3990 u8 8) u72 72),(R Z7848 u64 64)⟩,⟨Z1359,(R u120 Z2660 120),(R (R Z4816 u8 8) u72 72),Z1359⟩⟩,⟨⟨(R u65 Z65 65),Z1789,Z3037,Z6008⟩,⟨(R u76 Z541 76),(R u109 Z2110 109),Z3615,Z6620⟩,⟨Z1140,(R (R Z2459 u16 16) u64 64),Z4318,Z1140⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z2768,(R (R Z4839 u8 8) u72 72),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z116 65),(R u44 Z1833 44),(R u60 (R u44 Z3062 44) 60),Z6136⟩,⟨(R u80 (R u76 Z603 76) 80),(R u44 Z2197 44),Z3756,(R Z6708 u64 64)⟩,⟨(R Z1197 u88 88),(R u49 Z2524 49),Z4616,(R Z1197 u88 88)⟩,⟨(R u29 Z1503 29),(R Z2810 u56 56),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u29 Z1503 29)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1868 u108 108),Z3209,Z6432⟩,⟨Z927,(R u60 (R u44 Z2259 44) 60),Z3866,(R Z7500 u64 64)⟩,⟨Z1317,Z2575,(R (R (R Z4761 u8 8) u72 72) u78 78),Z1317⟩,⟨(R u29 Z1568 29),(R u120 Z2880 120),(R (R Z4883 u8 8) u72 72),(R u29 Z1568 29)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1751,Z2979,(R Z5606 u96 96)⟩,⟨Z459,Z1976,Z3384,Z6564⟩,⟨(R u24 (R u20 Z1006 20) 24),(R u45 Z2339 45),(R (R Z4012 u8 8) u72 72),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1395,(R u113 Z2708 113),(R (R Z4820 u8 8) u72 72),Z1395⟩⟩,⟨⟨(R u65 Z69 65),Z1815,Z3043,Z6024⟩,⟨(R u79 (R u76 Z545 76) 79),(R u109 Z2122 109),Z3632,Z6660⟩,⟨(R Z1145 u88 88),(R u49 Z2505 49),Z4422,(R Z1145 u88 88)⟩,⟨(R u93 Z1485 93),(R u120 Z2772 120),(R (R Z4843 u8 8) u72 72),(R u93 Z1485 93)⟩⟩,⟨⟨(R u65 Z126 65),Z1847,(R (R u60 Z3074 60) u64 64),Z6204⟩,⟨(R u45 (R u29 Z628 29) 45),Z2232,Z3763,Z6815⟩,⟨(R u24 (R u20 Z1202 20) 24),(R u49 Z2530 49),Z4652,(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u29 Z1508 29),(R u120 Z2820 120),(R (R Z4867 u8 8) u72 72),(R u29 Z1508 29)⟩⟩,⟨⟨Z267,(R u109 Z1905 109),Z3258,(R Z6448 u64 64)⟩,⟨(R Z933 u84 84),(R u109 Z2316 109),Z3875,Z7582⟩,⟨Z1337,(R u49 Z2591 49),(R (R (R Z4767 u8 8) u72 72) u78 78),Z1337⟩,⟨(R u93 (R u79 Z1593 79) 93),(R u120 (R Z2890 u88 88) 120),(R (R (R Z4889 u8 8) u72 72) u112 112),(R u93 (R u79 Z1593 79) 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u49 (R u1 Z1675 1) 49),(R u113 Z2928 113),(R (R Z4903 u8 8) u72 72)⟩,⟨(R (R Z295 u72 72) u78 78),Z1936,(R (R (R Z3313 u96 96) u112 112) u124 124),Z6516⟩,⟨(R Z985 u84 84),(R u109 Z2323 109),Z3881,Z7735⟩,⟨Z1348,(R u113 Z2612 113),(R (R (R Z4805 u8 8) u72 72) u103 103),Z1348⟩⟩,⟨⟨(R u1 Z39 1),Z1761,(R Z2993 u124 124),Z5852⟩,⟨Z495,Z1999,Z3454,Z6588⟩,⟨(R u93 Z1077 93),(R u45 Z2384 45),(R (R Z4028 u8 8) u72 72),(R u93 Z1077 93)⟩,⟨Z1412,Z2734,(R (R Z4829 u8 8) u72 72),Z1412⟩⟩,⟨⟨(R u1 Z92 1),Z1822,(R Z3048 u124 124),Z6072⟩,⟨(R u79 Z556 79),(R Z2183 u108 108),Z3642,Z6680⟩,⟨(R u24 Z1155 24),(R u113 Z2512 113),Z4462,(R u24 Z1155 24)⟩,⟨(R u93 Z1492 93),Z2777,(R (R (R (R Z4851 u8 8) u72 72) u96 96) u103 103),(R u93 Z1492 93)⟩⟩,⟨⟨Z141,Z1856,(R u109 (R u93 Z3150 93) 109),Z6272⟩,⟨(R u79 (R Z776 u77 77) 79),(R Z2239 u108 108),Z3816,(R Z6873 u64 64)⟩,⟨(R u29 Z1255 29),(R u113 Z2552 113),(R (R (R Z4754 u8 8) u72 72) u78 78),(R u29 Z1255 29)⟩,⟨(R u93 Z1535 93),(R u120 Z2867 120),(R (R Z4874 u8 8) u72 72),(R u93 Z1535 93)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u113 (R u65 Z1705 65) 113),Z2946,(R Z5163 u78 78)⟩,⟨(R (R Z321 u8 8) u15 15),Z1962,Z3337,(R Z6532 u64 64)⟩,⟨(R u24 (R u20 Z995 20) 24),(R u45 Z2331 45),Z3946,Z7835⟩,⟨Z1356,(R u113 Z2616 113),(R (R Z4812 u8 8) u72 72),Z1356⟩⟩,⟨⟨(R u1 Z45 1),Z1786,(R u60 Z3002 60),Z5992⟩,⟨Z505,(R (R Z2053 u8 8) u56 56),Z3566,Z6608⟩,⟨Z1095,(R u109 Z2420 109),(R (R Z4146 u78 78) u96 96),Z1095⟩,⟨(R u60 Z1426 60),(R u120 Z2762 120),(R (R (R Z4833 u8 8) u72 72) u112 112),(R u60 Z1426 60)⟩⟩,⟨⟨(R u1 Z103 1),(R u44 Z1827 44),(R u60 (R u44 Z3055 44) 60),Z6096⟩,⟨(R u80 (R u76 Z597 76) 80),Z2187,Z3680,Z6696⟩,⟨Z1193,(R u113 Z2519 113),(R Z4560 u103 103),Z1193⟩,⟨(R u93 (R Z1499 u77 77) 93),Z2787,(R (R (R Z4857 u8 8) u72 72) u96 96),(R u93 (R Z1499 u77 77) 93)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z1865 u108 108),Z3206,Z6416⟩,⟨(R u113 (R u65 Z875 65) 113),(R u60 (R u44 Z2248 44) 60),Z3854,Z7285⟩,⟨(R u93 Z1292 93),(R u113 Z2556 113),(R (R (R Z4758 u8 8) u72 72) u78 78),(R u93 Z1292 93)⟩,⟨(R u29 Z1555 29),(R u120 Z2874 120),(R (R (R (R Z4878 u8 8) u72 72) u103 103) u112 112),(R u29 Z1555 29)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1736,(R u60 Z2962 60),Z5531⟩,⟨(R (R Z349 u72 72) u103 103),Z1973,Z3352,Z6552⟩,⟨(R u24 (R u20 Z1000 20) 24),(R u45 Z2336 45),(R (R Z3994 u8 8) u72 72),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1360,(R u120 Z2666 120),(R (R Z4817 u8 8) u72 72),Z1360⟩⟩,⟨⟨(R u65 Z66 65),Z1799,Z3038,Z6012⟩,⟨(R u76 Z542 76),(R u109 Z2115 109),Z3618,Z6624⟩,⟨(R Z1142 u88 88),(R u49 Z2490 49),Z4362,(R Z1142 u88 88)⟩,⟨(R u29 Z1473 29),Z2769,(R (R Z4840 u8 8) u72 72),(R u29 Z1473 29)⟩⟩,⟨⟨(R u65 Z117 65),(R u44 Z1835 44),(R u60 (R u44 Z3066 44) 60),Z6140⟩,⟨(R u76 Z605 76),(R u44 Z2198 44),Z3758,(R Z6712 u64 64)⟩,⟨(R Z1198 u88 88),(R u49 Z2525 49),(R Z4624 u103 103),(R Z1198 u88 88)⟩,⟨(R u29 Z1504 29),(R u120 Z2815 120),(R (R Z4861 u8 8) u72 72),(R u29 Z1504 29)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1869 u108 108),(R Z3234 u64 64),Z6436⟩,⟨Z929,(R u109 Z2313 109),Z3868,Z7554⟩,⟨Z1323,(R u49 Z2578 49),(R (R (R Z4762 u8 8) u72 72) u78 78),Z1323⟩,⟨(R u93 Z1590 93),(R u120 Z2883 120),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u93 Z1590 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1753,Z2989,Z5610⟩,⟨Z478,Z1983,Z3417,(R Z6568 u64 64)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R u109 Z2360 109),(R (R Z4016 u8 8) u72 72),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1406,(R u113 Z2713 113),(R (R (R Z4821 u8 8) u72 72) u112 112),Z1406⟩⟩,⟨⟨(R u65 Z71 65),(R Z1817 u103 103),Z3044,(R Z6028 u64 64)⟩,⟨(R u76 Z546 76),Z2136,Z3633,Z6664⟩,⟨Z1146,(R u113 Z2506 113),(R Z4426 u96 96),Z1146⟩,⟨(R u93 Z1486 93),(R u120 Z2773 120),(R (R (R Z4844 u8 8) u72 72) u112 112),(R u93 Z1486 93)⟩⟩,⟨⟨(R u65 Z127 65),Z1848,(R u45 (R u29 Z3115 29) 45),Z6212⟩,⟨(R Z694 u16 16),Z2235,Z3764,(R Z6817 u64 64)⟩,⟨(R u24 Z1203 24),(R u49 Z2532 49),Z4668,(R u24 Z1203 24)⟩,⟨(R u29 Z1509 29),(R u120 Z2822 120),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u29 Z1509 29)⟩⟩,⟨⟨(R Z270 u8 8),(R u109 Z1906 109),Z3260,Z6496⟩,⟨Z962,(R u109 Z2318 109),Z3876,(R Z7622 u64 64)⟩,⟨Z1341,(R u113 Z2602 113),(R (R Z4799 u8 8) u72 72),Z1341⟩,⟨(R u93 Z1594 93),(R u120 (R Z2891 u88 88) 120),(R (R Z4892 u8 8) u72 72),(R u93 Z1594 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u113 (R u65 Z1695 65) 113),(R u113 Z2933 113),(R Z5100 u78 78)⟩,⟨(R (R Z297 u72 72) u78 78),Z1937,Z3318,Z6520⟩,⟨(R Z986 u84 84),(R u109 Z2325 109),Z3882,Z7761⟩,⟨Z1353,(R u113 Z2613 113),(R (R Z4806 u8 8) u72 72),Z1353⟩⟩,⟨⟨(R u1 Z40 1),Z1762,(R Z2994 u124 124),Z5956⟩,⟨(R u76 Z499 76),Z2030,Z3456,Z6592⟩,⟨(R u93 Z1082 93),(R u45 Z2385 45),(R (R (R Z4032 u8 8) u72 72) u112 112),(R u93 Z1082 93)⟩,⟨Z1413,Z2742,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1413⟩⟩,⟨⟨(R u1 Z99 1),(R u44 Z1823 44),(R Z3049 u124 124),Z6080⟩,⟨(R u79 Z557 79),(R Z2184 u108 108),Z3644,Z6684⟩,⟨(R u24 Z1158 24),(R u113 Z2513 113),Z4466,(R u24 Z1158 24)⟩,⟨(R u93 Z1493 93),Z2778,(R (R (R Z4852 u8 8) u72 72) u96 96),(R u93 Z1493 93)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z1857,(R u109 (R u93 Z3151 93) 109),Z6280⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z2240 u108 108),Z3821,Z6876⟩,⟨(R u93 Z1281 93),(R u113 Z2553 113),(R (R (R Z4755 u8 8) u72 72) u78 78),(R u93 Z1281 93)⟩,⟨(R (R Z1552 u78 78) u96 96),(R u120 Z2868 120),(R (R Z4875 u8 8) u72 72),(R (R Z1552 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1733,(R u60 Z2947 60),(R Z5432 u96 96)⟩,⟨(R Z323 u8 8),Z1963,Z3339,Z6536⟩,⟨(R u24 (R u20 Z996 20) 24),(R u45 Z2332 45),(R (R (R Z3978 u8 8) u72 72) u78 78),Z7844⟩,⟨Z1357,(R u113 Z2617 113),(R (R Z4813 u8 8) u72 72),Z1357⟩⟩,⟨⟨(R u65 Z62 65),Z1787,(R u60 Z3005 60),Z5996⟩,⟨(R Z536 u12 12),(R u120 Z2068 120),Z3589,Z6612⟩,⟨Z1105,(R u109 (R u79 Z2421 79) 109),(R (R Z4160 u78 78) u103 103),Z1105⟩,⟨(R u60 (R u20 Z1431 20) 60),(R u120 Z2763 120),(R (R Z4836 u8 8) u72 72),(R u60 (R u20 Z1431 20) 60)⟩⟩,⟨⟨(R u1 Z104 1),Z1831,(R u60 (R u44 Z3060 44) 60),(R Z6100 u64 64)⟩,⟨(R u76 Z599 76),(R Z2188 u108 108),Z3689,(R Z6700 u64 64)⟩,⟨(R Z1195 u88 88),(R u113 Z2521 113),(R Z4592 u103 103),(R Z1195 u88 88)⟩,⟨(R u29 Z1501 29),Z2803,(R (R (R Z4858 u8 8) u72 72) u96 96),(R u29 Z1501 29)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1866 u108 108),Z3207,Z6420⟩,⟨(R u113 (R u65 Z876 65) 113),(R u60 (R u44 Z2250 44) 60),Z3860,Z7390⟩,⟨Z1304,(R u113 Z2557 113),(R (R (R Z4759 u8 8) u72 72) u78 78),Z1304⟩,⟨(R u29 Z1557 29),(R u120 Z2877 120),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u29 Z1557 29)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1749,Z2965,(R Z5543 u103 103)⟩,⟨(R u1 Z408 1),Z1974,Z3373,Z6556⟩,⟨(R u24 (R u20 Z1001 20) 24),(R u45 Z2337 45),(R (R (R Z4006 u8 8) u72 72) u96 96),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1369,(R (R Z2678 u84 84) u124 124),(R (R (R Z4818 u8 8) u72 72) u103 103),Z1369⟩⟩,⟨⟨(R u65 Z67 65),Z1800,Z3041,Z6016⟩,⟨(R u79 (R u76 Z543 76) 79),(R u109 Z2116 109),Z3619,(R Z6628 u64 64)⟩,⟨(R Z1143 u88 88),(R u49 Z2491 49),(R Z4392 u103 103),(R Z1143 u88 88)⟩,⟨(R u29 Z1483 29),Z2770,(R (R (R Z4841 u8 8) u72 72) u103 103),(R u29 Z1483 29)⟩⟩,⟨⟨(R u65 Z118 65),(R u44 Z1838 44),(R u60 (R u44 Z3068 44) 60),Z6156⟩,⟨(R u80 (R u76 Z608 76) 80),Z2209,Z3759,Z6803⟩,⟨(R Z1199 u88 88),(R u49 Z2527 49),(R Z4644 u103 103),(R Z1199 u88 88)⟩,⟨(R u29 Z1506 29),(R u120 Z2817 120),(R (R Z4862 u8 8) u72 72),(R u29 Z1506 29)⟩⟩,⟨⟨(R Z244 u77 77),(R Z1870 u108 108),(R Z3235 u64 64),Z6440⟩,⟨(R Z931 u84 84),(R u109 Z2314 109),Z3873,Z7559⟩,⟨Z1330,(R u49 Z2587 49),(R (R (R (R Z4763 u8 8) u72 72) u78 78) u112 112),Z1330⟩,⟨(R u93 (R u79 Z1591 79) 93),(R u120 (R Z2888 u88 88) 120),(R (R Z4887 u8 8) u72 72),(R u93 (R u79 Z1591 79) 93)⟩⟩⟩,⟨⟨⟨Z35,Z1754,Z2990,(R Z5753 u103 103)⟩,⟨(R Z483 u12 12),Z1984,Z3422,Z6572⟩,⟨(R u24 (R u20 Z1008 20) 24),(R u109 Z2361 109),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1407,(R u113 Z2719 113),(R (R Z4826 u8 8) u72 72),Z1407⟩⟩,⟨⟨Z87,Z1818,Z3045,Z6036⟩,⟨(R u76 Z547 76),(R u44 Z2150 44),Z3635,Z6668⟩,⟨(R Z1147 u88 88),(R u113 Z2507 113),Z4446,(R Z1147 u88 88)⟩,⟨(R u93 Z1488 93),(R u120 Z2774 120),(R (R Z4848 u8 8) u72 72),(R u93 Z1488 93)⟩⟩,⟨⟨(R u65 Z128 65),Z1850,(R u45 (R u29 Z3121 29) 45),Z6216⟩,⟨(R Z695 u16 16),(R Z2236 u108 108),Z3765,Z6839⟩,⟨(R u24 (R u20 Z1206 20) 24),(R u113 Z2549 113),Z4688,(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u29 Z1510 29),Z2828,(R (R Z4869 u8 8) u72 72),(R u29 Z1510 29)⟩⟩,⟨⟨Z283,(R u109 Z1917 109),Z3261,Z6500⟩,⟨Z979,(R u109 Z2319 109),Z3878,Z7625⟩,⟨Z1343,(R u113 Z2603 113),(R (R Z4800 u8 8) u72 72),Z1343⟩,⟨(R u93 (R u79 Z1595 79) 93),(R u120 (R Z2892 u88 88) 120),(R (R Z4893 u8 8) u72 72),(R u93 (R u79 Z1595 79) 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13015 ok13015)
