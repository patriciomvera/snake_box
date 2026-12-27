import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s26807 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 8264925054926368129048) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 123157382692916) (lf 8389107741) (lf 8389107741)) (node (lf 999920077649821850) (lf 118760409858116) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 4899020807) (lf 3293511) (lf 4899020807) (lf 4899020807)) (node (lf 128105521160359) (lf 7084369465202851627036) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 936833943771676680) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1925315)) (node (node (lf 1225023082331226124) (lf 3441021) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 3288719405) (lf 8265042151815214858270) (lf 3288719405) (lf 3288719405)) (node (lf 15906513037) (lf 107760730464324) (lf 15906513037) (lf 15906513037)) (lf 1639378441399517284)) (node (node (lf 7896026205551489900678) (lf 1135006070465912884) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 7822284272944942678060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 828740400520232974) (lf 65426915254295) (lf 65426915254295)) (lf 1135041812513849524))) (node (node (node (lf 1597579) (lf 3326245) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 109961363914776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 8265105215404137693238) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 130857453863016) (lf 16980353181) (lf 16980353181))) (node (node (lf 900812294652502150) (lf 3424599) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11611234443) (lf 963856087936253980) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 936833944174329870) (lf 44535120453641) (lf 44535120453641)) (lf 15638241477)) (node (node (lf 46732801187861) (lf 10940022812) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 7895981175048344272936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929465414) (lf 101164197019656) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16980484325)) (node (node (lf 101715094462613) (lf 13422362691) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511025036863824265240) (lf 123156845821996) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798002144061472918) (lf 891794094777827348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 114852675792889672658288700))) (node (node (node (lf 11074084997) (lf 3195187) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 6715326497336932417564) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664705601592) (lf 117660629778496) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106390194929471084095537232) (lf 972868784883105830) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 95118293049483) (lf 3473761) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 8264898036627138740254) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 110514274869385) (lf 13959913552) (lf 110514274869385) (lf 110514274869385)) (lf 6912794663)) (node (node (lf 117110136348821) (lf 1134993975838007326) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 8265006128515753967656) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 78074720927756) (lf 14430150867) (lf 14430150867)) (lf 130857723298000)) (node (node (lf 1286299) (lf 14362894422) (lf 1286299) (lf 1286299)) (node (lf 864792845361676440) (lf 900815588220796974) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709622509721) (lf 129753378816036) (lf 123709622509721) (lf 123709622509721)) (lf 3195139))) (node (node (node (lf 2617434119) (lf 3506491) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241161) (lf 774704903049543708) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 1008923970718318670) (lf 1663171) (lf 1663171)) (lf 827459)) (node (node (lf 95667109314694) (lf 3309933) (lf 95667109314694) (lf 95667109314694)) (node (lf 61026049777679) (lf 8264925058224903012382) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 891803996086911014) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1621353596925313064)) (node (node (lf 87421443301511) (lf 954857684640227372) (lf 87421443301511) (lf 87421443301511)) (node (lf 30239992635415) (lf 7084333445201925619756) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007239381) (lf 9002677718788222386190) (lf 134705007239381) (lf 134705007239381)) (lf 68727329300565)) (node (node (lf 10551960965571011592206) (lf 6641539518842936737816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564851) (lf 8264961099116549947444) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 15570108464) (lf 778323) (lf 778323)) (lf 3375377)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608610) (lf 810731501045317656) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980123837) (lf 7822284278442500816950) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 13154385988) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760605869319544422404) (lf 3359055) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447385737) (lf 9297978754052024352796) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575462789314) (lf 10403020812) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 8929278100447367282850)) (node (node (lf 3422724115) (lf 711652308504789016) (lf 3422724115) (lf 3422724115)) (node (lf 35737416605737) (lf 10603839518) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062970472298791108) (lf 1071971070926241872) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 1639378441399468076)) (node (node (lf 31337759301653) (lf 900825483422752832) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 9298023798844391161900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 1098956382188994574) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1684411689229664310))) (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (node (lf 30239724199943) (lf 1134990677303214104) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575599) (lf 138550679928886) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 15838740588) (lf 6510338079) (lf 6510338079))) (node (node (lf 80396297311661228071944203) (lf 3211609) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8633859947400709554314) (lf 8265096193911231774748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 1071941932995690510) (lf 57729796874309) (lf 57729796874309)) (lf 15906676901)) (node (node (lf 117108257235091) (lf 774708756708950046) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864371) (lf 7084333443002902364200) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644899552838074382) (lf 118756383326216) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13503516619794991923246)) (node (node (lf 119309428007063) (lf 116553870327875) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 8264952088618760306734) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603593) (lf 107762206408726) (lf 48934106603593) (lf 48934106603593)) (lf 139104597409980))) (node (node (node (lf 13221601413) (lf 3506485) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 7822131141761518780444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624304824) (lf 138551351017536) (lf 106115624304824) (lf 106115624304824)) (node (lf 12987084341976450662480) (lf 1062950674377408560) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 11610988677) (lf 3162467) (lf 11610988677) (lf 11610988677)) (node (lf 1062952877763674276) (lf 6641602572536254922782) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502125705) (lf 15838961772) (lf 119310502125705) (lf 119310502125705)) (lf 15638257831)) (node (node (lf 7822230220957885309060) (lf 810740302842593320) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 8265042157312772997160) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 9395634188) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 15973810384)) (node (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (node (lf 1007677) (lf 954858784151945262) (lf 1007677) (lf 1007677)) (node (lf 123709622395033) (lf 11140464678) (lf 123709622395033) (lf 123709622395033)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 3440961) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 94568469331996) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 16912449614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 942147)) (node (node (lf 1006739465) (lf 3195253) (lf 1006739465) (lf 1006739465)) (node (lf 91277957943850287122169870) (lf 8264952079822667284510) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 101158828245019) (lf 1663051) (lf 1663051)) (lf 15638012073)) (node (node (lf 118207768879239) (lf 107214061289518) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 95669054717996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 101164599672846) (lf 134705007206597) (lf 134705007206597)) (lf 13724936101522781667380)) (node (node (lf 122606218043535) (lf 86871619387416) (lf 122606218043535) (lf 122606218043535)) (node (lf 1400987) (lf 7822284277342989189172) (lf 1400987) (lf 1400987)) (node (lf 614427) (lf 16509747248) (lf 614427) (lf 614427)) (lf 3522833)))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 7822239225953552613400) (lf 125905692598437) (lf 125905692598437)) (node (lf 12684992669) (lf 9298023804341949300790) (lf 12684992669) (lf 12684992669)) (node (lf 1843421) (lf 13288603718) (lf 1843421) (lf 1843421))) (node (node (lf 92919001325701) (lf 3490127) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 7896071240443822080028) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1035945575395639430) (lf 1062934733606715404) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7047258149)) (node (node (lf 14161207443) (lf 10200834072) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 8265105202209998159902) (lf 1466419) (lf 1466419)) (node (lf 1062970471896088716) (lf 78074452492296) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16980484331)) (node (node (lf 31337759285257) (lf 1008911880586788928) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 963864884029276204) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 9932505108) (lf 118211661586583) (lf 118211661586583)) (lf 16577781975))) (node (node (node (lf 1409392645) (lf 3391789) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 8265105198911463276568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292319) (lf 9298059838636526469184) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 16375611508) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3440987) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416811) (lf 123155772080156) (lf 59926672416811) (lf 59926672416811)) (node (lf 57730333810761) (lf 1269808) (lf 57730333810761) (lf 57730333810761)) (lf 1892455)) (node (node (lf 86321931657349) (lf 878301993499017246) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 95668786282536) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223439) (lf 9002749773083725561864) (lf 6510223439) (lf 6510223439)) (lf 16040911023)) (node (node (lf 828746454143238280) (lf 1597518) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703145) (lf 7896026214343152943150) (lf 106115288703145) (lf 106115288703145)) (node (lf 48934106505241) (lf 972859988790083606) (lf 48934106505241) (lf 48934106505241)) (lf 16510730462))) (node (node (node (lf 1105927) (lf 3473719) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 9297870667660967264284) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953567416) (lf 1135017065582280776) (lf 12953567416) (lf 12953567416)) (node (lf 1013431976714764496) (lf 114357799878704) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3154370575) (lf 3178857) (lf 3154370575) (lf 3154370575)) (node (lf 1062952877763625100) (lf 7822194193255813709854) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906181) (lf 16509788278) (lf 128107668906181) (lf 128107668906181)) (lf 16577781959)) (node (node (lf 47832447000599) (lf 783720904101576748) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 11274928168) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 129751768203276) (lf 64327403610133) (lf 64327403610133)) (lf 16443662547)) (node (node (lf 85837127663780156267462668) (lf 16913031292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1007679) (lf 1135002771931119662) (lf 1007679) (lf 1007679)) (node (lf 977398781112287384) (lf 127554489745446) (lf 977398781112287384) (lf 977398781112287384)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 3547567) (lf 10134610055) (lf 10134610055)) (node (lf 57728186064937) (lf 8264925057125391384604) (lf 57728186064937) (lf 57728186064937)) (node (lf 15369674949) (lf 123159664394326) (lf 15369674949) (lf 15369674949)) (lf 1990885)) (node (node (lf 5435940873) (lf 3277175) (lf 5435940873) (lf 5435940873)) (node (lf 131404458745999) (lf 100066161770526) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663115) (lf 114359611818032) (lf 1663115) (lf 1663115)) (lf 15906726091)) (node (node (lf 100615985488007) (lf 13087653934) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 98967589650476) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 118756785979406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664576181)) (node (node (lf 999903581552459918) (lf 6420241640352802766872) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 9298023803242437673012) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 114361557975096) (lf 1810635) (lf 1810635)) (lf 3211543)))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 7822284261949826400280) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 963870381587415094) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 130856380121176) (lf 16980353237) (lf 16980353237))) (node (node (lf 756688309476966532) (lf 3424597) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1400875) (lf 900805692616146972) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 747682759824424974) (lf 57729259987013) (lf 57729259987013)) (lf 7852564517)) (node (node (lf 29139004497941) (lf 756694358065217564) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 138549069316126) (lf 12148170899) (lf 12148170899)) (node (lf 44535523106831) (lf 6124985639985762959368) (lf 44535523106831) (lf 44535523106831)) (lf 15906676909)) (node (node (lf 10330573028832560988180) (lf 12886237248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542185) (lf 116559775957036) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571270) (lf 129752305074196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1024123))) (node (node (node (lf 4630683653) (lf 3440943) (lf 4630683653) (lf 4630683653)) (node (lf 96218610196615) (lf 138548666662936) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564831) (lf 12885540928) (lf 1564831) (lf 1564831)) (node (lf 1826975) (lf 1098968476816900132) (lf 1826975) (lf 1826975))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 6715371534432717832222) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135164195684672269221896) (lf 13154345028) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7047274535)) (node (node (lf 117108257235077) (lf 954849988058832926) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593337364) (lf 100066832859176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843409) (lf 1098953083654111240) (lf 1843409) (lf 1843409)) (lf 16040960233)) (node (node (lf 972878684850667656) (lf 14227767363) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495992488) (lf 7896071250339426730030) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287234073) (lf 107763145932836) (lf 53332287234073) (lf 53332287234073)) (lf 135255903944894))) (node (node (node (lf 4764803079) (lf 3359035) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 6420241642551826022428) (lf 26940786663433) (lf 26940786663433)) (node (lf 614467) (lf 138551887888456) (lf 614467) (lf 614467)) (lf 123709823844560)) (node (node (lf 96217938911371) (lf 3342697) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189316623) (lf 9297933719155262193694) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311039013001) (lf 828752501791981604) (lf 119311039013001) (lf 119311039013001)) (lf 1621353597059760168)) (node (node (lf 84023517546404981246148614) (lf 878300894926897196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 117659019165736) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 9002749775282748817420) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1108019665060905138)) (node (node (lf 990895282651873420) (lf 8264843990133075312664) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564861) (lf 123156980039726) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 13153894448) (lf 761939) (lf 761939)) (lf 3178761))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335525) (lf 810733700068573212) (lf 101716168335525) (lf 101716168335525)) (node (lf 47834058006599) (lf 10402988040) (lf 47834058006599) (lf 47834058006599)) (lf 1990887)) (node (node (lf 5436219405) (lf 3219847) (lf 5436219405) (lf 5436219405)) (node (lf 1071961176664260750) (lf 8265006123018195828766) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13624713357) (lf 1044936279022436408) (lf 13624713357) (lf 13624713357)) (lf 1071986469458493610)) (node (node (lf 6715326495144419672198) (lf 954862082686738484) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418967) (lf 8264961094718503436332) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 135249460641806) (lf 1761367) (lf 1761367)) (lf 139104664330421)) (node (node (lf 352291) (lf 9297933715856727310360) (lf 352291) (lf 352291)) (node (lf 4094074909) (lf 12080234548) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 135252279214136) (lf 1826971) (lf 1826971)) (lf 3408153))))) (node (node (node (node (node (lf 548869) (lf 3440925) (lf 548869) (lf 548869)) (node (lf 1466531) (lf 95667712540696) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 9298167918430513791028) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 127556503011396) (lf 1810525) (lf 1810525))) (node (node (lf 2751668233) (lf 3342663) (lf 2751668233) (lf 2751668233)) (node (lf 128104447402121) (lf 7822239228152575868956) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821735768159698950) (lf 1044920334828765192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1990851)) (node (node (lf 1225023082331226120) (lf 3506557) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 35737416622121) (lf 109961766567966) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906611397) (lf 936857582399258694) (lf 15906611397) (lf 15906611397)) (lf 13429788191944845590572)) (node (node (lf 7896026205551422750854) (lf 954863182198366262) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 7896071249239915102252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 936826793187737614) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1103514964915290292))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 963853888912998424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 117659958689846) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 135255500439656) (lf 1826911) (lf 1826911))) (node (node (lf 900812294652502148) (lf 3473751) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15772000427) (lf 1008892084881047580) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 972862741193359374) (lf 57730333745223) (lf 57730333745223)) (lf 15638241445)) (node (node (lf 83418980840614172431630340) (lf 10469531676) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 8264916056523206393896) (lf 1482805) (lf 1482805)) (node (lf 100948774286038799349235726) (lf 107761266884616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104127590573)) (node (node (lf 119307280507029) (lf 13423370312) (lf 119307280507029) (lf 119307280507029)) (node (lf 11511056563710483300376) (lf 9298167914032467279916) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9076798001593970114710) (lf 9002983966861419020308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672121417788))) (node (node (node (lf 13221568645) (lf 3375413) (lf 13221568645) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 7084261378811794538524) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11806492703664705601584) (lf 9298122889031309770816) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 12986944728738600517712) (lf 1098969576328527910) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10537246859) (lf 3490145) (lf 10537246859) (lf 10537246859)) (node (lf 90673421238059478307602444) (lf 92369580261406) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311039013063) (lf 14496235547) (lf 119311039013063) (lf 119311039013063)) (lf 16040927463)) (node (node (lf 6641530511650192507012) (lf 774711505823563816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 105564391079976) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309199059) (lf 639588116121894924) (lf 16309199059) (lf 16309199059)) (lf 15973843176)) (node (node (lf 1302683) (lf 1135024762163740739) (lf 1302683) (lf 1302683)) (node (lf 516157) (lf 7896107279136445759534) (lf 516157) (lf 516157)) (node (lf 119311441666201) (lf 134151425392676) (lf 119311441666201) (lf 119311441666201)) (lf 3219847))) (node (node (node (lf 4764917767) (lf 3350935) (lf 4764917767) (lf 4764917767)) (node (lf 31339370061861) (lf 7822194192156302082076) (lf 31339370061861) (lf 31339370061861)) (node (lf 1728707) (lf 14362001486) (lf 1728707) (lf 1728707)) (lf 876647)) (node (node (lf 95668115988618) (lf 3244399) (lf 95668115988618) (lf 95668115988618)) (node (lf 91276186993368266130636814) (lf 95668115193886) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560226109437932765320) (lf 1044926383417786406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15638257865)) (node (node (lf 100615985504407) (lf 11544059948) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 783720898397323308) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771141) (lf 90169483231246) (lf 134704738771141) (lf 134704738771141)) (lf 68727329300533)) (node (node (lf 10551960982613777399830) (lf 711652309242986520) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564843) (lf 100067638165556) (lf 1564843) (lf 1564843)) (node (lf 778267) (lf 15838576688) (lf 778267) (lf 778267)) (lf 3408145)))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 8264952076524132401176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 7896071254737473241142) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 118760544075846) (lf 8389369941) (lf 8389369941))) (node (node (lf 92919001325703) (lf 3408207) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160329) (lf 7379562406379015110684) (lf 128105521160329) (lf 128105521160329)) (node (lf 963880284776317062) (lf 738675560435449868) (lf 963880284776317062) (lf 963880284776317062)) (lf 7315726437)) (node (node (lf 3422740499) (lf 756694357796782104) (lf 3422740499) (lf 3422740499)) (node (lf 3288703017) (lf 1134993975838097438) (lf 3288703017) (lf 3288703017)) (node (lf 990906280788394124) (lf 118755846742104) (lf 990906280788394124) (lf 990906280788394124)) (lf 16980484331)) (node (node (lf 48929945346069) (lf 105558351306816) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 8265042159511796252716) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 78073915899918) (lf 135804250415303) (lf 135804250415303)) (lf 13798700558169410289718))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 8265096191712208519192) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575583) (lf 900825483825446976) (lf 12953575583) (lf 12953575583)) (node (lf 6376054863) (lf 135255903092846) (lf 6376054863) (lf 6376054863))) (node (node (lf 9597722763) (lf 3277145) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 116558702215196) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 9932333076) (lf 57730333745221) (lf 57730333745221)) (lf 16443547845)) (node (node (lf 99516339626131) (lf 774706001822973982) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987412501) (lf 783718699374067752) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 127552476479496) (lf 1712209) (lf 1712209)) (lf 1958123)) (node (node (lf 101715094446217) (lf 117653516173379) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719529) (lf 98967723868206) (lf 106115288719529) (lf 106115288719529)) (node (lf 48934106603545) (lf 108861718052886) (lf 48934106603545) (lf 48934106603545)) (lf 139104597278908))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 7895918118056491204636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115624304824) (lf 954873077803106376) (lf 106115624304824) (lf 106115624304824)) (node (lf 12987084341976316444752) (lf 1071957873766367280) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 11611119757) (lf 3260771) (lf 11611119757) (lf 11611119757)) (node (lf 1062944631225090188) (lf 7084324430306089467934) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147913) (lf 16375513115) (lf 128106595147913) (lf 128106595147913)) (lf 16577847527)) (node (node (lf 1237015) (lf 107213658636328) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 109962437656616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 101164465455116) (lf 1744981) (lf 1744981)) (lf 15839592656)) (node (node (lf 10478020865789331144716) (lf 1135030259721961539) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516147) (lf 963865983540903982) (lf 516147) (lf 516147)) (node (lf 1008925627905638600) (lf 101166210285606) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3473729) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 9297933718055750565916) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940565910645915652) (lf 117661971955796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 106994141370981130044981282)) (node (node (lf 3288457229) (lf 3309941) (lf 3288457229) (lf 3288457229)) (node (lf 91277957943850287122137102) (lf 98966650126366) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302214667) (lf 101165472088112) (lf 5302214667) (lf 5302214667)) (lf 1049465172316979368)) (node (node (lf 118209782161559) (lf 954858784151855150) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 9297942734051098345516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 107761669537806) (lf 134704470204565) (lf 134704470204565)) (lf 13724904574675183108148)) (node (node (lf 855771350710796430) (lf 7895963151853741735960) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 855787295240175770) (lf 7896071253637961613364) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 104576584825608356753915930) (lf 1048624) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195157)))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 8264961083723387158552) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091053) (lf 8265042165009354391606) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 135253889826896) (lf 16980386013) (lf 16980386013))) (node (node (lf 110511187370117) (lf 3539279) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 8265006121918684200988) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1646665) (lf 698139315632504846) (lf 1646665) (lf 1646665)) (lf 7852630117)) (node (node (lf 7748434236364146507923) (lf 10201096216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472298741900) (lf 639585917098639368) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 15906726061)) (node (node (lf 48929945329673) (lf 1008911876090257472) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558569) (lf 1008900880974069804) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804653068487) (lf 101165002326036) (lf 135804653068487) (lf 135804653068487)) (lf 16577781943))) (node (node (node (lf 2483134469) (lf 3457325) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 117657945423896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564855) (lf 954868679756595264) (lf 1564855) (lf 1564855)) (node (lf 15101321375) (lf 9002758795676143108132) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 33538393350181) (lf 9298167905236374257692) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874249) (lf 1007664) (lf 57729796874249) (lf 57729796874249)) (lf 7449944167)) (node (node (lf 99516339658901) (lf 864777994370547742) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 8264952085320225423400) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 738665114269679624) (lf 6510223433) (lf 6510223433)) (lf 1958063)) (node (node (lf 972861642219094152) (lf 138546787237955) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288703129) (lf 8264961095818015064110) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287332425) (lf 91270471270436) (lf 53332287332425) (lf 53332287332425)) (lf 16510730430))) (node (node (node (lf 1006706695) (lf 3178809) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 6346436651858344083484) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953551032) (lf 116561655005256) (lf 12953551032) (lf 12953551032)) (node (lf 123709958095064) (lf 127551939608624) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 5301854223) (lf 3211625) (lf 5301854223) (lf 5301854223)) (node (lf 1433647) (lf 7895981169550786134046) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 1269888) (lf 119310502109321) (lf 119310502109321)) (lf 16577781927)) (node (node (lf 47830836371475) (lf 878297596391964716) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857884217955877012) (lf 1134999473396236328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 134149814779916) (lf 64327135043605) (lf 64327135043605)) (lf 16443662515)) (node (node (lf 846763051944411276) (lf 6420169582758764707864) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 417835) (lf 116559910174766) (lf 417835) (lf 417835)) (node (lf 1008925627905540248) (lf 135251071254566) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3178821) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 95667980976156) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295801989) (lf 9298167937122211463254) (lf 14295801989) (lf 14295801989)) (lf 1876163)) (node (node (lf 5436219407) (lf 3342711) (lf 5436219407) (lf 5436219407)) (node (lf 855780147877691534) (lf 864777995108745246) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027415749) (lf 127553751547952) (lf 14027415749) (lf 14027415749)) (lf 15906726059)) (node (node (lf 118208171532423) (lf 1135002771931029550) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 9297969755648862617644) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 129751902421006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 134706483601589)) (node (node (lf 8191210140077751713934) (lf 7895981166252251250712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 109963242962996) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 118759604551736) (lf 1810587) (lf 1810587)) (lf 3277079)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 8265006119719660945432) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 1008906378532208694) (lf 4362592311) (lf 4362592311)) (node (lf 14832803997) (lf 134154915053656) (lf 14832803997) (lf 14832803997))) (node (node (lf 900803497552822404) (lf 3539285) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3154485291) (lf 109961632350236) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 85221681004558) (lf 40136939708425) (lf 40136939708425)) (lf 6778560549)) (node (node (lf 46731190542357) (lf 878294296783290396) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308936883) (lf 6420241649148895789096) (lf 16308936883) (lf 16308936883)) (node (lf 61028197556295) (lf 90169080578056) (lf 61028197556295) (lf 61028197556295)) (lf 2072813)) (node (node (lf 10330573028832560988168) (lf 12885450816) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 9298113870836938735660) (lf 35737953542169) (lf 35737953542169)) (node (lf 8191327264458147414166) (lf 134150351650836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007731))) (node (node (node (lf 4630814725) (lf 3457327) (lf 4630814725) (lf 4630814725)) (node (lf 127005338443943) (lf 6198817663272125448220) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581121) (lf 1135012667535769664) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 90168543805476) (lf 1843297) (lf 1843297))) (node (node (lf 1946263563) (lf 3375457) (lf 1946263563) (lf 1946263563)) (node (lf 59926403915789) (lf 7084306415907579953182) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 13288128539) (lf 114912455614661) (lf 114912455614661)) (lf 7986864231)) (node (node (lf 117110136316053) (lf 963857187447791646) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 9297978760649094119464) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206729) (lf 74775381016584) (lf 15101206729) (lf 15101206729)) (lf 16040960209)) (node (node (lf 972878684850651272) (lf 14228676692) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495992472) (lf 8265006131814288850990) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12691760790363645214744) (lf 114360215797796) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 70926889394241))) (node (node (node (lf 1543626759) (lf 3391803) (lf 1543626759) (lf 1543626759)) (node (lf 57727649128487) (lf 6641602571436743295004) (lf 57727649128487) (lf 57727649128487)) (node (lf 680003) (lf 963886874261880910) (lf 680003) (lf 680003)) (lf 843877)) (node (node (lf 96217938911367) (lf 3178861) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060967) (lf 7084333437505344225310) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 1044925283906158628) (lf 128107132035209) (lf 128107132035209)) (lf 13282128667113555558440)) (node (node (lf 87421443301523) (lf 864785690750451747) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772796951) (lf 123156577386536) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726246480931749908) (lf 1098955282677366796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2007157)) (node (node (lf 8117414155484147122316) (lf 85772107743256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 9298167915131978907694) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 13288128560) (lf 761931) (lf 761931)) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 8264952078723155656732) (lf 92919941079177) (lf 92919941079177)) (node (lf 56630687883271) (lf 85221278351368) (lf 56630687883271) (lf 56630687883271)) (lf 1892547)) (node (node (lf 5436219401) (lf 3375485) (lf 5436219401) (lf 5436219401)) (node (lf 1071961176664227982) (lf 105563719991326) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906463885) (lf 936856485035114564) (lf 15906463885) (lf 15906463885)) (lf 1941613)) (node (node (lf 7895918115861830975622) (lf 1008913530995081268) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322663) (lf 100067101294636) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587159) (lf 9530507278) (lf 48934106587159) (lf 48934106587159)) (lf 134705544077493)) (node (node (lf 417827) (lf 6715398552731947221016) (lf 417827) (lf 417827)) (node (lf 8389107765) (lf 8265096207105371308084) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 12349079608) (lf 1728715) (lf 1728715)) (lf 3424537))))) (node (node (node (node (node (lf 548871) (lf 3473693) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 9297942723055982067736) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 138550545711156) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 134153572876356) (lf 6510321749) (lf 6510321749))) (node (node (lf 4899151881) (lf 3457353) (lf 4899151881) (lf 4899151881)) (node (lf 101716168319113) (lf 8264961085922410414108) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023060679) (lf 1062934733338279944) (lf 127008023060679) (lf 127008023060679)) (lf 1990819)) (node (node (lf 1225023082331209736) (lf 3539325) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 3288719401) (lf 963857187447881758) (lf 3288719401) (lf 3288719401)) (node (lf 14832672909) (lf 1062958374113345606) (lf 14832672909) (lf 14832672909)) (lf 1639370194860933164)) (node (node (lf 1253401) (lf 12214362166) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 8265006130714777223212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 1044913185855242254) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1135041811574325428))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1008889885857792024) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 123157516910646) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 15570305128) (lf 6510338135) (lf 6510338135))) (node (node (lf 1138699) (lf 3539287) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 10469621788) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 1044920335231418382) (lf 48933166964745) (lf 48933166964745)) (lf 16443613413)) (node (node (lf 86321931657363) (lf 13087506460) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638579237) (lf 94569274638376) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465358) (lf 108860778528776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980484269)) (node (node (lf 101715094462601) (lf 1135017065582231619) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 138550008840236) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 10066722838) (lf 1777753) (lf 1777753)) (lf 114852565098911132447113276))) (node (node (node (lf 10000375941) (lf 3391797) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 7379409283991684235292) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11806492703664705568816) (lf 123158187999296) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 12987084341976450695256) (lf 91268055433254) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 95118293049477) (lf 3514795) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 9297915704756752678942) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 14496522328) (lf 128107132035271) (lf 128107132035271)) (lf 16577798375)) (node (node (lf 7822230220957885309074) (lf 878296496611885096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025301) (lf 900812289685913640) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916691) (lf 81373255860236) (lf 14295916691) (lf 14295916691)) (lf 130857723298000)) (node (node (lf 1269907) (lf 15033720928) (lf 1269907) (lf 1269907)) (node (lf 499755) (lf 8265042160611307880494) (lf 499755) (lf 499755)) (node (lf 123709622493337) (lf 135250937036836) (lf 123709622493337) (lf 123709622493337)) (lf 3260675))) (node (node (node (lf 4765048839) (lf 3375425) (lf 4765048839) (lf 4765048839)) (node (lf 26940786647049) (lf 7895981168451274506268) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 15033172046) (lf 1613893) (lf 1613893)) (lf 942183)) (node (node (lf 95668115988614) (lf 3285391) (lf 95668115988614) (lf 95668115988614)) (node (lf 91277957943850287122169894) (lf 7084360459103108497438) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262142083443769480) (lf 1062940781927301158) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638241481)) (node (node (lf 118208171548823) (lf 1135001672419401772) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 7895990184446622285868) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307415701) (lf 91268994875406) (lf 119311307415701) (lf 119311307415701)) (lf 68727329169461)) (node (node (lf 10551960982613777399822) (lf 7895918115857467949080) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564827) (lf 7379562419573154644020) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 15972810800) (lf 680011) (lf 680011)) (lf 3457297)))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 98966247473176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058205) (lf 8265006136212335362102) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 127556637229126) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187370119) (lf 3440975) (lf 110511187370119) (lf 110511187370119)) (node (lf 828755251310133384) (lf 864776895597117468) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035937878814244998) (lf 747682759690207244) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7852597349)) (node (node (lf 10134659219) (lf 774708756306296856) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 116558836432926) (lf 4362477613) (lf 4362477613)) (node (lf 1062963874826322060) (lf 1062977065811017832) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1941739)) (node (node (lf 48929945346057) (lf 954868679756505152) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558581) (lf 109962706092076) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 7674737325460087685134) (lf 119311441649815) (lf 119311441649815)) (lf 16577880279))) (node (node (node (lf 2483101701) (lf 3457321) (lf 2483101701) (lf 2483101701)) (node (lf 56628003266567) (lf 116558433779736) (lf 56628003266567) (lf 56628003266567)) (node (lf 1581247) (lf 8265042170506912530496) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 15972958318) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476770955) (lf 3359067) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131685) (lf 9298113862040845713436) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 738675561106538518) (lf 48933166948361) (lf 48933166948361)) (lf 16443547813)) (node (node (lf 117108525670547) (lf 783715955963707422) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638464533) (lf 7895990182247599030312) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412361) (lf 135249057988616) (lf 53331750412361) (lf 53331750412361)) (lf 16040943791)) (node (node (lf 119307280490633) (lf 123151745400899) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 7084369475098456277038) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348809) (lf 118757322850326) (lf 53332287348809) (lf 53332287348809)) (lf 139104060407996))) (node (node (node (lf 13221666949) (lf 3408183) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 8264852999531353325596) (lf 1384489) (lf 1384489)) (node (lf 106115624304824) (lf 963880277192065096) (lf 106115624304824) (lf 106115624304824)) (node (lf 123710025179345) (lf 1098979471933243440) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 774704907278172292) (lf 3309923) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763674252) (lf 7379472335485979164702) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311039013061) (lf 16509747227) (lf 119311039013061) (lf 119311039013061)) (lf 16040911047)) (node (node (lf 30238650343447) (lf 11275624488) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 954855485617061928) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 114358605185036) (lf 64327403610181) (lf 64327403610181)) (lf 7852679219)) (node (node (lf 10478164998020038606868) (lf 16912769148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 1008901980485697582) (lf 516139) (lf 516139)) (node (lf 8265118743802991411352) (lf 107763280150566) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 3506497) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 7084333436405832597532) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295834821) (lf 123159530176596) (lf 14295834821) (lf 14295834821)) (lf 1892581)) (node (node (lf 5435940877) (lf 3211639) (lf 5435940877) (lf 5435940877)) (node (lf 131403384971407) (lf 9297969747952281223198) (lf 131403384971407) (lf 131403384971407)) (node (lf 12175328513094792527882) (lf 107762541953072) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7449976939)) (node (node (lf 100615985488019) (lf 11678277678) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730988573316399126) (lf 7084360466799689891884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406084) (lf 108861181181966) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13724936101521842143284)) (node (node (lf 999886538786652302) (lf 8264898033328603856920) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 8265006135112823734324) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 107764488110136) (lf 1827037) (lf 1827037)) (lf 3277077)))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 100065759117336) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091037) (lf 109963377180726) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 13959692368) (lf 15101304989) (lf 15101304989))) (node (node (lf 110512261111941) (lf 3375445) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044936279962468488) (lf 105563585773596) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120453701) (lf 698140415144149006) (lf 44535120453701) (lf 44535120453701)) (lf 7315693637)) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 123155906297886) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523139655) (lf 639585922467348488) (lf 44535523139655) (lf 44535523139655)) (lf 16980484325)) (node (node (lf 48932092846101) (lf 1008913531800387648) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558553) (lf 11543363628) (lf 35737953558553) (lf 35737953558553)) (node (lf 122609976533143) (lf 107762072190996) (lf 122609976533143) (lf 122609976533143)) (lf 16577650871))) (node (node (node (lf 4630618117) (lf 3359023) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 123155503644696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 963875879145553984) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 747687706687225892) (lf 1827031) (lf 1827031))) (node (node (lf 13624500363) (lf 3490139) (lf 13624500363) (lf 13624500363)) (node (lf 26941055082509) (lf 138548935098396) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 13153894427) (lf 57730333745161) (lf 57730333745161)) (lf 7986815079)) (node (node (lf 117108525703317) (lf 89620801503262) (lf 117108525703317) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 98967321215016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206729) (lf 9002758780282980319240) (lf 15101206729) (lf 15101206729)) (lf 16040943791)) (node (node (lf 972878684850667668) (lf 963886874261880899) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101716973658265) (lf 100067235512366) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332287332377) (lf 11006246948) (lf 53332287332377) (lf 53332287332377)) (lf 16510599358))) (node (node (node (lf 1543577607) (lf 3211577) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 92369446043676) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 117661166649416) (lf 565315) (lf 565315)) (node (lf 123709958095056) (lf 891820486949388356) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5301985295) (lf 3260777) (lf 5301985295) (lf 5301985295)) (node (lf 26941189349415) (lf 8264916051025648255006) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595131529) (lf 1048699) (lf 128106595131529) (lf 128106595131529)) (lf 15503777959)) (node (node (lf 47832446984211) (lf 810742501865848876) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424645268) (lf 116559507521576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632900) (lf 135249326424076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577880275)) (node (node (lf 990878240020267148) (lf 7084252369413516525592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1007667) (lf 8265105211006091182126) (lf 1007667) (lf 1007667)) (node (lf 1008925627771322520) (lf 11141120038) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3195205) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 9297942725255005323292) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 138552827412566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1876131)) (node (node (lf 3288440841) (lf 3449251) (lf 3288440841) (lf 3288440841)) (node (lf 1071961176664260774) (lf 7822284265248361283614) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027415693) (lf 129752774836272) (lf 14027415693) (lf 14027415693)) (lf 16040943819)) (node (node (lf 118209782210711) (lf 864790088998453300) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 7084369473998944649260) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 130851414065166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461525)) (node (node (lf 303139) (lf 8264916047727113371672) (lf 303139) (lf 303139)) (node (lf 8389140541) (lf 963869282075787316) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 127555697705016) (lf 1827027) (lf 1827027)) (lf 3326231)))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855906) (lf 105563317338136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 12214452278) (lf 4362592303) (lf 4362592303)) (node (lf 2072797) (lf 135254426697816) (lf 2072797) (lf 2072797))) (node (node (lf 900812293645844612) (lf 3359063) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7181033515) (lf 9298059818845317169180) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852103) (lf 78073580355598) (lf 48933703852103) (lf 48933703852103)) (lf 15906709733)) (node (node (lf 46732801155093) (lf 774708756574732316) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 6715389554328785485864) (lf 12282388627) (lf 12282388627)) (node (lf 43435743043599) (lf 91268592222216) (lf 43435743043599) (lf 43435743043599)) (lf 16980484269)) (node (node (lf 10330573028832560971784) (lf 13087801408) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339638497305) (lf 8265105209906579554348) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798002144061571222) (lf 135249863294996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072701))) (node (node (node (lf 9463472261) (lf 3506479) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707719) (lf 6420178592157042720796) (lf 100616656707719) (lf 100616656707719)) (node (lf 70922862534705) (lf 116561118134336) (lf 70922862534705) (lf 70922862534705)) (node (lf 70925010329689) (lf 828752499980042276) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 24740957888523) (lf 3408225) (lf 24740957888523) (lf 24740957888523)) (node (lf 90671650296583557193433100) (lf 7379454321087469649950) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502125765) (lf 13288824902) (lf 119310502125765) (lf 119310502125765)) (lf 7449927751)) (node (node (lf 99516339626117) (lf 10603749406) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 7379562412976084877352) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 936823497874341896) (lf 1728595) (lf 1728595)) (lf 16040927441)) (node (node (lf 237595) (lf 1135023662652096579) (lf 237595) (lf 237595)) (node (lf 833265998702641304) (lf 105564793733166) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441764553) (lf 118758262374436) (lf 119311441764553) (lf 119311441764553)) (lf 3162371))) (node (node (node (lf 2617368583) (lf 3440955) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174537) (lf 6715389547731715719196) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 14227767374) (lf 1614019) (lf 1614019)) (lf 876645)) (node (node (lf 783713206178758790) (lf 3195245) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060943) (lf 783713201815928862) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906121) (lf 1062939682415673380) (lf 128107668906121) (lf 128107668906121)) (lf 13282128667113555558440)) (node (node (lf 100615582834835) (lf 900814488306475052) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 9298167911833444024360) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771155) (lf 81373390077966) (lf 134704738771155) (lf 134704738771155)) (lf 68727329415253)) (node (node (lf 1302559) (lf 9297861658262689251352) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 138550143057966) (lf 1548459) (lf 1548459)) (node (lf 1007709) (lf 13959299120) (lf 1007709) (lf 1007709)) (lf 3293449))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 98966515908636) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217821735768226848834) (lf 828747552714588168) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1892515)) (node (node (lf 1225005487863463944) (lf 3391869) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 26941189365801) (lf 9298023791147809767454) (lf 26941189365801) (lf 26941189365801)) (node (lf 15906513093) (lf 1062957274601717828) (lf 15906513093) (lf 15906513093)) (lf 68726792478765)) (node (node (lf 7896026205551489900690) (lf 12080930868) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 9297978762848117375020) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 738668407435853838) (lf 65426915254343) (lf 65426915254343)) (lf 1135041812513980628)) (node (node (lf 1351843) (lf 783709903281045528) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 116560312827956) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 108864805060676) (lf 1728667) (lf 1728667)) (lf 3522841))))) (node (node (node (node (node (lf 548883) (lf 3490077) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 7084360455804573614104) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559197) (lf 864791189248278582) (lf 12953559197) (lf 12953559197)) (node (lf 8389402717) (lf 135253084520516) (lf 8389402717) (lf 8389402717))) (node (node (lf 4899282953) (lf 3162443) (lf 4899282953) (lf 4899282953)) (node (lf 128105521160357) (lf 100066027552796) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 698136016963354636) (lf 118210990497927) (lf 118210990497927)) (lf 1597603)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 4362477615) (lf 1008893184392675358) (lf 4362477615) (lf 4362477615)) (node (lf 15906414733) (lf 108860242092102) (lf 15906414733) (lf 15906414733)) (lf 1639378441399517228)) (node (node (lf 13745439023113) (lf 1135007169977540662) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 105564659515436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 1062927584633159694) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023543))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 10201186328) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 9298167919530025418806) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 135255768875116) (lf 6510338127) (lf 6510338127))) (node (node (lf 1006739467) (lf 3178841) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 1134992876326469660) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 1062934733740933134) (lf 57729259986953) (lf 57729259986953)) (lf 15906676933)) (node (node (lf 99516071190675) (lf 878294296917508126) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579221) (lf 9297933724652820332584) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929432590) (lf 114358336749576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1957999)) (node (node (lf 119307280507017) (lf 116553870327843) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974313) (lf 7896017207143898185774) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348821) (lf 101165136543766) (lf 53332287348821) (lf 53332287348821)) (lf 139104597410012))) (node (node (node (lf 11074117765) (lf 3424565) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 711654508266242076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806492703664571351088) (lf 9298167925027583557696) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 12987084341976450695248) (lf 1044936275599491120) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 10537246853) (lf 3539297) (lf 10537246853) (lf 10537246853)) (node (lf 846771849111306380) (lf 6420241643651337650206) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455614601) (lf 15570526312) (lf 114912455614601) (lf 114912455614601)) (lf 15638257863)) (node (node (lf 7822230218758660702340) (lf 878297596123529256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460773) (lf 7896107275837910876200) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 90169349013516) (lf 14430134419) (lf 14430134419)) (lf 15973843152)) (node (node (lf 1269899) (lf 15033172035) (lf 1269899) (lf 1269899)) (node (lf 499739) (lf 109962840309806) (lf 499739) (lf 499739)) (node (lf 119311307448473) (lf 11006902308) (lf 119311307448473) (lf 119311307448473)) (lf 3293443))) (node (node (node (lf 79187223900077411688054791) (lf 3408193) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57727649128485) (lf 8264916049926136627228) (lf 57727649128485) (lf 57727649128485)) (node (lf 11953940559313576148996) (lf 1135030259721961550) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 843843)) (node (node (lf 783713206178758790) (lf 3482023) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957880799342247591950) (lf 810734799580200990) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8560262142083443753096) (lf 1071947981182058534) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15638241449)) (node (node (lf 100615582834823) (lf 95668451000366) (lf 100615582834823) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 8264925065921484406828) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771093) (lf 9529851918) (lf 134704738771093) (lf 134704738771093)) (lf 13724936101522781798452)) (node (node (lf 105014031999119) (lf 8264852997332330070040) (lf 105014031999119) (lf 105014031999119)) (node (lf 1466539) (lf 864790089736650804) (lf 1466539) (lf 1466539)) (node (lf 1007691) (lf 16375513136) (lf 1007691) (lf 1007691)) (lf 3490065)))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 9297969744653746339864) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091061) (lf 105565330604086) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 135253218738246) (lf 8389369885) (lf 8389369885))) (node (node (lf 110512261111943) (lf 3457359) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044936279962468516) (lf 7822284264148849655836) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8486466154191170060422) (lf 85221546786828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7047258181)) (node (node (lf 12013723795) (lf 1008913529116033048) (lf 12013723795) (lf 12013723795)) (node (lf 4362477609) (lf 9298113863140357341214) (lf 4362477609) (lf 4362477609)) (node (lf 1062970472298791052) (lf 76974940848136) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 15906726061)) (node (node (lf 48932092846103) (lf 963875879145463872) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772813353) (lf 9298059827641410191404) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415255) (lf 936826796409225230) (lf 135804250415255) (lf 135804250415255)) (lf 16577880247))) (node (node (node (lf 4630585349) (lf 3375405) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952419553314) (lf 9298113859841822457880) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292335) (lf 109964048269376) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 135256305746036) (lf 6375989279) (lf 6375989279))) (node (node (lf 13624254603) (lf 3391835) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131661) (lf 117658213859356) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 11007123492) (lf 57729259970569) (lf 57729259970569)) (lf 15369543845)) (node (node (lf 117110136283283) (lf 878297595452440606) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864357) (lf 8264925063722461151272) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465225) (lf 9127854088) (lf 5436465225) (lf 5436465225)) (lf 1958119)) (node (node (lf 119309428007049) (lf 639043) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107875993) (lf 819750794927980590) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287348761) (lf 135249997512726) (lf 53332287348761) (lf 53332287348761)) (lf 1139544861982818492))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 86871887822876) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953567420) (lf 13422411848) (lf 12953567420) (lf 12953567420)) (node (lf 123709890961617) (lf 101163660148784) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1171471) (lf 3342691) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 774706002561171486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455598217) (lf 16510050422) (lf 114912455598217) (lf 114912455598217)) (lf 16040911015)) (node (node (lf 47830836387863) (lf 11274838056) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 1008898681950814248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 118756651761676) (lf 48933972254741) (lf 48933972254741)) (lf 16577896691)) (node (node (lf 10478164998020038606860) (lf 16912449603) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516123) (lf 11677581358) (lf 516123) (lf 516123)) (node (lf 1008925627905638552) (lf 118758396592166) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 3522881) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061833) (lf 7895990175650529263644) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111478853765) (lf 138552693194836) (lf 117111478853765) (lf 117111478853765)) (lf 1925349)) (node (node (lf 3288457225) (lf 3252619) (lf 3288457225) (lf 3288457225)) (node (lf 131403384938639) (lf 8264961087021922041886) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 108862053597232) (lf 1925323) (lf 1925323)) (lf 16040960235)) (node (node (lf 118208171532435) (lf 11677491246) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 7896017206044386557996) (lf 105015777091751) (lf 105015777091751)) (node (lf 8117540287063797563540) (lf 114358739402766) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104664576213)) (node (node (lf 999903581552459926) (lf 92369177608216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575925) (lf 105565196386356) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 108863999754296) (lf 1810643) (lf 1810643)) (lf 3293461)))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 864774696573861912) (lf 99517413499013) (lf 99517413499013)) (node (lf 9298023808193998979228) (lf 954863182198456374) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810645) (lf 127557845188696) (lf 1810645) (lf 1810645))) (node (node (lf 110512261243017) (lf 3391829) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962452104) (lf 9298023790048298139676) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166964805) (lf 10403037198) (lf 48933166964805) (lf 48933166964805)) (lf 7315693605)) (node (node (lf 29139004465171) (lf 1134990677303123992) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 9298167906335885885470) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806791) (lf 6051198663690790535176) (lf 61028331806791) (lf 61028331806791)) (lf 1941733)) (node (node (lf 10330428896601853558792) (lf 12885426211) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 1135001672419491884) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116066455) (lf 118757188632596) (lf 135804116066455) (lf 135804116066455)) (lf 1112522164304265398))) (node (node (node (lf 2483200005) (lf 3408175) (lf 2483200005) (lf 2483200005)) (node (lf 100617059377319) (lf 9298167903037351002136) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564847) (lf 1008911876090347584) (lf 1564847) (lf 1564847)) (node (lf 14967038111) (lf 828752495148138532) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 6346436652957855711262) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877828) (lf 13154607172) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7047274567)) (node (node (lf 99516071190661) (lf 107212987547678) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 8264961092519480180776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712329) (lf 747672313524437000) (lf 1712329) (lf 1712329)) (lf 16040911023)) (node (node (lf 7969822186296669536392) (lf 14228414548) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288604825) (lf 864786791201767470) (lf 106115288604825) (lf 106115288604825)) (node (lf 48933972287513) (lf 101166076067876) (lf 48933972287513) (lf 48933972287513)) (lf 15973728446))) (node (node (node (lf 2617319431) (lf 3277113) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061863) (lf 9297915703657241051164) (lf 31339370061863) (lf 31339370061863)) (node (lf 581699) (lf 123158724870216) (lf 581699) (lf 581699)) (node (lf 123709958062288) (lf 1098997064925085784) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 43433863667727) (lf 3309929) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189349391) (lf 94568603549726) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668971721) (lf 90170355744804) (lf 128107668971721) (lf 128107668971721)) (lf 1621353597059760200)) (node (node (lf 47832447049751) (lf 810742495423397932) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 8265105207707556298792) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 9396289548) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880243)) (node (node (lf 990895282651873428) (lf 7895909108658213191704) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 94905178124558540946620442) (lf 117659421818926) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 12348489776) (lf 778333) (lf 778333)) (lf 3490055))) (node (node (node (lf 11208417415) (lf 3293509) (lf 11208417415) (lf 11208417415)) (node (lf 89462576903014139050622984) (lf 6715425576528734748700) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1630279) (lf 138553498501216) (lf 1630279) (lf 1630279)) (lf 1925351)) (node (node (lf 5435924489) (lf 3187075) (lf 5435924489) (lf 5435924489)) (node (lf 1071952929991475342) (lf 7896071241543333707806) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15906463941) (lf 130852286480432) (lf 15906463941) (lf 15906463941)) (lf 16040943787)) (node (node (lf 118209782145159) (lf 98961281540148) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418983) (lf 7896026213243641315372) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834291348) (lf 134149948997646) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139104664461493)) (node (node (lf 319523) (lf 94568200896536) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 1008905279020580916) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 134152767569976) (lf 1827019) (lf 1827019)) (lf 3375385)))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 1335435) (lf 1335435)) (node (lf 8412490009117514285188) (lf 8265042148516679974936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 116560447045686) (lf 4362592287) (lf 4362592287)) (node (lf 1810589) (lf 14496563288) (lf 1810589) (lf 1810589))) (node (node (lf 7379454317793297612932) (lf 3408215) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745468587) (lf 954848888547295260) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 891797947900542990) (lf 57729796874311) (lf 57729796874311)) (lf 16443580645)) (node (node (lf 29139004465157) (lf 1008892084880957468) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308953267) (lf 7084324435803647606824) (lf 16308953267) (lf 16308953267)) (node (lf 61028197523471) (lf 9127198728) (lf 61028197523471) (lf 61028197523471)) (lf 1941677)) (node (node (lf 84122774184073) (lf 1135012667535679552) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 117659287601196) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076770979996205891734) (lf 9933160468) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 70926889558125))) (node (node (node (lf 10000343173) (lf 3522863) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 6641539521041959993372) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 9298113881832055013440) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 70925010280529) (lf 828753594659766310) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 3020136461) (lf 3440993) (lf 3020136461) (lf 3020136461)) (node (lf 90673421184014633310388236) (lf 7822176178857304195102) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595147973) (lf 13288562758) (lf 128106595147973) (lf 128106595147973)) (lf 7449927719)) (node (node (lf 117108525670533) (lf 13087522846) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573477) (lf 7896071247040891846696) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 1044909888931430408) (lf 5839167571) (lf 5839167571)) (lf 15906709713)) (node (node (lf 253979) (lf 14362001475) (lf 253979) (lf 253979)) (node (lf 864792845495894168) (lf 9298023799943902789678) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 119311441764505) (lf 127554355527716) (lf 119311441764505) (lf 119311441764505)) (lf 3187075))) (node (node (node (lf 4764852231) (lf 3473723) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999399) (lf 7084324429206577840156) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 1135023662652096590) (lf 1630403) (lf 1630403)) (lf 942181)) (node (node (lf 86871016292486) (lf 3244397) (lf 86871016292486) (lf 86871016292486)) (node (lf 61026049810471) (lf 7895990176750040891422) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769540) (lf 91269867372582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1621353597059530792)) (node (node (lf 118207768879251) (lf 94568939372588) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508503) (lf 138549740404776) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319301) (lf 6051198666989325418510) (lf 134704470319301) (lf 134704470319301)) (lf 68727329415221)) (node (node (lf 10551816850382935736334) (lf 6420178589958019465240) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548443) (lf 819754093462863924) (lf 1548443) (lf 1548443)) (node (lf 761883) (lf 14496235568) (lf 761883) (lf 761883)) (lf 3457291))) (node (node (node (lf 2751537159) (lf 3227975) (lf 2751537159) (lf 2751537159)) (node (lf 101716168335497) (lf 9297969746852769595420) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217785703672605851654) (lf 882790748243132424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1990891)) (node (node (lf 1225023080049508360) (lf 3416479) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 35737416622125) (lf 900806792127774750) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027366541) (lf 107760730013723) (lf 14027366541) (lf 14027366541)) (lf 68726792429613)) (node (node (lf 7896026202252887867526) (lf 12080144436) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 864785691690139692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 747675606690611214) (lf 48934106488855) (lf 48934106488855)) (lf 1135041812513980596)) (node (node (lf 1368227) (lf 7895990173451506008088) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 117659824472116) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 114362363281476) (lf 1663131) (lf 1663131)) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p26807 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16727a4c74f0d561a22741c6ab0ac63d2246cc45d1d050d961b288268fbb218c46c86d8870f22e43ee4385870a0f841c34f878d3e1baa413c1f7104d3e162168eb69f07003c0058178904f1ae403082328913117c24447f383ee041c0c4835d0466056441388e50fe53e0614584dd01410d5603a848c86a30d541ed83509db301ec76c4f7f82ca18dc2ce4dbf826a186c2b84b6d9b7e2fc41ff8b6c9b7f0fd41f783f116e506062f684330f6905f60c0801702f909ae1358f7f1b7e09a46fa4f7f84da09d46db426b9a5634841358d1a9efb07f4023821a9ef7107c3148f248f0b04340a147818f0a19c43c04e8f803a030c747483391ce20ca7bcc6b70db93dde14d82e89eeb1abc1114f73815603327b8c74f0d561dfa7b7c42f06fd3db6086817a841707d401982bb04153dae05580e09ed304b47b4424b8da6092a32cc0e1054202ac16746578cb217b432b484f91ea213a7b4c61b088d07660e081d89ecf150c3ac48e991f223a27b2c0ab01bd3d8e10082a1004d3d8673783b702853d7e21484489ebb00643444f5b8d8211fe22b847e9eb3115c03284809eaf0c5c1f54f5583fe1b3c3444f538db63d4611888c911a13d3e43d88f70fb13d3600b801d01bd3d2e2aa8901113323d444c4f4988ba134c7a3c04308e93d1645e864488cf1154233447d88ae11f27a1c8f710f537866f08f431ba2093c6df4f4384ce096c6d94de19b6a378412a8dc89e8307d41054f3f80d6026a429c4550d1e12a423347518ea21802411c3a1104623dc4294f3d9e7a03e40758d6e9e7b35040798d4c9e771de43d54f3982ca18dc0f94f378c7210e43db4e8588623a12792cf250c893cd630b846d0a153cce31a87950f693cc63d9837305f53cbe0df8423029a078a796c1bf084a035c0f24f0f883a3c3a795c7750ede1a22794c3f50c0e1894793c6471e4b110c791c8c3118a21b20f7c1c303dd3c8621687b69e3f18b40df814f03c23c762c387c38f9a203a229c1bd0c8a15440e644518c3a1eb20a4c7ab0f5a1d3c3528688828b05140078148868707f402086ad06860a1411040a388a60f6422840a18146002c05047c180121f0c3e0449180f2124278dc8bf0ff723d43fd449188be165c36884909e3310dc3dc4f178d661b7a000c05901ea00046ed44c38d22082a000c0f500aa00046d2405188be130a000c0f501ee377407a805700a2372436a8f03097600046ec4f1588661eca3f7c5670b9d1f263e487ee8ad3157c2b486009e27185c2874f11862e0e02787c3f50885215e40c8854810304340bf407f91ca215a000c6d508be03d403f808100a222ac2488de10b2e00046f44f0d88ba07f402780269e17150430048a1914216ea784c4bf10413c1e78386dc8fd723e43f54ca999521802783c81911a521de45c8876903323e440c4f058e9e1e5a455c4c510431b1c78144c38b1a130c24747cb8f96208205bc1c7016d228646a88e51155202e450880a8917117c2454f0388be1232780c6cd0daa0bd277bc45f1ded3bfe7638c9a8fa7205432387d3118d3bf6314862f17253bbe777880a9df7148c35ac7cf1021000635a80009df3092c36786d30f713bde36a848c9deb1b4c1244ef383fe092a778c41103ad22264448eef920e22ea776c13f025a009a09cc1290272009a0ebc61b03ad3bae30b856e9dd3117c2484ee788be1b542484ed383823b4a772c1ff0daa092a771c407089d3b862a085749dbf10242274ed183823b4276ec90711111fb647287ec91bf23bc46f4edb8e9e1df243ac8f910e93b6636a82489daf22ec44ec9071139223e3f388bc8f9f1f3c447483191fe20c276ac8fd1179228648388fa8f9b1f344504ec583823b12769c61f1da3101c0ec4ecf90ee22e440f4ecd8c3a1442734c61f1cd13b2e42388f510053b260b281b89d8b18847624001800a000434784670dba21d447c88d29d8f070c0e380de9d8b10540ec4ec3908e23d44804ec1853e0bd275fc80712053af605c86fb1d613aee20284489d730edc2244eb7876639b275ac0c703b13ace100820307d53ac614f82cc9d5f0f7417a4ead88261c943d74e898f323a22745c41b1d153aae74984409d531f3c3f281009003219c3f3c8ff10011f463e887e69d4f0eec6eb4ea5841e102c16348458672219c47f88449d47118423186009d430ffc3078e629d3f1804279856e9d3b14fc2c34e9b822a1d6c2b84e99862e3a5e14f840b07d53a560de860f03993a4e47e88669d23103409984468fab1f5444e85869d1f07640ea840d028d3a3617483d306d53a2e189836a9d13183c3d04e87827606ea742c1c302c607ba741c6ab08e93a0640b88c991ee208a072c0d11acd038e071801501c921be3e9886e907f1f4c41f47bf8f7e2324335483b91ce20ea73fcc15071a2fca41ac907106939f60558e7b81620b320f8c1c303e139e62a0857091fb23fc47e4e7780d2037a73ac8651ce7241c4054813918a204a738c0b9059939be1d88e6d88061122735c40b059139a60e080cb08220762733c6270c522c22732c41d07e606f417f8443017e21b40e788078fa2201a731c1bd017e073c08087e3900223fc3f14e618c4e191a0ebc1c1026a075a223c1c103ad111622383c30889397e0de860907e6073272ec1bf0c52107c0f14e5b812e06ea325c4ef0a11192632585d70c9139661ca841b0889) (q (ReplayFast.packedGroup 6 0x3d1a819c2870d460d061a08220a0630cbc81850298d36119a363c6c7205140c634c820ca05f13bc37c502d862e0e0a42bc85707411fb63f68122a0571a8426886eaa05313141aa50278daa091a812c49f0db5408e0d38f3e8dbb1b7423f502180d202ac282403380660ad47a0501f80720cb4106501d80c20d74119501b8b1a3a2a80cc89910c1405e3568220a02b17b42ce50138cda087a808c40b1d6139e609d8e78a01f057c089500d80d6069404f500b8d46087a737c4291cdd402636a8fcea00f00ec34d9007065a21e43e5820ca00f153c23450058afe127424050038d921a8c800c249048e088474c821e9fff1abc1104ffd8d5e087a43dcfbf0afe21ea7fdc06b034a02627fcc041043520763488f068fdb1fb440e4ff78086135404e4ff582663fce206861f088d3fc601d86910db63fbe469887508cd051e01d8469041a152c0a345138d720984118450d8a1a17c42894fab919214147cc801d1f5514163608065119214141184fed8e3e1d127f5c2ef0d9e3bca478c2ef11e13fa6469887510a53efe0318fbe93d709c44f546f3875a1122056c6f301593f9e3228fe5908222f27f1c2710cb53f8618f8f669fbf0a9c34446f78dee02b605682a89fbb10ac2274fdb88660faa7ecc7e71cbd1b5e34686d69faf21743ff482b80ba20aa7eac4391fa718e40f84f7991a23de27d5c35702fd04be09781129f2b05442404f5b85b208c27a9c3d907113d4636286ea9e93101c2234f31885607aa794cf8d0cb53be621881ea9d6b187c0ea46e18ade1b7e2fd850a8cb71b8432d86de91b315ac46c4e8b80de122a731cc5502ae305205bc4f1016d241e3e3882891ff23d4347803911a621d423448f98d6e11fa47bc05d05b21ae411848f58d1e1b6a479cf5b09f23e62415cfd30d820b6441548838c2a0752415c883105608c2478c6cf048d00263f68008891f1b5424744538c12114a088cea30221239e3dd8f2891cb10cc79848cd87fa398a465c6b911e5231635c8f50918707fc77c48b980ee3d4a45bc0571f2922d622e8f48916701947d544c383ea130a0e6c1bd0399077e0df81de83cb06fc0f248b18c3e3ad23d2c7990f4908260fa8208841b07d410641cf837a073a0e8c1bd03a1072e0de81ca88d711542354871871a3a2a0f1c1bf03c507860df81e0846b07dc11a448188ae1202118c1f7046108be0fb822e8f431e643d0448388ae120a3d1c7990f4520564388814901321c440447fd90e21ff23f4c8710fd1216e462885a80cf231403348af918a230a448c8c511211f1e45c87c6910322e444040a991ce02a2442c8e7110920b6473882c8fcb239c3f2484791ea211a420c8ff10811f1647f87c490bb241c42e484b920e212a456c8e511e10c5647c831489db23dc27647bd91ee1ef2335c8cd0cd5221e465866a8bd722dc2f54861916217aa42fc8b30bd5217645685ea90b722d42f54841915e17aa276c88709d90f5e43083d68fbf21741eb47d790be0f5a3e2c85b07ad0c56420831481531f7c05440678fae019a004c7c500111ef63de80088f8f1f1c0044fd38d82019428c847e9f4b07047d24f81835e3e027ccc0651f310d5622f83549eeb07f47ba420b8d2e082a7adc0651eb53ce60e18f389e5b18bc7964ebb88523aea028c07900a1044e0e2811285530804154424783fe091a122c1ff0489074e0e081d283ab07040ea41db8382076a111c1fd044508860fe8220843b07f410e421f83fa087a121c1ff0485123e22f848e8643080c190454988c6152210dc1fd043507b60e181ec83e7070c0f941eb838607aa744c4011d113bd603b8ef49f6f1b447db4fd188663cca772c07b1dc93ab630e8eac877b0ef420183be85a3056c01342cb85960f741684fcf89823c0a7e6c143003a0332479c25b11e53f2e0378fc98d9a3c0a74cc42f1d313d4e0868f52828f0c8c0a3486380da09fc0d0482b90c620aa7a9c37d02fd3d4612d81f71e2e0b6c7a848f383ee0b6c7a9482784be209a3fac8f30fe93f1e00680e09deb07fc1be8ef49d1f187c74741a183fe06827e2c8bd112f23fc44b4fc3900210fa7dfc4571f7d3f0636983731e0904463a8860102221522773c07b1dcd11a622a8468846707dc119424b80ee07fc1be824a9f7f15fc2404f4783ee3d1a7dec0af0c013eee03a8ee89f731a3c35986da83431b4c0d048cf905619ac43188ce9f6f117c03c8597091d1fce03087f29f6b185c2b84fb38d8e123622f806f091923be2d98a2c8e531bb439448dd91f22372471c8ef11c53ec600e80e69f2f1a847cb4faf8c6219527cbc5651f2d2166483885907ad3eb6216844e9f2b07dc12c8f949f570d747cc4fa9835a3e9e01f809a9db310b4737487b90f623dc45385ba8aef07fc76c45738ae617bc2bb447588ba11d27d2c61b03a93e8e1ee82f29f431b241418f9f89aa3e7a7c7c75707d5141616980e089f33e3c440437b8a0a13e4300437786ee0dec1f548f390c623ca124c1ff04913e7e35086ea9f3b10dc1f541a186e60922040c1a101013e5e22e8f969f371f9c4064f97809a3e5a7ccc1f70d8208ca7cbc4d108e93e5616c82309f270b4c0734f91887218e40f747dd8fba20aa413c35d0662208c4134f8f917220a236ec6dd1f1b3d0c4684f4785b608c22d0c45f09823d1a2cfc59f0bea168277bc07b1ded3e2e2df8f898a82) (ReplayFast.packedGroup 6 0x33b40278cd685c30ccc4be4035996200d44af8c790be617fc1704c87997a1264663495f81ea3222494c1c70386198e17780e6832307140e181850322061c66c8cad06e205e225fc62907890b860218510806b321c170803507be0fa416685ff038a0f942f981c70a22117401381ff05ea12fc494910712be198c648495f856a0ae466e492992520b7416c8ce6925317fc2fc85f30bfa326416d8ca8897f071c0e180e685c300d41ef83e9059a17fc0e283e50be6071c0e18cf5191e33dc66b82bb0a22117401381ff05ea337c88382e101ce326a01ac3df07d20b342ff81c50be6071c0e1803519ea323c6438cd70576143c288845d004e07fc33e892919be322c12684bf041633bc40b86c100ca232411882d301ce257c06b8c9a991707fc66f894304aa1cf46794c878bfe07142f981c71e1a1442331cc8d190e322c16c82b7220d00d601a86630572071c0e282b719163c3465346638cc6329e2f985ff0a21321620f84408cc70f7c1f482cd038e071422e8027006a44342ff83e50be6143c6538ce50cc6323476390f9190a321a672c267049e1cf46714ca7838e07147868cae990b0b648834663838e071422e8027038624a44af83e50d2e082c40d881911be234c39e8ec721f2441c06b8705194a198c36c403587be0fa4166910d0bfe07142f981c71922339401a802703fa19f466e82b5049e250c6538cfd097e34142878c85104a206481b910a897f3c0c26084bf0521329e2ff85f308ca1442642c1c703861b040328ca6806b0f7c1f482cd221a339464881c70386117422f8cfd1a0a00d43608065190a337415a869b049e3d048878816990b19cc10f8f931a1a0a24642510f9192329e7ad8ca69f270934672845f1a0a117467e803509321a3c7c9887708cd3e4e03286c1038e070c41488f7194f08c47c98ca6a21b17fc0e285f3038e07fc013845d0a21321607a8c84a2171cf46864f0784ce3c1c26151099032234c36c5107838a071c4a98951004d44160a781e09e7718642078f3aa0771b5403d903aa20708e411d8ee8a20308dc1d78294a1ff1c3438b8688a1fb118c22f859aa1f71a9c352856c90d3213c43446f58dea180287cc20103fe0bca87bc61b0166180287ac60920a143ce0b78173004d43c629b871b0c3a15042de846d090a15b43258f2aa1df15042de856ea1db11742308508a1d71c5438586888ee31dc43bb8688a1d310c431b817503dd439e33c866d0f05439630490cca1c710c40b181eaa1c318dc0b281eea1bf1c6c28850dd8c1243344478644a1b714c431390d98c1243344478646a1af034c29881e51dde192286ac64902021fa63f488c689bf0c2c0438104890b1b8c24284dea1a7031c0ed50d18bf617dc2ce43c583ca0b0e7778644857f0b0c1e282bea19f16fc85e50cd87fa02fc0e750cb846e0bda864c4150f55431e29f85ab0ab142463109090a167188485942c187e20bfc16050b78d5a088a17dc621216d0bde17d83e305ed431609a8fa4a14b103485242c185360b02861c53f10b9430611b8384a17f1ccc85d50a98f2a42a285ec1350add42068409088a17710dc3db50b98c2a3a4285bc133216542d63098faea167105422350b1882a3b1428084508ff30a643fc42458da60912857c765067111262168448a15b0494855c54702253ae62148eb8a11f01cc121448f9f6e123c1c04901a11e2402854c16b0705429e31a8f20a14b04cc0e950a38d52087a3e0c2e90f821492831c11520c542862148eb68a931d542a4509f880640c284dd09b05d14276354821c909b1f144268366a137204c41e5099844e0b8a84bc5390c223eba84ac23705e9424e41a82e8a12310543d6508f913215623e3c23f1edd19ae3e3866aa11b1e3c3c9908b8e321c3c344508987f61d943d050878756112283cc41320f1421614f843705f1420e2fb850ea103216c481507f847a0dfa83ece930f45194e31886529d870fec76187a0a0f7213c40750798c26417283bc6cf048941d6399843705ea01cc17c507381c63622838c5450225226e404889aa0df1014227506d8802183c37d87a2a0d704cc1a75069841e0d32833c405206141962a0859aa0c71d6c1a75061844e0da282fc13b069d214641d8850a0bb1c743d6505b920622bc32050598d6a149282bc6331d0941563688488a0a710147d6505182320732761cec30671413e05c81d0a09b0504223504b91321552818c429089d3d3e21482f88abb15743004e6d8626216242bc3b7014520fe2168ee28ff3089417a47c1907e224a0cbc7c1032d1f5e356821c8f831f9c3fc46f3884e0e94736421b8096086a275c23705e511fe351821c86c7087410d866d0016091a1b0c07909150ace21386f2855b1f9440841f580ae129436080891e9e1202019c69b00650556818832f10ad02a60fa84570fb61f6440c88c91e863d047cc847f09020acc156836306c205543eb87c109d602a2824c6c104613fae0398fea9f6301c47d88182a08f0004044504585d220ec3eb50438d221b6a7e4c0751f9123c603988f0a083101c224503f808e087a81ec4bd08e9400e3579002a067012c81941478d36051a13ec27d044140ee357804f200140e644f8582a06f1a4401950358d221acc7838032a007013c23a47ed8fda083236ec6b30a2e1b7246cc04f2005013602688d8a00709f48014f478d7e))) (q (q (ReplayFast.packedGroup 6 0x4262262c1f11cfa40da19dc33b0e863cdc3a386e901c613148448de51bb6359c28f8c6499c70cec1fa872719c5435e06880d5160d433e6608f2ea1930a8481bc1ef03e201c40704ce388160e2c5ec8c65060e107406a843f10ca39cc41a8f2d05d22c5414c81c3087240da19dc40b086e1ccc14f8ec120ea0b2419d848119c63a5a85ece75087d42a600e817ea1130c3c1838b2ea0d71d54344506981ee34ba831c0690a2541462368508a09b02c4154504981a618bc0f2504788da171c2b9503785920cec1f550358c7210e43dc5029860e3c3a813c78f0d11326e30d8c9aa04b08dc04b8294a03f17d43dc5005854640ba755c41b1d553ff643784409fdf18e436e837503dd3efe3998fbe9fd3171c85e4fbf8dd21d127c9c62d03c93dd620880cb05993dbe39a902e9ebb10c41f54f5b81aa0ba27aac40d11ed3c760ab862d03c53c0e2fd85089dff183c8664ecf8e5a1d0a763c72705c93abe1cf84449d3b0f9c1674e8f85d23a0641a88649a27103422345f3812e17ca686c40b0432342614f82c88e5b1cb439886889943327c650444b8852112a106c6c1041934160e090f699fb189c86b4cfb8d6e409267cc00d1d1d1f2e31287ca99ef10cc8544cf58a82433a679c62d220933c630e90de99df10348354ced87f24142675c029208d3386205906899bf099c81a406380c6401266ec05d1eb50c560fd831489db116427648278312209a331c4010cc5336e01d902899af01948244cc98c16422247bc61b20991ca6309865284fb1a8c13e46bd84b623da16ec51f0d7a0b7439448b1838222c2663c40703ad0b1635482c4997b117c66e4cb7809e3ff2654c621219132960278f74994318e479b86dd1d0a1b2c3cb4c9f8856438264dc44703b202ac7764c99827e076a64ac4010c1e1f9c47e81cd20c63a22649c60b023610040e64c81846e3dba328c6110a72194263cc3f1061a10fa4afc60d219924a611d87311d8123fe31286090c8923d678e81e290f30e4c22242ad83ca0ab408140a7881a075a004c0a700620022429c62d029e078a3f6c5af0c91112e757844a8fb718cc32a47cb8b4e3a72275c42f09d51b7631c84390f691a3e0b1843106fd198e30781ce8bff0f8c1ec871f059917f639284508bf310dc39987b28be7083c14b4513887207aa281c41b05fe0a6c21f83d709ef0d6417142c5808e0b1411144b389ee140c300448184f20682234c0570a25051e43a8819028d119e26a8fb284e700ec34d846884db01ac086819f02fd08367df84f9203906466be8d7f04a6344a03dcb31060e2d0a02cc68f0956232a029c3b70519014604d809d035e0a3a017c02f18f2337c664404980363d72017c02f1902332201ac69b203d00be03e8cc9191200bc2838cc7090212ca017ccc71912332402c8035005e329201acc8900b2119c02c80491912332401a80750a0217e201ac059006a01441368ec70be501461398cc8806b00d43478059191201442408cf080a33b1c0778c99041a015c465403580b2012422f8c8900f633740228cb101de00d47638c92806b17f422f8cdd008e1b5403d868f006a03bc10680530d66234c46b88ff10320e1c2a7819101123b1c02845fd80f624a424085f999e217ce0778ca08903140466440539f720832028c05300a23282106c5ff0bf217cc2fe8ec7195106460c8811d0419016602c800b01f603c477f405980b2322466481c1038e03ec06687ed1d9e214a02ccc89199203ec64d40499912332436e804900b200bc2838cb688cf32946644059806a33240e081c700b203ec28080cd08ce0aac16288790f9636ea233c4671949016666480350016011402c887508ce03ec652405980b207140e187db10fa02240778185197a1adc24085791d8e05ec6498187192901660e381c300b2015c0298ce10cc6327a024c04919dd214e280850719e2214c67647ed806a332415582c50986335a024ccc9193600d466481c1038e012428080cd0a0e33c415582c519da214c66b88790f971f2c2614049809233b435b8035199214046788fe911e91b766448cc919b633bc67b80590dba07040e387ec8dbb00d4664895f0dba14046784cdb999203ec66d85011a11336e6648ca5006a00bc7dc868f1fdd3296280850719f5326e017850719d9119e3478466916f1b0445b426d8e76332201accc9049a3204675826d19ca00d464d8073194909ce39d8cf084db09cc679826d19ad09ce139826519b533ae66f8c78994b3204675827301de3292675cc81049a33cc1368cd719ca3222137c26f04ea09cc675426f84de33ca672c04719c9339e0b581b499cb1aa4162821e99c717e43dc4cdf99be002c01e803499bf07040e38c890fdb1c7c06646998d320ccc3f64cdd838a071c0ff807b004d336630784010f45330673a844087cb0f942fc87b6995b01ec8134ca7906621aa651c0d7192d326e64d8cdf04e6338a64dc25904c233ca004c0090245323e0c6857f03e9322601a8cb1191203ac07a8c9700d231e2019c03b0d36326c0194035806a323c2fc83e50e761eda643cc87196d326e7678466903b20746464c9189823f22647ccc1196203e46444c818bf20f9439c87b684df09bc67c4c7f9d023d1a259cc7f095e12cc67d4c7f990212a463f405180a60154651805119290dc61b88296991b099c81b4c8b8dde3d524afc68f0d22) (ReplayFast.packedGroup 6 0x1ffc3f3829b037a20d442c886705ca0d6421f42dfa19210e431c8e4905be1aa6864872f0e4e0c8c05a840b0d520c5c2198cf7225212248a1909901c635b446f8bc5179a11e45ea48df860e325c6b683eb22e20a6484d91728d53432419180b50d522f6418380e32132102c39383f5162a237c62b8c65212638dc2978299041e360c39d82c88d531aa48644fd38872033c7e95177860e45728bac52f1d533aa440851739f263cb4630517196022c1c23c8b10a2df2b5477f8a4ca2db2d9c77f8a709c8f391c5bc507182b641c28b5cb931dfe2a8a8b2c52f08f2148a609cc1315de459459b51698a5e0ab28b3ce7503c50f4e4258835044e0e4c1e95165810e0ab42978c1aa2bb038c6b3515b8eb645662df85411b7d44fe30787a29d2f10940f241c5838a0c6474b51398c1e10042f981cca1a7036c89c508f827a434a71fcd81211e38fa88fc0d3186d33be18b81c1081a04cc677834b0d5a447c10f8f19008e45627c9c0d1084a3e4a894c43303861a3c0b183eb0a260a8403980e09c9702d462245f39d7e3a2205ac049180244a405a824b1c9617cc73ed09907ea1e645d08bd9184a2c5473e81bf102239cc409883b10ca140a87bce7322b517ce2f98e371fdb038c84c8d689e0b033c2894e4b887218e47278e491e6e2f64632872701aa3fba724d1632149391e77f8a849c6f2d6c1c98c2487a741841e982e299d314dc7f646a9887218e48ab90f6849744a46008049016a092c84c80e322aa35a2125d129180202d488383f51c9e446c12591551e090b7e3938fee849710e46008049225202d472786a9049618e48ae424b887218e481a824b062245541fa911b220e10fc432879917b2392c6748e3f05be2162354c4390c7244fc397872b223645540e186dd22421b94354828f1c6e391c71f825516b51aa635686a91c91458e0f880ab206d393e21c863922ae43dc79b4e499c92393c3cf8e4ca1ef1cbc395840b087218e40e181f1206e43dc055840b0e32086416751618c723a1205ac0b521933cdc86451339cfa2e8455891331019457e63885ab18d945760e1840d07d6455e0f880b1206d444e3be834e816b02d4864cbd9060e435a05ac7270866432405a91131fdf446c5ec8ba11562107414d8fef1dfd02d60e18433062e103475983eb0e560aa4010872f0dba1e3c29b861f21fe02d2864c639038610cc18b840b21920faa8a2c12b027a009a894d1450e6630048ab910f11ca454c5d09129067742ec58a8c651562188c069833b1dfd44a68878ba1061a10340999128a2b72bbc60d862f22b544a6472873307ea42ec6128b1518ca17b431180d303b6079405c88111ce61f944328101087e14ac1c9912916b5456e5778dc903c945662f681da8be71ba42f951578e66443c47291531742455463c88651ce642ec6128b15146a188c7975155984a0e5451a51538e660a7c842907522a33d9438f9010a29f2004221514d9cea110a812c6e92049452e236850ca2930d4465b8572a28f39d40f251458bf21e3c3c98733138a272429b90ff0e8d3a967b28ea4a287107420f8ae0918713c481b424b8496230c0398512a283230c0398fd2a27f3fac461807703e544f660d8393169d0fa61f383dd07d23f7a518ca3102ae279a89dc3e707ba0d3289cc0d9004d30865098c21029e2bba3acc31b0eb144c61a6834f0096087a88ccb79072a27d2266c511099a143a88bc319004d01260248c449e07185c2368f030ad9424e796842521353fbe84987fe86770cec3ff46f787fe183c77f8ebf0f450cee73981e48093300419d86f700923fbc88b48f7881a23dc67c9036a22f446c1c591189fdf1c5c386911b0df600bc1fa838b0e5e445c31c84390dba44847f783a9226144de558913590ce44ce3f38efe9fdf0e2c88d83f51fde0e9c898d1071e09448e05980ab0a154486206861f1d663a8c344831b0eaa0fac89186009fdf3fbc1df4f05887e219c3f3912080931c5c399843707ea0e2c89886e90dc642ec79b85f9224e012489285ed0c6a239421f83bf07ce0f7478288670fce448409981db19ca0d4a898c5370e661d22897c75b06a544b609d9046a04f1e4c813512b8256009a894c6e90e91449e187830d1645449617a911105f1448e27784f1055144865d08eff1561447e21b87930f1e3f7e7598fdf07d5372660d80d315dd239620f841b15dd1bde472911d1b9102d637b82a9016a143a88ec6e90a6e1d2a88dc307061a2d9a6e4cdc90716422488ccf37222d444e0678fd32131372688990771b91445e1fa88dea22b306c06a8bb2a20f10748834dc996b630946e48bd8a22742247f7c43307ea0e2c7f788de91cb1ccc47286e90e85239688788e4a22301cc12448e58e661d0c85d85f90dca1b8c31a80491e0a2d6c1878de31bd61e7c6f34049886e23941b9878f05ea0a94153804901bd443e3998f36a21b2004222510b97762d041828d6716822eec606908f1b93089c1828dc89acb089c6b2433b988a1c7c19d4f3d9e7a35246ee80ed1acd441e20d8bb2a20b03dc6a450f9860e2f6287bc639087207c481b8eb3004202c434490df86360faa74ec15703bd19c6338866d0f2d338e74e835291bf2f6473e841d2179206e46f881a8677338c19d50d781c6359c84cd0d7179a034c5704e7d97b231947968b14898b18e421c84c49bcb2f645ad8c25083a)) (q (ReplayFast.packedGroup 6 0x1b74393872b0e5e1c248a0833b016a187c8908c270dce08541498d1b211e026a613ca01230a375a19dd107146e309c19d4709838210343844c4786961ab41a745b7814623dc8998c7704ee42640718f55064602d463685d5146a315c2db8d7091ef028c6238bbb226607041918e4b232a30b47ae8c130c7210e447b4f5d8c3e092c500840d03b22be45dd80b9186e45d47964d6d886235b2769c3171eb9280688d8a011775320e31685ab1905361e05c8ed2978b020c5ae4ae19b0e0aec6be4a01860e0c045c2466b8c3a1eaa115c225070103f621d82770496446c1918bdb16ce45b405f87ff100a39cc3f28bdb140210ec1158e4b1faa2f14067808501f908ae8a18ae120922f32114c22b045219aa0bcc07102f146ce0348098a30f18ac76e889d0a4a17942c351339562299c8994e939d26110a899c0a3236e0c8c5ec91b9236644cc63b829b060202fc77f8e4b04ba1ffc8c78f37106a10748c3513398ee092c899518fa31e286a8ddc00b1ee546e60678fd5213146de125832304ee311c5dd8b850c1e0c047258c2d232a23342978c3687070c5c1c151b58c2e14225c5c085171517ce2f98efe89ef203440887c5107613da8d9c24b174146c62158eb69ba320246e851afa09a0faa8d6c6a50d3e1d02559cba3017e2aca386c72b0e19097e12f8d211b9609846fa4b2f965e0c041828b22965f2cbc1858b66a3570e546eb4d098e3a34228d4c6391d45469e06a81008497102c2fe824aa34b200422048f58c5a23d263dc42318f5468630691a0a2172eec8ca910aa34718341f991a1823607328cfc5371be1467613b8c44a337059c3e351998dba3cdc31c86cb22cd45fe8bf8c44a32f34ec72282531c751c8e20587770e461ea263dc7ff1ce631ea8cac0d5186d34fe2008e94990714fc47a4c7d810e392c6164c7ba09230da137c26f190631ec1388c7c9a6f34dc69d825b1a7d418e18b837e9a3701ac831424b8496346c622512f880244ba8c9c0b92325374648287a49b6707bc03881f09a3b02643f1803f03a5346e2058fac8fc700f404c4275807a026a134c6d300e6091a12ec6630fc603f2128c25104d209746d942519a3a094468d425f84ea097c12e8d2a84eb374413a8d1c8fa3040c3e8883c832f10040cb8e94a327201c33151918816085c09e834aa31f021461646c98d920bd28c5d077048a1eca83fc2f905e61b3c7f6c06d04910db683d836c9bcb0c4408a83529adb05c483f424b8876092a686cf831ff50b3e38c8d0c8497092c1678fed1bc90b3e167827722fe092c6b681c104ee462a8c6c0a11a3d462e74c83bf1bad0e0e0ba83828497092c63b51878e4e0ba287cc0cb22f5092e13b8323049643e413b8d6d146a3d542ea8c571dca377a844cc571dcb16dc6364243848a3b9412180770b3d2d2604180851691393e29781029adb35b418791871c9e2d6c7f6c42f053e102c10783a7046e0b247608739051d393e18b8307081642245ed8a71041e0e9c1fa834d06961d6c08a8e9510122414744843d1c9e3fb28c3cde5230d462620d83950881461e87c8d6ca25f3a547448115225d35b68c38d6d1bc9461e72790d6a30b46141cf8395166d4616509839313d9287e0418087143d450631c84392281309e1ca8c269d1b18e479b86dd03de07c439387870296033c746518387ea1e828c0c7950f711c2618b84310e120faa8bfca35073e2d6a384c63922ad1c1e8aa8dd68cbb1c2432e87068e1b1c34817517d817245ee10782ca99cf0ea46735179819e23328b4c71f0595329e0698ea8858331e465382c0a2cf3a8c0a4513d817e35227adc21306953a9621b873705ea1b4c81a4e818e5641326f2c29f221e1ccc7f790751d4a421213bc27718ee299e2078450905b10fc63c83f314cd114638d845086772e8c19d8e8118f10cee5ed8ba318ce0a6c7ad42df8e4e1e1c81a42cf861e2d6a13bc2df07520ed41c583f5064602d462b8c2516b6021c20d830f087e21ac3f2827715621034099913d059e443c7f7833a859f304c84c427787ea2d6c1878c25083610fc435882d10ce1f9c43288351dfe198c5d080b908163fbc38f8bd9044e09dc10282cf05320b946f287271e6e426289ec08701fa420e05c81d2982710e431c8e48960f01a403881b2960306a40f744df883e412216fcff505bd0cee89388e50e6642ec2f686230c6a076c05c84df06762c0460d913d18c210fc0ab91669603239406990491826204473987e510ca040421f852f07262d2219dc8e515de2b0419d83930fca21ac21f44df96462e2c56a8b93010e034c8b4433b96022b04583852f09bd0b7e84182df221e1ccc5d08b15083e0cea8b9c5ef0bf614428b8c317046e320434781670e6608dc217916ba1960bd4894c2a501bd445e3f3830d219144561868ba0a193219c221509b8406445a841c2df221e454a7f7c29f086e1ccc2fc91250da63b0273ecebf0cc538de2f690829adb32c474c4aa38c063a42168c2a307d505860b082d08d5301a404e43598196074a16fd0c90e4e1aa416f835901c6426488d8d6686b310cc31c81631c92144c0678fee85bf1aa473e91070d52446c8648727064602d431c84391c920b7c067911503e63ce40a5835916ce2f145e68a7117aa14bc77f84790c561ffc76e889d0a4217942c488df8f0e1b721acc3f50f3203548b58b931546) (ReplayFast.packedGroup 6 0x28a1acc41106b139161cc8c4484c309847224c998c3610440628c989efb03441564aa982322aa23ebc6371f11086e3eb909d1efa329410d8080919f081c6da41d5818e0752117c1f7119e08ba899c3f50f450b5616a8366918717dc46150c7823a431a7bac29b07ee1f12782c71f1ee90ce61c883388623101c782422b901a20443e2883b062208ac1714fdd880e3f722fec4130bf944ae08c839b1b25449e1c690bca243171c72d4e9588260faa199c3331d2921a61c68868859b02e4166421184220a3a400c3f9100231ea83dc01f00320372736c0e31ab9178e17487c1106e178c3e248498df60b2a421c4211cd91f7e1fc81bd1086212442c88070bba33b219ac11907f206f47c583350bba1f7a7c5c3f9023226546764ecb8f2a3e2a63ec3f918f63b2c63e4381988a41ec612431f863e0e0219bc313066d447e11b842f1d81363e6a58df101f2375a69ecd8f1ca203bc69e511b9bd635ec0798e14a2170e4419a47a58df61d6c3d24aa9823a2aa287bcc7b1d7e332285dc39b234a33b2857ccef1ff9423e0fe81ff051d20060908800a11310ac83750878e361e9a83dc38d1801241e22b89069f9b025c0db4e819ce63a027c1c3dd04ed3db60698cf29e7f3b2c0e54f1d88664602782c427210d3b96374846d0b8e139a3efc8470fbd3af673a8b48920f01944838cd69d03219463c4c8189d60f9c64048b19162200a725c0451f9933be2008cee863b0c746404e47883631e2176c2ed1d0137461d580a29b930f2c0a58f0505d1347606784ea879b1a8c11042eb81723cd20cbc119032d0b9e17583cd05cd346e29b914a9a1b2acc2fd8f3499df1f9c47e8e9506623a22434c86910e131f609090ae90d321a421f433386663a2263dc3f90c1a04840e64c2d8836110259bc4010c1e1f9c47e8b36971700fc0a14b4988463c7259bc6631d7a1e8a166c2990599287e12290770f71279e3f381cc932b200c4238334905b055c316836b20f6078a400cecb06711f8e007801701311db630784011ba2198a3b4c0f11a3d1c1e88a8c448093299c024465f8eda197c3b442c18dd20a5a13bc2f905ea01cc7b2425d8042004c066424b881e1de430c87ae847746ec7b240818c2e14442fd857480930204887804882db103419d416782da01041a5404998ee2004383824b0646059c1d483a7105a01243f1416790020204383842f062e0c8c0b387331c96097411b8c8107020bd419e823b0f2a0f74153817b1eda0094623902684bb02848bf8a1e82cf20040408707085e0c5c13b8af90e66097464081670581097613b832301021ccc4ca824b170a20b45a08cef18fa2a4c05f911f04b920063798706867704cc19d90a48fc72d248c6470790023d543f1870704960c8c4f380491742175454291211bbd2a168448a3493cf1f8c8ce48018fc61c1c1c5824b13ce2de460688011c8d279e38387e30716092c5d089e715f245bc400c8e5100231e24f3cc7b084644dc63c47e38e0e0ec41d9840304962e8468d89e7166e347c3f18d1d00d237246b347e3966e347c54287e32279279e12583b30762346c58a8b5b146a05340418da51a1a347a383d0bb2216092c1918e4b13ce2de43838c0c93cf279c7aa824b171617547638dd71be6423c1868ee518593b1e8aa8c4493cf092c4f38e47181a1ffc47290f693cf092c5c58ec715f2446c4f34ec798f61c1e186870698f731ec5494a1f943e34825c5cec713ea2b545c5814d1a42369c7c18f3ea177442c13b8af904ee02043998c7b15263a442f690ba98f730341258c7b170944861868c44a2370c348d5510b8102100c7af4c7b98f63bfa86bc2a5018602da84cc6a30d3e0d425c5cb8b13e9423e50d830d13e920b6893882d170939de17a82f7054a39da588c151029a2c4233fc67f0cee1e5a68dcb5b06162e82597c5bd0a822ace2368eea905b0c2c5a0468180ee0bda19ec20103fe0bd2160c23722d508ee11f87c700e20bda0b8d07b06cd05b61a58c47043d04f611d82f681fb15042de861708da15b205ac17102da009a056c4232091020612580b507162cbc0408317074a32c4160840f027a18848598ec5068a02e43d786fb015a0fac20c80fc827b092c05a8b2f221604f2160c24b016a2cbc04083a5074e0ea41918b491a3e028402482c1081a347468d90d685831f8c5598d488103092c05a8b2f0102442c762813da132352207ecc4517b20b045d04081849602d407e81c1081a442c0e981d90bda04f419e8081165e435a040c4391faa36cc0f78eb307d6020405882a90d0243ca07ec24b223203f4847910b016a2cbc1c583231a922acc02490d70c7210e46d99037001a026c68f918f220e20b44328867106a212c3f38e8d1c8d3c2e30b8f0aa233100c7d6510b849602d459790d70c7210e48b14bc58016038207ecbbb01fa29c25a4cbc50092287e50f8b4913d942665d080bf15612f165e28a368fc71f8c01e801501992cde5098083166d423e05a8277076a442a597cb2f0762280281fc621038242448cc86ef1e6d3d7630f840d211d3d6e206813d1eb53b1e88c8b849a270fc42214c27844a3b1a47bc80f11631fec0cc47099eaa10340e0861f1fea22c467c912b1a2516de3ad8115218d0cee623903f069502d605a91330527103422840b5814623dc13b824b140244cc20681c1064616dc31c84391e6e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c2a98663137602e4231428388be384446e84930936385469786730cf637ac375873f049a0a2c14482830e7a38a46fd8dc71baa38b434a803b00ca31fc7a0464d89c2153622f845d1c121254708446388c2117423186170aea144408a86fb1cfa34fa285c3a90d451386270850b139114d63268e148a17142c4d144e189c2183c29a89a308ba22f43f388fd0cc6336405c86fb0a6e143229ac54d0c8d142e29a850a89c3268c270852b0ed93e5621c8ebf8806113a3b6c8fd19b211743f3876d0cc5138645e8ebf09c2169430789c90a9a191275fc52b0a151386270852b0cad138627089c88a171844285497b809225ea270c52b08ba153427088bd0fce23f43318cd90edb02e437d850c8a9b189c4d844e189c214ac2a6876d137515368f989c089c3183c322852b08ba117c270879d0ce61a0c75f850b0bda43f43be89bb08ba16d448a819f0a993afe295876c9cfb3afc66c45538fce23f469f85531d1137d63ad81152271193e3188ea28c9b334c326864f1d45142e230845d21da142c37d8dab817239f466c48dd88ba38223b6c46108ba118c30b856d236a142c3ad86fb01721db2381c8c91e863e5411945818d2e237440c870304121e74191877e8afb101c818454f8a9e36ac2c08e0e8a9f15fc2be8dae8a9b153c6ca854d1b35153e2a8854f1c09098e13382631be93d0615b82631e8132f60278cbd2075012e0258fb49daf06bc04f451980be146447c487b831e21ea136c3570af209b21a0ced70c85012e0258340920f07dc4834e7f9cfe30ba345c68b0db10d862c683608993132480d51fb88121eaa8fcc2b71e811f763ee86bca3ef01b4020827b01391b7e30b86df0ae9238620f86291e4d22a60698531236d1dae433886d0fce23f445784531d11199643d857f0cca16ec3b588e91151164e2c990549047208c7cc446b88d623828fac06901353d663608f589b6f36dc6e582531a41453e8a78e5ea3e7169c47f51f18bf617c42b6446b90ee11aa8f7c6170ad947b620487a89f8b3f143214ed5829a108c1614ce38816083c67146418c1e190476a8e88a3d734fc7cd81e2a0bf0c5c1d4905ea3d3101415951d9886a18e47ea81ef02b6434a817c40908a11ebe21b87b28e231c4481747218e421dd43d7505981ae4162480ccc90eca240287ac3f9039940fe20a903e9fd3186c7f45025875e409267cc1c119f141c61f991d89d3b108c74e431d875e0c72094c12920e13dbe1538f6e9f570fe487a40a980ca02a2281c83d0a05123e0388faa80f301e424751e793ee16bc5cf48ef8b7223ba8f2c3ff0f41478e1fe81cea3b30ff48ec415d82ba044a2a3c1270a8d4636068918ca3c3107c4294e71992a198c1f38e709d2f034474b4015802a002c066506ba38e191a688c6290ffe1f9c73988bd03ca03cc3234d0fa0d6343c68880f51a81349e77a85988ed31da46938d1101f635ba8efc5fb0be215c28eec30d164d476e7918444a0c707f48314a9d8c0e182454e51d988022e22097c545025d475e042819a98ab0c6c62a4ed383863b4a8d2c3f3039d418e10082c8a01f43745214bb9a34a0c3c5dc45478a8e403a52cd06314be0c1c52c5063861a0c0453646a382d6418a1a6c69f0d460d328eac6070c0a30fa8e9ce751a2547461f983f114d1470658685a7162544168e09104a243472c6424e63876a04ec89043198b5a398a097c319025d403e18c900ea227107c2214d278ed203bc0798d269ecf1dec1a64c558ee63d9a2b0d1130b5e16e462a455d8ac215727dbd03508723edc0f74aad8c0e18243028aaca39f385c35b8e0aa39b0e2c220519995f64664561431f88661e3c18f4d0f81de03ac68751cb87e60fc41fa8a6aa39301bc020809ca38f3bbc0f147699ace1da46ee42c38c520b0c0f14fdb862e3f6a8e2cb7521ba2a028e1cc6b1466169c5164b29a3722ca28e0d1c11a9a03d469351c181f203ec68751059bba441468f517fa2fe3102629c5b50b72314a8dfc1650b86166a5dcc30d156d2c7e1808bb896372c6c58f4b2995960c0456d4b1f96520c141808b1e96532d841858b28a37b19e4336877c9d270fd47499182a37727a42da8b0ca3730c341838ac6a36f18a420f91ab8c8e3bbc0f251a595760c2c565519d84b6335a8ccc39315e10da620d8368a32b28742da8c3ca31f33040f2518d884a12fa8c2c41b1769460620e8f0f1a262b62830c42120c145fe2d38c3c878b18a420f83c4a22728cc2d68a20988f0d3c3a78c47222531ae2d785b518d52c6e1868307061e2c6a8bac6250b0542a600a90a8a2df1a0c33d87968f071a0c339878285cb0bf414d82e4a27f186479587aa909310043f388fd0cc644fc05c8848a2db053c47b8852a2d742f48244c21871a3a040564a31946230828aac6ad0efd33d630d8cf49623101c224417980e205ea00bc01702f128c65888a3083a710e40e084151d6640fa098c0c50262074a1bcc3750775043e1bc810e90d3106c434506b9a92347c0748d66978b00345e24839834a07ba41bc00d0016037a06ec6350f6d005e00e801701b920c6751906b0c0120b6211838f062620b2087c10f0641084e1da821301220a32190c7570641074618983f9037a0a6c21082e9208a20dc41c85dd0fce20c442781d1057a0cb41b5514b862644f6211882c83ab187c09881d4863b057418e5137875a) (ReplayFast.packedGroup 6 0x39e639987b899171de473c42f985f2322c1794fe582061fa4323433d85f20cf46be4cc19982078a7efc3170f8d3f6631486090b7234c27e7c7990c162102641c41f060e453474b452f8c5614bc23c85268e23320c3ff42a7854e1c42653d0490a62329a7d4c5ad1f1714cc3244f7d829e16bc1614f638c721db27a0c14b03bd0676042819c9e571fa40814f238b5e1912783c48b0f693bce3128dd881ff02e407f4eed8f221e342c84ecf8b5e23fa761c3f520fa110a751c3f3017e445c8f14e9b9ce6397273ec6350f61398620f88f791ee078a719c7e711fa34fc74d87a0990739cc7964653a0b23cb2306c6150ca5156630681210ab1024e0a78c82811b024c04680269c5309647a34e159f6207a42b484f101c138160f883d903b137b61a88cb701011fc6186910d2199122e36587ad0dde05220c3c3c11bad01560c3805486b701d424543158dde1b342c8410b82160d6c18a87f102b1376e2868ca51b7537663028644801334fc00486629b9b14fc31285849b7318a48e386429b6f3f6c3cb4013802647626d6c01321353656009913e9b07004c8a240b5802602d20b0c01302c11c2600987089afb004c8694d4380263f7a1f4c01307d134a6009902699e3004c8464c9b8026326a645c0131915328e009908a8e5b004c3964c7f80263b3a563c01321e504e6009813893a3004c87549c9802643c24e0c01321fd1dc600987709363004c776499d80263d8a344c0131e55052600981488b23004c34440278026009a259c48b0b2a1644259490180de3f3a256c4ad1a4a125c69144ad895a12946fe41478c16240202ac02d00aa0222086c10d033e00fc0a34971871a30b24b4cf7510cd25665b180d3158d254e35b904292971a5401d82b71e0d251e2988e60928b107c1f98609039e1f9c68890c888c30e6c2304581856e160249fc3e707ba0d2a49bc04f196e40447ff42bf840e0afa498c39906121112497c30f0889249e1868d12924b0c5442c44318862058c1d4902c922b107c67e48e19fb222f23f7c3f51ef51e0e31887b08c9f18e4790461187fa46820d6c42d0f65004e00989c90a7206b430886fb0c9d1a1e85e91e08c8319047d5464f805e193a341c41d088519ee1fe82b9039d19ce75481e48aa718246984461a3c239d4642445d8b5e3c9212ec60907e6238212ac60707ea2382123cfe50c8500963ad8eac804316bc69591e080371eec8c140138d0e009400d8021002640fc34184151952188431a824702f624fc20a8ca90c42091c63f8ca90c7642cc3f78dad1382053c48a42479d22075c3c140138026181c4e84013802600840e0861f2352154c4d888a9127d064614f8155886e2562073cf2308810086073892500420552073c9250026154c010c0130c3a008431c89b1127e107c82483f30c12118422e880d0fce073c05c8cf08043006c01090bf1d4625c44d881c301ce328c49f40139a5219ec339801b002600846ca894701be267412e8937124e254c123892f060a03546c18d7f044e24c437982211afa064412a809d09b6361248dc60911990976010801b01be254c12e896912960c14072425d8036008406f80d30036254c216906f1f5a359c203894504ba246a4a9c42d0e6617e44ac82f703420f74224494586160c144a9491b923625124a3c4390c72008488790369237246c4a58947017e03541808d429b2b36544ce4da98e3642426cacdd110ae006c33d8d950e663bcc01080e11f5a100c3398407080a097400982231e7a1cf41488537013536562168f210f6618d48b74d318c86223c7d54d2b9dde190a1bac4330c7207bc36e8375014534a629889b0872f0e5c10383131f15321e2128f7c98ff24542d789c09377104c82e49a3883a10fa2accc7b113615621e5cec3120a0f2c7fe497b8536035c84949598e660be2487c41503b50e9620183a491bb10e48704849893634aa3bece391c660964698476d887240da351c637237d1a0e0e086211d450e9618b83a5069d19361fa91888c83223c324425184a236da2aec8bd11fa33222a9c7bb13a115360708fd48a7714ec32b415582aa274229ac43d1bb513e634b91f889c30a2c05144838bda111a231c6350c01117e27c848285073804705849b1a51098e314842320d505560aa8924835b1844876415589c2055446e845f1c22153424b85351c3d055627084930cf619cc22f801b002611743268283190e118c6fe8e03094e128c6918e010aa606b432488bd0fce23f469f8e89006215740c281af034e37b46d488271b9a19048008fed1b720d5c6ec826302a9190622e846308be37f4270864d0506380c25181ad0c9222f43f38d3f094e348c70084930aa623f466c8e890eb615740d78ded034e36a44138dcd0662045413d8dd910920d4415c89588abb006c009809a835b25ec231845d08be37f4270864d0506380c2518e01094e348c0e4879d064606b46ca81190aba243c0d78dec835b009400981ad0285157619186730d061174198877f1c09154e231845d08be37f4270864d0506380c2518e01094e348c249801b0026198c3f38809117a24147d4809b0c923a246ca81af12f60cc46f6446389c2118c24c864d05063892231c4e108be19341418e0d0956382c22e8c870f3a19cc230868308c61d6c3be855d0c4619044e4446389c2117c32682831c1a12ac4e48649117a)) (q (ReplayFast.packedGroup 6 0xd4249804308ea152c127804d1c26127470e90231f023a0c7cb8daf1bf238bc6ce8037020e062434c404d81520194127820a806b02a4032824f021a34b40268e13006a381c105c4fd09fe389c6aa820b102e23247a3873d1c5500d6054810d1a5a013470984db08ee093c43a80351bf20a2c0d280a0821b03ec709810d041303d46aa410d805a02a4127810d102e067e27c873f1c4d04363608065119208c466e82d31af202ac071850500e23e42054ce23033e043469680f501510436711819f0d820134709881d0219067e71186c1049e08141128493094e127c24c84a31a5a384c7038e1d021a010c0288c8d00d2205c6bc88c919b904367118d550152126427f8e068153355434886c100ca093c6668cd1021a34b4016819f119222dc2348d7905a602ac07080711b5e1c0c0548088833f1a4446886da821b1a441278f791192408435e8d78809b1b04127882b1af20134711869119f6207446890211aa90136127882b1af201a407c8d552042205c4398cdb1c0e13542838ff71c4e0a2c34b84f9056e37e401b82091b3a0cbc0268e2e806b04346ce8035200e205c40f8e1d1e8621dc7ac82730af2152c0d385d0821b1b04032810d104a21f4119826d1eb102761278fb310ea01ac811809d01363874145819f1a6a37e243ace0f049e21d41458f811c3a167c2a78b4690eb36bc1278df91166209443a8cda9a6b401c6ce406180de081411284670982388c04e809b0d22232c14781a500c236ba699cf431eb1346607d8d2c8e5342cc65485670e510dee0e086350a820dec67a469d8d3e1a743d34d17801e002c0bf4159820e0d7c0c4815880970d0c142804a903b099c40e4d0f9f56223c76749cd8c6a2732684c75b11f6460a658c3f310ca219c73987e71cba062c0e643d388420f4a4a1c5311285014e30b8052995f169c6e64c8b8b7e322a230c3ef08c127360b58eca8d171acc34549c580ae38a2390c4371cf1146624f851887d3187439043e387c60fa2389c713200926de2638fca8153093c054422988423a320fbc1f7045113de21084f68a0721b428143198af20c621e9c30307a521a61f7886892fb18ac8b2496d8c723eda4b1c6351dda1ed248ec81b0c12247249ac635125b102421689219e0e3c8248ecda914a9243e20f89269037181c5af465d853e3c12101c3011241039e0738644803f258c00f881b080a418c4b681ff0cba10ac83d8dd505b235ea100c201040610b41f5481b803e243c4cc465d8df600bc759436580c23d1c71583651c41153620f9127169112b63c386f8802336a4008425d87e6107c314825d088603b48a340118022007e0ff8201123900662098d088023004400c801f0a9900463ce81fd20f6004412684ad0e3624b46b18d731bc6082c40d865c895b24d483d892d1a810046008801f095a41ec00880191e7a343c29b809c92a30fcc8a7494d8a62469a4a4c3071241250e18080d5123524d6008801f095b12b4066492184a6034475443bf83520efa48ec4372075246620087bb0726110247fc5ad11fd243e183896c921b14fc2ac490b8c6219423bec631217d1c966e08d510d0b40b449a8d468cfb18a4797401b8c0e006a33ac2ff087d136630e9086889f16d46ec42e18c0e3a4a15dcfff13890ae63138642851b163c2e942658c42243a011c42d0045094e3148e9680a714dc8284023a05e19d4342828d00a6028c4b182b90806101c15d877f002207f400f825300461bec008801904ca0b843a5809b099e13642b942e18cfa19d414586eb1f3e13742b942bb80a6028c15c84070806008c4b1828d0cfa19d40ff868503fa06bc1db877f0576253413285731f3e378215dc6750d0a1dfc00881fd003e094e06682528573258c146820104060fac0fe8caf056e32c2011c011004606ac0a1425384a60aec15c8e3884a7356415b8d5a80a70a3422780a3080e100c02982e10cea07fc34281fd0efe094c4a642e183fe07f44b182e1129a465c15b8d3304b238d2029c6750022008c34281fd00a63d843bf872512c637ac15b8dc68e4b07f41708d9b123a379c15b8dc285c31e7c4e64265939a0b844be42538efa099472182531a710b863b289b6851b00bc759840708060044011801f019a1c9417089210286243414689431232252481f890a851b0b842038011003e03340ff81fd051a0a4469a873f220924360118011028607fc0fe830b121a24740418d17049e3462490c011003e03340ff820103fa014c4a6830b060a254417a910509c31cf46f0405383fe07f402942e18e4a0b844a6830b12c50b862038011003e0334201867500461a140fe84e1211e3d843bf89211a8a354c1708d469a6b101c2018011004607f41db8f611aa236646e0891c8e4b101c008801f019a24846a444ad8e4a104c831426584ca093c69a4283895a0a0a199c8fd0fce0fec67783331c7931f61898c7c9cc318b40a78e6092cf3a04824495587f242ea49ac2b71a9124b649a892d01a6259a48ec955121a046448e503f8232351249ac0d101aa24d2072c30101c940ee39982f49bc7358c15d8d729b8340b46e082b51bc540b615d82b91b69409e39e91049287250c05f89189243248405f8962a03726647ffc7bb13991be61c6914a8be31c2c2f887b70bda17dc3d683dd0df117c61ec83e30f5a17c437c4ffd9a523c527f6c7911cf9) (ReplayFast.packedGroup 6 0xb66f480351c4600ec6bc802d1b8a01440198e0f0d6e01342bc804f1c3a128c01b84cf1c2601540258dd311e238ac28b847d1102235c36b8e2f06863f8c6fc404b8946096c02540558946093413d8dd300973ca47ac40378066383c01a8e23009e3874251804d0af201440168dc50d5e367480180370a96012c6fc8271032a2d2c2dd827b114e34cc6e9404f807635e4028802d1b8a013c01a8e2300aa3672026c051005a3714027803b1af200d47118d9d009a01562698e831c5e1aa4142827b204637e46e988271b5d01360198e0f00a200b46e286af009e00ec6bc80351c463874251804d099e384c02b824d050a09ec6fc8dd3041a196c6d7805511a1015e7118e0f1c3a128c35b8d9d00ae36bc2a780630316220446b86d71c5e0d0c6fc81b513d5015e1108323043e388c70e84a300d202647fd81851bf209c432d88d111aa232403f83a319d20c1c478919d1ba5015613d8097091e374a026c0331c1e00d47118e1d09461adc028802d1b8a1abc02781fd007635e46ce8ccf2006152c30b80370ae2012c6fc8271032a21ec6d78b4b04f6374c03288c51c5601346528e6900d2288454d8bf3022e047c02a82d31d76241c73f80a5063a009a02acbc71c2a0c1c8f48c2e809b400c5a580690646083c1a3833f10460bb41f5835705e2385201bc02d1b8a400c2a580331c1e00d47118e1d094600ec6bc805100d21abc0278d9d0a8a157c7868e2f01561a346aa8fa5006e0a148068221013e36bc19181850cc900de7118e2f1bf209c41988b4b15362fcc10780bf171900ce028802d1b8a1abc01d8d79006a388c6ce8ccf192213042d089011c561b546e9825b006e384c0198e1d09623a2c70e854b0af215040258df9032a228478b40338d5e240436a8dd30b4213043588069009e00cc1ad809f0af216341428daf0fe637e201bc6af0b421304034804f0d5213cc142809b1d1600cc0da85950a8215a47da402d807635e401a8e231b3a00dc02680551c4e1a9c01688d3103232342838d54805b34b47118267005a015c707402d805a374c7118267040a1b5402e80590daa01cc0ff88f11fd61bbc14b836f12c63ba202acd2d005a374c7118267006e081427c881f10320e1c46980571c1e1b5402e904300aa1acc6d78e2b11e20dc47f5405d89260d5202bc4a712a501360168dd31c46099c026881911a6017402b8e0e80bb01cc804404d84ce067a01dc0351c4600ec6e2869104ce01340778d2d0982133c7078e130a323e3467d40599c561acc82140578d221adc36c404d8076371401a8e231b3a00dc0168dd301d635540268ef71c1d013635b82670d22141c713910909f100ee357804f006a388c66780ef1a5a00ec13d806d197a400470786cf00be38ac28f91f7092623e4075887f1aaa238c67282dd1c4d00ee0778d2d019e00d47118dd305b21af441488c91102234401d8e0f0a32013201dc0351c46374c12d8ccf120201bc26086cd1c560bdc01d80570d1612cc71340579bf2374c01a8e231b3a36bc1c2818906ba209c4fd8e2f1d0606d201dc285239100d66f480351af200ec026ce1309fe03ac6aa403b806a35e40798de8806b00d40348d2d009a37a201ac0351b8a37a401d828900a334b4026c0a9009900ee01a8dc5009e00ec70e84d11bd2333c46c8f091c1e402c1e6805900ae384c27f86a900a2355202cc6c32055015e6f48dd31c56015c760843522a1015e16d851717822cac25082571a5a3b5c6fc403b9e12383c6f480351b8a00ec6968ccf11b2374c12c8d9d032600ac02b85a5191e07d42528daf0af202243ec88c9138a38ac12c805701121f644648f9906ae335c1698fb103d2079c39c804f00b20a1c0dd848e80b3232466b82d320160f34205850522c639ea01dc04f051213543544035806a374c6f4803b1c2613fc6aa8fa100a303d4696403b806a374c6f48fa11a3100d60168de8806713042df835a805b00cc703802d1a5a00d470780591af23244715803b1c26119c7118043098201bc102822500a201842588e1c80b300ec0798e12807700b469680351c1e00cc70384671c461ae4348824f00761f746bc403b805a34b401a8e0f136e38ac0198e0709fa389c376846700861304037824f040a08943548355051e014404d8e8b0cf219b40d581a50b4236bc2a083651f6a16044124033806600ec709403380b235e40168d2d006a383c12780331c563f2424984cb1c461ae47f84033805a34b401a8e0f049e1afc02e80331aaa00f47f88e230996027202ec0351c1e00b4696806f092612a44108e22807701646bc803b005a34b401a8e0f049e1b1c4db8e231c56017426188171032232446983651f7236bc25584c91c39017615b82b51c4e14046aa4059806a383c0168d2d00de0814112805d01d6355401e80f31c26131c4db8e2b1156388c02880591c3900b6016810d1c4500b60168e070d36015c35c84af1296232c07d8e271c561cec709402d80ae00d4707824f021a388c0168f470d7a38ac6bc8fc909760132016c02d104a20640cfcc8d09f235542838e26821b00d470780ef1af21b1c026c0fb1c2500d601a804d1a5a128424d8e131c0e02a627f8208809b00d424980a90d820194127804d1c0e00ec24a84971c2638747c08df9021a209440c819e821b08c466e901d05a635e46d780691f8e408a026c0a90d42))) (q (q (ReplayFast.packedGroup 6 0x244c1c1897f09a213fa1c1c41907160e544c284390f2a0e0a20cc7bb0832134631389ae8943116c22c81bf0c523f9a24ec6271355120e4da898d074718d400843659a0e162c68542bb8c52181c15d42db8c4e148a114c22912450aee3cc848284530aec6d484cb0c4a08a416d83a306c9120e3dd8482874706fc22c845b0c0e1e6442088bd198e1134321852b0a66007c4c4436585b607741148cc70996267c20f89b30a620d9216dc22907460b6c4a043a384523bc466384cb0c4a0b6c499892b07ea127216dc1d509424312114c4cb0c4a0e8c114861f05b624e47fa8e6903aa25e44b083fb093a263476884a1818613ca24ec6070f32116c22c87bb061a3f9c1e78f2485b7132c31283a30452189430f8e691fea075424e860708aa115c25082db0eca32d46618cbb19961aac81e44a188aa116c4ba8f49022a25dc2ab85311f891276303879908b611643dd844d093a3f9c4638957079e21bc4934229928226f47fa8e6903aa26044b284a1130e13444cf830d071a391c4328439002620d4425822912e513460ea86050c3e115422d845708b23d247688115018626cc2ab81610a6222547988edd019e148a250c60508ae116487189b3019e14c426843a389960e8c4e7448b88b6115c25043a3837e189430f87990c0e0e8c0ab8ff508b2116c3cc8607108222f422684f9080e0acc7a48983022a122a27cc98d05b625d20f5c435040207aa03fc30d00fd0b6e3cc845508b61164305876505b5122e22a845b08b2181424544f382c23e4215dc2bb1225133e22b84590a422224321448388b611640df8fe685770aec49143c788b6116432284f911760f241e3885c8833181c1fa84f8857710640a784cb0c4a0aec2bc84f31336133c4dc893d02a2052c4e7898509063be2267c45508b611643cc86070f760fd47f384f9099e32d466181890aca32aa241c415216607a403a84828a03115422d84591a0233fc7f344ff87de0e6c27cc45b08b2039c1e783d11fcd13ce0a784e68907115422b8dfd0aca382a20cc4cb0832248c24184e79fba24f2241c4cb124610646d4845708b618942c287cd117e120c22689ce8907189422a84571266267c3cc8607074632ec65a8cc3097a12ea226c6070f76191212cc61904b1106622b845b0c4a161445287fd102a06fc24181e307a20e8c301892303c610640f080d313163d24203811503320e2c22644db814a3e9226ac733223d134e4c4902f1349133e84b845508ae330c65d84d319690aee15d89231b52273c267893c89a712f42e644d18c86222429144cf8c16116c22b86dd0f0e133c26886250f7645d43e688bf0c863f74298898a89a33cdc39386dd0f0e425c22d845708b226b4315858311461f3c7e98528899f1b7422b8f9109223842265d097138d1326220899a862b052c7c842bba12e116c22c81bf090618b40a782bb062a22943e6881503c60f444308605123e264c4e5840708a1125622d8457092911d62128474898f13bc01744c39a7e183c7eb43a388b6115c1d144bb9faa3f244b644b3a16242d2258c37b218912a609c802708e615ba250c15716921f0c2c2449f927a127c4d7436592820d944d9449f883e0d921aac59b0da20d5224ec45508b633243b28f4a86cb034c1b2449b8f0e160a24ac08d2071123e30a8faf038218c465490911d8a439c352870b0e7613ec1108782891740642ab44838c5a0aec3e191e088fb0fcc1cd8fc319d911d606b836488df062c234c46f21dd119e0ba87950fad0f3618b83a919ed09c623682710eb63c0c8f886fb1b563cd21d1c08d113e16121b8c75b0f461bec781436f8c66185432a436588ae11643178efb03c90d76325802e862b18b40df845b08b216ac7e78314868706fc22d84590bd620540f1433f8186031c0378026865f0fd46424315913e0aea178c7950b3d0b763ad80fc85b7412c43042bb88b6115c0a78584856f18dc83242b58da22402147c62710ca21b476e88af0a4a176c3214289840207ca142c61b014a15d213dc71d212109ce2108227060a0b8a046c45908b6210200fc46d0b8e185c09a8fe9003e1b842a2854301de030c04686e309cd09c630b91391d12045448191930dc1051e2da8cc9028e240c2f088af089d09b61fa8eab2305099e1338391072a2fba133ca0d071a287212dcc0118da1d9463b405d8f760172008c42d08121874008892084b300444964257802224d212ac01112c5093e0088ffc811b0044046424580220c52119c0111dd908c6008848a802700440094221802220c2106c0111b29082e0088d82816b004405a416180220582104c0110e1108060088d7c83ff004469441fd802233c20fac01122cd07a60088c9a83cf0044651419f80221cb20c9c01118fd062e0088ac68273004409c414980222742086c011139103be00889c0815300443b840a5802226c204fc011116902760088688809b00440a4402f80221642013c011004d008e09d85c7003f014c2fd8ab280230044011840520c61bec01782008023425c4cc8011009a37ac186801e81133cbc73a8e5880ff0fbc2a640638836189c030c5311e4d017e3dd825480bb18a464140598c0e251a02bc60720b6332202ac40b1fb50146319877d206d013e30387bb1d85013680d82bb1321012e2bb8d26807741dc12287b0806f085c6d640358f361e2a019c48303dd) (ReplayFast.packedGroup 6 0x6f418a85eb101221bc40a885b000615e40f68669000a17f400383fd039a0e8c8f1841f088239741a08195055e0f5c193810a874715e426583a30b66120a1d1c3a313110d060f69112800f132c4b085b312b9000e2658003000e13e218ac1ed19a9001e00184cb0c5207b40578609037a116c22c89bf0b5e244c1a08007022a04ec0e6897f0ffe1f9c739885d10ce2d241e8898503c6079418a814b019e11bc4cd84410732253c640896f1e5a26ba237c61903da11548fd856b1a010d0630c80af07e60fe44cd897f0ef247ea003c4cb000626fc2d789130b4a18a40578609037a116c22c80070172073c3ff87e71ce621744338b4907a20d044c240078996000c4df85ad13421694314846f118e001a237c4cb000626fc2d689a10b5e244c2d28629015e18240de845b08b220544378b49130a001c45d885d07a20d060f1814b036a0c560f6838b075a1322003c1ed015e132c30486470a563432001c003015e132c30481ed09420f243148645117a1f9c0e783d1097e0aec4cd80eb1e49000e05784cb0c1207b425083c90c52191445e87e7039a0f4444b88bb113a1e74334845b0cce115c4df8f7d091645d43c488ed0fd623a40018c7b1371000e05784cb0c1219a422a80070006116c33081230ece155215dc61903da11548fd8d010ac6342a123cc9f127907b61a0842d1dbe273c1a0842d135e091c15d87270e561ccc12a896f03da0c5215dc4cb0f320aec4d78627068202bc30481bd1e4206b431a878709f212544df42bb899626bc3138341015e18240de82bb0e563c840d686350f0e19fc4e78799137e12542d7913712250c5626589af0c4e1e644df831512790aee1238341085a095426589af0c4e02bc30481bd08b6116415d863f08de1e642f589bf102a0c5424a893d0f0e3cb42fc896e88df26bc26582bb0a5a091c1a0842d04aa189c21d84551386134c236846f0e4e1ccc4b981ed128232e418a41ed8996189c22b845903d911be1238341085a09544e184cb057618fc4d786271e6e093c4a0848b130d0aee26589af0c4e091c1a080af0c1206f422d845708b210b412a89cf0f32217c2f589bf0f9e205418a8521127a1c9c5a4824f1309091e337866d0682091c204820d137211d405784cb0c121d6c054897f08de226c63d42478996091c31f863d0b4a19bc3368341015e18240de845b08ae11644e789af0f32130c42f81150f9e14843938f21035a17d42f6863509f215bc04f8570848f02bc2658609037a116c22c84cf057626bc31389cf0f32091a15dc66f0cda0d042048475041a02a44dc82bb12fd133e4d784cb0a5614b438b89a1093f1b943a544758e2a47b21a0c99b0a32132c0578609037a116c22b84590f76273c4d78627068218fc24f87270e5e1ccc395852112de222c23a8841127a133c12a87150a3e438427f451f8c3202743d344cf8dba1cac39784cb0c7e115c27c84910c320274681873b0f4d127e26583410c7e3cdc24f4341899614644d78627015e182428f84cf0e4e1edc3d986350f0e0d044df451f899614644d787bb139e02bc22d852d1342114426c871b07ba103c3ad870d12fe15644dc8053013a17dc39787b68a33132c1ec899b0f7611444e74341815e132c304845b08ae0d048ba4315815e06f42658609011a227c36e878708b6115c18a44919dd2124403a851283db3cb406b81ec8577132c0578c7b0242200c44c82ba898702bc0de845b08b2130a18ac3150b11141e1f981570c5a33020fac7b707ca0f640fa86010de21eb2282c72b0be10e0e81a85410c72144c1c1859c89e71e54390446f815e115422d81210ab502be84b80af138d11a6048831d0116009a1bdc39b0453107c4b341ed8d6a14a20c5c25909f102be49180af139e08a476290910a0e1154704863f216237fa0bbc0c3018e009a0b9c61b02e6062c0528468815f08a41bd84ff015e244c30d85a50b7216bc4d0899b137e13cc2a08635127a3e447ea81ed1a0a11ba057c4ff0c36181c3cc81c10b4a116c22c8ed11e92244c2dc85af134226fc2a081ed0c6a180449e80af037e18a40528841090e20348328f2f02ee261227fc9130b6a26e2279c7bb0c0e1e6422d8459037e18a420f885d068621940c7832e896324242d7893a87971eec1fa86070796006a1f6c6290c0e0fd43dd841f0c8e110c07981e486f708a41bd89b906f60fb43dd86070f32116c22c84f911ba3fd449e897f037e18a484043ed89f223741f6849d8c5224f21f6c99b11ba26e4303879908aa116c22c893d037e187c7fa885d1e9225fc44a84f286f7331c86283ed06f6263c2d6801f13110fb60eb83ed026a181c3cc85a508b611643dd849d037e18a420f834310ba052c43291cd0369127625884ff0c4a127227fc7bb026a181c2d284ff03ae0f6486281d5018611b4282893b0c7205840f745058b5a268227fc79908aa116c22c8cb50ae6217468444f9937e169c4dc401f8a6e007a279c1150eca156a136c38d04d907b631b8541025a04fc0f68d050316009c24382b683db18dc2a0861b038207b47028fbd03150aee22a845b0c0a155a114c22912460aec6d489ce89cf4244654870b013a10663978fec84cb0dec09a826483e718d42a08439031640d40f987d70707168c2de8fc8857726fc2658383057620fc4cd43838706139c4cd43838996181c3dd893d11ba)) (q (ReplayFast.packedGroup 6 0x16e462d8c4d0a6e3c0a1e1c3c3173e10441bbc29f086a070c31c87210e663a941f58ec10eae0ddc3cb43c387621eec1fa860717ae10741e18f26878f106c5d843c38c4e318a139c273188107160cf81c506790df610090d68507032c8b44257860e107414d8e8f18f105fe5198c7504e6037c12b863908723e446d98aaf05061c843998ec111720df40bf81c5077631048958bfe85070a0c1e18fd51f2210e431c8607038640dc05890a900aa0f1c02c88bd118e1f9c4378fab20522e9a1e3cbcb17ea10744aa43c385063f547c884390c72070c81b8c35016242a402c88bd0fce3eac02a8bea87630c1c5eb42579faa033c557910f0c0e0ec412b891b0a620f0c61a8e6517950f0e3dd8c348763181c5c18b650f7640a443688af128e2e421d1c31320c109ce1398c7086e31e0470d427381be443c139436b8c4e288a0f4c0db03d109ce63a80df14663f74139436588da0d7e2e991de84e718e4790872704e62abc5eb86070682318c5ff86270a6203547d58d310ffe470c2b08edd08da1c7c29b852509d246d2139c6dd0c723c84397842b0386100c1a1829908921bcc1d88bd718c62d64611853101aa020c18287d104e50d0e86f8db68683318c4a18b9e862b14ac13842ed8a62318a15dc2710ac1037e6388c7516260aec06f42d5872a433a15dc6070f7622a463140df81be310215ac62716090abe1b887a085071eec620405d87ea017212ec94504ba096607580f9236d095e1868b1e81bf31c412b84290e663c843d78fad0afa028c2fa85ed07ba055483a82f504ee037c7a681a110c63f04240800d1ec20a0488191050e8613f429b85750ba6158412c8dbd0506385c8e7881d1a9d0ab618588ce84b3470c2e78dde84af414c12b89e513fe27cc51184250602250c6538d8713ad095e41f80e320a6095c8298fad080609640728a6f17962e9c29880d31fb235bc29b8bc284b329945b28b6f04a63e6c7d5425794962b7c56989431609091e40687e721ca2aba122c0d1084a020c18282ac83eb016463141f3973e0c2c5ac41ed83da2d941858b2c83db0c041828b20835310e40e184090c9e32841768f8f0db9062e406880f0f8a213c16a40af8b9e387a046c5390fb500b614f84370e6617e476082770eae1b4c0f38eb08023107c17f91d31e59001e3ad8fb4800b183c3ff88fb0cf63362001c0030dba132c01689af002213fc4898627011a00144cd85a5000602bc30481bd08b611643c38795130a106c0c58395000e0adc432814b109621741ea836a80230044046418b811a000c2cb8f90811b00b426584f9137e16b44d0846d011905663688490811b000c0f6845508ae3cdc36e8e550e5e1242016c4cb135e189c0164035846607ca016c0af0996182422d845903da06f47f3800308ae1b742808d0b1a0e0d9425e9054802323740014007815e0fcc0f691888007000c49e4005800624f40038005099618e464f80110316273a008c0051f2207b405181a91c3d001e00281ed015e132c30481bd08b611643cc80071fce18943138011193e26aa008c4cb015e182422d845903da1e640de8007093a3f9a003c0050006091c4df85a5015e1e640f684cb0c1206f422d84590c4a169c2d684c30bd6023408a8809117a198c32380b90a5626e468689a0800b001c4e781ed015e10042658609037a116422d8799135e189c42d89030f461bec00882af0bd6202433180b9098604542d28e890eb6477c0024011899602bc304845b08b207b400389cf0f3206f42688fe6800f07b405784cb0c1206f422d8459000e004415d82590c463f9a008c011000e07b405784cb0c1206f484b845b08ae11647f385011a16341c25e85d48023188c0084007855e186400184cb04b2095c31c84b08007000c05784cb0c1207b4003802d0941001e265862903da02bc30481bd08b6116400380350f3210042f5885b011a20544048903117a073c74487a30c8e02e422986fb0a5638dc4d490bf1e5a25aa01ac003139d001e0018007005b1e644e74007800607b405781bd08b2116c26586090c52216c481802d000e1d6c74489ce805b132c3148003022a130c4e74007815e132c304862908b2116c0de85eb102a16940018573000e0f0c1f983f908020d0c4cf898102960e944c38f2f1692245c4e183b30a8218d47c481b7056a166a003c5a50ae602bc0de845908b6132c304862910b6240c00181ed000e1bec66c846d1f6a26942a085ad1385001e05784cb0c1218a422c845b037a17ac40481cf017216948ef81ed000b023445e86470a563c4a001c0af099618240f68035094233140018007006a02bc265860903da128430c8257079218a432288bd0fce073408a83d1058615e422a8457197232fc2c5802d000a0f1c4cd40358006001c2a086190b4a18d408590fb006a1eac3b781591cfa3fb40fa4159846209142cc40358c6a00d2085c6350a8218643d387ad0eea00d61ec83df04aa1bd43db4005800a199c1af81590fea00d2003c4cb03da02bc304800719aa1282003c1ed08ae38440f684551c12132c31481ed015e18240de8315011a22f4323845908b617ac40a80070982042c1e181e501e234ba157c4ff0995042e05784cb0c1218a422c845b037a0c542f58809039e001c26084cb0c5207b40578609037a0c5404688bd20d2191a003c0af09961824314845908b6) (ReplayFast.packedGroup 6 0x157c79b80570d45165644987cf10de230424e80591511102673484d108ee165488784088b2b2ab44a388bd11fa2aac6648ab488ef39a453e42db88ee0b6a268ce69154912c607e8df5165d03fe8748a1080af1c9c23b8526800f39a426880070a6214cc6158aff0b1a2a62003c0571cd2001c07f84b11529148e31a84f2896318a43048647117639cc61c8c2f17de02b47ec8c0f139a287207fc00709a22bea003ce69000e107c2c680ff19fa2a9207fc5950826163420f8629154a2a6c53e88a901a641241f785db1022320c3f287cf14e6148c25884a501fd16562c68591956a2a9430388a8800f17f402b85411cd2134452780070c9222f43f38e5f15d604644f485bf1c3d001e30485a51612251c45e87e711fa397c08a8b19000e460a02bc4d11cd2015c29885331856312c57f8a990c0a097202bc5fd00ad1636304825c8b172a9445485218c0a2aaa28ccc7b18791286454825d1549015e3c08057099638c202bce6909a22ab428c8057163212847448903115e148202bca49148a29445238a3f0b66015a28cc629236e191c06788bb1ce6064428c44a189422c622c4c6070c122a5a2c0c6090c0a2a3a2bbc0d1176d15ae30c89ba89a32374268435582ca18dc1aa8f7e8ad339446c580f11a75157e874855b8776099c6fd44afa05233245d544a7894e12bc24c8848895f38342578d24894f37f470184a71a4515661c68c7c8aaf0a7c7ce44fd8c5246aa268cfd109fa099e2688267181d15564a38b088a9f280c2a6c5b517a514a64548c688a43399c323451984a614264548bce8a030f8462344ff84a62edc0568bac89a3099c26844fd9fa20eec6fd44f99ad2134e0798dd689a328541cd8be2899f30a41ca8a38898723c426144cb97de31243b28c3c899310e4387871904a913162f7901489870c5c1c44289886a0a220a3c11d028d041632487e90209130623891ee897b0c3c43c43ed91f6240c4828e73115e21bc1f6449d87de25c2062c1690939030606080c489631c7475841f198ba16d4513416f8c6e10d40f881ef02de0802250cb0d0eca2baa0f3c29f0c6a10dc39987210f1a1e440f3449d82be009a24ac15f024a06d2248c99d07d5122e3b28a2c87af18a43e98252876305fc81780148683414c00a42478f0e17e20cfc1ff0bf1029615280a4811b067c3a3401582fe091c046861320f21c6c6d487a70a72195c32a85f71c6e142400a8e831eca1da2046c17f048e184c046424798e205fc2fe84511b520f641ee848b06820ec41eb8247173d0ec65488b8315ee30d430490e50a62034c3ff88cd1ce60ec40568b3f18161ccc84a448ba21e36a42fe834186822aba057d1c3015d011e2988648805f3ab400c86ad08261c6c7588047053e070c0648435202e3a544948753033e1c4c01744098e3a104c26240c5818a009a1fec2411e210f1e28990d70169066e041839d033507ce0e183a7041e0c5c7ed893f1ada4644150812b004d07b63c28d9282ff31d40bf80df03da0f1c05183b703e50f1e1e38c40879310bc84a43b1861e0c2c5c141eda0a60ec43be81ec87630ec40bf425981c635da0f6cc7101be05fc12c83c903da0ff48878733155e2c4c5cf8c6321ca0c2c3ff8b591ce60edc056844b046e308a1fec4071d7207ca0f6c85703d90f26829825880af189c02b4259879210240bf8c4118e2181c3dd83fd083e22a412c8d110cc62a821fec7bb160a01641fe88ba88130f240bf840918820c345698b9d1722181c3dd88a8881310240e083c9053e104421b802d07d510261e4817f18820c1c5ea8adf0c0e1eec4548bca879305fc88783b0878f0c345cf43b187623102019c15b024a00ca009c13100250bb61fc81ce82ff05fc63a41f58df645ca0bfd09702fe10ec176417f98e205fc62083c9081105fe0bf8c410f76037c00986391d0a07d40ea848b08360f1c55744098f760fd4204844283cf079c13b8eb088d31b9c2349100878f306486d8b7683eb1eec1fa8377081607d422284430836308c26a8bff07322d620bfcc711882037c1e3817e880b10e472443c78f760fd431c8e85078e10120fac86d115e07d21e3c41d078d04c6208813082ff0fd43dd817f08862194739886d115e016458282531795122e3dd83f5088621b4457805915421eec43688af00b2181c7518b90880b110c43688af0f7607d2176c405188231c4833883f05da2abc5cf910f12362c4c0698c62856b18a415a44838a921802237c733086e0a7c13b901088b7251c77780ac880b31042378c7101be10141db83ad17ae2c4c5ac8c23085a462c068822701c635fa202c40517ae116c5888aae8903171c138445b9626116c5cf4405880a112223ac7e71ce111be2378c7086830d045eb446f97ae11bc829834088df3f74557445b88ae094a22cc5e92089115e7cd90e488ab096c3c08de6881321941fece7307af2c4c20f8b132092318a1eac20f1cd509ce45682728793107c5894009810a393a001c003001108be001822e83ef000c0fb42cf80061ef2139c003110d071600187be82ff107c20e8ade81bf425c02740c9886a070c38f840b053e0b3c80890df01920712027c04f18e1032e38f80cb1a35013e5198c7502fe037c13982ed009d0f0e8b18d1a809f0f0c887830d0f760fd43038bd7083a40a47498f27009e21b43ad86270df622bc32485a50b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x102c76982a108660c5c0e182d10432085c0ff80b5206a130c28946618d960d0a2f7c2a50bdd16de1868444874f16bc073434b862e0e9c107834b0b6e33820f9c1c11d322b8c0f98b308cb30e7c497434f87ce0f741a74657884a3df232ac865000a344a327c60501cd043608685128c971504231418f883e0b520c4c3f30c1218a420f818f0c8a039c0c482c28c270c3420d8f26827b1cc409e45ef885e3d5a11cc7310c25065611c82f6831f0fcc0ca85ef190a1ffc0c78e9a832b397c1f985ef032a321231fcac3040e2b5a140c2810e9116660a684230b310b96210822705c918f64fb85b5173118c62138f328c472c0c2dc89e88c2b10041fd8a3e895f12bc50146138dc61d22305cc5311de28820c4c18911c117c62ce8c3883e7102c0f945078846141a170c7bb05c1014621c80508bdf182465840c18822030219cc3f9067117ae2d38ef281bf1e7406f4341800e0d02281c3f10a0517a620f8cc08bc310043b545d18836246219ec4350679008631680208b9b182432145bb883a107c57145ab8c0e16aa2d1c5050b4516ae1fa80e68b47103c2cb80a90bde1ea438a814904661d622d0c60907e6039a2cec7bb18d1166608c91ea8b2f103c05487aa8b2b189c58445918c4e18a4579430386063aba2c5c8c710de15de5ca8569883a0bfc689455f9872154654a8943170d146620787770f5113fe08d8be889eb0c045c342438c6a3c743ca8242870705d43ca838285e3025c37482f088eb23f423a4007a0a6001a23ad06d08e91246190849089a31cac12a44c98e3e4472260c0d101a62f3a257c5b9178d11de2378bcf01a62b8a12ac42d04a90f4e78d91d681e734f42b480fb01e634521c2c7ad0f52186487342f1876e0a52177c4a71695090e177838482d732b4121816b05e10da62da8c1e842318d478e40f98a6214cc5a240c19ed20302021c043007e15ba064c6070c122ad2039c07300d20a5201dc0d101aa278a014c6291a56094a003c5fd0e3e18d485f8fd1000e2ef40148c3901aa39a406480e315f613fc40687e7217e31246078a950cc602e48bd803b1aca2d0a064c0c9005317f431a90bf000e2ef47e88bef187214c431380d51cd200a40718afb192e0b1c27f880d1ce61f9c45d8c49152a181c69f8c7b0c86045461e85a50a82185c74f40299cd217f40038bef01f23f4431a90bf0dba450411982110996303c54a8c3d062600a440042118386015e31a85410c2e015a014c38b071e2d0c3738210800f001c2fe8635217e1eec5ee830718d203548ae80070bfa1eec31a90bf17ba3f44614802908ee3012014c41d060e0fbc1c68313006e10fc58c886510d63cdc36e8edd10961f9463487270f0e21c41b485310c4e03544a68527051e0f4c0818029191d121e7aa919488df03540688b0888cf121c27243398626046419c4037883e0c1c85e8252800f00dc003871f095e11bc23344af800e0326064863708ef1c7c20580f91faa10e412a82191b661962233c0e3054635ea16fc5310a6630aa16dc61919150b1e0718d6f05470a8c2bb8af28547034c06a8ada84bb18d485f41e782762cba07cc2a30e1900de003840b006e03e40f3803701f2038c12e86170a8218d46698d7b0c0213d46ab80eb1bd5097607c80e3223503fe3bd84c081f3001c30b8541038618dc06480578c0213c43b64037800e102c01b81e7006e015c304825d07e603e402b860910da22bc01b825d0aa903e62798ae2806f015c07c8609128e22f43f391a5017203fc003829f0386102c7ea855701b6036401b82c681ff015c1f9860901f2251c463886f117a1f9c8d280b9000e13cc26490e922f603fc1878b3081ff13cc8c2844281f3001c064805707e6001c7ea90e9019e0b6c07c8443060e2f3a07cc0ff09921824432886710da1f9c47e88af234a397c05c917b05be468c23386490a6603e48a08bcf189e30745a88a270b86089c72044678aa2006c63442df906a2f2460b8b4d060e089c1e982df05cd1026187807a85b7106c20e8bae856f106c20e8bb480af39a420484d1000e102c73480c908a22ab44a388c710de015a07fc63708721ed479b87230e5608ca02bca7320522ad2003c00708ce0adc02b82db0c12251c45e87e701fe43d202bc0571871119e15b805718720b6c3048947117a1f9c28c42db9cd2015c54a42b780ae2fba086c0cf05b60ada02bce6900ae14c455286090b2239a400380570a622a9425784670a62043423b446787e614c462e846718f600bc3f38bcf10ce13ce1838682895f015c2988bf880af001c734805709e618242af858b0b2a251c45e87e7095d1656304859184ba2c222c5c60904ba2c244a388bd0fce31ec586455f8c12097457544f38812293c08685908813162c5274057881218242ca8947117a1f9c02b8007095f397c07fc115165d015e20486090b2a251c45e87e7118e21bc00384af18f63eac24e80ff0b8618244a388c710de127445e87e718f63eac07f816511763b7431386371faa033c02b8c1e895f10242ca80070bfa18244a388bd0fce397c08a88c710de23f4257855e80af1e5478e80570b3d12be2e1863717fa3014257859709e62f8a2cbc3f3083630b448c838b1cb62cd22cac5fd17f21024003846708ef12c4634446798ba43dc63444098bfa39a400384090b7a119c2a0847709a2189c2ca8fd5019e) (q (ReplayFast.packedGroup 6 0x18e421c8e4901520b9c378871f00450b9e3128c39152a14c406a85cd11761c7c76e889d004630bc058c4790a5e25f439385e5086102a620580b10c7210e472488dd002a45fc2c080a90c4a30e46078a95187a312429880d5037a14fc3cc8643117622f438f8835113a21743f38663017245ec5a18305044e0b9c393851b0863126c81a426980aa46c42af40b183860c5c1d4816308623f6c3478513016209a411e80e08abf01842af80548bf7020423c84650971157e31c84391c92157a0c0c6170fce23f469f86631d12060466c43658bf60d9210ac2151ecd07d63318cd9017207d202acf9500a90d9630b83650ae9149629880d50a49127e2108702841314dc24f405580c218e421c81c31f2240dc61c8055087218e46d98b871286082454a4055800e0152384cc3d1892324c54a470386020a6c31380d50a623ddc3e0883d0bb61bd645782b88a3b147465746f1988216b461746ef951a14b454546e788f225f42f291748d9f169c555462b8a62035479582b88ba3181c3028f55187d146629880d521a9143e30b805308da346c2fd862b0ae9101647e87e70802198c69f87a30172045437d8dec86d714dc13842bb8b4a0aea1afc53321b100d6239847100690b862d38bfc830302e408a875b0df6143c68d835e816b18941b5406180c22eac03080b50f760b845ee40b580c202d40548b69179e436c53982fb030102d603080b483e729d45b590db17a102d60ee8bdd179e016445e88c70fce21bc28c83410c7202d453981f3080a280a0f9c2d70cb207cc5da40b591fa006c3ad866d0df61f9c30380b51cbe46945da8115017217446718b308a332da48728a731fea1b3a030c0610a32074c5fc8a7d128617f45b8451980c21464290c7bb1809146603083070a32231c4378f0f180914660308bf900b230121a1c6070c1229fa030c06105c302a417042e9a2fa4692170c40f0a0a106428c41f7973216cc5c641098c121482059c10903ed01860598c1301660c1c20e843b038601843dd86d71e6e1b7421c86090e4e1cbc2f885310c4e03544a18ba50682001c205871f06860a64174883d115e2244321852f0b4e31640118c6e80c302cc183841d0dce0d0431280610c0e0fd417088e71e4a1d6c29985310b4e313c8968c5c80c31894183841d156a31a430483f300c11b9e183841d2396110c433886d0fce22bc36d86e180b22e5477f8aa48db72e948728ab481671b3c05946d981961582367cf5519f23d8a10ccba518d231bc1f885310c4e181479340b3860e10740e186cf0dae086405946d78f762ad2059d1cb0c76110c43688af0166013c552853100b21fb451c40b3838618dc21c8fd5206e02cc7858aad0dab251c55246d18c7615842e98e1e8d9f070c3678219800e10e431c82191f211b3e36787bb18d2250c5d246cf87e61824183841d0886399443688af128e2e52366c8af0bd51b1e2988b6288eb11d445e46c38572222429746bda3962ab479243a78e3e43e216cc60506950ae629882b885af189420d83f50f76181c1ca83a683bf16e47c5418b837e05340c581df05b20b5c4264687883e1a1a35cce7523c1112e399844a898f183c23e44a98f261e3c07784c6863f10bc399831f07c60bd223fc6170951068639987af086e028c7d683dd20ea068417a4363a13a11fc3a142619c7611fc7fc83631ca6098469b450d9b7642746ed417182ae05c474e44c78a1a3c4c23884c68d6f0f6c7a9411387b6044a35ac00f0016060a2d1cad50b462ba2316c62d18e10aa606290d0830306042078f3708321cbc15446b3809a1b4c17b46618e361982358c71b0a0a114428f83d90e5e1ecc36287408cf346b412746618a0a1b7479b86cb0a3d0276282820f0139066608c81990cc20b420d4c1a91fa9198633c87f686db055c1b68b488c5b16c462b45a3840e2b02106c7350e6e08322cbc43b0b2d08c6316862f18c107fe30e8231054e07fa2cbc6af18010c6e1cd88450ce90be61f3831b05f107ee0d8858f0375013628285f9217e17b4026409d8a0a147c04e871503f60522110c671044114660e18fd508721b7479b904d0cc1106620c85a2830314142cb81810f2614620b6c31702d91abe7228b5a8d57049c09b80268d53202c5a441fb83fe3f820fcc1f903f6216201dc03b13fa034c4ef462b822a413a213c62b21850dce213873306e617e2351c6c50e851a762008e328d3720dc8fa435b86b61222281cf2d01ae204c2814697883a0e34189896907d50e263ca838886b70d6c34b469993aa28640908a068d2f1b3477b82f68007041c0014557838210442ab42a985521b72348c5310aa50b9642882e48d1b190c8c388ba8d130e74168468387220b461688cec8cf317643ea466d8c0e44ca2cbc5050b2e083e336820e871310cc3dc8c27071114663c781ff02921462107c72f049d02d618b80b50816083a33ac39b07de10fa1f5c3f1083a19d2168c11911610aa63cb8f370e56443c36e843903861d3c3ab8ead07d60aa482682d08cdf16bc2a9466984ce0eec6d346678a0a199639990bf033e17b438a869d0e850dce81880a307ba0dcc17a44c38c4a3c8a168d0a90a250a8631c843922ad086681b805585420154854402d805a155a057c63b015d085e08a813f025a06640a5828881533ab428286dd1e6e1b2c054420f91fa1f9c89740b5841e) (ReplayFast.packedGroup 6 0xd368728aa4856b189415a41799e9a05e2030c0610b990d2e65b856506a10c0e4f388bc85d30f9c1ee834d226108e6191910f0041023629b823901de0824046406d80da026210ac3e7042a0f8a01ac5410386185c23184ef00690b8e15280b685b31a54376846b0e0102a6303860913b9022604480a88577016451340a9815214ac31285790c8a28e415d89da8153189432380898c0e28e2010d119004100c65288b0f0c222b62010c021006202243dd8a671471022602a8309000a008401889e900ba022479d8a38811315e40574031943a0086002830900aa00c404480211eaa299c36f86d70c1205042ce4021883a299c3858853101a1f9c01087bb0dae468c6374021883a1c2c429880d112e1eec53385af081a3fcc08a8e61073e133c6378b5f05b210f420e8853101e1f340a787bb174a31bc3028caf0b3a008428b897a811300c404482e30b5e10940a78f5510a6203447e87e70c4a02f42128a670b1236e42958a95080247ac33185f1022a02e41ae80a9185d0b8e044842514ce02f461e85af029e47546dc8853101e1f3440681bf0c4a14fc6578fcf0a2a30e205eca671891022638580318b5e189453383eb083a02f40a7865710a617643038811101e39cc41d87cd10ca22ec2c285690606206c1748f5500621c7c1ea917b053202e418381df01a2146404488f305c50ba632b8389074e2ab205eca6707d610742d7862506963d5436384c3117a231c3f3886f0606106438f82e9017a293a174cac505d229421a5ca6707d610742d786250bc2130c45e88c70fce225c4378303083239a41a58b0f017a29221a5c40b2346294451d82d70696290220cca670a120fae57d86570ba216221c4c42510a639cc45d88650cae17ac30391d50ad22e6a1aec6291e5a14b469541f186023dda0e6c1cd15b1001688c800483cf16948dd835d0c45073652890db1615054e2008629097e0b0c322888f000502f62d0838b02a502ce73380e6800b00543478309000a02cc5338341017a1eec36b8ba5128617c205eca670aa217c2059c40d14ce18d41a08fd11eaa17c47968e7310ca02cc3dd8ba505fe0fac4bd838b099e1c9c09987b70a021ec2059c61f14ce47540598e91232902ce0798f2c806327e40c48a6a800b0c243478005083200c41e680b30682061421281f1017a16940e685410c2e04ec0f385710eb60e246348e9305fe2e521c4c0d71e5a46dc4068e730a5a23f443291830ad22e3a0e6c1f12396109431481cd03ca3cb472e8aa50aee219c2d987e7134e000c62f41cda39618a44068e730fce23f443288bb0ad22e9400d8a6908a62e6205ec0bd0a82185c2df81cc83e306fc2ee86070c122a9c544850314d507368e58629078a19147bd80d7117a0bfc530869d172d02f62128629155a1af41e282ff01ae2e52059cff5006310641a080b30a82185c7aa80c90062169405e8f2d154a2e540c4856914521a7443340bd8b4a203473988650ad229a40c4869d13f102ce05980310c7a00440f840b38c0e181463740318c520f1432280d70b1500163478309083200147aa83410b12185c2a080310b7e079c6248c39084a035c79684fd101a1a7437740318a8200c42d28c391e5a2034624869d152900c631a84250c5212fc32282c301ae22ec45e814b142e2a3461d8b7f106a1f9c47e8ed519b20a6c603867b0711001620c834123aa10943148c3901ae3cb425f880d102239cc8ca87e711fa20ec45d83cd1fea2a5483881cd039e3124744845318122e0447e8e8919b21a4c3cc8031084a06fc14d80bd000a1f1437e82e30e9a02ca347c0550d1e1c2e53386df95f61eec58c468f861201543478b128d8f181c3048a508d1f106457d80072372460443688af16320164584404790da22bc0238b088c9f18243028a488bc3181c3028b0e8b671784634454f8e462a9a1c4c317071114262b48ad688eb181c3028c5e8743055c6dc4309809e2eaa158c5b30a66190a0a9c40b08ea113202dc41f07ea18a40df86070f32169c2f58f7b0b560b0c45d88bd0612055c0a988fd0742006c33688550eba0ac4492404f809e3e142a7879d090a01545718bbd0c0e1422001c05b000607322a7ca6717b913761f8864e809f013c5d541418b5e03cc7b640a988da346c3d286de809f01540548a03205e2b8c3148bdd179e181c29880d3009e203473987e71176190c257870b0a9e1a3c597834102820b9a027d02f0c7619f46798bb50c62013a079ceef057102a602a86c701521c7c1a0870b000e387c36885370e96137407180f28d8f299c242cbbd0f762f72054c0a90b4a12bc3858537002a153c1aec61708da150407e848501fe1dcc077835c8153299c363870f1eaa299c32488bd0fce1c4c0548deb1652062452c471396c22efc77f8a6c8e1f299c38786c78e261c643638bdd0e47181c3f747198a622b72387c63b0c921c3c45d8b291ce618a45de841f03ca0c344ac46c7861a1b1a389c531176d1c3e6ef8ddd0a6e1752385c5af14051a3e2d78bd68abf1f9c173ca7321ca2da2030c88f21c9015602a80611f2a2eaa054c9d313e2436c4fe406180aa01845de405580aa414c173405580aa157c02a80610151157e5fc8a7d12862dc228dc4e91e1510c686d8bf885cf01540308bee81533f745f7405580aa10e475b80a884d322f42f540a980c2015446e801504d2))) (q (q (ReplayFast.packedGroup 6 0x443c00a81b900ee3d54064824903ce09ae607825188b630e2124ca4f15f609063f88ad68467403c565416d8c4a05b41194239969239cc432892e82db2d0c312891d083e0b0c073815702d908ce55d8abf156e2ae420d84dc843f14c406984fc837700c41d983a9071606ec0e3c1c70c52191445d8e7303f6082e61c80ad181d07ee3148645118e21bc49741bb80620ea41d9910f1cce06ea0f3c8a9125e3af460e40b5803e2c0a03bc17f00ee169c8e0917f18de317405a853100bd01de31281bb00ee071e8ea891508e901de31281bb0c8a22ec4638e7310de2d246078077083e16ac10541bb9772178432288c710de01dc57d41b990362b0c5a188a916a1049e0939124808f011c222416d87e22c7209bcaa50b1a30e2093d12905ed03e618b919b00f21aaa007c0f90062003c0dd81b9221e1ccc0938437026e1aac0c182a50c6a449417a86d30e4104de038868081f3003c01881bb062e466c3558437054a06e4399823305e901e60e385ee80ef087c222400f8062299c07c81a302da1ccc21b910f00f21ad403b85c704a20d84007909920161bac49f86c8801f003c1774077a21e299c07c8031034605b403c86b5086e1ccc03b8f850b4a18ec2e581370dc6402c49f912482db18d40fd8720826f2ab40a582b5001e191445d8e73026d01de20690a506760f9c13b400f84d6097c03b81830492003c80940798062299c07c81a3086e1694887816d03ce171c128807921323d441fe86ea80f30c5c21b8031079a01e415a8f850296129c54e8645117639cc11c826b04be09bc1208ef50e4231542fa85ed0aea0d1c3568d4284a3158c1a54239957a397459e41e7a21e00c41e682b514ce03e40b68f850346052c39985a50c76172c5568645117639cc09b81e721321b8c18f82339dea3c520f3c031079a09ac12f8cb71dce14dc27141379686397456140f9806206c4099813b155a04dc39984370b4a443c11982390eb60d248de9125054a03341288f8704d603e40f3864884a346f43ad8aad0b4a170c15a864503ce09ac12884d722223cf20f3c8bd11fa079c8f28b24847300c409d863b047209742e542398e6610dc11c82e90dc6449211cc031026604ec55685a5221e10dc2e182b50c8a22f447e81370e6608e489d826b04ee079c59283ff0d0a1e8a11cc733214614dc3a24233806206c409d8733086e443c31d8317079a466c2e586ab054a09dc29b9104843f46641c987231851079e5a98a5721b62c9a0d3c1a71f21065631c872081ff1f9c59280bda1ca295205ac30b061e2e1a02dcb7b21b63072018c23900620c8c8a98020806300c405a805b0b4a00c405e8a671eaa03fc2b08537147209c44ed40ff817a016c2d283230042150407f87330c6a3c643c6879104660f8c38640bd80b60c8c01091c30c1614dc39986351e321e343c880ef1ede1d14372823280b700c402d80b594ce4464054ca1d0f7628e202dc0310646016c2a58a67016a44647aa80a9143a28e448880bd13b504ae39986170c6a3c643c6879101de3dbc119877b08e23b8205ec41f02a502d601880bc80b700c411c832314ce06544f480b5143a28b45198a3900b627da05ac239025602d432289e9117639cc379838914650656191825d004104ae3038605145d02f611c89e880630c8c01080310b5e299c049c25d02fd00c60188a670646008405e812b083e10ec3dd825d217e17e42f88c750bee1e1c0a791e1012623d44068c6f0bb21f9c7aa8db90dae14ac29691a505d63162095c12b1eaa04ac05e803114ce0c8c01081e723aa06520f3cf5d081a02f43148a6704720c8c010863b1cde3d7c379838b04ba17e41d885cf02fa1e1c338814f1b623b6c10f81e7183a082c303814084172df41858b3a83cf053c211913d1bca23da095c0bd0062299c1918021025616240cac25d0be20504620412b8646427c01040bd8062299c11c83230042427c36f4031847206547aa80bd006216bc19180210256470c31e8629083e0fc416a852306d1065605e803123a208e42d78323004204ac3148189083e0b5411f412b83ce2c4a05ec0312232121c88c80310b5e16d42dc8a95187a31046178f3b09623122018c323004200c431480bd0312107c09586070b563b541e28f7d05860e2c1cf80cf029608fc7f990d704163f7c59c8733032904ae01880bd03120c8c01083eb1eaa3fcc0958605068b299c637412b83120fac2068ed5078a033c86b820b0c521914463886f083e0b0c0a5812b062e1f1c1c5834501ce19ac1f88ba487d7299c55a423f950e148c557412b921e2dea05ec0310c5206fc88c8323004202f43cc86071daa191445d8e73113a04ac7aa8c0f0a4630f461c8c41029e33cc28e8426825700c431480bd0c0e191445e87e71daa446419180210c7608fc8e28523152a04ac5c3423f8f3a1c2205ed119017908be3048a94825723f41ff87a30df647943ad87e70cf6143c2e98dde80630c8c01087330c7608e488c8afb07d63fcc0958f551eba10340e080310c0e0b4c56b8b0d1cce191445e88c711fa21bc8f2866d0c9a1d843ae86fd15e2148c7ed85cf054a009c11f8e191b9e196435f822e87d708e41eaca4f15ae0a4e86d8b08806308e40188293163100c611c80311e762c62018c2390c9e299c0188b0b0fce189c7a241e78c4614dc0f343a78bb23c7a1c4cb491429) (ReplayFast.packedGroup 6 0x107c7318127101a39cc3f38865005605fc0978927038d04be45d86450b5a1b6c5c68655153500ae018800f0056006c0dd8107024e39cc432841f124e059a093c031083e0ed4314813b1cba07940a580cf025e06c4048808b0416009a083c1fb020e06ec314801b024e16240dc864483f7003c0dd8629006222ec739821302fe2d240fd8127181d07ee1da81fa842722ec739800f006218a400d85470b7e0ed409d81b51d0e052c0b4809103c2009c067820b854a0552083c1bb0c52006c0e381070c8e191429585a5041605fc2d68ba514d209c45c6420b837600c4007802b02cd041e0078031076a06ec31488bb1ce604ac0bf810703f70c5c2178237063a466c1bf8213004e052c1528d1d03c104ae018801b027604aa0a9c1531851079e3038ba483b708543b9834e83773cec00d41b78b5a2a6a03cc3b5081a0c5c18e807923363d6c013401b80623fd400d4153969204167398865121d039e2a38133081a3d7430f81db018605dc062808b036d024e39986b30f5d006e533801a805710bc073401b803600ac3678092805700ac082858d04ba3b648bf413788363a8a082d10f07a9039e11b850a8037006c76c800e80372ab400d86290c8a231c437820b121e041200dd10f0b2a054c56b400f80363cec018801b05f600c400d840f03f6003a03ec6cf155d011e0ae8b9e801f011c018800f0036103c03e820b021206ec09b404781ce006c207910f00624704327804703f62bea073c03100360bec01880e70766006c2078f5e81cf079c3148031001e006c207807d045e43740848a8714aa2a54211839301cd08be0f3820b94d216345c341e78062003c00d840f00fa443c0f381fb87663d7a0f3c031177246640f381af1bbd079e5dc8dd6820f2d245bd407d862e0ea4083401b80563d5400d4077998e007c378401b805601f400d81e700ee049c0dcc031027616940fd8ce70b1209440dc41fb80621bc46248a950dee1bec01141e78036049c5c341cd94d22e945bd86a91d11071e303860914d5059e064816681f3251c567402b8056049c07c41bb843e436c2118a868307169c367816da1b631720b3cb7b0846087c5ca415d8b4e2e6207cc077155a01f400d826b22fe0f34018407d81f23d5407c801b221e049c03e4153a1ba293a091d10f15ad01f62c4815d0c52048c03e86290c8a22f447e854b064600c40c2895b14be054c74484230eb647141d4840482bb2b2c521859121b903e600d812701f23122093d0a1006103e603b86290c0e191445d8e730062003c07c81270036082a093c133081a0c5c1d4816681f301dc3148aad0c8a22f43f380f90db5048e54b90dd171103e603b8629155a191445d8e730036003c08280f9015a048c86e8aa4824703e401883b3080618a45568645117a048c64a8a6882472ab421184bf019e0d5c21483e720fd03e601883b3080618a45568645117a23f409190dd23ca1d6c54380f90749048e0188b7b062e041e07c8166820b2e1c03ed0dd15290106887804080ef006c88780310083428457d401b803600ae7fa80308037472c00d841f0b1a00ac22188651ce6137c552401b803610ec88780310d8e0104023c43b00ee0922020c5a50062470409d8b19020e293c56b838b0be61d6c8a4401b808210ec8878bb9003605fc018804700ef0f348cc404b8a662c0a00dc6250036010620f858d19fa153c015c30f061a294a00dc43b001e443c5dc86c70c8a22f446388fd10de11141c59199039a19b400d86fb0eb600ac2988b08805700c418b919b00fa04147f280b9019e0b8c3558351008232dc013917302b9003e03b8031001e0ecc1d4802b00960b6c0918c0f08460bec2c08126824700c4015804b05b60bec084803100960bec250807681cf168432280e7118e0fc44378b25097a297203bc0310056012c16d82fb001e0ecc1c5910f0c9e0922025c0311fea012c2d28031001e0ea41d9838b00ee18a4091813b0366052c0b68031027606cc0a58589030606e42118263043e14ac16f8a8d04e230ea0dcca8121b6301a0c1cb7508b62dfa0b6d1cb0bd1048e03b804b0062003c1d483b307162ab4091826a824f087c61c4123955a18a42d291cb224217a4433814b0fce06cc08a8e5f11522a9203bc031001e0ecc1c5910f020d012e018800f07660e2c03b804b1d223d54301812303762d0a091c6290c8a231c43781fb088a0cbc8ee404b805600c400783a9221e048c09d85bf0a8206cc0b484370c6a1ccc390804b0f22049a091c0770c5200c400783a907660e2c5568645118e21bc89081c7168501de0158031001e0ecc8878bb902463fd403b4123806216fc6ef40778062003c1d9910f17720e2c0dc8591008f443c023402b8062003c1d483b30716443c00a8077081e0bec01585a5020e048c09d824b0ef218640d985730ae232dc353854506a6060c1f08b0705f1048e2d386cf22fe141c60f4107949e1824124402b80620bec1d980150c4a0ea41c5816d0056041c8e2842302ae08bc16141078c4a107c2d08a870c4a055c8e885e880571de409d854b0f3a0ecc1d4818506462ee46f38ddf1b22347c1df802b1b4a041c09187c911d6197a0b6c62502da06e40f385810c8a22ec7398b49181d079e312841f04720c3c22285a110da1b3454141b99772193c32288c710de111411940778062003c1d983a90716)) (q (ReplayFast.packedGroup 6 0x2e32089c3ef16e103e6568860501f1017e025801b11762b5c73984df172a012e00783f1009618a4487830d190621944368e73115e137c09d81570226017a0abc4df02ae31a42d28135082a09941f48015169216b460e8bcf189e10cc10681ff203e2aca0abc6490a5614cc358801f18a104ee025890f10ca39cc26f886711fa000c09d813d97f2332462e413b801e012c20f830d1b520862089c533003e313a05ec097058102d62ae85ea8097003c00d8003017a044c586801f0096006c05e813b0036003c05e800307e20c345758113161a007c09a8b191612399c05a80591e4e22f4463841b0b7623f44378af10f4211144e68331002a11e41ad8da08277181c58c41138c0a155445e88fd15d6332458c40bd9b52003a03ec38f066d01d61ec8f82801f003c05e8a95001f003c2c6812f001e006c149400f8276033c00180750c52107c0f28e7310ca47446428443001e219445d82d314fa127403e8113047e11340db8399204a295209dc13b017a2a5209dc13d0b1a04f400d813a82a7000c56490db15cd04f603a8aa501a635ea09dc293025d04e62968c38826f39cc5ee8f2d18d104be00d8ad6824f148c614409382aa0f740494113950e29cc3338ab480eb293c00dc0750036185c21c86390386443c46186010a86328203ac01b0c7210e4093811300ea3f52093d0c5009e458a089cf910006044c20b910f0dba10e40e1816302b6049c7ea412ba2e63baa093c67f064246ba091c6170ae215cc2a284730511044e330801a81b3185c30084f108fd01d606c85bf0a8218dc0b2859b0c2e0d5403a80e108da14dc89140d98b7e150431b81650b3610d479c835500ea036409c8ab28037006c088cf9102b610e431c88dd0386187c02788c30c02152436e405b8a6231a2027c1d5009e056c1be8160809f10d40f581ef024a00cc2fa81128037006c027816d1731013e555801b809e006c02d8c9f017b30e486d8b8680b7006c30283f300b6015463d87e710ce22f42798947179d016e00d804f02ca3f5430280bd18f61f9c45e8947172a31ec3f38867093a18143f8838b0486016a05ec6050006148c5b890db1d46106c5ef40a780062dc200dc04f193e2a5400d80550c0a1b541f788bd118e1f9c43780a68037006c1868a68803718140278fd502ca006c05e844510da22bc36a40bd8716090c03e401b8006296c53c801b061a0fc431389471e4e231c20d886f14ee11141c58242809f000c02780bd0c4a169c2f590dd117a1f9c63d8b70817b00540d4817e809f10e431c804f035207bc0bf814b0bd622ec44e88df0f95013e54a80030876005431285a70bd622f43f3804f18f643745b8404f887600542f588c710de22f43f3804f00aa0fbc053c4f305cd013e21d80150bd6231c43788bd11fa14fc302804f199229a424e87e7087600543128931124e0f3c1e8884109d218e40e18a870db602f40b1831d014e18742414107928e30e2053c3af218101f61c68a86809f000c53e402b88723e4431c81c30c3a443c26c88c30221006e2988a78801f29cc17f8a688007006c053807d0006006c191800f000a189402a804f0d8e00ac58c8a4f07fe010457d841d05fe04160838f2480570c8c015800380fa04140648002820b006c053c0a7006100465d2805d170d000e191800f000a048c03e804f000600441ff862500f20412008cc49002231a2082cc831529000e191800f000a04142d6807d009e1094018801b0276152c3128185024e000a082c0310036029c082412380fa006c1918031198e003c00281230192100c02784250276152c31281850256417c3ad800300f22ad48f2880b1f25000e5d28a690802000c744412b998e0324212812b00f2087c552412b8b5a0734093cb8d0eb6411a091c0310036331c082c07d0192049a03ecf3b00370c8c00780050c4a15e402a804f0246006c8e085e1020a191200dc3230062048c095801b001e001403e812682572a8c556407d8af23fd403e41278646003c8c6804e82470c8c00780550246006c01882fb149d048e00d8323001e013c018804105f6048c302858114c615a44328e731e5a2a7a091c323001e00142bc801b00620bec03e8041009e109431284bf0c8a035c463886f024615a454641238646003c0028579003600c417d807d009e109425f80d714c10416463886f15ae15a457d80419f0a00c200dc323001e0014312857900aa006c8e090dd008101e622b8f9280370c8c007804f000a182400d86090392060c8c64041864600ae007805515ad006e2bc80472319003e0158031221e003c091801b00f2293a00dc105008210ec0958015024606ec015801b221e00c45278af11632106c18688e70a6602d2091c031001e0ed4020802b221e04148b88609026e2bc2083c5a50b5a2c641b58b02808300c40158040820b00ac091400391f6240c739880703c639cc3cc81bf03ca07e400140e79886055c608402b837600c400d813b001e0ed4015807901ce0ec40838127020a181c0a98ba4820b107c31486450b5a04bc09e810503c504f62d2814b1f9a0c62097c01f1719049e083841f005600c400d813b001e10341da8629117639cc0f280cf027a076c0aa41078056039c018801b198e06ec31481fb020e181c624410780ee1912073c01b005600c400783b50b7e039a015c00f037618a400d8031020e) (ReplayFast.packedGroup 6 0x39c08981fd012e1ba48878485181e10842f88f370e4e056410985a50a6e1392109c70309922e1a0fecc0f221e12142f880d506460ee45a18305044e0e3c71f411381ce443c24285f11e6e1c9c36e87870f76044c8b08c2883cb16b43614113860e10741f780d50c4e14c41c68869087e095c432828f174a3b741a0857f0a4d039e36f85f1022610dc2fc873304ba1e1c10a81fd0426039c0e6c07d03c9039e378817f0dbe14c4607842301ce0732109c7330dd214dc3a441fd8dbe17c4089821504ba05fc2fc878701a614c431483230462076c3788213181e07f45c38c490c0e2d0c321808706163caa109c82d042508c636f85f10226085412e817f217e17d42fc878701a614c431483230462181c5a1882d181e07f45c3830b119a081c0b082330c8623043f28101017214dc28642338b4a45fc6df8f711fd108c636f85f10226085462441fd8e6617e421b829f210a07f47608277106e1d0c13e82ca842b09740bf85f90f0e1ccc21b87bb083e137c37c8e731852219403e816d16be079611b83af05ea0c7c152846882db0fbc1cc830f087d044e2f886df0c520c8c24280e31d2e39cc45d8215046608c40ed816d187a07940038b871286044c0b041e583b618a474b88110f9e034c0f2817e84631b7c2f8848501c6085411882338c523a5c40887cf01a614c40c287bb07de0c1c4a48037190e0e346148fd102fe08cc0ed85ad12fa176c0144233849a124c3748ceb070e235c32d8d84842b1b7c31484851d2e39cc43288110f9e038c2f880d3037e0854119817f0462076c0f2c1e50bb625f2119c4850646001c7e88b871636303c1dc83f70536360464e84f6846317c42988537058d08563dd8307042a2d7a073c5d90c0e039c47a422f871e0e8a10ac3ef0732268a109c2130846206c1d0821395761eec562420f818a42b4013420d932a43d2105ca5f18f62e020f9c6090b5e07ca104c5a7121905c62d786c7149e07cc57840d794fa2a1c5528a55149e29cc06b817083f71a640fd84fe83ff00c4506863b0b9e470c0a28a2d0242365a0fdc119023a2a3a0fac52117dd07ce0a8868283df10cc28287b70cf2093c2f687150f4d07ae351851e83cf1894346415982b21b720f2c1db0de20d720f1cbef099647548638c3c83b730bc3dd8c58839b108c1d041bb873610742d541b99a1e06de5278461152906c6191863b0f02470c2e7848b1cad02be04e80ae8043008402a89e083530fe445e90af118d0686211841f181d060e209871d070a01320b8c22706260e3c211817082db181415841678c4e14920b2c41f087d058e21d86ae82c31b5c54a415b8c5e194a0abc7bb0e4504ee38b8208825f31ac8af40f98c162a12053c629046101f633b820e80bf0c245d4402186460082002c3230009006e394848e801f006c314805f01f21824053861700fa000c007846d0b8e04bc45e87e711fa04ac09d8b728257171c23690f505da045405c8157208e1a94095412f8c1204ba007c00f00fa2e32097c647128e14ac1388b968037017c00780f9014e006c03e8ad9159a14dc240400f814e003c663801b00fa04bc02f817f15ae27340b3412f81f223fc45e88fd0fce22ec44e8edd1ce61824053800f198e006c03e800300be2b5c5a4812f0802198c69f87a30f4202e408a86fb0eb602046528b7116f60eb4199412f8b5a18945cb8f9301a611e40f9897d0bf2179424d40f980fa003c0538cc714d101f609780a700fa003c81785c70a6e09c407c41578b8e411c55985430efd04be053807d0a6e04bc1ff85c70c0e0abc48188af100e003c66386e0827707d434e407d827601f486d8c4e80fb01f409d862906bd04ee00780a7198e2a6c097860700fa18a400780a7198e055c1db813b117639cc29983d714e62a9422580ad046e2a1a0abc12f0c0e01f4314800f014e331c09d88c10fca14cc52a80870616040c0698aa4827714cc323412f801e029c663805f156901f6007801b0006215c0d08aeb158618fc03e8ae2820f14ac24040a7814e2e6400780a700be20fc0018b71174a43dc534407787f201da053c00f107e029c0b68aaa814f029c41f800e814f029c0838cc91206201c45790e500b22a92083c05f156a03e686d8c68814f000c2188a7c80ef1814090807680fb0bf413040778c520c0c322405fa05e003a025c8d10d15007e1fb820700f9003e0258b870096003c001805f1b52007c08980f8803f003c6d4805f0096005403b801f1f52029c6154077802a17ac6d491d5128e30ca02fc04b001e006c00188bb117a39cc47e8da900be01dc08381138c6a36a40e085bf22b233d478584731ee213c415441078c523a5c00191d5099630e48f280ad177e148c608407795ca2bf41fb8cc90c0e1e848ad8af480bf005445d8e7300be2d24001804b117a23f40078da9113a3b74083801f00ee2fbc4cb8c49187230bc1fb86070f461e8406984790a5e25f437f86fd0ebe17948ba86bb04e61e22083c04b001e36a400188bd11fa475426591e5189103e68ea8106814f14c44a380590c9247542d6801f1861017e00d8afb0097003c025805f01f218a4089801f1b52029a089c13b117503e6025812e814f2e3429981e70c8d017e001804b00be044c00d80f9014e219409dce7309be2e52053c629014e320c20f8443093a0c3c5cc8b69164a2dec30282b1204a)))) (q (q (q (ReplayFast.packedGroup 6 0x6f4180829b1286439460e87ff1966210a01cc0091ba2007e0148f370dba443c0048fdd0072011c5398bcf16d22ed4304853121ca02fc40288031066211c0268b31017e0c2c1cb82bf003e1e7c502404da28218e42168323193e19c48b18d4d166208742704047807200a479b87270dba1e1c0048fdd009a011c03f89f716f63eac3ff884b045e2c9203fc6091286289c60e839716a1011e30480291e6e1c9c36e87870c72443c0e18009085a327c6508755206e3e447ea8db3003a052c0678046809b29a452a804d150d011e0bf807f172a14c40f385a501b2011a03fc301128602fc0e88c1c807300a488780091fba4584318817f0c4a00e45398bcf017a280a01cc0090c6205fc01491611e6e1c9c7ee803914d2276c5528a55060216bc29880d5010618ac08185db0fc23b740b34039801218c40bf86250052458401c8b9513ee479c34840398c120024318817f0052458479b8727128643945138b510ffe16bc41a8038809b0b94117403982320a6c1fc839d05fa081c3448dc9041900a6004902f001200e41b98028806f42fc2fb85ed0bf21e3c399807d01de1c343a185110d42093a014c009006e00e4829863102fe0c8c02680290152182406b814113ee250c5014029801200dc01c9053009a038c31882b502fe0c8c05480d70a62034c0148b6921ca246c03087ff061616b47398b31178e0784178857f1dce14dc6c640298a62182403f802881af2e5403c8bce8153414c02680e300fa2a945398a690a62034c180820312f602e43938f21035a17b42fb878f01de14446528ae0809b2c245278ae312862b5a01cc037001200e4314804d015217e412e878702fe028c1c5914b183a285454380bd8a6219ba054c009006e013482980390c5206fc07180dd1d2e1094068880d0fce039406b8fab13ed013601c8629006e0024191804d0bf21ccc12e90530f0e19c40bf80a9076e3d7c22583dd044a3d3c41b822301be30745438b7b0a6201842d680bd1829037e189842306d902a605480df0a62034c0738b49105a03fc40640e796f6246c1858b3881bf30744168b5081532a1c4168a54809b00e431481bf006e002421680e3009a0edc837844901ba0f741ef8e97084a03444068e730fce22ec054853101ae173403f894302fe1c34853863504aa1c9c09d815b0a3607da03fc6090c523a5c40687e7064601e403f40d7950e29a41898301193a3dd2054c34d172901360048039006e0134054817f214e18d426880d701bb2ed45e780dd0159035e39386291d2e1094068880d102239cc3f3883b117607c45ca81c70a620ae40ad84e914d20fe40e780b90276322478581f681530c8c06b80a9176a2d2406ec55f101902a6304862906463a5c03c880d1ce62e543f388bb057201fe0ae85ad02562e32026d053001100e601b80091612293c01c89e920a605c456b817f1286097457140398012028c0048323076e2b0c01c87331fde0d8c1568ad680732b0c5788b09085a038c8c58ae301aa359201bc83f0013002401b8039002a3cdc36e86cb0f1a05240e980a8807319842bc802a806f00e47e88037001202748bf82b500fa0c8c03f8733030601340f784150a56160432188bd0fce082c8728a9480ff00e47e88037001202748bf82b500fe160457d8bbd1d2e00a440685310fce17f45bf90e5151901fe6d48008807300e401b800900fe00541a0825d16c22b6c5d68bb7015a20343f390e51b5229b203fc037007200242bc8bbd0bf219c438d84d90e9e1e5c362819280730b4c01b82a30b22002401c8015068236a4228871b07b2042c06e8afb0e4e3a5c212880d10221f9c41d81f1041500e616980370546038c00485050f3a18ec2bc8c390a621c6c26c8d73058e14dc3788d710b96158c2b3854b0a3e35ac6ae872f00720b646ba4037806e002403f809d1fa200aa03fc009006e074c03f80151e6e1b74365878d029202a67ea8341221e2f147b985050872136404f88c31d9901fe01b8f370dba1b2c00485790f2e1d3c26c403780fe00541a0825d1fa216ec01b8bb516d22b8c6108bce806f01fc00a825d006d01fe73380090a0a0c8c03f809d0152037c3328ae30b762f4c82486050b4e03ca06fc09d00fa2f3c62e8733030601342d381ef172a10542958061154901fe00483230152037c298807f15e22ed4069818316f60c3448d8da9150d01fe29880091b5217f403f85f90f0e1be456b8a4f01260c34304917880ff2b8c03f8b6881bf2c2460e8bcf048e1be2054c2d3006f0c1c237915c80130c8c07380a90012443c36e8f37090a17c436587270a62035401b82130f32181c1fd815101be0d047e88b87181e0a6c18083130842044a0a8c0d50a621e1c2bc85af03ce07f415c8151117622f46078edd112e1e3c0b381e301de085627480528427039c0548009221e12142f88f370e4e312401bc0d50a621eec1cd841d060e095c33a8ba5051e16bc1a0400981ce02a436f86290426121474b880d0fce3eac0b08e69006e2e1c18086df0c52121474b88110fca03442f880e30a6200246b7853703b500de1f78036842717e412e85f10f0e05fc0a080d30b5e0e9a0acc0d505360c04089c4590bc500de1cd803681cf039c88786dd1e6e12142f887870e4e035408988dd03fa45840ac41fd82fe076c37884790a5e22343e787cd118245d42ec82b882b3) (ReplayFast.packedGroup 6 0x8c019800100260fec3038323000a001c1a08625016a28b401c86391932004450e8359025a010450181950aae043c1444041800a107418386d91e4900e60088a1d0c0e00144f488a9144d00ce000801300460aac0088005000e0d044ed8a1d03fe011c5018089117a231c0d48cef10de106c4978a1509aa27ba000c0230066197400080050026181c01c8aa500b222a44638a4f10de12748b08a86807300040198005002600440118007002a02d401c8c5d00b222f446381a919de21bc20d892f183e13545aa4039804600cc14f8013000a0044003801507f6181c01c8041117a1f9c47e90f5039e1e8c3d0811501721bec3ad8081166e11cc1ed81290e660cf2020c6250c0e001402c8fa90c8e041c6274039800a16345848059117a231c0d48cef10de106c4978af109aa2b0a000c005002600440118007002a02d41fd8607064630f44cb8a95187214c402c88bd11821f9c47e888521ea073c09587a30f42045408f80b9017630bc37886fb0eb611e40408465097212dc08b80e90002021c0f282cf009500ce0118323008218e421c80330072004c0088023000e0054155804714e62f3c00280b517a60fec30383230a62016445e88c1118e1f9c47e8cef110a21bc87a81cf02561e8c3d08445022a02e407a8bc70df61d6c2d685fa808f18941fd86070f32001420e9029060e2194433886d1d863a4c4738f250fce1d8c3af8531154a06f44a881cf03f2047c08b832b017603dc07687c5053a1c1446d84ed038a0b3c42e847b045a15ec03340418072001400980110046001c00a80b500823bc45e9805d1619010601c80130022008c00380150b76001405a83fb008e01740208b0c808f0014571858d14e501063128607000a01741838105149d00e600280130022008c0038015016a30f45de80391de22a5201cc0110026008c0038c390022001400a80b5187a1894303803915f60c8c02c88bb117a3b7444e87e7025630bc37880308073181c002918d07ae169418a86f08027008c51c80050022001c00a8323006e00e40208bdd0026065463480c9156a1e1c4a388bb117a3b7444e87e718f631bc0958fd518b2033c2d686e680830fbc00284f310da22bc2f58fa918de3164778800507de13cc43387e7064603240958ab480673a1401986dc807300dc0028b190b1a2ad401c86051de231ba01cc0050a5100de0088c4880630354058402da3aa3bc42c4402380460014007802d13ee00c48878a02806300140088a1d0ad221b445782ba805b008c1fd8607000a003c008802d143a27a420f830d07da18a479381571d2614ac29985a509160abc510402d800a003c4fb402981aa291a011c005001e28e2008c83f008240bc0088023221e015479b8727005200b40bf83411fa229a45528ab514e62a1c1fb8531007100b6011910f00aa3cdc393800513b600b438f80c9154a2ad453984c301aa02d445d81e515563b7454d821502cd00b688780550046276c2d780051e6e1c9c36e80c914d22a9455a8a73060214c406a849f016a43540268a87155602e454d8537095100a688780551e6e1c9c0028609005a05fc1a080291f561f9c40488bd120a077c4a38c4f18d212c409e40298052280a016c609000a18ec2bc8d0f140628e451381b1128e03540f288bd144214dc0c0402993ee250c5134023800a42240074011801200143999053001e09742168fad06e6028c6f586d11c5a0f7403a83bd09260bd46ab86e904f2389466f8dc68013001407184771af500160088a670012001405e8aea802302f400280370dbd001600285fd000a299c06b80370022097400a8733000a00246d4802921ca1ffc7398b49004614ac29881ef17bd008e0028da90052035c01b801104ba0054314800900460b840304029801229f2011c0110bf2001438d87330a0a07aa008c00514ce00241848253101a1f9c00280d721ca36a453e400583ba00dc00481f5000a102c008873307ca00b2008c005006e00241848011006e094c31480231cd20582011ce7311760d04004803703ea00c430485cd008e169c0ed8007006e1c7c01183450f7645fa002c009006e07d40188005217e09742f685f10a62034c03c8e91006e005400481f5006218a40b0802912360184185830d0de22d0c7318c3c80f32e1c3dd8ba4800b00dc00280118a6217c2002c03700120c240fa8031000a0584099840d210600dc1018949170d001601b8009061207d40028079002103660698bf8806f20fc817803720a600c406b8037017a00c40048a0d14fa2bac30490e50ffe39cc129867d061209741b9817f0282307201bcf85001229f401b905301af00245b84037801202f457590e50ffe39cc129830904ba05fc5a48be30e6602f415983dd00ea00da05ec0090153443c02a407f8b5e0f4c02340298c4a00a2026c0850b7218aa023c6250a6616b43214033838610446d981310066124201cc799062610840ac40298b4e018200fc06b02f50026004902f001200a48448029221e00247ee801f10ae00e40238a73179e2da45da85310c4e43940308803095e211c50181f30a9a0ce416e817e808f00e40148f370e4e00247ee804714d22a9454383f706020a6c298862701aa0c4c21087c10bce044a023c039001200a400f88571e6e1cac0238b9513ee2dec298862703e6154c0bf85b904aa04ec5c6404787f2)) (q (ReplayFast.packedGroup 6 0x431408840298ea20522004cf911faa183402881a30156220a003d09700022c5400080070012450c21d83fb0f3a1e6419181bf005a04d40718bd909820c1c0148f9307160e0440684331de22e8414d8f7504560ca419283270f1e357c8aa8d60805b00043ce832304b61e040008bd901a20c1c8394009907e2bec01680090b8a1832004c031177a13d45de8009000d00c60038ef106461e743c084cb177a034412c400981a20c8c004402d907e003a011c00101a603445e6401b80022f62004c79d0011001e0038bdd003600045ec800780462c64010800680530c1c20e90bd1f25008e011801b8646006a011c0011b5231da010c0d122ed00460008c6c801f00046224007907e001c624400989961e048394007800212cc6224005800230da001cc7700030004002800f0006102c003800906ee0152004c005001e000c8a98008801f0004054800115d600a40118021001e000400880050c52107c01680150682148c5b6826701b2463a016c41f000200142c6802d0062181c4548f7d141100c620f8b73141e1ae4493402d883e0004002802d0c0e3df4506402d8002197453f402380420044007800504ba02bc2ad4021800200440028309005a008c0108b6d09e621944368e73115e094c576805915cd00860118001061200b420e800f000a0d0431283071cd200d41a180330c2a1174010402380020c2400285fd1b52038c6bd80d102a6008a016c00f000200440028ae5140e00dc3148e731176113c0ef8be917ca14dc3588bf100b22f9a007c0010052003c0188aea801f00b4002865d001d00b60008309000a003c2fe802d00722bac019c05d006500e60028e69001d00b6002800f000200440168ae5084a087c5f34037800200441298ae4806b00145078aed031229fa019c0050b1a29fa018c0050b1a29f2014c01100022fba011c0291479004e1ee80b68003000401186610002004c0198023002200c400a871b021500c600281b88047004c0c28033064600140a2810900460e6c01b8039023a367a011c3230066004c0c281450022001454a81fb1b3d004e00080130cc2004c1918011000a008c0848031006e003c4fb89db0fe23e4401a817504cd00de2fe8000806b07fc4ed4031800a287454a8c3d001e31ec1a087e704d1008e0118013800a004c0198031006e15ac00040318002004c30c8011000a00d450e40138022001401980130062001c01bc00f13d216344ed4031802200cc00980010c3a001400a803113b600d64dd800e806300140ff800f1d5a1d6c104858d1619004e0028a1d002600c2019cda9000100c60028a9515f630f48bf80768047074c0004013800e003a000c3230002004c01b83fb000a051c0208031006a181c0038047032a148c0118b99183e3174186806280470014023832307f6051c01a839b0c72181c0e081850c76150478584f1004616942de828d0a26036c019875b0f4209b448186f51839011e19183fb000a051c01a81c100ae2f4c814886d115e016462e40358c72181c002861f038206140088c3d0a820e0c7858c3904ce13c402c8035117a22fc47e87fb0f421d6c07e8ee10ada30bc08a85a5033900c60208639000a000401b814707f6181c0098323002218ec00a86250b5e130c45d88bd117e231c76e889d11fa1fec43787a30f421bec3ad8031073606ec2228047032a1e1c025830d0cba2e62025c61f0382061410b83650c0214f42a2858702960a2409180c7099a174a023cbd3061a2da40658359178e04540ce40318022061400a85af0c7230f401881950f0e30e40238217025a04fc1338201078d011e00880150c4a187c0e0863b06ca180429e80530b0611e4617403180222ef400a85af0c4a10e431c8c3900620f0c6174041800200dc1fd8005028e0104023839b0c0e001c02585231cce01345848ad715e214c4309404d800a063c4548c1c8097181c00285bb0882219c47e87a10eb602cc0c285b9009603f45e9805d2375012e5e3805d1605011e303800500222bec61c821f034210942918bbc8083000401b860700260044020839b000a005423084c31cd2231c56b886f0b6d0106303801118822bec0a08c38806f004c0028001002231241f7839b006e2c64020804717ba06542918787185231a4003841b093a189c2988ba510ca21b41868edd115e08644348f270c92052c2ed85a50219011e0088c4907de00041cd8005083a110443688af002600dc58c8041000e2e941838c690432251c1c185dd0bbe1a5c6144041802231240028c7500822f7432e8c69174a14c418691db0fd901060088c4918ea0014279886d115e016c3f6403780020044624839b07de00143148461031e321463a8c2910ca148c09b40338a8200d41424023838618d4785803523e201047754013806618d4000801300460e6c00281470c0e001c01b81c308723e4401c86170a823c2c27888c3006a06542c7856f23de010608a875b079500e65cc87f1155500de01980070002004c011839b0c0e00dc5348a4f06f62a9201bc00503120902019c0010026008c1cd8607000a004400a86250b5e343c16b81b7098606ec5438f91117e29cc0a587fb032a01fc0cd878f0f2603bc54d8a550a6e3efa011c005028e004454a8c3d1a1e31042588c2f0b7204e432040138002001401b80c9156a343c4aa8c75083a106c0938bdc8003) (ReplayFast.packedGroup 6 0x2ac82b8633221e014436e80390872287c3db86710e5e1bac12f807a815717047644051a21e025c82b863300a210e47ea91410f6e02ac8138294812f443c08d9053012d046e887805e80830104187830b01ca003a083c0ab1eca05bc07040b39a4237cc0c68da6810f021c04280b2816302c43438090809b01347068e17020e380a089c0db035e242a026c113023601346fe41139c16044c70040db81b60ea41d681a50082003c0168f910042107c0b688651ce6137c02d40db828e010482980db0766414c7fc8041026236d20a3c03107710136255804c810f021c02641418b620132092c5a900990486252804c8237128c026411389320132083c497009903f625a804c81d33c0407440658d820192004c2d3001103e6210818a81bf0fbc18d406580ca117c11a408181be035c00280f301ba020431785988193046c0644085810a0132077c52f009903a67738fbb05e5036e185803681b303e42ea8781028a04440008da2819303241c680da818f044c061407f894e013684b804c8003000406380db024203ba000c00101b201fa073c7331d8103968298036816f013c069807500ba081c05b40b58a720dba038c3f507fe02d2015cf9100e23f5200bc0170056030a049c09301ae0fcc03f409387de0fe4040402b8006024c22883d921c219840154093800640bc01880270e360394049883709b217f47b990b70e4a00da072c003205e038c0318d67012f00bc007406781c6359c031c0230041017e00d8301006d00be183801a803314dc04b8ee4802f050400b8019001d00968878106803300c401680310736061475340178006050400b8147029200bc18380250032039c88780fc804b00c4072910f00bd006620d871d08260064102812501d2443c03340198626106c38e841300320b240128066805f1c74209803101e6037c04080d7062600bc0318421024a0814164802585321f7c0128338824b0c4c1c883f9066a0b34092414980a6015488780de828f09ec02b4017802e05068178002827f0534023413d8c5e091200bc017008d042e0c281c9023207b200bc14d030a04f408581dd006219a41dd8017004635a209ec18503ba09740be80310cd104e6406880f109e0d9c3fc87c4825f347c0978d90826f046405f8d911c96352209ac28105e9046e1ca839b01e9017e02f830701ad036608d80d8825b0c0409641338332175c1684131806e081c016412582323cfc092412f8fc62e2a096c305015104ae09780c28253173c097812782220dc2092c3130232442a08bc07700c20e4402e41018246030a06ac123018600c4092800f022e004c01a802900360fcc06a84f3024e219206ac05b024e04947e8801500fa003c0098029022e00d400d830707e6035408080370992013424484790a69040641787ff0fc202fc14d8eff12be0af40e58101065a14ac06c86b10195049e0928fd1002a003c08b8035003639cc7c9916100410496018810c8247003c1cd8032823f018c00287111a7d00060008aa8822f00042cb4113800218b2088c00104b5043e0008a30821b00041c0410b80023b1a084c00111c9041e0009106820b00044fa410380022d9a07fc00117b503f60008bb281eb00045f040f380023032077c001145503b60008c7281d3000452640e780022bba072c00115d1037e0008af881bb000450d40db8002282a06cc00117f5035e0008bec8197000460140c98002284a063c00113b103160008a368187000451a40bd80022de205dc001174502de0008b92816b00045c240b3800227b2058c00116ad02be0008b3281530004591409180022b02045c001168102260008b5c81030004549407f800229ea03cc00118cd01de0008c1a80eb00045a74067800229c2031c001177501860008a2480bb00045fb405b80023192025c001162d01268878bc48053000455840278092004e0008013004e00a4734800707623f4412e838100b6014c02e804a80b70a2c1dc404b84b61e047264013800e0ec4014805b004e06940d781ab002645640eb90c519ea0f6c7b890ab067e167a009c05b004e06bc0d28013005239a400383b100960ee4048808b04fe01640298733086e0bd41f382a5041d01660008454809708443ca872f00b1009e00383b1009604d42df802680970004014825b0f0239a400383b10c6a42fc030402783aa06cc75a80c30189004e02d80070762018c00383b10b86012c46e8635217e038c0ea853708ce187c0bb802700260762031c5c3034a06ac04b83b90a461e540b584c50d6e111a030c0531bcd016e00383b100b6017609a90c50b7e12540da816902ed016e000802904b61e0400383b11fa20e046fb40299d8a001c1d8863509ce00a202cc48d0b3d015e000870680ab000488a405380022802027c0010b4501360008c56809704940af81b28093001c1d885c10c19011e0008c24800f3fd400340398b9214ea003c0390efa001a01cc001180220fc01c404180022d6a01cc00f000e00e4000910f0bf230942568b14807300040078007009e197401a8b15174231940b18228806f00045d040358e6610dc0e640298c420704654909121ce13ec014402180022c52003c007006a42e45d58009907e00d40048035000e00dc01a90b9000e00845754037a1722fba01ac007006700b4018c001009100b60008c00800f001c31c843922c6))) (q (q (ReplayFast.packedGroup 6 0x82004c0070006035400780c30002186c0088031078201ec01087e30026002400a40138af215042de8043013246cc036806f00d635a46e58def1b4e0344069814d00c9004600780070062030c06a800300220f0403d8d210a6e020c6f88041015e022c04880f107de107c0b280b110ca16f47398f410165004600780c30026021400840138026003c01885370dd2441400b82c50e8a001c0284017852e0a441dd8237047a3daa009c011001e030c04285370ed1004668f80571cd200060078001006200d41dd4001801e030c03e80d51b260004022803f1a96348404280f7233d000606a8007001e00c4061807d1b26050c00e8001002e00446b48013019a352c04080eb021200b2009c00701aa35a40c8806280233d34003c00f0062030c06a8047077600447c88d17000e00a40858032800f001c023800f00223e448548fd5001e00c402383bb0026006488780e080331ba40394011800e003c01880470776030c06a80031faa3e4400880290066012408540118c6e15046828172800f003c0618085008e00c41dd80d5000634840158006801f00c4007812d004e00a401b8047002e0354049802510ce1f9c00c8010804b011c012843e803304b401780370c7210e406a8dd71072347c5808ddf008e005c01380290006198c05c80190e3e0b2c25d80fd02420a1c7064037805e009c0498029025a035401a8017021210fc43387e70022198c05c85ff0e3e375c165827901ce019a017c027025a035401d8dd680233bfc01b4009803e053c6d340079f4e09d46c98fa500f90016004877d086e14ac0038005005e3b8c818905300520f74008402f801200bc3be800e805f00243be80050072001c00b841f07ea00c402d810d22d50016004877d018600243be8007002e0774011802f0cba01c401880c90f321ccc21b804b009a035c002831301590136004877d005e19740ee8007004600c406480551d4d012e05e807701560dec079402f80121df40ee8007004600c406480170a6e00a40618033010a04fc0cb40238efa005c3ce87330a6e15f412e81ad0146030c014810f02fe1e1c1c58033028204ca008c77d0072005c0aa80cf1d4200da003c0090a6e1df42918373006a39a4026800700ae031c6ef40098a72008c0048011003739a402940118012008c01c81dd0a5636a40088017018a03fc188804a802300bc38f80230012101c2248359050640cc3a18727022a0e2c6d48537002214ac00d861b038200e4018842500ba13a4325817f018605048b6402f801201fc0114009804600e40179053001100be0148039005e00d400b4023804607748ae402f805e047c03e80dc80bb0c140ad807500c20c4402e407f907e014a004c0090a6e14ac014805f00463a840818efd00fe0412004c0230a6e00442958017013a3f4405d80ff01da029c180842500fe03140048089005101fe0428c86808f0dd402380350006004c39990cb07920f740f440479faa003c0678003006a3d540e9801b01aa458406183830762004c20e83070196219441a8edd00b63cdc39381f101de132401b402d8052131c019400380061e74016807f0256173c023407f80061e7401c803100b1004601685cb0022000c3ce80478062049a008c0030f3a00b40bf8125002100ee01a83b88007005c001902f1b5200d2016c02d1fa2005a016c0310f3a00b431a90bf1e4213443c0811100fe04ec41f80d901c600e40318d88805b1e743c0811100fe021c01680350a46009c01d8258805b021c0618027005200b400780110ab2011a043c07f0f3a04443c08123030a37dc1dd852300c6096203fc08d21d202340188087006a074c03f812901850236018807f0186023400b879d02220044016811d221e006c02382b7060e0c4c06f407f8062021c0138087006a005c3ce803100fd02360078087887240bc75f8fdd00ff04443c080bf0072379a009c0b50062004a03dc0a1010e3482009cfdd016a01ec00980d5030d004e7ee801280fb0394014404d800e174a01ac03500024584000812d00cd00d6000812d01aa00c400784330052148c399910f006a0134046829f210a1c7c7608dd704ee03a441b82cb04fa044c49b8ce900fd01363998523013a0a9c0f784d900fa42fc2fc819f0a6e164c34f809f0b960132046c3f30006008420f8037226a10fa000c00100523f448878015001e17e43c78fd10202030c01981190042398404680c68003040401880f501f2000c04e8001028a1b747c883791b2503e60198029006203d40618119000602740a280631cd903d606180290c1e00cc007801b083a0c1c23e40e5823200ca064c0c901ca037205fc781000205140888d9a811302fc339407987b23e8a025c079009604f404440cb8cea10fc1fa80ca81cb0324079839101ad02b60df814d015a108c09c405d8f3201dc02e811706260fec07c40ab806203d2020cdf101f6348201cc041025a414c01b812d01ca006c21483b7208200a407280ab002e1e7400d80391dfe1ffc739825d02fe2d2402340ab81ca02ac00d403980720082072c30101ca04b6007802f006200e4055825d002a003c2fc802d004212b402340ab806a010204bc12d0035001e00383b080a31ccc07140398072069c028407ba21e10248878bbd060a443c03d403980a200e404b863308722c02028c0970c66194201cc0970146) (ReplayFast.packedGroup 3 0x146b3823b2209001e41f8001801e00c400380110012004c1dd827f000210bc3998e768003004400580690002001c031801b1acd002e0048011002609fc0078031077600040038003001603047b2800d00c6014c6b3400d8c3601e427580a5088d002e00780110006001c000800b013614dc004801304fe186c0ec8f3d07b20f7481d80e280170034005803d09b5004e00980090022005c04780950a6e035400a8d69020e363a00ac0d5002e14dc2698df08027004400980030002003c00380c301aa00540a78da7003e3da41ee81791ad20554031401781aa005c6f88011001e001c06a869b09f1005e0028013800e)) (q (ReplayFast.packedGroup 2 0x70c01880590c2e443c31c8f91118640dc42b864b2151000e00090530006001c00480e300c6017c6b3400981460eac7d683dd085a1ccc0118134800f00047d680a3000a025c1b983bc800b001c061807d006200cc0148137025e020c05440038002028c0039053000600c401c83b701b6086c6da804f016e) (ReplayFast.packedGroup 1 0x425c00090530006046c000800308563b7c02381c30062001c0028c9f00b2443c31c82a10c2e230c79087b50e1a1cbc11040078002000c2158edf008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26807 : (runProg 6 (evenMask 217) (s26807,get4 s26807 0) p26807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h80 h88 h102 h103 h120 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s26807 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4974,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7446 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u8 Z148 8),Z3649,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1024,Z5127,Z1024,Z1024⟩,⟨Z1789,Z5998,Z1789,Z1789⟩,(R u113 Z2516 113)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3876,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u8 Z1204 8),Z5272,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u102 Z1966 102),(R Z6567 u128 128),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R (R Z2755 u38 38) u56 56)⟩,⟨⟨Z563,Z4463,Z563,Z563⟩,⟨Z1408,Z5457,Z1408,Z1408⟩,⟨Z2199,(R Z7107 u88 88),Z2199,Z2199⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z933,(R (R Z5018 u60 60) u124 124),Z933,Z933⟩,⟨(R u29 Z1564 29),Z5693,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2365 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3719,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u93 Z1076 93),(R Z5166 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z6138,Z1825,Z1825⟩,(R u113 Z2551 113)⟩,⟨⟨Z478,(R (R Z4178 u60 60) u124 124),Z478,Z478⟩,⟨Z1304,Z5321,Z1304,Z1304⟩,⟨Z1998,(R (R Z6782 u16 16) u80 80),Z1998,Z1998⟩,(R u102 Z2777 102)⟩,⟨⟨Z594,(R (R Z4579 u60 60) u124 124),Z594,Z594⟩,⟨(R Z1437 u60 60),(R (R Z5500 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2240,(R Z7229 u88 88),Z2240,Z2240⟩,Z3181⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3555,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,Z5061,Z980,Z980⟩,⟨(R Z1629 u16 16),(R (R Z5740 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2456,(R Z7571 u88 88),Z2456,Z2456⟩⟩,⟨⟨Z281,Z3761,Z281,Z281⟩,⟨Z1119,Z5203,Z1119,Z1119⟩,⟨Z1848,(R (R Z6318 u16 16) u80 80),Z1848,Z1848⟩,(R u49 Z2591 49)⟩,⟨⟨Z504,Z4247,Z504,Z504⟩,⟨Z1347,Z5368,Z1347,Z1347⟩,⟨(R u109 Z2110 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4684 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1465 u124 124),(R Z5543 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2275,(R (R Z7406 u16 16) u80 80),Z2275,Z2275⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3595,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z999,(R Z5094 u103 103),Z999,Z999⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5823 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2493 49)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3816,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1167,Z5230,Z1167,Z1167⟩,⟨Z1866,Z6414,Z1866,Z1866⟩,(R (R Z2654 u56 56) u60 60)⟩,⟨⟨Z543,Z4343,Z543,Z543⟩,⟨Z1374,Z5420,Z1374,Z1374⟩,⟨Z2174,Z7050,Z2174,Z2174⟩,Z2963⟩,⟨⟨(R Z746 u16 16),Z4924,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1489 93),Z5593,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z905,(R Z4983 u103 103),Z905,Z905⟩,⟨(R u93 Z1530 93),Z5656,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z165,Z3680,Z165,Z165⟩,⟨Z1031,Z5136,Z1031,Z1031⟩,⟨(R Z1812 u103 103),(R (R Z6042 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2521 113)⟩,⟨⟨(R u1 Z414 1),Z4055,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1212,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1212,Z1212⟩,⟨(R u102 Z1971 102),Z6614,(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R (R Z2760 u38 38) u56 56)⟩,⟨⟨Z568,Z4515,Z568,Z568⟩,⟨Z1412,Z5462,Z1412,Z1412⟩,⟨Z2215,(R Z7115 u88 88),Z2215,Z2215⟩,(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z953,(R Z5034 u103 103),Z953,Z953⟩,⟨(R u93 Z1581 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z218,Z3726,Z218,Z218⟩,⟨Z1091,Z5173,Z1091,Z1091⟩,⟨Z1830,Z6154,Z1830,Z1830⟩,(R u113 Z2555 113)⟩,⟨⟨Z489,Z4194,Z489,Z489⟩,⟨Z1311,Z5329,Z1311,Z1311⟩,⟨Z2003,(R (R Z6786 u16 16) u80 80),Z2003,Z2003⟩,(R Z2810 u56 56)⟩,⟨⟨Z601,(R Z4623 u103 103),Z601,Z601⟩,⟨Z1442,Z5516,Z1442,Z1442⟩,⟨Z2244,(R (R Z7297 u16 16) u80 80),Z2244,Z2244⟩,(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,Z5066,Z986,Z986⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5750 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2460 u16 16),(R Z7638 u88 88),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u102 Z292 102),Z3765,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1143 u88 88),Z5209,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1853,(R (R Z6330 u16 16) u80 80),Z1853,Z1853⟩,(R u113 Z2605 113)⟩,⟨⟨Z511,Z4262,Z511,Z511⟩,⟨Z1353,Z5377,Z1353,Z1353⟩,⟨Z2133,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2133,Z2133⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,⟨⟨Z671,(R (R Z4700 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1472 29),(R Z5559 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2286,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2286,Z2286⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1003,(R (R Z5099 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1736,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1736,Z1736⟩,(R u49 Z2502 49)⟩,⟨⟨(R u8 Z354 8),Z3843,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1172,Z5242,Z1172,Z1172⟩,⟨Z1871,(R Z6449 u88 88),Z1871,Z1871⟩,(R u120 Z2673 120)⟩,⟨⟨Z547,(R Z4392 u103 103),Z547,Z547⟩,⟨Z1382,(R (R Z5428 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2179,(R (R Z7071 u16 16) u80 80),Z2179,Z2179⟩,(R Z2969 u60 60)⟩,⟨⟨Z768,(R (R Z4934 u60 60) u124 124),Z768,Z768⟩,⟨(R u93 Z1496 93),Z5601,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2310 45),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z4995,Z922,Z922⟩,⟨(R u93 Z1534 93),Z5661,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z181,Z3686,Z181,Z181⟩,⟨(R Z1038 u88 88),Z5142,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1817 u103 103),Z6082,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2526 49)⟩,⟨⟨(R u65 Z447 65),(R (R Z4109 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,Z5298,Z1254,Z1254⟩,⟨(R u102 Z1975 102),(R (R Z6733 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u102 Z2768 102)⟩,⟨⟨Z579,Z4534,Z579,Z579⟩,⟨Z1416,(R Z5482 u103 103),Z1416,Z1416⟩,⟨Z2230,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2230,Z2230⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z959,Z5042,Z959,Z959⟩,⟨(R u93 Z1591 93),Z5715,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1099,(R (R Z5184 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1835,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1835,Z1835⟩,Z2575⟩,⟨⟨Z496,Z4208,Z496,Z496⟩,⟨Z1323,(R (R Z5337 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u8 Z2039 8),Z6803,(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R u120 Z2820 120)⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1450,Z5526,Z1450,Z1450⟩,⟨Z2251,(R Z7336 u88 88),Z2251,Z2251⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨Z88,Z3577,Z88,Z88⟩,⟨Z991,Z5071,Z991,Z991⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5766 u103 103),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R Z2482 u128 128),(R (R Z7666 u88 88) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u8 Z308 8),Z3793,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1147 u88 88),Z5215,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1858,(R (R Z6343 u16 16) u80 80),Z1858,Z1858⟩,(R u113 Z2615 113)⟩,⟨⟨Z522,Z4314,Z522,Z522⟩,⟨Z1357,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1357,Z1357⟩,⟨Z2152,(R (R Z6941 u16 16) u80 80),Z2152,Z2152⟩,(R u113 Z2927 113)⟩,⟨⟨Z696,(R (R Z4724 u60 60) u124 124),Z696,Z696⟩,⟨(R u29 Z1476 29),(R Z5564 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2292 u124 124),(R (R Z7417 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1007,Z5110,Z1007,Z1007⟩,⟨(R u102 Z1755 102),(R (R Z5854 u60 60) u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u113 Z2508 113)⟩,⟨⟨(R u8 Z360 8),Z3855,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1194,(R (R Z5255 u60 60) u124 124),Z1194,Z1194⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z6462 u88 88),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z555,(R (R Z4412 u60 60) u124 124),Z555,Z555⟩,⟨Z1394,(R (R Z5440 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2185,(R (R Z7075 u16 16) u80 80),Z2185,Z2185⟩,Z2979⟩,⟨⟨(R Z774 u80 80),Z4952,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),Z5606,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,Z5005,Z927,Z927⟩,⟨Z1553,(R Z5681 u103 103),Z1553,Z1553⟩,⟨(R u109 Z2361 109),(R (R Z7470 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3710,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1042,(R Z5149 u103 103),Z1042,Z1042⟩,⟨Z1821,Z6118,Z1821,Z1821⟩,(R u49 Z2531 49)⟩,⟨⟨Z471,Z4126,Z471,Z471⟩,⟨(R u93 Z1286 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1984,Z6751,Z1984,Z1984⟩,(R u120 Z2773 120)⟩,⟨⟨(R Z588 u16 16),(R (R Z4542 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1424,(R (R Z5491 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2236,(R (R Z7197 u16 16) u80 80),Z2236,Z2236⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z968,(R (R Z5054 u60 60) u124 124),Z968,Z968⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7509 u88 88),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z1111,Z5196,Z1111,Z1111⟩,⟨Z1840,(R (R Z6311 u16 16) u80 80),Z1840,Z1840⟩,(R u49 Z2579 49)⟩,⟨⟨Z500,Z4227,Z500,Z500⟩,⟨Z1330,(R (R Z5360 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u120 (R u102 Z2070 102) 120),(R Z6826 u88 88),(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,(R u120 Z2867 120)⟩,⟨⟨(R Z616 u80 80),(R (R Z4663 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1461 u124 124),Z5536,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2260,(R (R Z7401 u16 16) u80 80),Z2260,Z2260⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z995,Z5088,Z995,Z995⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5786 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z340,Z3800,Z340,Z340⟩,⟨Z1154,Z5220,Z1154,Z1154⟩,⟨Z1862,Z6358,Z1862,Z1862⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨Z536,Z4320,Z536,Z536⟩,⟨Z1362,(R (R Z5405 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2159,Z6956,Z2159,Z2159⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z721 u80 80),Z4916,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1017,(R Z5119 u103 103),Z1017,Z1017⟩,⟨Z1770,(R (R Z5970 u16 16) u80 80),Z1770,Z1770⟩,(R u113 Z2512 113)⟩,⟨⟨(R u8 Z369 8),Z3868,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1198 u88 88),Z5263,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u102 Z1957 102),Z6510,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2731 u125 125)⟩,⟨⟨Z559,Z4443,Z559,Z559⟩,⟨Z1402,Z5449,Z1402,Z1402⟩,⟨Z2189,(R (R Z7080 u16 16) u80 80),Z2189,Z2189⟩,Z2991⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4964,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1506 29),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3454,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4976 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),Z5645,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,(R (R Z7447 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u8 Z158 8),Z3651,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1025,Z5131,Z1025,Z1025⟩,⟨Z1791,Z6006,Z1791,Z1791⟩,(R u113 Z2518 113)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3878,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1206,(R (R Z5274 u60 60) u124 124),Z1206,Z1206⟩,⟨(R u102 Z1967 102),Z6571,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R Z2756 u56 56)⟩,⟨⟨Z564,Z4487,Z564,Z564⟩,⟨Z1409,Z5458,Z1409,Z1409⟩,⟨Z2210,(R Z7110 u88 88),Z2210,Z2210⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,(R Z5030 u103 103),Z934,Z934⟩,⟨(R u29 Z1565 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,(R (R Z7477 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R Z193 u72 72),Z3721,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u93 Z1077 93),(R Z5167 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,Z6142,Z1826,Z1826⟩,(R u113 Z2552 113)⟩,⟨⟨Z483,(R (R Z4179 u60 60) u124 124),Z483,Z483⟩,⟨Z1307,Z5322,Z1307,Z1307⟩,⟨Z1999,(R (R Z6783 u16 16) u80 80),Z1999,Z1999⟩,Z2778⟩,⟨⟨Z595,(R (R Z4580 u60 60) u124 124),Z595,Z595⟩,⟨(R Z1439 u60 60),Z5501,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2241,Z7275,Z2241,Z2241⟩,Z3182⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z983,Z5062,Z983,Z983⟩,⟨(R Z1630 u16 16),Z5741,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2457 u16 16),(R Z7575 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u102 Z282 102),Z3762,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1121,(R (R Z5205 u60 60) u124 124),Z1121,Z1121⟩,⟨Z1849,(R (R Z6321 u16 16) u80 80),Z1849,Z1849⟩,(R u113 Z2602 113)⟩,⟨⟨Z506,Z4254,Z506,Z506⟩,⟨Z1348,(R (R Z5370 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u109 Z2115 109),(R Z6889 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4687,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1468 29),Z5545,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2277,(R (R Z7408 u16 16) u80 80),Z2277,Z2277⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1000,Z5095,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2495 49)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3821,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1169,(R (R Z5232 u60 60) u124 124),Z1169,Z1169⟩,⟨Z1867,Z6426,Z1867,Z1867⟩,(R u120 Z2660 120)⟩,⟨⟨Z544,(R (R Z4358 u60 60) u124 124),Z544,Z544⟩,⟨Z1377,(R Z5423 u103 103),Z1377,Z1377⟩,⟨Z2176,(R (R Z7068 u16 16) u80 80),Z2176,Z2176⟩,Z2964⟩,⟨⟨(R Z747 u16 16),(R Z4929 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2305 45),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z906,Z4986,Z906,Z906⟩,⟨(R u93 Z1531 93),Z5657,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),(R (R Z7454 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z175,Z3682,Z175,Z175⟩,⟨Z1035,Z5138,Z1035,Z1035⟩,⟨(R Z1813 u103 103),Z6046,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u1 Z420 1),Z4058,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u8 Z1213 8),(R Z5290 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u102 Z1972 102),(R Z6651 u128 128),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u120 Z2762 120)⟩,⟨⟨Z569,(R Z4523 u103 103),Z569,Z569⟩,⟨Z1413,Z5468,Z1413,Z1413⟩,⟨Z2223,(R (R Z7117 u88 88) u128 128),Z2223,Z2223⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,Z5037,Z954,Z954⟩,⟨(R u93 Z1582 93),(R Z5709 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2393 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3729,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,(R (R Z5175 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1832,(R (R Z6173 u16 16) u80 80),Z1832,Z1832⟩,(R u113 Z2556 113)⟩,⟨⟨Z491,Z4195,Z491,Z491⟩,⟨Z1317,(R Z5332 u103 103),Z1317,Z1317⟩,⟨Z2030,(R (R Z6787 u16 16) u80 80),Z2030,Z2030⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨Z605,(R Z4627 u103 103),Z605,Z605⟩,⟨Z1444,(R (R Z5518 u60 60) u124 124),Z1444,Z1444⟩,⟨Z2246,(R (R Z7298 u16 16) u80 80),Z2246,Z2246⟩,(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z988,Z5067,Z988,Z988⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5761 u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2461 u16 16),(R Z7639 u88 88),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u102 Z293 102),Z3771,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1144 u88 88),Z5211,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1854,(R (R Z6337 u16 16) u80 80),Z1854,Z1854⟩,(R u113 Z2612 113)⟩,⟨⟨Z512,(R Z4284 u103 103),Z512,Z512⟩,⟨Z1354,(R (R Z5379 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2136,(R (R Z6935 u16 16) u80 80),Z2136,Z2136⟩,(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,⟨⟨(R Z692 u16 16),Z4703,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5560 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2289 u124 124),(R (R Z7412 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,Z5100,Z1004,Z1004⟩,⟨(R Z1737 u38 38),(R (R Z5840 u60 60) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u49 Z2505 49)⟩,⟨⟨(R u8 Z356 8),Z3848,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1173,(R (R Z5244 u60 60) u124 124),Z1173,Z1173⟩,⟨(R u45 Z1886 45),(R Z6450 u88 88),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R Z2678 u124 124)⟩,⟨⟨Z548,Z4395,Z548,Z548⟩,⟨Z1383,Z5429,Z1383,Z1383⟩,⟨Z2182,(R (R Z7072 u16 16) u80 80),Z2182,Z2182⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z771 u80 80),Z4946,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5602,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2312 45),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,Z4997,Z923,Z923⟩,⟨(R u93 Z1535 93),Z5667,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z182,Z3688,Z182,Z182⟩,⟨Z1039,Z5143,Z1039,Z1039⟩,⟨Z1818,Z6102,Z1818,Z1818⟩,(R u49 Z2527 49)⟩,⟨⟨Z455,(R (R Z4111 u60 60) u124 124),Z455,Z455⟩,⟨(R u29 Z1255 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z1976 102),(R Z6736 u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u102 Z2770 102)⟩,⟨⟨Z580,Z4535,Z580,Z580⟩,⟨Z1418,(R Z5483 u103 103),Z1418,Z1418⟩,⟨Z2232,(R (R Z7191 u16 16) u80 80),Z2232,Z2232⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,(R (R Z5044 u60 60) u124 124),Z960,Z960⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5725 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2412 109),Z7498,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1106,Z5185,Z1106,Z1106⟩,⟨Z1837,(R (R (R Z6303 u16 16) u80 80) u88 88),Z1837,Z1837⟩,(R u49 Z2576 49)⟩,⟨⟨Z497,Z4211,Z497,Z497⟩,⟨Z1327,Z5347,Z1327,Z1327⟩,⟨(R u8 Z2048 8),(R Z6805 u128 128),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨(R Z613 u80 80),(R Z4643 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1451,Z5527,Z1451,Z1451⟩,⟨Z2253,(R (R Z7398 u16 16) u80 80),Z2253,Z2253⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3581,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,Z5073,Z992,Z992⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5771 u60 60) u124 124),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z7677 u88 88) u128 128),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z309 8),Z3794,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1148,Z5216,Z1148,Z1148⟩,⟨Z1859,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1859,Z1859⟩,(R u113 Z2616 113)⟩,⟨⟨Z525,Z4316,Z525,Z525⟩,⟨Z1358,(R Z5395 u103 103),Z1358,Z1358⟩,⟨Z2156,(R (R Z6943 u16 16) u80 80),Z2156,Z2156⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z718 u80 80),Z4907,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2293 u124 124),(R (R Z7421 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1008,(R (R Z5112 u60 60) u124 124),Z1008,Z1008⟩,⟨(R u102 Z1756 102),Z5855,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2509 113)⟩,⟨⟨(R u8 Z363 8),Z3857,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1195 u88 88),(R Z5260 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z1951 102),(R Z6470 u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u113 Z2714 113)⟩,⟨⟨Z556,Z4415,Z556,Z556⟩,⟨Z1395,Z5441,Z1395,Z1395⟩,⟨Z2186,(R (R Z7077 u16 16) u80 80),Z2186,Z2186⟩,Z2982⟩,⟨⟨Z776,Z4960,Z776,Z776⟩,⟨(R u29 Z1503 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,Z5007,Z930,Z930⟩,⟨(R u29 Z1554 29),(R Z5682 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2362 109),(R (R Z7471 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3715,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u29 Z1044 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,(R Z6122 u88 88),Z1822,Z1822⟩,(R u49 Z2532 49)⟩,⟨⟨Z472,Z4128,Z472,Z472⟩,⟨(R u93 Z1287 93),Z5313,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1989,(R (R Z6779 u16 16) u80 80),Z1989,Z1989⟩,(R u120 (R u102 Z2774 102) 120)⟩,⟨⟨(R Z590 u16 16),(R (R Z4543 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1425,Z5492,Z1425,Z1425⟩,⟨Z2237,(R (R Z7199 u16 16) u80 80),Z2237,Z2237⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z5057,Z969,Z969⟩,⟨Z1606,(R Z5730 u103 103),Z1606,Z1606⟩,⟨Z2435,(R (R Z7511 u88 88) u128 128),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z249 8),Z3758,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1114,Z5197,Z1114,Z1114⟩,⟨Z1845,(R (R Z6313 u16 16) u80 80),Z1845,Z1845⟩,(R u49 Z2586 49)⟩,⟨⟨Z501,Z4231,Z501,Z501⟩,⟨Z1335,Z5361,Z1335,Z1335⟩,⟨(R u120 Z2073 120),(R (R Z6828 u88 88) u128 128),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u120 Z2869 120)⟩,⟨⟨(R Z617 u80 80),(R (R Z4664 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1462 u124 124),Z5537,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2266 u60 60),(R (R Z7403 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z996,Z5089,Z996,Z996⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5817 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2490 49)⟩,⟨⟨Z343,Z3810,Z343,Z343⟩,⟨Z1155,Z5224,Z1155,Z1155⟩,⟨Z1863,Z6378,Z1863,Z1863⟩,(R Z2651 u56 56)⟩,⟨⟨Z539,Z4325,Z539,Z539⟩,⟨Z1363,(R (R Z5409 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2161,(R Z6979 u88 88),Z2161,Z2161⟩,Z2946⟩,⟨⟨Z722,(R (R Z4918 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1485 93),Z5579,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z5122,Z1018,Z1018⟩,⟨Z1785,(R Z5982 u88 88),Z1785,Z1785⟩,(R u113 Z2513 113)⟩,⟨⟨(R u8 Z372 8),Z3873,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1199 u88 88),(R (R Z5265 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u102 Z1960 102),Z6538,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2734⟩,⟨⟨Z560,Z4452,Z560,Z560⟩,⟨Z1404,(R (R Z5451 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2193,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2193,Z2193⟩,Z2992⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4967,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1507 29),Z5633,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3455,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z883,Z4977,Z883,Z883⟩,⟨(R u93 Z1528 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),(R (R Z7450 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3656,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1029,Z5133,Z1029,Z1029⟩,⟨Z1799,Z6010,Z1799,Z1799⟩,(R u113 Z2519 113)⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3879,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u8 Z1207 8),(R Z5286 u103 103),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u102 Z1968 102),Z6582,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R (R Z2757 u38 38) u56 56)⟩,⟨⟨Z565,(R (R Z4503 u60 60) u124 124),Z565,Z565⟩,⟨Z1410,Z5459,Z1410,Z1410⟩,⟨Z2211,(R Z7112 u88 88),Z2211,Z2211⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,(R Z5031 u103 103),Z936,Z936⟩,⟨(R u29 Z1567 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z194,Z3724,Z194,Z194⟩,⟨(R u93 Z1082 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z6146,Z1827,Z1827⟩,(R u113 Z2553 113)⟩,⟨⟨Z486,(R (R Z4180 u60 60) u124 124),Z486,Z486⟩,⟨Z1309,(R (R Z5324 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2001,(R (R Z6784 u16 16) u80 80),Z2001,Z2001⟩,(R u102 Z2780 102)⟩,⟨⟨Z599,Z4583,Z599,Z599⟩,⟨Z1440,(R (R Z5506 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2242,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2242,Z2242⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z984,Z5063,Z984,Z984⟩,⟨(R Z1631 u16 16),(R (R Z5744 u60 60) u124 124),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2458 u16 16),(R (R Z7577 u88 88) u128 128),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z290,Z3763,Z290,Z290⟩,⟨Z1140,Z5206,Z1140,Z1140⟩,⟨Z1850,(R (R Z6323 u16 16) u80 80),Z1850,Z1850⟩,(R u113 Z2603 113)⟩,⟨⟨Z508,Z4256,Z508,Z508⟩,⟨Z1349,(R Z5374 u103 103),Z1349,Z1349⟩,⟨(R u109 Z2116 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4698 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1470 29),Z5546,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2281,(R (R Z7409 u16 16) u80 80),Z2281,Z2281⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1001,Z5096,Z1001,Z1001⟩,⟨Z1712,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1712,Z1712⟩,(R u49 Z2496 49)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3823,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1170,Z5236,Z1170,Z1170⟩,⟨Z1869,Z6430,Z1869,Z1869⟩,(R u120 Z2666 120)⟩,⟨⟨Z545,Z4363,Z545,Z545⟩,⟨Z1380,Z5425,Z1380,Z1380⟩,⟨Z2177,(R (R Z7069 u16 16) u80 80),Z2177,Z2177⟩,Z2965⟩,⟨⟨(R Z748 u16 16),Z4931,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1491 93),Z5598,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,(R (R Z4988 u60 60) u124 124),Z907,Z907⟩,⟨(R u93 Z1532 93),Z5658,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z176,Z3683,Z176,Z176⟩,⟨(R Z1036 u88 88),(R Z5140 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1814 u103 103),Z6050,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z434 65),Z4062,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1215 8),(R (R Z5295 u60 60) u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u102 Z1973 102),Z6654,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u120 (R u102 Z2763 102) 120)⟩,⟨⟨Z574,Z4527,Z574,Z574⟩,⟨Z1414,(R (R Z5470 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2224,Z7137,Z2224,Z2224⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z955,(R (R Z5039 u60 60) u124 124),Z955,Z955⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5712,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2395 45),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1096,Z5176,Z1096,Z1096⟩,⟨Z1833,Z6238,Z1833,Z1833⟩,(R u113 Z2557 113)⟩,⟨⟨Z492,Z4198,Z492,Z492⟩,⟨Z1321,Z5334,Z1321,Z1321⟩,⟨Z2035,(R (R Z6791 u16 16) u80 80),Z2035,Z2035⟩,(R u120 Z2817 120)⟩,⟨⟨Z606,(R Z4631 u103 103),Z606,Z606⟩,⟨Z1445,Z5521,Z1445,Z1445⟩,⟨Z2247,(R (R Z7300 u16 16) u80 80),Z2247,Z2247⟩,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,Z5068,Z989,Z989⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5762 u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2466,(R Z7640 u88 88),Z2466,Z2466⟩⟩,⟨⟨(R Z294 u72 72),Z3773,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1145 u88 88),Z5212,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1855,(R (R Z6341 u16 16) u80 80),Z1855,Z1855⟩,(R u113 Z2613 113)⟩,⟨⟨Z518,(R (R Z4302 u60 60) u124 124),Z518,Z518⟩,⟨Z1355,(R Z5390 u103 103),Z1355,Z1355⟩,⟨Z2150,(R (R Z6938 u16 16) u80 80),Z2150,Z2150⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z694 u16 16),(R (R Z4722 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),(R Z5561 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2290,(R (R Z7413 u16 16) u80 80),Z2290,Z2290⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,Z5104,Z1005,Z1005⟩,⟨(R u102 Z1749 102),(R (R Z5844 u60 60) u124 124),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u113 Z2506 113)⟩,⟨⟨(R u8 Z357 8),Z3852,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1190,Z5245,Z1190,Z1190⟩,⟨(R Z1894 u38 38),(R Z6454 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u49 Z2682 49)⟩,⟨⟨Z550,(R (R Z4410 u60 60) u124 124),Z550,Z550⟩,⟨Z1386,Z5432,Z1386,Z1386⟩,⟨Z2183,(R (R Z7073 u16 16) u80 80),Z2183,Z2183⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z772 u80 80),Z4947,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1500,Z5603,Z1500,Z1500⟩,⟨(R u109 Z2313 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R (R Z4999 u60 60) u124 124),Z924,Z924⟩,⟨(R u93 Z1536 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z183,Z3707,Z183,Z183⟩,⟨(R Z1040 u88 88),(R (R Z5145 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1819,Z6106,Z1819,Z1819⟩,(R u49 Z2528 49)⟩,⟨⟨Z459,(R (R Z4112 u60 60) u124 124),Z459,Z459⟩,⟨Z1278,(R (R Z5304 u60 60) u124 124),Z1278,Z1278⟩,⟨Z1978,(R Z6747 u128 128),Z1978,Z1978⟩,(R u120 Z2771 120)⟩,⟨⟨Z581,Z4536,Z581,Z581⟩,⟨Z1419,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1419,Z1419⟩,⟨Z2233,(R (R Z7192 u16 16) u80 80),Z2233,Z2233⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z962,(R (R Z5048 u60 60) u124 124),Z962,Z962⟩,⟨(R u93 Z1593 93),(R Z5726 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7500 u128 128),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1107,(R (R Z5190 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1838,(R (R Z6309 u16 16) u80 80),Z1838,Z1838⟩,(R u49 Z2577 49)⟩,⟨⟨Z498,(R Z4222 u103 103),Z498,Z498⟩,⟨Z1328,(R (R Z5349 u60 60) u124 124),Z1328,Z1328⟩,⟨(R u102 Z2067 102),Z6815,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u127 Z2828 127)⟩,⟨⟨(R Z614 u80 80),Z4651,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1453,(R (R Z5529 u60 60) u124 124),Z1453,Z1453⟩,⟨Z2255,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2255,Z2255⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3582,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z993,(R (R Z5085 u60 60) u124 124),Z993,Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5776 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7740 u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z310 8),Z3797,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1149,Z5217,Z1149,Z1149⟩,⟨Z1860,(R (R (R Z6347 u16 16) u80 80) u128 128),Z1860,Z1860⟩,(R u113 Z2617 113)⟩,⟨⟨Z528,Z4318,Z528,Z528⟩,⟨Z1359,(R (R Z5400 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2157,(R (R Z6944 u16 16) u80 80),Z2157,Z2157⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z719 u80 80),Z4910,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1479 29),Z5572,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2294 u124 124),(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1009,Z5113,Z1009,Z1009⟩,⟨Z1762,(R (R Z5860 u60 60) u124 124),Z1762,Z1762⟩,(R u113 Z2510 113)⟩,⟨⟨(R u8 Z365 8),Z3861,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1196 u88 88),Z5261,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u102 Z1954 102),(R Z6474 u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u113 Z2719 113)⟩,⟨⟨Z557,Z4427,Z557,Z557⟩,⟨Z1396,Z5443,Z1396,Z1396⟩,⟨Z2187,(R (R Z7078 u16 16) u80 80),Z2187,Z2187⟩,Z2989⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4961,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1504 29),(R Z5626 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z931,(R (R Z5009 u60 60) u124 124),Z931,Z931⟩,⟨(R u29 Z1555 29),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7472 u16 16) u80 80),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3716,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1057 29),Z5155,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1823,(R Z6123 u88 88),Z1823,Z1823⟩,(R u113 Z2549 113)⟩,⟨⟨Z475,Z4130,Z475,Z475⟩,⟨(R u93 Z1292 93),Z5315,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1990,(R (R Z6780 u16 16) u80 80),Z1990,Z1990⟩,(R u120 Z2775 120)⟩,⟨⟨(R Z591 u16 16),(R (R Z4544 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1427,Z5494,Z1427,Z1427⟩,⟨Z2238,(R (R Z7200 u16 16) u80 80),Z2238,Z2238⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,Z5059,Z970,Z970⟩,⟨Z1624,(R (R Z5735 u60 60) u124 124),Z1624,Z1624⟩,⟨Z2441,(R Z7521 u128 128),Z2441,Z2441⟩⟩,⟨⟨Z255,Z3759,Z255,Z255⟩,⟨Z1116,Z5198,Z1116,Z1116⟩,⟨Z1846,(R (R Z6314 u16 16) u80 80),Z1846,Z1846⟩,(R u49 Z2587 49)⟩,⟨⟨Z502,(R (R Z4243 u60 60) u124 124),Z502,Z502⟩,⟨Z1336,Z5363,Z1336,Z1336⟩,⟨Z2083,(R Z6862 u128 128),Z2083,Z2083⟩,(R u120 Z2872 120)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4667,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1463 u124 124),(R (R Z5539 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2270,(R (R Z7404 u16 16) u80 80),Z2270,Z2270⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3593,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z997,Z5090,Z997,Z997⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2491 49)⟩,⟨⟨(R Z347 u72 72),Z3811,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1158,(R Z5227 u103 103),Z1158,Z1158⟩,⟨Z1864,Z6382,Z1864,Z1864⟩,(R Z2652 u60 60)⟩,⟨⟨Z541,Z4331,Z541,Z541⟩,⟨Z1368,Z5410,Z1368,Z1368⟩,⟨Z2165,(R (R Z7038 u16 16) u80 80),Z2165,Z2165⟩,Z2952⟩,⟨⟨Z724,Z4919,Z724,Z724⟩,⟨(R u93 Z1486 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2300 45),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3357⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨Z1019,(R (R Z5124 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1786,Z5986,Z1786,Z1786⟩,(R u113 Z2514 113)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3874,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1202,Z5266,Z1202,Z1202⟩,⟨(R u102 Z1962 102),Z6550,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2743⟩,⟨⟨Z561,(R (R Z4458 u60 60) u124 124),Z561,Z561⟩,⟨Z1406,Z5452,Z1406,Z1406⟩,⟨Z2197,(R Z7083 u88 88),Z2197,Z2197⟩,(R Z2993 u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4971 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3456,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z4980,Z894,Z894⟩,⟨(R u93 Z1529 93),(R Z5655 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2332 45),(R (R Z7451 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u8 Z160 8),Z3661,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1030,(R (R Z5135 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1800,Z6030,Z1800,Z1800⟩,(R u113 Z2520 113)⟩,⟨⟨(R u1 Z408 1),Z3881,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u8 Z1209 8),(R Z5287 u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u102 Z1969 102),(R Z6599 u128 128),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R Z2758 u38 38) u56 56)⟩,⟨⟨Z567,Z4507,Z567,Z567⟩,⟨Z1411,(R (R Z5461 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2212,(R Z7113 u88 88),Z2212,Z2212⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R (R (R Z5033 u60 60) u103 103) u124 124),Z941,Z941⟩,⟨(R u93 Z1580 93),Z5700,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2384 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3725,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),(R Z5170 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z6150,Z1828,Z1828⟩,(R u113 Z2554 113)⟩,⟨⟨Z488,Z4192,Z488,Z488⟩,⟨Z1310,Z5325,Z1310,Z1310⟩,⟨Z2002,(R (R Z6785 u16 16) u80 80),Z2002,Z2002⟩,Z2787⟩,⟨⟨Z600,(R Z4621 u103 103),Z600,Z600⟩,⟨Z1441,Z5515,Z1441,Z1441⟩,⟨Z2243,(R (R Z7296 u16 16) u80 80),Z2243,Z2243⟩,(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,(R Z5065 u103 103),Z985,Z985⟩,⟨(R Z1632 u16 16),Z5745,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2459 u16 16),(R Z7637 u88 88),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u102 Z291 102),Z3764,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1142 u88 88),Z5208,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1851,(R (R Z6326 u16 16) u80 80),Z1851,Z1851⟩,(R u113 Z2604 113)⟩,⟨⟨Z509,Z4260,Z509,Z509⟩,⟨Z1351,Z5376,Z1351,Z1351⟩,⟨(R u109 Z2122 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4699 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1471 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2283,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2283,Z2283⟩,Z3325⟩⟩,⟨⟨⟨Z113,Z3615,Z113,Z113⟩,⟨Z1002,Z5097,Z1002,Z1002⟩,⟨(R Z1735 u38 38),(R Z5830 u103 103),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u49 Z2497 49)⟩,⟨⟨(R Z352 u103 103),Z3830,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1171,(R Z5239 u103 103),Z1171,Z1171⟩,⟨Z1870,Z6434,Z1870,Z1870⟩,(R u120 Z2667 120)⟩,⟨⟨Z546,(R Z4390 u103 103),Z546,Z546⟩,⟨Z1381,Z5426,Z1381,Z1381⟩,⟨Z2178,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2178,Z2178⟩,(R Z2968 u60 60)⟩,⟨⟨Z767,Z4932,Z767,Z767⟩,⟨(R u93 Z1493 93),(R Z5600 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2309 45),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,Z4989,Z920,Z920⟩,⟨(R u93 Z1533 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2339 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z177,Z3684,Z177,Z177⟩,⟨(R Z1037 u88 88),Z5141,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1815,(R Z6054 u88 88),Z1815,Z1815⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u8 Z1218 8),Z5296,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u102 Z1974 102),(R (R Z6716 u16 16) u80 80),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u120 Z2764 120)⟩,⟨⟨Z575,Z4531,Z575,Z575⟩,⟨Z1415,Z5471,Z1415,Z1415⟩,⟨Z2225,(R Z7151 u128 128),Z2225,Z2225⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3527,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5040,Z958,Z958⟩,⟨(R u93 Z1590 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2397 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1098,(R (R Z5180 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1834,(R (R Z6294 u16 16) u80 80),Z1834,Z1834⟩,(R u113 Z2558 113)⟩,⟨⟨Z495,Z4200,Z495,Z495⟩,⟨Z1322,Z5335,Z1322,Z1322⟩,⟨(R u8 Z2037 8),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u8 Z2037 8),(R u8 Z2037 8)⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨Z611,(R (R (R Z4639 u60 60) u103 103) u124 124),Z611,Z611⟩,⟨Z1447,(R Z5524 u103 103),Z1447,Z1447⟩,⟨Z2249,(R (R Z7305 u16 16) u80 80),Z2249,Z2249⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z990,(R (R Z5070 u60 60) u124 124),Z990,Z990⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z5765 u60 60) u103 103) u124 124),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2472,(R (R Z7642 u88 88) u128 128),Z2472,Z2472⟩⟩,⟨⟨Z300,Z3774,Z300,Z300⟩,⟨Z1146,(R Z5214 u103 103),Z1146,Z1146⟩,⟨Z1857,(R (R Z6342 u16 16) u80 80),Z1857,Z1857⟩,(R u113 Z2614 113)⟩,⟨⟨Z519,(R (R Z4303 u60 60) u124 124),Z519,Z519⟩,⟨Z1356,(R Z5392 u103 103),Z1356,Z1356⟩,⟨Z2151,(R (R Z6939 u16 16) u80 80),Z2151,Z2151⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z695 u16 16),(R (R Z4723 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1475 29),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2291 u124 124),(R (R Z7416 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,Z5109,Z1006,Z1006⟩,⟨Z1753,(R (R Z5850 u60 60) u124 124),Z1753,Z1753⟩,(R u113 Z2507 113)⟩,⟨⟨(R u8 Z359 8),Z3854,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1193,Z5253,Z1193,Z1193⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6458 u88 88),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z551,(R (R Z4411 u60 60) u124 124),Z551,Z551⟩,⟨Z1391,Z5437,Z1391,Z1391⟩,⟨Z2184,(R (R Z7074 u16 16) u80 80),Z2184,Z2184⟩,Z2978⟩,⟨⟨(R Z773 u80 80),(R (R Z4949 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z5004 u103 103),Z926,Z926⟩,⟨Z1552,(R Z5680 u103 103),Z1552,Z1552⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7468 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z187,Z3708,Z187,Z187⟩,⟨(R Z1041 u88 88),Z5146,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1820,(R (R Z6110 u16 16) u80 80),Z1820,Z1820⟩,(R u49 Z2529 49)⟩,⟨⟨Z465,Z4115,Z465,Z465⟩,⟨(R u93 Z1281 93),Z5305,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1983,Z6750,Z1983,Z1983⟩,(R u120 (R u102 Z2772 102) 120)⟩,⟨⟨(R Z586 u16 16),(R (R Z4541 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1421,(R Z5486 u103 103),Z1421,Z1421⟩,⟨Z2235,(R (R Z7195 u16 16) u80 80),Z2235,Z2235⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,Z5049,Z967,Z967⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5727 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2421 109),(R Z7501 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z3741,Z244,Z244⟩,⟨Z1108,Z5193,Z1108,Z1108⟩,⟨Z1839,(R (R Z6310 u16 16) u80 80),Z1839,Z1839⟩,(R u49 Z2578 49)⟩,⟨⟨Z499,(R Z4224 u103 103),Z499,Z499⟩,⟨Z1329,Z5358,Z1329,Z1329⟩,⟨(R u120 (R u102 Z2068 102) 120),(R Z6817 u128 128),(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,(R u127 Z2831 127)⟩,⟨⟨Z615,(R (R Z4662 u60 60) u124 124),Z615,Z615⟩,⟨Z1456,(R Z5534 u103 103),Z1456,Z1456⟩,⟨Z2257,(R (R Z7400 u16 16) u80 80),Z2257,Z2257⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z994,Z5086,Z994,Z994⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5780 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7831 u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z320,Z3799,Z320,Z320⟩,⟨Z1151,(R (R Z5219 u60 60) u124 124),Z1151,Z1151⟩,⟨Z1861,(R Z6354 u88 88),Z1861,Z1861⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z531,Z4319,Z531,Z531⟩,⟨Z1360,Z5403,Z1360,Z1360⟩,⟨Z2158,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2158,Z2158⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z720 u80 80),Z4915,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3347⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1010,Z5115,Z1010,Z1010⟩,⟨Z1765,(R (R Z5866 u60 60) u124 124),Z1765,Z1765⟩,(R u113 Z2511 113)⟩,⟨⟨(R u8 Z366 8),Z3866,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1197 u88 88),Z5262,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u102 Z1956 102),(R Z6478 u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u113 Z2720 113)⟩,⟨⟨Z558,(R Z4439 u103 103),Z558,Z558⟩,⟨Z1401,Z5448,Z1401,Z1401⟩,⟨Z2188,(R (R Z7079 u16 16) u80 80),Z2188,Z2188⟩,Z2990⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4963 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5627 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,Z5016,Z932,Z932⟩,⟨(R u29 Z1556 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨Z191,Z3718,Z191,Z191⟩,⟨(R u93 Z1070 93),(R Z5165 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z6134,Z1824,Z1824⟩,(R u113 Z2550 113)⟩,⟨⟨Z476,Z4171,Z476,Z476⟩,⟨(R u93 Z1293 93),Z5316,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1996,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1996,Z1996⟩,(R u120 (R u102 Z2776 102) 120)⟩,⟨⟨Z593,Z4547,Z593,Z593⟩,⟨Z1430,(R (R Z5496 u60 60) u124 124),Z1430,Z1430⟩,⟨Z2239,(R (R (R Z7201 u16 16) u80 80) u128 128),Z2239,Z2239⟩,Z3169⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,Z5060,Z979,Z979⟩,⟨(R Z1627 u16 16),Z5736,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2452,(R Z7567 u88 88),Z2452,Z2452⟩⟩,⟨⟨(R u8 Z261 8),Z3760,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1118,Z5201,Z1118,Z1118⟩,⟨Z1847,(R (R Z6315 u16 16) u80 80),Z1847,Z1847⟩,(R u49 Z2588 49)⟩,⟨⟨Z503,(R (R Z4244 u60 60) u124 124),Z503,Z503⟩,⟨Z1342,Z5367,Z1342,Z1342⟩,⟨(R u45 Z2084 45),(R Z6873 u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u120 Z2878 120)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4683 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1464 u124 124),Z5540,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2272,(R (R Z7405 u16 16) u80 80),Z2272,Z2272⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3594,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z998,Z5091,Z998,Z998⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5821 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2492 49)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3813,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1161,Z5229,Z1161,Z1161⟩,⟨Z1865,(R Z6402 u88 88),Z1865,Z1865⟩,(R (R Z2653 u56 56) u60 60)⟩,⟨⟨Z542,(R Z4338 u103 103),Z542,Z542⟩,⟨Z1370,(R (R Z5415 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2170,Z7039,Z2170,Z2170⟩,Z2953⟩,⟨⟨(R Z745 u16 16),Z4923,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5590 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3366⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3645,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1023,Z5125,Z1023,Z1023⟩,⟨Z1788,Z5990,Z1788,Z1788⟩,(R u113 Z2515 113)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3875,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1203,(R Z5269 u103 103),Z1203,Z1203⟩,⟨(R u102 Z1963 102),(R Z6565 u128 128),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2752⟩,⟨⟨Z562,(R (R Z4459 u60 60) u124 124),Z562,Z562⟩,⟨Z1407,(R Z5456 u103 103),Z1407,Z1407⟩,⟨Z2198,(R Z7095 u88 88),Z2198,Z2198⟩,(R Z2994 u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4973,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26807 ok26807)
