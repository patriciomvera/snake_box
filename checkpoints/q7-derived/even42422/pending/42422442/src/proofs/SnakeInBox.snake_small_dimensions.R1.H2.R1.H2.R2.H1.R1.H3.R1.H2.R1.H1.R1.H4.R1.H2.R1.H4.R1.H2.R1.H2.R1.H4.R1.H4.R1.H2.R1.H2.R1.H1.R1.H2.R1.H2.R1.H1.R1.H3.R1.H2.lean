import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s27141 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 18144022470673) (lf 7527136372163099492404) (lf 18144022470673) (lf 18144022470673)) (node (lf 8389107757) (lf 7305649321597894688782) (lf 8389107757) (lf 8389107757)) (lf 14832803997)) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 891797947900542990) (lf 59926403964965) (lf 59926403964965)) (node (lf 1026937276964839556) (lf 1107982273275625504) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16577798375)) (node (node (lf 9346855575561) (lf 112160655638556) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622125) (lf 891809493645049904) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323589) (lf 9076861023945032040484) (lf 130306155323589) (lf 130306155323589)) (lf 8389566517)) (node (node (lf 117110136348821) (lf 6641539521041959993372) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 8560081958509419560968) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14832803989) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3260743) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 116561655005256) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 1107966880112705556) (lf 4228309039) (lf 4228309039)) (lf 1826975)) (node (node (lf 42334217805837) (lf 116557896908816) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 1071941933398343700) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874311) (lf 1044943972181000224) (lf 57729796874311) (lf 57729796874311)) (lf 15638249672)) (node (node (lf 26940249612297) (lf 138549069316126) (lf 26940249612297) (lf 26940249612297)) (node (lf 97318457409680) (lf 1062957274601717828) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449747471) (lf 8560181064089500958776) (lf 7449747471) (lf 7449747471)) (lf 7986896983)) (node (node (lf 84023517546408279781031942) (lf 7527172387765978988572) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 639588115048153100) (lf 135801968320663) (lf 135801968320663)) (lf 14967038103) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3473751) (lf 1006706695) (lf 1006706695)) (node (lf 126455515504774) (lf 792718755695558664) (lf 126455515504774) (lf 126455515504774)) (node (lf 11806208975238779568176) (lf 8560181044298291658772) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1990885)) (node (node (lf 112711552868493) (lf 7084261372214724771856) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026184060943) (lf 108862053597216) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 6789149506826970382372) (lf 128107132035269) (lf 128107132035269)) (lf 13429720636300764741676)) (node (node (lf 114910844559497) (lf 138550143057966) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987297813) (lf 630578716770140168) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 9076861061328427384936) (lf 53331750395921) (lf 53331750395921)) (lf 206715971502136)) (node (node (lf 1286299) (lf 98966650126366) (lf 1286299) (lf 1286299)) (node (lf 532537) (lf 7674584201973245181964) (lf 532537) (lf 532537)) (lf 761939) (lf 3277079))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 3825508361) (lf 792718755963994124) (lf 3825508361) (lf 3825508361)) (node (lf 46734412161093) (lf 891802890870751264) (lf 46734412161093) (lf 46734412161093)) (lf 16443613413)) (node (node (lf 3154370575) (lf 105562780467216) (lf 3154370575) (lf 3154370575)) (node (lf 131404458762415) (lf 1044925283906158628) (lf 131404458762415) (lf 131404458762415)) (node (lf 128656552321162) (lf 7674728330355460833316) (lf 128656552321162) (lf 128656552321162)) (lf 16040943791)) (node (node (lf 12013723795) (lf 1572928) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 936823494652723208) (lf 103915996881045) (lf 103915996881045)) (lf 16309199059) (lf 1139544861982818492)) (node (node (lf 990878240020267148) (lf 100067101294636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 9076734909961325903884) (lf 1564851) (lf 1564851)) (lf 6510321749) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 53328528793617) (lf 7527172400960118521908) (lf 53328528793617) (lf 53328528793617)) (node (lf 12953559197) (lf 9002749776382260445198) (lf 12953559197) (lf 12953559197)) (lf 9298167940976408625308)) (node (node (lf 11476770955) (lf 3473789) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 1071941932995690510) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839052807) (lf 936849882931986464) (lf 5839052807) (lf 5839052807)) (lf 16040911047)) (node (node (lf 18143082831881) (lf 1277980) (lf 18143082831881) (lf 18143082831881)) (node (lf 35737416622097) (lf 1071953478740197424) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886822541) (lf 8707691956389057855526) (lf 130305886822541) (lf 130305886822541)) (lf 139104664576181)) (node (node (lf 954862087519248530) (lf 94568469331996) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669491) (lf 8560117987306438590472) (lf 135802102669491) (lf 135802102669491)) (lf 121510330671253) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3457357) (lf 9463472261) (lf 9463472261)) (node (lf 125356406571173) (lf 123158993305676) (lf 125356406571173) (lf 125356406571173)) (node (lf 12953575599) (lf 8560027921910960783380) (lf 12953575599) (lf 12953575599)) (lf 12986944728738600452128)) (node (node (lf 81000834017453136398098436) (lf 138548129792016) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304812884133) (lf 792718756635082774) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 1062963868517138464) (lf 44535120437257) (lf 44535120437257)) (lf 16040960235)) (node (node (lf 82208726765350394861289480) (lf 105564659515436) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1466419) (lf 1062958374113345606) (lf 1466419) (lf 1466419)) (node (lf 12322920481182422974478) (lf 1153049060304551992) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 16577880247)) (node (node (lf 118208171532423) (lf 9298077833243826683932) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 9002650696090946486284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 135804116164759) (lf 3244301))) (node (node (node (lf 1543626759) (lf 3473755) (lf 1543626759) (lf 1543626759)) (node (lf 3825524773) (lf 936833943771676680) (lf 3825524773) (lf 3825524773)) (node (lf 11806208974138999439392) (lf 9076861015148939018260) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 133056612319460)) (node (node (lf 112711552966797) (lf 9297870661063897497616) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 130852286480416) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 9002758795676143108132) (lf 128106595131529) (lf 128106595131529)) (lf 139104127590605)) (node (node (lf 936845489248256140) (lf 1474612) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973740197) (lf 8559919828922833928200) (lf 101716973740197) (lf 101716973740197)) (lf 114912724066449) (lf 14020088513050675347548)) (node (node (lf 1286173) (lf 105563719991326) (lf 1286173) (lf 1286173)) (node (lf 12886417590) (lf 7305703363693911605260) (lf 12886417590) (lf 12886417590)) (lf 680011) (lf 3473693))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046897713) (lf 936833944040112140) (lf 7046897713) (lf 7046897713)) (node (lf 11953940565911115702276) (lf 140748494503968) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16443547813)) (node (node (lf 87420906365063) (lf 112159850332176) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 140748495478820) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 9002902910864219226148) (lf 44535388872717) (lf 44535388872717)) (lf 7986913395)) (node (node (lf 29139004465171) (lf 138551887888456) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 6125057697579801018376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1089988771796639890) (lf 17248936127)) (node (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 6051207674188580175886) (lf 1466523) (lf 1466523)) (lf 6241820749) (lf 3359023)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 109963377180726) (lf 53330676293661) (lf 53330676293661)) (node (lf 16980091061) (lf 8560036925811680657422) (lf 16980091061) (lf 16980091061)) (lf 778327)) (node (node (lf 7453250302387237781643) (lf 85771570872336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 747682760227078164) (lf 97318390292621) (lf 97318390292621)) (node (lf 117661167575174) (lf 140749836845088) (lf 117661167575174) (lf 117661167575174)) (lf 15503777959)) (node (node (lf 44532435656719) (lf 98966650126366) (lf 44532435656719) (lf 44532435656719)) (node (lf 4362477585) (lf 891813891691561016) (lf 4362477585) (lf 4362477585)) (node (lf 8707800064226900869260) (lf 9003056034351061729318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104664330421)) (node (node (lf 47830836371475) (lf 95667980976156) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107859607) (lf 8560172030501967134728) (lf 101717107859607) (lf 101717107859607)) (lf 12618104422856248672326) (lf 3482023))) (node (node (node (lf 10000375941) (lf 3440975) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 108862054031430) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 7674638249566820237332) (lf 12819292319) (lf 12819292319)) (lf 17248821471)) (node (node (lf 95118293049483) (lf 6641530507245635469328) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488486564) (lf 1044920335768289302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 140751447654432) (lf 110514274869385) (lf 110514274869385)) (lf 16040943787)) (node (node (lf 79724190736521) (lf 1409068) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308936883) (lf 1062977065811017832) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 8560181070686570725444) (lf 1712209) (lf 1712209)) (lf 135805189939383)) (node (node (lf 963857191810515078) (lf 123155772080156) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737953558581) (lf 828739301008474124) (lf 35737953558581) (lf 35737953558581)) (lf 14430150857) (lf 3408145))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (node (lf 3288653833) (lf 1098963530357309448) (lf 3288653833) (lf 3288653833)) (node (lf 106115557171377) (lf 1107967979624333334) (lf 106115557171377) (lf 106115557171377)) (lf 7047258181)) (node (node (lf 7527046286980976582794) (lf 7084333429808762830864) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91277957943849737030778894) (lf 747687708499165220) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15638012041) (lf 7674638258362913259556) (lf 15638012041) (lf 15638012041)) (lf 1135037413930598604)) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 8559928836122088685576) (lf 134702322573477) (lf 134702322573477)) (lf 114912656949392) (lf 114852565098911132447113276)) (node (node (lf 33537050976269) (lf 9298113863140357341214) (lf 33537050976269) (lf 33537050976269)) (node (lf 516139) (lf 9076626823570268815372) (lf 516139) (lf 516139)) (lf 1810635) (lf 3408159))) (node (node (node (lf 9740205138888510980100) (lf 3359091) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154485291) (lf 1098963530625744908) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 1044926379994693664) (lf 117111478853765) (lf 117111478853765)) (lf 7986815079)) (node (node (lf 96217938911367) (lf 138548129792016) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 891803996086911014) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344237589254090412032012) (lf 8707800041680603316260) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662515)) (node (node (lf 10182836931262867980292) (lf 138552156323916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424645268) (lf 9002749773083725561864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12544308438262509879316) (lf 140753462083774)) (node (node (lf 86441664369572614550798350) (lf 116559775957036) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4362575925) (lf 891790796242812942) (lf 4362575925) (lf 4362575925)) (lf 6241755165) (lf 3424565)))) (node (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 1153035863346249742) (lf 1564735) (lf 1564735)) (lf 1843423)) (node (node (lf 24740957921293) (lf 98965710602256) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125901) (lf 891797948303196180) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 1062957271447273504) (lf 1646665) (lf 1646665)) (lf 128108541542600)) (node (node (lf 44531361882121) (lf 116558836432926) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751783057) (lf 1071957876786708536) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436432399) (lf 8560118009296671146032) (lf 5436432399) (lf 5436432399)) (lf 1135041812513849524)) (node (node (lf 10256632915856606773254) (lf 7379517370382741323804) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968418983) (lf 9002947931467330224136) (lf 135801968418983) (lf 135801968418983)) (lf 12618104422856248573974) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 698140414741495816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564831) (lf 9076626827968315326484) (lf 1564831) (lf 1564831)) (lf 1153045214564942032)) (node (node (lf 95117487743109) (lf 85771570872336) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 91269867290656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012103) (lf 140753326932000) (lf 15638012103) (lf 15638012103)) (lf 68726792478797)) (node (node (lf 114910844559503) (lf 112161863598126) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482805) (lf 140753058881640) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 8560226107782356140102) (lf 6510223433) (lf 6510223433)) (lf 7852597305)) (node (node (lf 7896026205551422750854) (lf 94568603549726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 466999) (lf 1062926485121400844) (lf 466999) (lf 466999)) (lf 14363033800) (lf 3277077))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 7046750217) (lf 698139315498287116) (lf 7046750217) (lf 7046750217)) (node (lf 9445602264933595545776) (lf 9076861016248450646038) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15906709733)) (node (node (lf 25840603766799) (lf 7084369458605781860368) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155303) (lf 891802890870751259) (lf 105015240155303) (lf 105015240155303)) (node (lf 876619) (lf 7674674287159932289060) (lf 876619) (lf 876619)) (lf 1135037413527748780)) (node (node (lf 5570224147) (lf 112163071557696) (lf 5570224147) (lf 5570224147)) (node (lf 134702859493557) (lf 792708304429383688) (lf 134702859493557) (lf 134702859493557)) (lf 1728595) (lf 1153060609204256988)) (node (node (lf 85837127663781805736280076) (lf 95669054717996) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 9002902897670079692812) (lf 1564861) (lf 1564861)) (lf 1728715) (lf 3244321))) (node (node (node (lf 900799099506311300) (lf 3424633) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452171) (lf 747682759824424974) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276964864197) (lf 891809487940616224) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7986798663)) (node (node (lf 783713206245908618) (lf 98966515908636) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8781505959783715618958) (lf 1071947981182058534) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082829) (lf 1153035864822644772) (lf 114912724082829) (lf 114912724082829)) (lf 2007157)) (node (node (lf 117108525670547) (lf 1753174) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 9002758780282980319240) (lf 65424767508503) (lf 65424767508503)) (lf 14295916693) (lf 17248821441)) (node (node (lf 999886538786652302) (lf 105564793733166) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 6125057700878335901710) (lf 4094074925) (lf 4094074925)) (lf 16980386013) (lf 3506487))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 90119) (lf 90119)) (node (lf 35736342749213) (lf 7822284277342989189172) (lf 35736342749213) (lf 35736342749213)) (node (lf 8389107741) (lf 7674584203072756809742) (lf 8389107741) (lf 8389107741)) (lf 16980353229)) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 936833944174329870) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 140749299908640) (lf 1630279) (lf 1630279)) (lf 15638257863)) (node (node (lf 18143082831885) (lf 116558702215196) (lf 18143082831885) (lf 18143082831885)) (node (lf 26941189365777) (lf 936845489918836784) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724033677) (lf 8707655927592038826022) (lf 114912724033677) (lf 114912724033677)) (lf 7852433461)) (node (node (lf 117110136283269) (lf 7084261378811794538524) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407757334) (lf 9002803816279254106120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16443416773) (lf 3219847))) (node (node (node (lf 4630618117) (lf 3293511) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 117661166649416) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228309023) (lf 6789140490831622602772) (lf 4228309023) (lf 4228309023)) (lf 1843297)) (node (node (lf 80999653353768227677749252) (lf 117657408552976) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812916909) (lf 85222217744406) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453641) (lf 1107994367903711264) (lf 44535120453641) (lf 44535120453641)) (lf 15638233288)) (node (node (lf 44532435656713) (lf 95669054717996) (lf 44532435656713) (lf 44532435656713)) (node (lf 864788446912544912) (lf 1071964473856475204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449665551) (lf 8560226100085774745656) (lf 7449665551) (lf 7449665551)) (lf 7986667575)) (node (node (lf 100615985488019) (lf 109961632350236) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 6051171644292049518604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577650887) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3490135) (lf 1543577607) (lf 1543577607)) (node (lf 126456052375686) (lf 828747552714588168) (lf 126456052375686) (lf 126456052375686)) (node (lf 11806208975238779568160) (lf 9076689878363098628116) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1925351)) (node (node (lf 95118293049477) (lf 7822131135164449013776) (lf 95118293049477) (lf 95118293049477)) (node (lf 25841409253391) (lf 114359611818016) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 7305658340891777351716) (lf 114912455598217) (lf 114912455598217)) (lf 139104127639757)) (node (node (lf 792713258540826760) (lf 100067638165556) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93091568025198314593337380) (lf 6493884492663606050824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750363153) (lf 9076870070726705397868) (lf 53331750363153) (lf 53331750363153)) (lf 1024123)) (node (node (lf 1302683) (lf 9297969747952281223198) (lf 1302683) (lf 1302683)) (node (lf 106115288719541) (lf 8560027917512914272268) (lf 106115288719541) (lf 106115288719541)) (lf 761883) (lf 3375389))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (node (lf 7046897701) (lf 828747552983023628) (lf 7046897701) (lf 7046897701)) (node (lf 11953868503918762827780) (lf 936838887815544864) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 15906676933)) (node (node (lf 81604190059559036492267526) (lf 7527172381168909221904) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 1062939682415673380) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 7674737337554715590692) (lf 1679437) (lf 1679437)) (lf 16040911023)) (node (node (lf 14161207443) (lf 138551351017536) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460773) (lf 1044909887320227848) (lf 134702859460773) (lf 134702859460773)) (lf 14295916691) (lf 17249001711)) (node (node (lf 990895282651873428) (lf 7527136367765052981292) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 8707908114877520871436) (lf 1564843) (lf 1564843)) (lf 6510321741) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 53330676293663) (lf 7822338320538517733428) (lf 53330676293663) (lf 53330676293663)) (node (lf 16980123837) (lf 9076536752677232869390) (lf 16980123837) (lf 16980123837)) (lf 6510338135)) (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 140747891392526) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027736550504451858438) (lf 1044936275599491104) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040911015)) (node (node (lf 26939175854089) (lf 138548935098396) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477613) (lf 1098975076504469552) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629901) (lf 9002839861568947552294) (lf 130306960629901) (lf 130306960629901)) (lf 134706483601589)) (node (node (lf 954862087049461892) (lf 9297933718055750565916) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091751) (lf 1153022668803866632) (lf 105015777091751) (lf 105015777091751)) (lf 9003002017000365523092) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3490125) (lf 10000343173) (lf 10000343173)) (node (lf 125355869642884) (lf 138552693194836) (lf 125355869642884) (lf 125355869642884)) (node (lf 12953575583) (lf 6789149498030877360148) (lf 12953575583) (lf 12953575583)) (lf 1585320401457250336)) (node (node (lf 86321394720907) (lf 5829873768000938803216) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739076749) (lf 828747553654112278) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 1071971067906097184) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091)) (node (node (lf 82209907429036952849072140) (lf 112161729380396) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3691421747) (lf 1071965573368102982) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879407054862) (lf 9076861034940148318264) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16577781975)) (node (node (lf 118209782210711) (lf 116558702215196) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 1152999579327774732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 135804116066455) (lf 3293453))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 2617548809) (lf 1044920334828765192) (lf 2617548809) (lf 2617548809)) (node (lf 106115691389105) (lf 828744798566613014) (lf 106115691389105) (lf 106115691389105)) (lf 1876069)) (node (node (lf 6346382602072256233604) (lf 7527046280379342618640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91276186993368266130636814) (lf 134150821412896) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638077641) (lf 1153012775078117412) (lf 15638077641) (lf 15638077641)) (lf 139104127590573)) (node (node (lf 936845489248256136) (lf 138550545711156) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101716973740181) (lf 639585916024897544) (lf 101716973740181) (lf 101716973740181)) (lf 123709085556881) (lf 14020088513050675347516)) (node (node (lf 18143888187405) (lf 109961766567966) (lf 18143888187405) (lf 18143888187405)) (node (lf 12886417588) (lf 7674638245168773726220) (lf 12886417588) (lf 12886417588)) (lf 104576584825608356753915930) (lf 3490077))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (node (lf 7046832137) (lf 1044920335097200652) (lf 7046832137) (lf 7046832137)) (node (lf 117111747322053) (lf 792724797103849504) (lf 117111747322053) (lf 117111747322053)) (lf 15369543845)) (node (node (lf 96216999387271) (lf 116557896908816) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105872015) (lf 792724804284579878) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 9076689887159191650340) (lf 59928820162573) (lf 59928820162573)) (lf 111830139851395719213236274)) (node (node (lf 46731190509587) (lf 116561923440716) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 6789140484234552836104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1744981) (lf 140753999085790)) (node (node (lf 18144022421519) (lf 7896125292435443646508) (lf 18144022421519) (lf 18144022421519)) (node (lf 1400987) (lf 738668406630514702) (lf 1400987) (lf 1400987)) (lf 8389369941) (lf 3457327)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 53330676293649) (lf 123157516910646) (lf 53330676293649) (lf 53330676293649)) (node (lf 12684992669) (lf 7674638246268285353998) (lf 12684992669) (lf 12684992669)) (lf 6376054815)) (node (node (lf 1155085) (lf 86871082516496) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 792718756500865044) (lf 130304007577771) (lf 130304007577771)) (node (lf 126457260597382) (lf 891820483057057824) (lf 126457260597382) (lf 126457260597382)) (lf 9076870068535266164902)) (node (node (lf 44533509398543) (lf 100066161770526) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215908654132681342992) (lf 936849887965347896) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854109071898132620) (lf 1153049059096592422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 134705544077493)) (node (node (lf 47832446984211) (lf 7379508363183486566428) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669479) (lf 7674737322161552801800) (lf 135802102669479) (lf 135802102669479)) (lf 12617996332616565440534) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3457359) (lf 11074117765) (lf 11074117765)) (node (lf 3691372583) (lf 698134917183275016) (lf 3691372583) (lf 3691372583)) (node (lf 1564855) (lf 8560081965106489327636) (lf 1564855) (lf 1564855)) (lf 15101305041)) (node (node (lf 112710479093899) (lf 6715317483540607893520) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707655931444491223180) (lf 1062934734277804054) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 1108013059601661984) (lf 14027399367) (lf 14027399367)) (lf 15772246187)) (node (node (lf 97316511015053) (lf 138550008840236) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282388627) (lf 1071984265065775208) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 8560226106682844512324) (lf 5436448841) (lf 5436448841)) (lf 1112522164304265398)) (node (node (lf 963870386419851410) (lf 138548935098396) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3825655861) (lf 882782497342226444) (lf 3825655861) (lf 3825655861)) (lf 15101255881) (lf 3457297))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 7046832167) (lf 1107970729612066824) (lf 7046832167) (lf 7046832167)) (node (lf 141300197728441) (lf 140747554947094) (lf 141300197728441) (lf 141300197728441)) (lf 7315693637)) (node (node (lf 7527046286980775231620) (lf 95667175669776) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524510375) (lf 792723704772952100) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560226109437932765320) (lf 8560081973902582349860) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1135037413930598572)) (node (node (lf 3422724115) (lf 1490998) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 8559955857719852957704) (lf 134702322573461) (lf 134702322573461)) (lf 123159329734800) (lf 141304224719085)) (node (node (lf 51129237020685) (lf 123155906297886) (lf 51129237020685) (lf 51129237020685)) (node (lf 1007679) (lf 7305793435686459179020) (lf 1007679) (lf 1007679)) (lf 1810587) (lf 3440927))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745468587) (lf 698140415144149006) (lf 11745468587) (lf 11745468587)) (node (lf 125908377247941) (lf 1107976775717404704) (lf 125908377247941) (lf 125908377247941)) (lf 7047274567)) (node (node (lf 6420178585566483398790) (lf 86871887822876) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 936839992360697894) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 8781587017975575740452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577880275)) (node (node (lf 10182981046450943836164) (lf 1736788) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 1153011673687425032) (lf 1499191) (lf 1499191)) (lf 12544308438262509764628) (lf 135255903944894)) (node (node (lf 105014031999119) (lf 123156845821996) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575917) (lf 936826793187606542) (lf 4362575917) (lf 4362575917)) (lf 8389369885) (lf 3359031)))) (node (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 3557138469) (lf 9298113881832055013440) (lf 3557138469) (lf 3557138469)) (node (lf 4362592311) (lf 1153049057485979662) (lf 4362592311) (lf 4362592311)) (lf 15101321375)) (node (node (lf 42333143965709) (lf 100065222246416) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511141) (lf 936833944576983060) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 1107993268392067104) (lf 44535120453701) (lf 44535120453701)) (lf 15638249700)) (node (node (lf 26940249612301) (lf 117658348077086) (lf 26940249612301) (lf 26940249612301)) (node (lf 106114751766673) (lf 891820488761327684) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747527) (lf 9076861030542101807152) (lf 7449747527) (lf 7449747527)) (lf 1103514964915290292)) (node (node (lf 10256777031044682629126) (lf 100066027552796) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968418967) (lf 9076734907762302648328) (lf 135801968418967) (lf 135801968418967)) (lf 16577650899) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 127005338427527) (lf 85221278220296) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 1153022669609173012) (lf 1581121) (lf 1581121)) (lf 1594336947366314084)) (node (node (lf 112709673787525) (lf 9297861653864642740240) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 96767425511456) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 1108016358136594464) (lf 13490512009) (lf 13490512009)) (lf 68726792429645)) (node (node (lf 97316510998665) (lf 116559910174766) (lf 97316510998665) (lf 97316510998665)) (node (lf 29140480991253) (lf 1071986464089030764) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 9076861042636729712710) (lf 5436416017) (lf 5436416017)) (lf 1693418338862825528)) (node (node (lf 1269787) (lf 7084333437505344225310) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 1107962482066194444) (lf 4362543157) (lf 4362543157)) (lf 15034138824) (lf 3326229))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 3825606693) (lf 85221546655756) (lf 3825606693) (lf 3825606693)) (node (lf 1153027620231151800) (lf 747687700647411744) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16443580645)) (node (node (lf 2080514063) (lf 100065222246416) (lf 2080514063) (lf 2080514063)) (node (lf 97318524477583) (lf 891802896575283236) (lf 97318524477583) (lf 97318524477583)) (node (lf 614411) (lf 8560118002699601379364) (lf 614411) (lf 614411)) (lf 1957999)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 828737101985218568) (lf 101716973625493) (lf 101716973625493)) (lf 5839167571) (lf 1153060609204256956)) (node (node (lf 85837127663780156267462668) (lf 7822230229749414133804) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 8560226075896518934540) (lf 1548467) (lf 1548467)) (lf 1728667) (lf 3309861))) (node (node (node (lf 109960357789828) (lf 3449251) (lf 109960357789828) (lf 109960357789828)) (node (lf 15772016811) (lf 792718756098211854) (lf 15772016811) (lf 15772016811)) (node (lf 954875284611965060) (lf 936845484885409824) (lf 954875284611965060) (lf 954875284611965060)) (lf 7986798631)) (node (node (lf 783713206245908614) (lf 100066027552796) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959233624260750) (lf 140748629696550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 8707908128071660404772) (lf 130305886871749) (lf 130305886871749)) (lf 8389566579)) (node (node (lf 117110136283283) (lf 138552827412566) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 1153012773199069192) (lf 65424633159703) (lf 65424633159703)) (lf 134704470319301) (lf 141304157438144)) (node (node (lf 999903581552459926) (lf 109962840309806) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074909) (lf 6493992582353198022670) (lf 4094074909) (lf 4094074909)) (lf 15101304989) (lf 3359035))))) (node (node (node (node (node (lf 155659) (lf 3440961) (lf 155659) (lf 155659)) (node (lf 53328528793629) (lf 105565196386356) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953559221) (lf 8560027918612425900046) (lf 12953559221) (lf 12953559221)) (lf 14832738461)) (node (node (lf 5033271307) (lf 3416479) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416805) (lf 1044920335231418382) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839069255) (lf 882806686598234144) (lf 5839069255) (lf 5839069255)) (lf 15638257831)) (node (node (lf 26939175854093) (lf 117658213859356) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477615) (lf 1044931880975925296) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323533) (lf 9002803832771928522790) (lf 130306155323533) (lf 130306155323533)) (lf 68727329169461)) (node (node (lf 810733704834072708) (lf 86871887822876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957927) (lf 9076590792574226530312) (lf 101717107957927) (lf 101717107957927)) (lf 14295802005) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 123158724870216) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 7305649324896429572116) (lf 4228243487) (lf 4228243487)) (lf 1585320401457348688)) (node (node (lf 81000833945388945089052676) (lf 123154966773776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 738675561106538518) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 140750776483872) (lf 57729259986953) (lf 57729259986953)) (lf 1925227)) (node (node (lf 44533509398537) (lf 98967589650476) (lf 44533509398537) (lf 44533509398537)) (node (lf 105564995960976) (lf 1098986071620747332) (lf 105564995960976) (lf 105564995960976)) (node (lf 12322920488879407054918) (lf 9002947957855609290808) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 13798700558169410289718)) (node (node (lf 118208171532435) (lf 7822338307344378200092) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 6493893502061884063756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14430036119) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652230) (lf 882790748243132424) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11806208975238779502624) (lf 8560226080294565445652) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1990887)) (node (node (lf 112710479093893) (lf 8264852992934283558928) (lf 112710479093893) (lf 112710479093893)) (node (lf 34637770711055) (lf 127553751547936) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638012101) (lf 7674593222366639472676) (lf 15638012101) (lf 15638012101)) (lf 139104127639725)) (node (node (lf 936828446616682632) (lf 105565196386356) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593337364) (lf 6789032397843495747592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396644407632368042000) (lf 9076897092324469669996) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1007731)) (node (node (lf 1269907) (lf 7084369466302363254814) (lf 1269907) (lf 1269907)) (node (lf 105565532897460) (lf 7674593209172499939340) (lf 105565532897460) (lf 105565532897460)) (lf 778323) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 7046733833) (lf 882790748511567884) (lf 7046733833) (lf 7046733833)) (node (lf 11953940561512800755716) (lf 1044925280483049504) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15906676901)) (node (node (lf 87420906365067) (lf 109960827043856) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 1071946881670430756) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710733) (lf 8560181053094384680996) (lf 59928551710733) (lf 59928551710733)) (lf 131407344877742)) (node (node (lf 7748434236364146507923) (lf 117661166649416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1107960283042938888) (lf 134702322458773) (lf 134702322458773)) (lf 16309215443) (lf 17249001663)) (node (node (lf 990895282651873420) (lf 105564659515436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564827) (lf 9076861010750892507148) (lf 1564827) (lf 1564827)) (lf 8389402717) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 35736342732817) (lf 112162266251316) (lf 35736342732817) (lf 35736342732817)) (node (lf 12685058221) (lf 1153011674090078222) (lf 12685058221) (lf 12685058221)) (lf 794719)) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 85222083526676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118210990497927) (lf 1098979471933243424) (lf 118210990497927) (lf 118210990497927)) (lf 16577781959)) (node (node (lf 44531361898505) (lf 94568603549726) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288702993) (lf 1107982275759226928) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132676) (lf 1153022670817132582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664461525)) (node (node (lf 954862087519248516) (lf 7084333436405832597532) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015777091735) (lf 7305793433487435923464) (lf 105015777091735) (lf 105015777091735)) (lf 1761367) (lf 3416479))) (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 125356406513796) (lf 123159664394326) (lf 125356406513796) (lf 125356406513796)) (node (lf 1581247) (lf 7674593213570546450452) (lf 1581247) (lf 1581247)) (lf 1585320401323032608)) (node (node (lf 95117487743115) (lf 6346382602065745772560) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884109) (lf 882790749182656534) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874249) (lf 1098992666072973344) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059)) (node (node (lf 82209907429036952849072136) (lf 116559775957036) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12282405043) (lf 1044949473161969744) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879407022094) (lf 1153055657374416952) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16577781943)) (node (node (lf 118209782145159) (lf 9298113862040845713436) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 738667307118886924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076798001593970114710) (lf 3326221))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 7046750245) (lf 1062934733338279944) (lf 7046750245) (lf 7046750245)) (node (lf 141300197744825) (lf 936831191234117654) (lf 141300197744825) (lf 141300197744825)) (lf 7315726437)) (node (node (lf 7526974222789667537028) (lf 94567664025616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91277957943850287122169894) (lf 135250333057056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399305) (lf 6789194542823244169252) (lf 14027399305) (lf 14027399305)) (lf 130307497500845)) (node (node (lf 936845489248239752) (lf 105565330604086) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702591025331) (lf 6051171642093026263048) (lf 134702591025331) (lf 134702591025331)) (lf 123709085524113) (lf 14020088513050675216444)) (node (node (lf 33537319477261) (lf 112160789856286) (lf 33537319477261) (lf 33537319477261)) (node (lf 516157) (lf 8560081960708442816524) (lf 516157) (lf 516157)) (lf 1827037) (lf 3522845))) (node (node (node (lf 1140924423) (lf 3285391) (lf 1140924423) (lf 1140924423)) (node (lf 7046897673) (lf 1062934733606715404) (lf 7046897673) (lf 7046897673)) (node (lf 125907840344261) (lf 828753594659684384) (lf 125907840344261) (lf 125907840344261)) (lf 9003074085041038983332)) (node (node (lf 96217938927759) (lf 117657408552976) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458746023) (lf 828753601303609382) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 1153030367264423972) (lf 59928551661581) (lf 59928551661581)) (lf 16577896691)) (node (node (lf 46731190509573) (lf 117661435084876) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 7674584199774221926408) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 46734814781461) (lf 140753999085758)) (node (node (lf 86441664234464075638292494) (lf 8265060173910305767468) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 855787295240175770) (lf 792711602964267022) (lf 855787295240175770) (lf 855787295240175770)) (lf 6241820701) (lf 3326257)))) (node (node (node (node (lf 80273610948740) (lf 3260741) (lf 80273610948740) (lf 80273610948740)) (node (lf 10625756950164884652048) (lf 138550679928886) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16980091053) (lf 1153018271159943182) (lf 16980091053) (lf 16980091053)) (lf 778271)) (node (node (lf 24740957888523) (lf 94567664025616) (lf 24740957888523) (lf 24740957888523)) (node (lf 95119232770189) (lf 828747553519894548) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575462789254) (lf 936856480001851424) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1908841)) (node (node (lf 18143082815497) (lf 105563719991326) (lf 18143082815497) (lf 18143082815497)) (node (lf 106114751783085) (lf 1044936279022436408) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 9076861025044543668262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1135041812513980628)) (node (node (lf 47830836371463) (lf 98966515908636) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669463) (lf 8560181037701221892104) (lf 135802102669463) (lf 135802102669463)) (lf 12618104422856248672278) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3244369) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 698136016694919176) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12819226783) (lf 7674674278363839266836) (lf 12819226783) (lf 12819226783)) (lf 17248821469)) (node (node (lf 112711552835723) (lf 7084252365015470014480) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 1071941933532561430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 140753058463776) (lf 128107132035271) (lf 128107132035271)) (lf 1071986469458493610)) (node (node (lf 97316511015049) (lf 100067235512366) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308953267) (lf 1099005862830047336) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 9002947964452679057476) (lf 6510223437) (lf 6510223437)) (lf 7986913385)) (node (node (lf 963870385950048390) (lf 6420241643651337650206) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543159) (lf 936825693675978764) (lf 4362543159) (lf 4362543159)) (lf 15101239497) (lf 3522833))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 3825524745) (lf 140747891343368) (lf 3825524745) (lf 3825524745)) (node (lf 141300197695665) (lf 7305649325995941199894) (lf 141300197695665) (lf 141300197695665)) (lf 7852564549)) (node (node (lf 7527046286980976582788) (lf 9297942718657935556624) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524510351) (lf 828752501791981604) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 9002803831672416895012) (lf 1663051) (lf 1663051)) (lf 1067481769849749676)) (node (node (lf 5570207763) (lf 138550679928886) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447589) (lf 738665108095631368) (lf 103916265447589) (lf 103916265447589)) (lf 123159329702032) (lf 141304224653533)) (node (node (lf 85837127537679366701088780) (lf 138549069316126) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 417835) (lf 8560172032700990390284) (lf 417835) (lf 417835)) (lf 1827019) (lf 3473695))) (node (node (node (lf 110510650499205) (lf 3277175) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234443) (lf 85221680873486) (lf 11611234443) (lf 11611234443)) (node (lf 117111747289221) (lf 140748628738080) (lf 117111747289221) (lf 117111747289221)) (lf 7047274535)) (node (node (lf 711647915559436422) (lf 94568469331996) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8781442908838841073806) (lf 1044926383417786406) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082885) (lf 9002947946860493013028) (lf 114912724082885) (lf 114912724082885)) (lf 16577880243)) (node (node (lf 10182981059645083369476) (lf 138552693194836) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772698647) (lf 6789149491433807593480) (lf 31339772698647) (lf 31339772698647)) (lf 14295916741) (lf 17249050849)) (node (node (lf 122606218043535) (lf 7896026214343152943150) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362575901) (lf 1107963581577822222) (lf 4362575901) (lf 4362575901)) (lf 15101305045) (lf 3424567)))) (node (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599370608644) (lf 138551351017536) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4362592303) (lf 9076861011850404134926) (lf 4362592303) (lf 4362592303)) (lf 1827031)) (node (node (lf 42334217707533) (lf 105562780467216) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390243469) (lf 1044920335634071572) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 140750642249760) (lf 57729259987013) (lf 57729259987013)) (lf 128108541542600)) (node (node (lf 44532435656717) (lf 123155906297886) (lf 44532435656717) (lf 44532435656717)) (node (lf 864788446912544912) (lf 936856485035114564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436399631) (lf 8560172056890246201400) (lf 5436399631) (lf 5436399631)) (lf 1135041811574325428)) (node (node (lf 10256777044238822162438) (lf 105563585773596) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 1153049057083326472) (lf 105015642742935) (lf 105015642742935)) (lf 14430134423) (lf 3227913))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100067236438150) (lf 738675560167014408) (lf 100067236438150) (lf 100067236438150)) (node (lf 35737953509409) (lf 7305793440084505690132) (lf 35737953509409) (lf 35737953509409)) (lf 1892581)) (node (node (lf 95118293082253) (lf 6420178585559972954128) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189316623) (lf 101165472088096) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 140753461166112) (lf 128106595147913) (lf 128106595147913)) (lf 68726792233005)) (node (node (lf 114908697043081) (lf 117659421818926) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638464533) (lf 1099008061853302892) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223377) (lf 9076861048134287851600) (lf 6510223377) (lf 6510223377)) (lf 206716105818168)) (node (node (lf 237595) (lf 95668115193886) (lf 237595) (lf 237595)) (node (lf 4362543157) (lf 140746883858444) (lf 4362543157) (lf 4362543157)) (lf 15034122440) (lf 3162391))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (node (lf 3288637449) (lf 738675560435449868) (lf 3288637449) (lf 3288637449)) (node (lf 1153027620231151792) (lf 792723697592205344) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15638241477)) (node (node (lf 3154255887) (lf 7527136352371890192400) (lf 3154255887) (lf 3154255887)) (node (lf 131403519221927) (lf 891802894427799588) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 1153022670682914852) (lf 15772262603) (lf 15772262603)) (lf 7449960495)) (node (node (lf 12013707411) (lf 117660629778496) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 882780298318970888) (lf 134702591025317) (lf 134702591025317)) (lf 12470512451469814947858) (lf 1153060609204125884)) (node (node (lf 103914386137229) (lf 98967589650476) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548459) (lf 8707800028486463782924) (lf 1548459) (lf 1548459)) (lf 1663131) (lf 3162407))) (node (node (node (lf 109960827576454) (lf 3187075) (lf 109960827576454) (lf 109960827576454)) (node (lf 1053937981860438154) (lf 828747553117241358) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1026932878649892996) (lf 1044931877552914464) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 6912794663)) (node (node (lf 783713206178758790) (lf 105563585773596) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1450033) (lf 828759098861748272) (lf 1450033) (lf 1450033)) (node (lf 130305886871693) (lf 9003056033251550101540) (lf 130305886871693) (lf 130305886871693)) (lf 68727329415221)) (node (node (lf 99516339626117) (lf 1835104) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 6789194527430081380360) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 117112149942421) (lf 3162371)) (node (node (lf 999903581552459918) (lf 112161863598126) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107765) (lf 6789140487533087719438) (lf 8389107765) (lf 8389107765)) (lf 14832804045) (lf 3506491))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3473729) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 35736342749201) (lf 9298023803242437673012) (lf 35736342749201) (lf 35736342749201)) (node (lf 12953559213) (lf 8781388847497343172622) (lf 12953559213) (lf 12953559213)) (lf 16980353181)) (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 1062934733740933134) (lf 59926672416781) (lf 59926672416781)) (node (lf 6912925767) (lf 891813885987192864) (lf 6912925767) (lf 6912925767)) (lf 16577847527)) (node (node (lf 44531361898509) (lf 123155772080156) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288719377) (lf 1062946279485440048) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629957) (lf 8560118003799113007142) (lf 130306960629957) (lf 130306960629957)) (lf 139104664576213)) (node (node (lf 954848892909928580) (lf 7527046286976412385308) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 7674674271766769500168) (lf 101717107957911) (lf 101717107957911)) (lf 16443416725) (lf 3260675))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 98967590576260) (lf 138551887888456) (lf 98967590576260) (lf 98967590576260)) (node (lf 12953575607) (lf 7674584206371291693076) (lf 12953575607) (lf 12953575607)) (lf 1585320401457348640)) (node (node (lf 81000834017446539126980612) (lf 1179664) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 747682760361295894) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874309) (lf 1044949469739221024) (lf 57729796874309) (lf 57729796874309)) (lf 7449976939)) (node (node (lf 44533509529617) (lf 100067101294636) (lf 44533509529617) (lf 44533509529617)) (node (lf 105564995944592) (lf 1044943975603830854) (lf 105564995944592) (lf 105564995944592)) (node (lf 12322848423588385046542) (lf 9003056044246666379320) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16577880279)) (node (node (lf 100615985488007) (lf 112160655638556) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 7674485122781442850828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577650839) (lf 3195149))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 3288653861) (lf 891797947497889800) (lf 3288653861) (lf 3288653861)) (node (lf 11806208975238511067168) (lf 9076734914359372414996) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1990891)) (node (node (lf 112711552835717) (lf 86871082516496) (lf 112711552835717) (lf 112711552835717)) (node (lf 61027123585063) (lf 129752774836256) (lf 61027123585063) (lf 61027123585063)) (node (lf 13490495625) (lf 8560036937906308562980) (lf 13490495625) (lf 13490495625)) (lf 130307900154029)) (node (node (lf 7674638247921714299016) (lf 112162266251316) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93091568025198314593222676) (lf 7674476113383164837896) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556937) (lf 1153055660864077932) (lf 123709085556937) (lf 123709085556937)) (lf 2072701)) (node (node (lf 1269899) (lf 7527136360068471586846) (lf 1269899) (lf 1269899)) (node (lf 12416630964) (lf 8560036924712169029644) (lf 12416630964) (lf 12416630964)) (lf 778315) (lf 3440925))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 3825606665) (lf 891797947766325260) (lf 3825606665) (lf 3825606665)) (node (lf 11953940565910847266820) (lf 1107975676205760544) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16443547845)) (node (node (lf 96216999387275) (lf 7822338300747308433424) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971431) (lf 1107975678689460260) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 8781541981979301953572) (lf 59928820162629) (lf 59928820162629)) (lf 1990771)) (node (node (lf 1220629) (lf 1638472) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 140746615422984) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14430134419) (lf 17248936159)) (node (node (lf 8117414155484147122316) (lf 7527172396562072010796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 6051198666989325418510) (lf 1466539) (lf 1466539)) (lf 6510321693) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 53328528777233) (lf 138550545711156) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685058205) (lf 6789149494732342476814) (lf 12685058205) (lf 12685058205)) (lf 6510338079)) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292645) (lf 738675560972320788) (lf 97318390292645) (lf 97318390292645)) (node (lf 126458200129735) (lf 1107986671322202144) (lf 126458200129735) (lf 126458200129735)) (lf 16577781927)) (node (node (lf 26940249612303) (lf 95668115193886) (lf 26940249612303) (lf 26940249612303)) (node (lf 35737416605713) (lf 882806692436803640) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117504253868195217548) (lf 7674737338654227218470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664461493)) (node (node (lf 1237015) (lf 7822203199355556839452) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 7674728314962298044424) (lf 135802505339063) (lf 135802505339063)) (lf 65426780905495) (lf 3449251))) (node (node (node (lf 13221568645) (lf 3408207) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631049348) (lf 85221278965768) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819292335) (lf 7305703368091958116372) (lf 12819292335) (lf 12819292335)) (lf 15101321425)) (node (node (lf 112709673787531) (lf 6420169578360718196752) (lf 112709673787531) (lf 112709673787531)) (node (lf 6936768500368374268044) (lf 891797948437413910) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 1107999865461932064) (lf 128106595147973) (lf 128106595147973)) (lf 16040943819)) (node (node (lf 82209907429036952849055752) (lf 117659287601196) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12148170899) (lf 1062963871671484496) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879004368910) (lf 7674737355146901635140) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 16577650871)) (node (node (lf 819742003734659206) (lf 117658213859356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515577) (lf 792710503452639244) (lf 1515577) (lf 1515577)) (lf 15101255893) (lf 3162383))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 3825606695) (lf 1071941932593037320) (lf 3825606695) (lf 3825606695)) (node (lf 141300197744817) (lf 1044917583901622294) (lf 141300197744817) (lf 141300197744817)) (lf 7852597349)) (node (node (lf 7527046280383705464964) (lf 6715398548333900709904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 17181138976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035209) (lf 7305703376888051138596) (lf 128107132035209) (lf 128107132035209)) (lf 139104127393965)) (node (node (lf 1204243) (lf 112162400469046) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 6124958618387998687240) (lf 99517816152213) (lf 99517816152213)) (lf 123159329734856) (lf 14020088513050138345532)) (node (node (lf 51129505521677) (lf 116558836432926) (lf 51129505521677) (lf 51129505521677)) (node (lf 516147) (lf 7674674273965792755724) (lf 516147) (lf 516147)) (lf 1810643) (lf 3359007))) (node (node (node (lf 4899086345) (lf 3482023) (lf 4899086345) (lf 4899086345)) (node (lf 1400875) (lf 1071941932861472780) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 936839987327189024) (lf 112713432342661) (lf 112713432342661)) (lf 7449944167)) (node (node (lf 96217938911371) (lf 123154966773776) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 882796796832153638) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 8560226089090658467876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443662547)) (node (node (lf 46732801187861) (lf 1671244) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 8560027915313891016712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 64327135043605) (lf 140753998954686)) (node (node (lf 86441664369572614550798358) (lf 112161729380396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548349) (lf 828740400520101902) (lf 1548349) (lf 1548349)) (lf 8389369933) (lf 3391797)))) (node (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 10625756967207516225552) (lf 109964048269376) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 16980091037) (lf 8560117990604973473806) (lf 16980091037) (lf 16980091037)) (lf 15101321431)) (node (node (lf 42333143932939) (lf 95667175669776) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739125925) (lf 882790749048438804) (lf 130303739125925) (lf 130303739125925)) (node (lf 126458200121478) (lf 1044942872669356064) (lf 126458200121478) (lf 126458200121478)) (lf 860233)) (node (node (lf 26939175837705) (lf 112160789856286) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318524526737) (lf 1062950677531951160) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898083468) (lf 1153051258119880742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1135041812513980596)) (node (node (lf 47832447049751) (lf 7084369465202851627036) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 8560226073697495678984) (lf 100617327796375) (lf 100617327796375)) (lf 12618104419007622332438) (lf 3383707))) (node (node (node (lf 11074183301) (lf 3342675) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 698139315229851656) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564847) (lf 8560117993903508357140) (lf 1564847) (lf 1564847)) (lf 17248821457)) (node (node (lf 86321394720901) (lf 8264843985735028801552) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 90170355646496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 1108015258624950304) (lf 114912455614601) (lf 114912455614601)) (lf 1941613)) (node (node (lf 114908697059465) (lf 105564793733166) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089971177462849682) (lf 1108013062084804712) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5436448785) (lf 9076861041537218084932) (lf 5436448785) (lf 5436448785)) (lf 7986815033)) (node (node (lf 963870386419851398) (lf 7527046288075924013086) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543159) (lf 1044912086343483404) (lf 4362543159) (lf 4362543159)) (lf 15034138836) (lf 3195157))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 7046897703) (lf 698136016963354636) (lf 7046897703) (lf 7046897703)) (node (lf 869299194305118384) (lf 7674584207470803320854) (lf 869299194305118384) (lf 869299194305118384)) (lf 6778560549)) (node (node (lf 1171471) (lf 98965710602256) (lf 1171471) (lf 1171471)) (node (lf 131403519221931) (lf 882795697320525860) (lf 131403519221931) (lf 131403519221931)) (node (lf 630859) (lf 7305739405685070168100) (lf 630859) (lf 630859)) (lf 1135037413930401964)) (node (node (lf 3422740499) (lf 109964048269376) (lf 3422740499) (lf 3422740499)) (node (lf 103916265447573) (lf 747672307484590088) (lf 103916265447573) (lf 103916265447573)) (lf 1008921229187940496) (lf 139104664527037)) (node (node (lf 85837127663781805736280084) (lf 7527055302971760164908) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558540946620442) (lf 8560181039900245147660) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1826971) (lf 3522847))) (node (node (node (lf 79174032212100) (lf 3408249) (lf 79174032212100) (lf 79174032212100)) (node (lf 15772000427) (lf 738675560569667598) (lf 15772000427) (lf 15772000427)) (node (lf 125907840311429) (lf 828759092217905184) (lf 125907840311429) (lf 125907840311429)) (lf 7449927751)) (node (node (lf 783705509597364358) (lf 95667980976156) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 1062940781927301158) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323595) (lf 9076734923155465437220) (lf 130306155323595) (lf 130306155323595)) (lf 1108019665060905138)) (node (node (lf 99516339626131) (lf 123159664394326) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 8560036922513145774088) (lf 65424767508519) (lf 65424767508519)) (lf 16443416787) (lf 17249050817)) (node (node (lf 855771350710796430) (lf 100067235512366) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389140541) (lf 140747018076174) (lf 8389140541) (lf 8389140541)) (lf 15101305037) (lf 3473719)))) (node (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 112163608428616) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 1044916484389994516) (lf 4362592287) (lf 4362592287)) (lf 14967038111)) (node (node (lf 42333143932933) (lf 112159850332176) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577765) (lf 1062934734143586324) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 936857579513495584) (lf 40136939708425) (lf 40136939708425)) (lf 128108541542600)) (node (node (lf 44533509398541) (lf 1294366) (lf 44533509398541) (lf 44533509398541)) (node (lf 105564995961004) (lf 1044942876092203076) (lf 105564995961004) (lf 105564995961004)) (node (lf 6376005647) (lf 9002893914660080746552) (lf 6376005647) (lf 6376005647)) (lf 2023543)) (node (node (lf 10256777044239291965446) (lf 9298023790048298139676) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505322663) (lf 9076861008551869251592) (lf 135802505322663) (lf 135802505322663)) (lf 16577716439) (lf 3260681))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 126456052433063) (lf 747682759421771784) (lf 126456052433063) (lf 126456052433063)) (node (lf 96716463925156082222497824) (lf 8560172037099036901396) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1925349)) (node (node (lf 112710479126669) (lf 6715326490739862650896) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026184060967) (lf 107762541953056) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399365) (lf 1108019656671526944) (lf 14027399365) (lf 14027399365)) (lf 13429788191944845590604)) (node (node (lf 114910844559501) (lf 1425454) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325255864341) (lf 1108015261108060268) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 9003074085033454960744) (lf 53331750395977) (lf 53331750395977)) (lf 206716105719864)) (node (node (lf 253979) (lf 7822230222052832739358) (lf 253979) (lf 253979)) (node (lf 466997) (lf 7305649320498383061004) (lf 466997) (lf 466997)) (lf 778333) (lf 3211543))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 7046832165) (lf 747682759690207244) (lf 7046832165) (lf 7046832165)) (node (lf 1613893) (lf 828752495148040224) (lf 1613893) (lf 1613893)) (lf 15638241445)) (node (node (lf 2080497675) (lf 8265006115321614434320) (lf 2080497675) (lf 2080497675)) (node (lf 105015240155279) (lf 936838892849070116) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 7305793448880598712356) (lf 13758980235) (lf 13758980235)) (lf 1648378493627318318)) (node (node (lf 14161191059) (lf 123158187999296) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 891787497707929608) (lf 134702591025301) (lf 134702591025301)) (lf 14430150867) (lf 1153060608667254972)) (node (node (lf 846763051944411276) (lf 9297969755648862617644) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548443) (lf 9002947933666353479692) (lf 1548443) (lf 1548443)) (lf 999920077649821850) (lf 3211559))) (node (node (node (lf 109960827576452) (lf 3219847) (lf 109960827576452) (lf 109960827576452)) (node (lf 1417261) (lf 882790748645785614) (lf 1417261) (lf 1417261)) (node (lf 1026937276696404100) (lf 1071953475719790624) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16040927463)) (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (node (lf 3288719405) (lf 882802294390292528) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 1153049058962374692) (lf 121510062301381) (lf 121510062301381)) (lf 8389566549)) (node (node (lf 117108525670533) (lf 2064508) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 7674638242969750470664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443482325) (lf 3187075)) (node (node (lf 8191210140077751713934) (lf 138550143057966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 7231862345302922264590) (lf 4094009373) (lf 4094009373)) (lf 16980353237) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p27141 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1914377857f0b0e16bc2da85df0d461b9426f850b001201f401e4b458942127464a4993841a25823a5c7430e95142e322848f079601fc5a2801502ca2e6c5be8b8104ce142c39b89928a17142c5cb8b49034604745a94b81970a2e041308cd2970b1cdc1368b8496fb01fc5c38ccd1a3209945be4b8780fe2e1c5c4825d19b52e1e724826b170d2e6e03f8b9b1762322c1358c769763099c640873718f92d1603f83cb1af62ec402f8063046e2d145cd8e3f176e32245f78c850952363a5d8c07f07960bc41d2805d168a2e6c71f8bb71762312c7088c76976f1cdc5db8c4f1c2231f271fcbbb19023144708c11711452e6e5ad8b630e6e2d925a2c07f07962d4c091850b13261cdc5a2811d170d048e08a812302422f2a5a9ce111447224c101889c93272e6c7248b848a172e545a98b9717122d245c8849b0396264a156c7670cc21d4c36886d31a9e030415280c7055613f405a850b05320ab451185df1c7e15dc38a4a238ed21d8c3b381c51ca2191400a869b1446016402a8e589447176c727806300ce16b426986e5046e288c7258b0515c209745254e4f9cb6393c72f805d1cb1397e2ed83e9075a16b472f8a229c9f01847274e5f9c962c1472ecae1048e2bd272dc4d300c2396617886e48e931d0c3a448a39146226c0cb88929caf1d0c1fe874a9ca30fa438a87170b0e39441b34e538cfe1a62511c1c315862afc5628aa3094e288c4e58197142139461f487690ec6394c1e1877b0b5e16d47288e4d07593946350807f038a070c1c881b100ba393e1788e511c9d394e0e183c90ef2393432486e30cfe03e47298e4e9ca33944725ce4b1cae2c0a727cac315762ae453a81131c9d394e0e18e511caa394c72bc25f15bd3956569824d15d5394e09388b9118e08144774e51960a2cb457a8a85024e393e15e88969c9b1a2c3244e4b9c922b4c1328a409c93049c34b88e49c8f0d341f64e458ca2129c2324e438dca09cc1f64e4185260fb22bdc7530cc213ec28387670bbe1bbc2bd87149c7f1bbc2ef4e3d9c7a047c0828bf29c7b2e840898bb49c771c443ae4e3982b6061a71bc43903f5035631084390ee10346068800b01a938a671486269c6b17f4235850e9c671874397876e9c6306fc21280e103e137ce20e8df29c5f1c3438386489c5b100435e874e9c5718a4714c4451c4f215c42c880883f7070c0fd4e25885a18643bc876f0d0e102c2fc8e238ebe1aa40c64e1d8c323872710c273062a0bda70fc5e10c4938763bc8e1b885a1dc23e9c595107e1f4a70cc20f041223ca70bc907041a257a70ac6030ebd06363ae875f0dda19843244189831200340c64005800a000427480a49c2700b4334835d0459384644888950826077a03fc07f001201f2707c0070f071e0c3c04e0d8d5e13826e6c5a90bbd16ae03285aa9b2f0c546cb45ab8b563732705c4370ee538263488dee9c0f0e441214e0588661db2701c5870b6d380634282409bff023417280f29bfb0e543994dfb866a0fb26fcc5fd0a2537de19683a49beb00e40c54df387ee11126f8c15b036937be25984929bdb00ec00a4deb8abe177a544ca890bbd37a642688169bcf1bb43994de5896a378e34184929bc3169425984949bbf05741f647bb8f161eea048c1c70121377616c82d307d937166e284669ba7023c07a47d78d220bca3cac7d70c521e5442d47cf9ba61f3a6edc68f0ee5376634884929baf1a3c1214dd582c206ba6a6c5fb1a99374e447884e9ba305fc0bc80149b9f1bd43994dcd8d1a125a6e5c691092d36c60e08db09b9317dc2a3850e9b8f157c2c547a990e61ea23dcc7b902e936be0e08dae905b223c4164dc582ea370e40a8dc190da1ee2432c87310c936fe37687149b7b17dc2874dbb90fe20426dcc691048536de2328db590ca21cc409483d911e20f2419c7c510a11e463c888329b67356c428484390b2210a41fc78f107d36960e08da49b6318146d7c40903c936b640b884d0fb536ae2038d909a9f18146a74da98fe221ec3e34da58c0e36926d3c1c3038e03d26d2c41703c9266638083fd0e99264e4c983b31331368e3f8887b110d368613982f29b3f1a0434c46a38cb61c5c32286988d431a8431e86a29b3b1e4c4454d9b81261adc6c84d999ab6361a6cbc40708ad361e1fd8d869b2b0f9c17d4d93818a07926c8c27305691f763ee887d101d363e47280db1395363620a86cf0ec121763a1885c9b1709346334d8980ba03d26c3c7430be61c043a64d638836358a6c2cd670885360e06b8d818f221ecc0954d7f90061f1644287c49afb359c2204d7b81e207f26bcc16303f51fbe44287ee9aef156c2b84d758ab616526b9c0c7043e0ada6b8c3491ad935be1968d6d84e610341f64d6b837a17cc0eb4d698e860ef438084410e96359e6ad88029acb07940f0840f0315358e195837e90bb17cc3a640fb8cb61a6207cc0f9001e03ea405c79510151dfe3bf885d0c751fae43787ea9ac3223c3f44d5f82b600526aec1c303f9356e44288829ab320046abc88f0f9d355604982b49aa7101422b4d51881a0ac26a7c1c10192353620981e48f9710741fa81bd0602111404c880903b21e4e3c987ca9a9706f404c81d902561ec63e288850f611126306862883c707040f1444788920f34223462d837a179c1fa821103ad18ae31685bf0c55352635a83eb0bbd) (q (ReplayFast.packedGroup 6 0x18843b74e77984e33842c2865d098a11fa73accf30ec633e2150c2dd1c01064e0c982a116da03fc263807e9ce710e4738c62103f5064e0c98b6d0543318c0848c0300be0964662429185420a441f64ba79b7620720c9cce115be015c02c8055198a300c0c98025184e318c0878cd104ae33643ee8cf50e6a33dc67c845507920e3c0fb8c128fbb002400881a18b0e0d7c0c5419399c2016c671849d00aa300c02c8cc500ae315c5d38cf1007e095c1298cd919a2064c5e08c6303d61f7467b837b0e6a396c2c78cf519f2208422a886d07961f041af81a102a2309a3eec05b19c601645d3849d18c6331456f87dd1cdf115467c48178e661a1c70e47dd81fe00fc004800f07960f241b9832d071e23b420783ed0522033c18e84e3057611943ee82348327020c2768465102e203c426887d0fc61df440d80070916064c06e82349cdb0a9406784e30a12338400e84649cd70024007864d19e219441528ce10a12033a734c5a10b3a177a0eec2a103ba3332733c6750c7539960338dd89cc7014424e858f1c43396c710819c9cc3199c2c182969cbf122c0cd8e219c42208272dc6791cb3163c2454e5180ae01ea1d5c68d00b612521d4c3a907c20eaa727c04903d6066a725c0490106001a724c00d001206ba71fc0090361388643687c09c33134403f437180c2124a1b6c37107b60db26dcc0671b71385e2d1848e9c2313046d6c65d0d31277e1fb83f107e6277a6c7c4330edd06de0148077001e033a0d9c1b7002206ca38ec3bb0e3935e66bc8d8f18ca09846454d8f84ca09b462f4d7996c62d6c1318b549a4700cc113471d8782251238cc71d0c821c6236cc0130166359236bc6d90c7e1b5a690c4cd0c7134761ec87750ee134663a185ef013a38b435e828b11121f9e43787e694371c043818a1a9a1f14dc4b74cd38afa177a666c087019531de1c7838907d9304e4b08207123d2f2e0ad81b0974f19cc33a8d0e974b2e945e58ba70236304a627c08701ed312e04380f2988f021c0674c45841e2422621c1c31af2177a614c179185131064be8c3f8412247a61ec68f048930e64848201123d30d62148e20986708344844c3181ee09d404382b6985b101c216845c8feb21ec3fa4c298c02078a5f0cbe10426082448a4be1923a081c4af41e5838207925edce170426083c47e4bcb821e040c5e54bd7810e03325eac1c7038203325e9c5610ded2f4604380f4974b044408e812717492f3e13a8014979b022c2704bc78852115a5e2c2bb0dc92f0e171813506492ede029848a97630cb41f64b9b86de0f2a0b1c1630b3a15a25c2c4c90d312df6345805904812d1603d8a2d80fe01540a44a2590fe1e6a509c5750bbd284640d887d0f3126c6008801301e923be13982f09073221c2bdc87b10710a5e263802f08fd01f633087530da201f428486d31a9e0a5c3bc87630af6160c38e87150c8a26c414f86e5062e0b7437788ef156e274e562824d157126c62c183eb07be0abc01d835d0dde11fc263814d11de2b3455e8737158923be45388ed9326242214bc5091a9e0a5c2bd48839106236e70c88b9040a231a441c9b111de08044e946ef8cfe1a6a14bc3eb07d207143a9877b080e10b433085830e3a0a5c22b829f06ce0ab601c8186852f101c1ae8455055d01f633087530da21b4c6a786f90d6e1d8c3b482ad07de01f4151829307da1bc438a87170b0e0d3419686490dc619fc3458689052e1de418d86ef0b6224244a983b911b6220c5e88c8f039630e246dcc89179e072c61a488391061c8c509853d11b5220e516853d11d91bbe37783b91106268c4fd8a2511ca08cc107853d18dd220e34b8d211a46126c68e46ef942628444cd88db0a721a5c1078ca6852f1dec2d7890912a625841db8b7c80fb19843a986d1055a0fbc3698d4f0df21adc36d807d04de0f741f38273052e1b94322867f0d161c5438b858706ce1bbc5a247e99b5a08723cbc5b50ef51e3620e84408ddf1e343bc83c3127e25f44bf89530a1610843778233041e2204453879702921fa406b82d08f1b0ebc3bd85b512fe2e14441878d10ee1d045c3c69712cd2df65be878d110625fc5c2c5f30e912df643b873d12f21c8c4a94b5387ea110a43cc8870e7a1e3e3c78878968b0ebc5a2877b0b6a2d243a088770f1a220c4d9899d07ee1d2a5a4c69713452d161d78779078626c45a288830f1a21dc39e87410d2e268c4cd85b10e4626ba5a2c9b30ddf17943a446a390fa206a285c50b1692097c1298c5a8a1731745be8c7c87df174c2ee850e80fb0ab43b487630ece19843a986d10da6353c37c86b70a160abc03e83ef081a101c0a681490e2e1c743bd80550c8a161c2d785b5092a1a8c37282ef0dde2d4c5a28c5d16fb09346354b4584be2d123c5c78b10312d166308b4512cd2d4e63e8b4998e2091c63246ef8dde2d245be8b53179a2f1c1238bc296fb30a412d8c3296a7072c4844b498e6e24245a48c4703962f825a4cb7d03962e0462146ef8dde24245a48b7d03962e045a98c3c96fb2df45c0c4a112cd2df65e98b53894e259a5a4cb4903962f2c1298bc4969330b41298c308ddf1d0443b878d11061d2c3778bdb188a072c4d946ef93662d240e58bd50dde2f5a5a4cc3f18821bbe24d89688a17198415483ed0de20d4438b407d9a9e09fc15783db081a101c38b871d0ef6) (ReplayFast.packedGroup 6 0x3a5a61ec063074230f2736c2db1cd70b74742419381fe312c6688b6d00da003c7358e6d03253a5e03687390e661bb467a4e7d80ca124273bc73919e939d60228043198a315c6fec3911b71359604585de99df1cd467b4ccd8d1e3a5a625cb6d04d601b2435c73719ed208e34885a5092d1fee24c84928af315e42ef47d980b6124a3d7c87d0f5d1ef6439886a8f6f0a1c32984ed1b851e86015807a8f3f126434c479d8a4633ca33cc6190c7101b6677806d0b3f1264350431d8d0a1a620eec88f0ff60f5a0b1c7c110da1e7a036ccef1d6633bc75c8cef02c601b20b9c6430d35058e0b9805d18063b1c6628b6d1cea00fc6718e7702c63aac03841639cee19f43cd87a310fe1ffc40888250a46122c679858d0cfe0944668869b0d42192c320863f0cba196473e86e519c233c430c82e102c637f43b741739d8e01a462b8ce3198a19f401f817301fe077467b858f1cb60dec4118821109a21b43f187c1046a067c15d821583d203e20eecc6316da05cc0908cd1022a2f0407f8e771d8e01a462b8ce3198a19f473a803f0012004456f82150b1a167c245881d104621fc42688110fc605c461381dd0cf2062c1a5831d0792112c1f681fb05aa03e218ec37318960f0c11a82bb063905c6245882110da1f0440e887f0f6e054472f819d04020dcc0b88339078d08563408e7500122b7c10a81dd0f3a003c1e383c90e660d2c225864705220fb416a827c8f3b003c1c7838918960fb416a827d063a03e4358845501a9085656f8e9f18963334623860503c6114420783ca82e7318c5b68e771d8e01a462b8ce3198a19f401f800900222b7c038879b0f461e843cc879d10fe1ffc426887d10e620443db88250fc61ef43ec8e5b091633dc2c6825119a205cc6138679030e16dc0e486230bf608546b281e9032e04cc07c82bb046905ce340817306e63a7a754c45506493a7e3408e9e82e7054473b867d046a066415d825103d2334407c81331782072c0b9869b0cba196c7548ce09d8f2db473a8e7700be300c0318c570d0a338c01f8eab15be01c43d187ff104a396c2918cf719e60e4c1e383c9047e101421482e707da0d2c1988c270e6616340cdc01b02a2066c0384e759d72338c5b68cd91cea018c12a8cc49ceb336412a8cc518ae39dc01f805f1806318c08480710f461ffc4128e5b0a4639d467b4e7f8cb23a6a33cc6791cfd066e3cc887d0f7a1e6c43f87810336037c0034e218c8e1b921bcc58f06f23882762c683097a124a761c1eb180501b6677806d1d722db2760cc2717822b7c63181cb11fe078430085fb0b793afe09a8e829d7b18040f04ebb8c7e1b9275cc4d10d413a7e74f8732842f21f43de406d99de01b410b4509806a142233cc5850b0e19e46704eb786ae0f2a758c35706960fb2720cc0302022f02036c06d1d61370e35386c080db3acc0364c4f9b86119a625c389071e0a42036ce41198a0944668825519b201b407f8c630212300c75b8e6f19c633dc6258c5715be0e1c1c68291189e0b541f68451064d312e33e837b0b1e396c4118821109a21b43f187c1046a067c15d81e918953ade340825119a2095466c8adf1d723adc22884550896313c17182d507da1bd46d687329d73021c56f8389071e0a44193845107da0b5407b4eb784aa33641e483cb065a09446688adf071e0a441934eb586720d5c1ac8c2719ea15bc0a881749d6712e43504eb1978204546314eaf85b63802720ce411c020b6c756cc031d57042463145098a1211f2754c56f19e93906668812118c536b630e8770842f33bc10b8dad198a390474e864504a2334412a8cd91c821a8432584c519c2195467a8ea119f13a9e16a82931d4b023413e4ea188aa1e5a720ccf10ca63a8c6704dad8c963a4a33cc65519e90e7e37883ec87330e641cf83ec842f33bc10b86590cf21d5e341869a8cf3085c6d68ce31d3a1a1433f8cc504a2334412a8cd91cde0dcc33c46dd8da21b543ab8e408cf339dc6798cf70cf2011c75080710f4221343f186dd04691e5e3a987970e293a7632c869a9b5b19645e6c6810d3518d634184af1b590a865128070842f3a2c6718cf10542336474e8cc5042e19fc3408cf30d4e3a820b1cadf1cfa11942da86310c6a138c27681630bbe2f345e04ea3898a1a82750ccf70cfa011c73b80710f361e8c43f87ff10be20947504e6f9cde0f2210bc21719e13a8631d8721091539ee043813301ed085e73b8e9d198a19f402380710f361e8c3d087990f3a21fc3ff884d10fa21cc42f88110f0220943f187bd0fb2122c2c68e7b1d3e1ccc67b8e5b18ae0f240d98e7d087607a4311821718c53a7e320869a9cf70dcc11a82bb1cf6315c1ca8cf70d3618fc32d86e519ea33cc37486a70c7539ee2c68e7b029e05440c88c271cfe39f42dc8623098a338423284ed178200c40c381c9042a318a74ec0470d0a381c1218c57072633dc72d881b10fa1e640238e7700e10a86671825504ce331466886850542090274dc6a90da93a6621b83ec9d2f0e4c1214e958d521b92749c6850d353a462d38df09d1f1f143e84e8d84f60fb2512ca2510213a2e3418e898972124a73ec5b70b7615ac2628e7c85430a84743c2db1d0b33cc741c52318053a063428e069cff15ac2c28e7d88ce338273dc199000e07a404080df01fa300a73bc017003a006c73b4e798872))) (q (q (ReplayFast.packedGroup 6 0xacc1ee82b880db0f5c000806d00b2315c02881fd19c50f5e000806d00b202040fec6910976124a036cc5700da33120cdc13500ed06662e583d70336212a036c001009e020425d806d0332300c0fe8451826a01fa0ccc001009e02042288cf706f601b40fe8001010212ec02d807f0f4201ec09d8c27002e318c5e0815103d6066472587830f7d168634484928a1312ec02d8dd888a312ec2d183aa871f1eb43c584648713114403643798cc61422176c42f1add066e42c87fc832701645be868b05ce0bb41c440df80b23332040c081000200ac6718193198a066c66c83790b4233dc67c86a519a211541e4838f0dba037c03b46dd98ae000456f81351806318c0fb81eb123d1a96129806c8c9f1ffc3f245a180da1cd467c8cf504a60d7c668845507950de6000802b00da015c0ad81a119ea1cd467b83951d21064e00080810056338c036805906f2315c0c98cd9199a1e8467b84c70e6a338467a858706be0f1c0c58373029e398a0c9c00100b201b439b8cf704d2064c668437980da0de466c84518e6e33dc34785a71d090e8626f85128713090c0dbc38507d9058e0e580a4810301b434b808081bf015460187630f3902060b183a1198a309c0368ce3036e315c0408cf50e6a33dc67c80df03fb094c66840df99ea0004613845507920f2c1c4836f01be3384263807f02763b0206fc06d0c9e00942b78c4f1d6902060a8800100da19cc56f8e6119c200941298cd101020dcc11983c707920d641a6845508960fb463180df19e607f472f817103d63afc60182d5112d07f60cb8e9e81bf0b5c49f408180023984670802502a201b43398e6319ee254c1c4838f03fa08d43ef87e110fe21b43c087c1000e066404081e901be300c02a838d826a03d20fec001057607f467982c91806015409a835683fb01b40008e6119c205447318cf715be1a1c1c683cb08a207f21c6c06d02a2398c67b868715be0d640fec3ed0d622f120dbc001184e01b402b848119c2194401281b719ea1cd42b78cf708ce0e542d38815078e06d44368339029e1ee20dbcc2700021204670802500da19cc0fe848b103a21fc000848119c201b4328881108ce15ac23284e315be094c6688e6f071a0e1c0db8bc119f213b435285a119e107f6000848119c20094036865100ae16340fe83730e460f1c1e481b519ee0ce40a786ed102e16dc2b58dc483fb00042408ce1004a015c036867315be254c1ca838d070e33dc3908cf904a6334422a83cb06b20fb4352887f0fbe07f411a46a580da19440008adf10be204473384650d4a138c0db8bc109da33c433086dc83fb0aec00081fd19e60b246018135011a03da0fec00115be2f0c601876701c207f448f45a18cc21d4c3738714890300bc2638e508743000402c8ce300da0e8424c849d00f600bc67043a18002058c02c8ccd19ee309c0368ce30ce62b7c39a8cf51cc233841bc8c5702a2163c72f8e6306e608f41e383c9080a0d3421483ed18c60b947614379800201646668ce3072208f4121868b19e60de42d08e0a86f300040d981b5001a01dc0768e8282c733640368ce30002058c24e8ce11cc239da0b1ccd900da058c12b8cc482c700040b18c5700da015c66c819f10d50d5e03b8215801603da0dbc13b052206da0cfc3a11bad058e66c8c2719c600040a8837919ee066c66280590326058a0cdc25700d9064e671868f1cda09020b1ccd900da09a4668400180da2db41368cd90002011c73a8ce28003312c668806d16da0964662800100ce1a441368cd915be3b1c2288eb700da2db412c8cc50002019c3488c270ff62db4036826d19b2096466280011bfa315c6258cd100ce1a4412082db180636e41b98c6302a2006c0f581090332058c038400180da338c5b68259198a09b466c8c4b19a200041ab8c56800301b4671867316da12940cd858d0916208443687c1103621f43cc881d10fe204412c8cc5033e017c0c98c0300e20004240419f80da338c3398b6d094a066c2c6848b104221b43e08259198a312c668819f00023aca0cfcb6d00da338c33984a503361634245882110da1f0440d887d0f3209646628c4b19a201c407f8ead0b1a0b6c11e8373042a067a0c9c06d16da0964662800900be064c72044819c9e318a0cdc06d16da338c12c8cc504da33646258cd103360d5e1c880631d0d066e0368c570336309c5b6826d19b212043ee8cf5002209646628c4b19a22b7c4b285851bea0d2c1ab8ddd19de3b261c98e6b8d1e08fa4b2cb6d00da315c67184a50d2a134c4b28e6b0b1e33da240c48118ad3b1e1218241070a3772240cb6d00da09b466c819b184e338c2528259198a333467b8e5b104221b43e0858f0d2a2b7c4b284d30b0a00e47638241047a18f41b98481033a053c00a81870db3181436c4ec799c601b45b68259198a312c7368cd08337338c763819b1cd633da0cdc06d16da0964662805f180600242528e5b0b1e20740cd887f020220440c98bc09cd701b45b68259198a09b466c8c4b1cd63342763cb6d02a201b467184a504b233141368cd9189633446668cf71cb6163c410886d0f823ace0ce83731d0f090c11e868b1d0d39f62d28e7c9c2f1a3470b4cd39afe10fa2c4c58919a53aae2b784669d4f1ab47534c3d85ba30f274fc0d5123d39ae1c9868f048608fc02f8e6a9d2f1a1c74a4e858742) (ReplayFast.packedGroup 6 0xcd41348d1a90db19a4116486b881a364242bc0c10531213601680590f5d0eae32f822a8147020c1418021009205440e583ab014521262988d370432346c5f282b305320a0c274892a8fc7379469e47dd84be091c12d8d411a2a0bac69542a7854e089a3dfc4e911d11ebe342865f0f0b090c120822d05da08aa33ac66b04591426180889487571ea43c243358756345443e8d43066a307428486558a4634ea2c0c1410af3133403f45458cd608aa284c3ab0a12345228bc05700ed0eae19a8c1d075612ec26685111a750eae28b83ab00fe04ec3508d41189232dc5f281cb11fe09340ef8d010826103c01682268a2f126428b8d3d0a3f050403f45178932145c28cc6a11a81145e24c84a1094e34ec69b805b10d50eae01583ab1a76016c25d807a87570cd460e83ab0282144628e8d3c87570eac03f445380b201da1d5c4cd1a7a0cd41c7c51d18390cd609a805500ee0cd468a8451005a340412684d11a810cd609a805505b60d5a14cc5110ba2145a122c2ef0d1609120e7c15b07ae2f2a0acc2ef1091054e2c08578800b00041d5800502a62b7c6008a7709a230140ac8bfd01be302c39a8c09181a073c0c9884c82b3054c1d5800115be300442684d102b23012044c2990d5a0222162c4e30da10b0e19a8bd2839b09ec32441538caa054a0d0c6430da1054e00283ab0002054c56f8adb0342037c675873519d233b40e68193039f0d6422983ca839b21ec00041a199ae1cdc6758ced0ec621ea0ccc6b10113022413e415389761344672400582a62fe41d5800517f613441298c0482e319fc74a41538caa054a0b1c6530106008c143838f014d054e1d584d1000a0eac25d8870809b19643774005800a2fe41d584990002134425d84c7180a19d46008bff009a058c09d86dd114e21340ac8bfd033205645fe86dd00ae2fa45f58be7004a05c42c7815283331f74604873502a5058e5d1885710be13a440987bf109a05645fe85450c4616dc606845507961dec3b1871116d9056639b8153974e302a002c3ab09a200120a7c6230b6d0016000851d000904462738e44800b053c1d5800102b2054c25d8ce515b22b746308c55022207ac28c851f000a2efc09d889304ae07dc66b8ced086a3aa2002c1eb0222012c002414f8756000402b86dd10ae14740a781538976330a0a7c15908be015c25d8ce5177e19d4041802310e61f8c0a7825702a606d466b802b072a0684436415989762eb20abc0250222020c274816281c710cc1f640058106217c439880f102605640ab87af0f52038c00282c5058607340e7819890e7012c4394bc588aa0c9a3f1c04b03d203840d881b3029e0dcc3c487e304692f0e1ee81e4870f0e1c0da46dd80521b725e0c689092d2eb62638cde974f1d8c6064b7d887218846ae4adf89760eaa439c083004621ca437c17b02c9217e011885e8cab147400044678caa119a1d5c3ab12cd21ae017807a87572b7c00086a110de301443583ab1cc22db6605873518112b7e35084910002147434b8ce49333175431c46758cea19f467249658812078a4afc32f02c9241e30281e090e721cc42f488f804619cc42f8ba7091522162ec850e90ff18840fc487d80b2212a43dc5210a3a339a248c05b092121d626f809083a72b6c2ef41d189d211920a9c51d0a32147c6728ad915ba2efc66f8c251986020c42f804b101e204c3be87af0f5205540a9800501c6074c0e882c3058a0662439c77d101d21c66728cc304a6333a42bc85717d6041c5d6486f980a1284600486d99d21cd4675486b980a129c5ff48618cb21a6242fc4e91c892176055801490b3186c6ae4857822204745d1484d8a3a146c603484b85ba21263458240908f188c2dd40079b82001a422c95f123a080c4834837921208444b048358bce189a3cbc6610f2d20ae1ff8d4a9053100468c407d8d5201f23e5c20d0f95066e02a819a8e3b10ec38e48278e8638b240dce251c39075e0de81d683e306fc0f848158c0a364a3a8c7430ea107660de81d883b706f40ed41d5837a0752408c3b11ac507be0df81ee83db06fc0f6480d886a35ea3ffc74313311d363a1874c8e9f1d0c3a747cd901a1f323dac80d0f691ff642c88568ff7216441547ed8ffe1fb23d1c7ff0f451e2642687888f5721343d547f390de20a23d9c86f0f651fc643d87f08f0f22143c347e5910a209a375c88f0dd51ee644787b88fbf223c3f947c190da21d23dfc87310691e9e43f87a68efb21f43be46eb90e21baa31dc8610c75172e42485ca8f7321142e54787908e172a2aec8370ab9001e3c380068f0b1e14003477d8efa001a3c4c789000d1eb60e08ebc8f3b1a24247478b8c3234723c1c6151c611e062148d968e4301946f046ed80be37fa352c1c11a9905960e2816483bf07040ef41e1838207820f3c1c103cd07e60e181f883ff070c0ff41f7838607da1c4c40310b90bae0318e80833f017c7574081886638ca036c6031b190136026805317f100063528ce30102014c662804d18060004036805715be067c1c48cd9072208f407682eb05ca37541f683c7080a0f221c4c06d0d4a338c0408053071233120cfc6a519c602040298cc5000201b402b819f009a300c03b800b01ea03dc0fa82ef1c151a96000806d00ae12ec35246dd827601da352c5a509210f5e07280148573016416d82408567)) (q (ReplayFast.packedGroup 6 0x117230bc7790c2d268e2f586ff0e99266e37f83888c2f266c2028b49198a185c70e85af085a18643b788170d0e3882319c18103c5185e319854d0b7215342a58b4913361014662881b1812268c30b8a27142a27fc51584611c3a10b43b7872b0b361b9431f86af047e11e42ef823315dd268e4cd854d0a96101440d8c090dae268c4f886bd085a316422e89ab027e02843508a2117c5268e4cd854d0a961014662881b0c2e302437f8e1d085a1dbc62c872b164a117439385a70dca118409c813f1c6e18fc4f489fb1346272c38a80a101c22ea2592c6171c3a10b43b7872b0e4e166c372863f0d5e1c5423c8b250bbd266e40d899a998b0c64661c42908b932de2bb85de98c717ec4b24c4f865607720edc16f03b5266e2a5899b12dd30360768858933731644988b490a62135c62783f9181a28544cd85ef0d7a1c0405084f30ff61d42627c4d7132a283c2f88c4e981b24c4606897e98b31de421685fb0812079409f845c981b1af42f783f906560ecc3808751110e1fc410d83429693152c2a684271692303460e863708ba101c2058c5898c300b403d47fb8ff6222a62cc6d7129225bc4bf8b8712621c0410d86bd1a7e33ec62bc6690451315627085de989f1af441380a1189722243f984f2989302f40f24c27855e09dc3684a218d2e288238bc6610e2e309632386d0983b109c1e18d529837161c38c4c098a9625ba5d5c037044d2d26213813910b2247c3bc813f06320c6c09c854b0a9a30346058c0918362eac5a4896f014224c2606c54d0d41302e2fd8dae9813038449f4c078bf60792601c89701c2224a600c65f17ff00b41154bfb80ba357a5f5c15d066d2fa656c83ec973f18643b74b4580c21682233c56f08cd172e29587910b95056602f815891ff191471042df89961a62122c2df048a3502225c66b11fd09162258d15048a09645cf42df889634541228b9f05be092c68042df97ca0b7a225c245173e0b7c2258d1b168a350412e8be51a0121ee01b887a97cf187c6ae4be58cbe1bba5dfc6f1066d2eb6335803b0f092e9e0318e06974700dc334836504592db629a897c968b09145cf844b04d6346a59fc08b1c192b7e13e83ec95bb0a3c56cc6b104f9112e16f82dd0d163aec16f82dd0d160904004823f048a2e7c59f8ad91a8209b41328d2b1a020e2c1c2844a95b31bbc16f4a118c8e18fc38d48ff807611fa0cec19d0b1a125a43dc65f10930d6c11647dd8cae119225ac6830969074632b81d08f4b197c34d46b589ba1ad2257c32d074d0e3e34184af01f50b7e6a182df071e35040048e8b1a76167c28d8d3c8b3f132c35044b5896a0dc21c7c0170012002c1228b9f04b209ac1328d151a36340401d8037006634dc6248be5071e34ec28d85231a7a307416d813901ed0e3e3288245173e12ac1328d0104d6346c1368d2b04b2345459f87a50d223074763804102020a6c1aa807104521e6c3348dbb1d56351216fcd43048a2e7c59f838f17ca0b7c3ee8d010b3e350412c826d04d6129468a8d2b1a36212469d48718d061a723eec245173e1264132824b1a82345434287dd1a76019c6f147dd848a2e7c251849f1a7a384469b46558fc63b1c31e822d04560d241478ddd07da0e2c11e42df848a2e7c00c8b3f05be34ec32a8c1d00820404038879b0f4e1f746a0825904da09ac1328d151a56346c680884980ce1a4476387e385360d5411347dd848a2e7c08080830fba34041258d1500ce14843f147dd8d0609145cf80190cbe08ac13f80a709c61f7469b84e91a7a12d434e47dd895e11f232ac245173e1e946a086551a36067c68a824b1a021ebe32f87568f4b01841228b9f04b209ac68a8d1b05b61df6348824085bf09145cf8b3f0a3634f42918c1d05be350412c826d04d6099468a8d2b1a36340402f82db047a09041c2838b0c7a112e116822b06aa0a3c1f642df848a2e7c59f86551a3604e40cf8d15049609546808d2b0cbe08b4115829b051e0d241f682df08960c9232ac245173e2cfc128825d1a2a340402f87ae871f09145cf838f1a02092c68a825d1a3609946a0819f183a098469582eb18b2350c65b810903d6195416c81f7112604fc2908d3c8cab067c7008c1d00ce19521c7c245173e1e94695838f1a2a0964128877c8f4b09145cf826704da1df668d8d41053a0eaa1c7c245173e2cfc1c78d1b04d63504288c65f1d250e3e153829d0456348c31e863f06923b1c6ee800f047e09f41c583ec866b284403842a786aa0a9a122c38f097634ec1228029066a346c2688d4104a6345402c8077026230742668510871f0914014807b00fe016c02a813d071e34ea28cc05900f50e3e1c78d3c848b0cd468d877d1a7a133412280591a2a094c28c42458efa34f4266807f196e04dc60e80ff048a31645f283351a361e8403d8c49005a028c680477d866a14c43be802f098e2d123bec3351a362f9408f824518b234dc01184e90fba212460e808300921df402d851d1a751df61228c5917ca0cd468d87a100f6312401681511a020a0c3be87a5014d212619a805500f600b44248d008fbb0cd468d84bb09a234ec6a082531a2a146c28e80591a86056460e424590e234ac19a8d1b00ae1f7425d84cd09a234ec69e8d4104a6345428d851d0722350c1228c1c8fbb0cd468d8e51005a1f746804873839623d2438ceb91a82) (ReplayFast.packedGroup 6 0xac28a828514ba097c53584b51d2219fc26780fa896b296452e8a6507be174c1f485db14e20dbc2c589da86270c4c042826b14d619fc535825d0f4a2972189c0851c9e0c4c25a856d0efe09ac5428e8105de218e1288af48eff09ac3bf8b1f00761fb612e8ae08eff045c24f81628adb13041358b2689831a246f744b5862612d4275826b165912d62ee85d30a26045c143806b07be0fac15a838f829a232a189c25d062601ac7368be501090c4e042867f022e0a1c3d2831282c713b40b1431382b201ac2cf83df07d60ad42ee85d30a26051c00084eb119506ee1f485db199a15b2042c3df07d60ad42ee85d707ca174c1f485db1a92275c179831304ba09ac133838f010a2b9459981bb16310e3e1f485db14ba29ac53181bb8cbe1a1466689ea810b174c2ee8e4f0bae176c6a483eb07ca275c179831304ba09ac133838f0a2a0bdc00b83df056a0a1c08b84c10efe02142768e6f096a2c6a042c685050e232c0428ad70f5e2c6a042c287038626dc0e089870376194c3db886710d21eac6f487ed08d211940428499092628c23bfc1c115c22c7c01b84ed153a261c0e58ac48983130458f86530f6e13b424f8db6898319dc14386a70d0a130456a8b0f0cbe194c3db864910c61b9c3bf44c18d0a0fa42ed82eb199a130432f89eb8c9215b672286f68983175c24185db0b5a2b5c5528ae709da163c4f5438f87d2176c01d8ae115aa1a1432e8ccd0c921bdc07d838f09822b6c28d800086270fac1f289d705e6174c2eb85dd0bb6352472783e915920c4c22f8e8704be096c5258a430d0a197466686490dee131407d4313959228cc1438a2f07be0fac15a8e4f07ca275c17b8aa1002e17740dd81c10ba6071c0e18515148a194c3db84ed10ce21a44c389b70f5637a43f6846901ea02162f680d7057603fc0538313010a107c1fa82030c2a07c43e887c50f0e15b40eb4ac987be0fac15a8e4f07ca275c17b85dd0ba600bc0168515050a2b2409b8e919cde27ba564c1c703860fac1f289d701ea0bda4edc56f0682276a550c5dd0382174c5378a4f050e00bc015851516462a842768ac89d0f3a1c01d802f14793a1e522802d15ad397e1c88e4893af3a1c4eb8e5f1d213ab63078dc09d572b5c24f8ada9d2328f4736826b04821a145704e5f93ae3a1c736825d04be09043428a4a93af3a1c4eb8a5d04be091c5358e0114bd376e0e381c31cbd275e2e985dd1c9e00bc28a83df07d60ad47438e91050a00bc7558ad709da275c15f8ddb15a13aae017825f048e24ac2768b1f1c022bba748cae504be091c7484ea981fa2a2274fc4ed12552b264c381cb15913a4657c8e0116653a1e2e985dd038e07146f685151c9e00b41ef83eb056a3a1c519825114be0904342826b14d53a1e0e381c3050e3a1c27689d71bb603f47414ddb8bae0f946ed82409d0f29141288aef04821a141358b1e9d0b168c1d342859d0a0a145364e8585060a1c5714e839d060b0415e8af89d0717742eb85d30bb629e415f8a889d03071c0e180fc9cef03f453d4e75883e110a737ce6f09d6139c5324e6f94d213b458e4e6d9cda091c12e8a3e9cdb2b441288a3c9cbb397412f825315a1399e09b8da69cbf04dc0794e4f838a071c00a4285850a2972725c02d002938ee2ff84111c752eb63488067175939161ae8228900b02840ec47f58fea2012720c6af0bbd38ce300808f0bbd38c66d2803117c538b610888909c4b06940d480149c4316b42af85bc9c23178c2794e078e121c3c32448418862187c0d581fa8f231e444204dff8862069c0fb48338bce083c69c88330c4d37d629e860d0bce083c69c88330c51379610480db0a7a07c46f0c7cf0c55375e315812b0f6b1ed442d4dc5818a079a6e0c1f11b5f1f3c3134d3987fe02640ec48b59a7222d410288c09a73083c10489829a67155414c4b979a662e5c24f8d389b47105c3ae4d6f8b36177a68dc6071a352f8e3038d6e85170fcc180828a85f318743b742f585f20f8c17a48278bc62f8c413428b84e20a2a6cbc55b0f71364e21b87709b1b02fc6d24d7b8bf218643ba86389adf105c0f14d63882e36942828e1483c302fc0f04d5f9ac20b2a6a9c5e50ffd3536205842d0eee11726a5c271060620a26a2c05f047933e667c88869a8710b43bb845a9a831ddc3ae43bf8c3a386a10dc3f904360efc1a34d3f8cca08aa630c16718c1057e0af86f30ad134f637a8bea9a7721e41c44d378c2e19e63bc86789a57018c11e4d239b460d0a68ec0bf1b61346e20b875e9a3317bc4134d1588820f3c1a244f389ae13ca680c6610e36191c36a4cfb8cc23a6a67cc57b0ae11e263c4863a99ef17e420a86190eea10cc3af876f0ee21b146714cf5817202b400a4cf38baa144a678c66308fd33be6be874c99db1e6c0384ceb8882339e6b3874e89df135c2774cd787fa335a672c68b047d33862098ce099c71a1c0c641658ac6059241dc7cd107533862fd8c4899bf0abc66cc6650459335e1a287f1110e1d32668c4030be61adc3a74cc3880e0c546614ccf817a3692630c6f906d5316605e81de984b135c2954c0d80be0052604c6411849272e20389ca97c7222c3fe8624975305240a682af00aa31825a4c0c105692c962f587fe944f102c6624a21886a303230bc617142b101c18d89ca93f7368c1a249e99ab61ffa4e5c42d0ef2)))) (q (q (ReplayFast.packedGroup 6 0x392c000404781be05ac5248003010a051c0ce80470cb209447498af2842f085c533416b800602140a380df033a011c0b5804d148e146c52742178a3629ba0ddc51b164505ae04280df0006051c0ce80470cb205ac1288e9315e105ae06f8085028e06740238003012a146c28e804d0bba0fac2eb83e50ba6176c0e381c305e63aa204ac6591d25011e2ee81c50382174c0e38a6b14962cb459380190ce2128c02381bb042e0a0c5708ded0a1e134c58f89a1012a005401b8a9d19da36ec707816b08c5085e5358a4b165a2c9c33881bb008e128c00c85dd038a07042e981c704ba2b846f6850f09a62c7c4d089e7002a00dc10f8a9d141205bc0388a2508c506ee0e281c709d2168458f419d828e02147458a4b033a071c0e285a0833b02140a380df1d162cb45258671038e07140dd8015002e1a4458f84a904ba2b8401b8a9d10462ac40ce83731b710676021815100e21e6410b819c83773a2c0dd46a395e62bbc56884e90506279a0ddc147010a218c52540df810a051c2cf8a4b01be0fac0dd83e509661f5c17b82510efa2bd206fc1470b3e292c0428a6b03760fac0e283e5038e2c9c3df82f30b422ccc59386771496045c00c8b1f093e037a0dccccd0ee5037e02381c50386099c4078b15166e01c43cc86a301be396c2c68ab1072206e24edc1c5038200dc1ad81849043099c58a47bf828e167c0dd8b330a463a0454245a19bda1fb2260c4bf0f7d0e3e3408772866b0bcc74042c191a6142447041bb871e000c1608147010a06ec52542df8932127c2d08b2683771aa4128825d04ce2bd45708b150d1619940dd86488583000c0a3808507d60f7c157866505820b7c1c78a6b066a1a2c431433589822c9c02381170032208459b825104ce2bd458a8ba7066a2ac2410c7631671203e128826715ea333458a438f8cfe0e3a16fc1470006292c33f82de8583071c0e28ded093216841508e5314950a8624c82a1093e394c59342a18932394c58f414780060fac0e283df038e051c1608821101e37b415782a0901f12642d089d70956129440749d7948e12745224821828e02140e281c710e637b4410867290e721cc25584ad163921ce52484a714890b06042826b058219cc04242c1828e126404283eb038a0f940e38ded1042293c522849d148e1f5c51a82f7058224fa410c26b01091f5e1f583e5038e070c07e87d706e1051e042826b028d203e2608b1a8543198c15047bf8b0611e2338c125022e29a20a3c147010a203c5228a330bba174c3388a490a1e13a408f814d11d119c62598966828f29540a38a4f148e148c51a81c10a36369c52486371476259c2a48671121228ec51983eb038a0f7c0e380a1039628dc3df89f3055e00dc00a47bf8386081448f46718382070c4d389cd040a28a20a3c80f010a000c354825f04a609a451e8a3f14861994345824302b233345d38373146a294c51c86710092051c2608a470b1e396c41087c10e4a1b9c3244147946628d40828a450bba174c524850f028e1efa407c085038a071c6f6867384be28f2150c5011d35037e023848a814b1aa47264085810a2c1453081c31c9e0a845808673014a2904017802d15fe2b4c24e8263049a1dfc57e8aeb1606037c42f8e5f161a203c55486a300a23962052c26d094a096457e8aeb199a2c3402380170386029472f8aa9066b0cd472d42a19c9e005c0428b0514c221cc1508a4090e7393c0428b05005a12ec569824d1bb22baa150c1c5038e0994136825915a62bf45758ded10e61a4457f84ab1bde2c0c42f8119054126de32186d4930f07ac47948e3838a070c2d281b09197087c1574873808e01140218b0115d637f4554477f899a259a2b6c663097e11f6280847c871f0b7c00140858006167c581808509722c0474e867f0a362c22042ceb91482021457f80030b3e2c0c2548a6109d204641f7865911c6051c34f831d87d60f940e381c30cfe1a1417980fc85bf196416f408580061964262869907d60f940e381c30cfe1a143418b0905e62c042918e768007393c042800315fe00ec0178ad3148209941258b0515d60c4e32e84c50639000e0428a61160e393c1ef83eb056a17742e9845f0ca613b428a856d05122b4c01b8a93005a290422f80170382174c2ed8313071e119440988190f521e8c11486691616162c2b789a50132000a1c7c4990956127c1c78b04862700b45208225062612ac24f8b050eae2c02189c037152600b4520801708ca204c40c87a90f46000c052c1151575000e0388003062602922b6c5d30bba117c28a808514c22c1c1ef83eb056a3a7a1c7cde316010c4e0e58aba810b393c1ef83eb056a02145368313149a00b4142838e896b047c27488ca871f00ac54f81c110e62b1a189c085062609ac598431384ba2b8c32f82511d262bda143c25d149902161ef83eb056a393c0428313096a0a1c2ee85d30ada1dfc2898a4909d6047c1c7477f86260f7c1f582b51c9e02142b684b5050e17742e9877f08be13b428a81c3136e07044c383df07ca28ec102820313da278c31b845c8eff0f7c1f582b51c9e0214189856d096a0a1c0e08e87148a00e451b8a3b0236072c3bf88ac90d3097c2cf8a4a8eff08640a18e8105de39b22b6c4b5050e0704017802b0ada2a5c4398abe8adb174c2ee802f0a2a0a1c74f44b58bba174c519802f005a) (q (ReplayFast.packedGroup 6 0x70c1438b07026627ac030838d01e6143416d8bd515ee00a41258a4c93d70a1c583801914da04cc0e189eb13db0b8c07c49eb9652146c59d438d803229b401a81c5038e018400a4287808a2b8c00c8a6d0a620fac1ef82fd056202a40988286815317740e085d3038e034406580350a19011600c8a6d038a071c019801501522ca41c6801914da00cc0e081c7008a2c1c099829d0195011602a8a4d008a094457b438d8a3a2a1a054c05b149a011457b801914da14c4054829d04a22c1a022c04500be019c118ca25150d02a601985dd0382174c0e380d30a8a1432022c01914da00cc7274019812627ac54389f50032282457b4019871a2934022823113e627ac543825513ce2c5c32f801900c22ca428d89ec803327cc43d8a9f0cbe0e345268019023207140e38ded164213a456381cb00e21e6c6dd87a708ce02a459e827f1c8927ce1c68a4d15c627cc514c2651661282602f800313c70b6c4f149f393e62b8a4fac38d13ea29324f9c38d149a27ac543825d160e067c1258af6871b27ac5438093038e070c02a838d000527ae0e281c713e629345048af70a42147459d8b290d12016c24984bd1662005401689ea94170d042b78a0a941327cc526809300b2000c43e8a0893e7024c4f98a29008e019c5124a2f8d0a019c7444a2993e6282416e877d144b147459449f393e62bda504c521167527d625184ad09522ca45988635164127ce4f3824b15c6197c29089ed8dde2cea4f5c24d15c5279e57b8259166121ce525887312cd278e0e381c304b7017c07e41438382070c0a181c10386096a4ebcb2d04b22bca4d0c5f308061d3a495cb0904a22be246fcd59088523160a680f8916f2c142528b00916b2bd41648b3291572a142508a8090d3163c431c5210a3a2caa411ca85094e29fa0ddc1c5038e06ea3bec0670ef9203e401843e8faf17cc3a746a395ca099459945a187ca175c3b8458f8bba175c2e985db15062a2428d8a8089870eb41e4443d950a094c53c4143828622ac10588b68287084410188c482432aec56282531571043e0878aeb04d62bd2087c25104b22c1206fc0470012290406f8a3500be04841ef83eb021e0ad41d58e6c821f048402380df146a018402f805d0cb228fc52083eb07ca013452782f3057e2f340874121808e037c51a805f147e29041298a4a821f28e451f8a470bae0f941f485db14a60eb42d6858f06f627d2003c00702e9037e02380df148e019451c8a4100ce28fc15e83e501ae0fac178810e81bf011c06f80631472035c5198a41010a0f7c0e083e5038604840a18a3b03d622ac43481cb147a28dc4ed8457148610f4460447d93ae292a090c51d1491043e06b80850386050c51d81eb1179037e06b8a4107d60f9451f82f1057a02140a18896810b021402380df14c204540818a4100aa29ea06fc1210236043c519805514ad02160238abb14b6041408b8a7500aa28ea023c003008e037c0518084863b148c572425b916a237a0b5ca6514d6127453340a38cc600bc261847c810b011c12d802b005a028c18e80df010a097c52e8a8f02d62adc02380850236072c4b38075101d05ae72e8e0902d5096e06f87d7008d085e5328b0f157e072c1ad8a9682d7097c10b849d15b5028e18e8a6b01be011c04281c5038e16847338a85158a05ac35181051cba2b84345825b01462c545d38ab0901f070445c47d7899a01ea351ca9d005600522d0c31d008e02142d087d707d60f9417b86a28faf037c73380468d470c7459980df008e376c3be8671950a148c59345a1838a071c7258e5c8907072c54e431d81be011c0cec4cf0d41037e001819d01be0c740268b2c863b011c0e281c71c96037c241808482af12842538b1a81bf02142d0800301be011c34f819d009a056418e81c5038e0054016802b0ce2217c40987a904be29dc5478157156d19c601682168b43000c2ee85d3008e1a7c287819d009a021418e83eb038a0f7c0e38b1f09d2005401682af15c20a0c49544b58a3a2c9a18ec19d00060c740268a6a863b021402381c5038e392c12f8a5c833b0c740238085038a071c0ce8b2d002a00b4241c25f000106ee4b380750029067602381c5038e392c042804701be0c740ce85dd0ba61a7c28783eb07be0abc72781bb0d2219c410b84b500ea124a0ddc5dd0ba6143c0dd4217963e097c56b41bb842e06ec27484b500ea279c24d84a7164d06ee0dd8b1a833b05ac2d0848303fa0672338ca5d04be29aa241c483042e0a0c28d8ae48b4329a41418000866b1a14430431d81be1a1474e8002833b17742eb85d30bb6299c14181d281bf021406f819d008e1a7c18e84991cba17742eb85d30bb6378c19a431d810a0c741f580df07be067415780470bba175c2e985db0a1e39742d084bd066b0cd457845a19cba17742eb85d30bb6378c3518335848e074a18ec19d0ce2021206fc0df063a0cd428e8a56866b0fac18e85dd07be067415780df008e02142e985a10d3e143c19a84e91c9e1efc14189e700ea12d23dfc51d14ed16860e281c70936168419ac51d14fd0c760ce8085066a0c7472e479989362c7a34fc1c5038e168218ec00307be0fac0ce82af008e196418e8e7f170a0fba19ac3eb07ca0cd2338ca5f048e29722d0c02f00290676023816b838a071c725414789a21a7a06fcaf3008e02140e281c7048e) (ReplayFast.packedGroup 6 0x16402d805714e62a9c557824d03fb2ac40268523156904de09b80171d72087414281fd07220a1c24085790b661ebc0ddc499037515e603f8967028215e431a84938f322c9a143c0171d72087447181fd8bae176c558824d154e33340fe85ac850b07142eb85db038606bc558824d154e33346dc85ac843b07140e181b115620934553887d156a372c5578285047a0b6c10e42858d3e2ab443e8ab5155e12744b3828505720872142caaf156a071c0e18e4f047201d4079821d8a4629ca09bc121002e07140e18aa300ae06bc1c88ab71d72274a090c02d0031005e0908009002e00bc01680290056011c09b86470c7e190c354828504fe1b1c362828714b62adc55f86570b022b0c2748493043a1f6c6f487dd10be126434e8ac489272a3419c83410e2e2b2a143c0090052011c2c08286887b23b43df4287801200a4023802b005e10f403f8967026a124c2c7873110c60a1a21ec0090052011c015802d07be175c2e983e9087a348422a8ea117350a160908823024200240148047005600b401785810bba174c28786d707be0fa42ed8a5b156e2afc5468ac309d22b3c3a9836f0b16282c565413782420a142ee802f0ba600a40158009008e1604287802d07be0fa448e8136904700240148047005600b401785d70ba6208c4c3814100fe0c9c22a8d20930f17741ef85d70ba60fa42878639123b115436b83cb0ea60dba411c0090052011c015802f087a01fc0a08135104522ae32c86d4904717742e9850f12ce1cc414386a110450a1e0e081c314d20a1c54148238386208c0f5891d0a7e245a438c65910e11cc654b8a9b0936129c54c8a9d0cb21d5a21ec0750f5d0a1609080090052011c01685d70ba610f403f8731050a11546618d2104821ebc03f8ab709a2274a142c07f001200a4015802d005e0a1425d84cd1582369c561851d14e90a162ee83df03820fa447681431b920a123dfca2311211cc621e812100520024398804700fe174c2eb84551a422b3c3d7c1c30382220a398c63d00fe04840048029008e00bc19287310da213341f74731824200ac016818f07be175c1f285d307d20f2c1e4836f0e2208e43a983ad1a421cc42db443d824200240148047005600b401785dd0bae174c0a080750636143c21e863d0da21ebc3a98639079638ec2de47af87be0fa45cd443d824200ac01683df07d20a16142866117350a161ef83e90da22e6c70383ca8243048403d8499037601da09bc3df0ba61b5c36a86610eb904863d7843d0336048402d8059026e38643df8579115614741428af091572a141268a788f7f175c2ee85d30bb600043df81d28f5f016c02c843d033604dc09085dd0bae174c2ed80730d421ebc00081d317022b823d7c57912ce22ac25a8635849a1284578457995e60934596443d826e393c02c8eb906e7397472a8b04826f04843328019026e08aa189c43d14f50af65818af304a62cb2118c6870dc904f626486a0826f0aac023805507ca0fac02c82f1010a04f4118804d026e3a0c0398896846304f4023805507ca0fac02c82f1010a070c21e823100e6300a118ca2d008d04f6023805500b62c0c53d851d160104de1f583df175201fa090c0a30af204f40a0804700e6016402d81370cca08b41ad8120826f1a8472e8967160a2bac118849d050904862bc813d0282011c02d805900e604dc05185d30bb61994709858b02422a4454982530b3e2a72090c18f0382175c2ed81c30b7216b46cf85bd024218dc4b3816b15160a1e0e58986850b2c9c1268ada84632b5c1268b1e80330a7c69f400380060064597828504622b8c0018019165e132c514423180060064597823109962cc2118c019165e000c1188285899a2932118c00300322cbc11884b3165108c634a89e704d609b45838b1713b62a7c1188b3b0a46278c543423184622c84425868b05ba018c11f8ec915660dcc12281511cc508c60018019097e2cba001c019165e000c4b38231150e018402a82848463259c0018019165e08c4559805700ca0a165268b29094a167c598423181ae0a1c57b82311642000c0048019165e0fac1ef83e503860c4c526807f027a050458382f1056a2b1c15e854503d60a144da4313850e063c00180d700d601a41188b210c6a279a143c96704622c84001806700b22ca452684a506262cc2118c96704622934255849f16622ca43d78003001214341438af68463000c02d8b29093a08c4598400384622cc400189eb1642259c255807f149927ae0e381c5002a071c0e28ded15c608c4598802f04ca2932001c9eb000608c45988019165e07140e38141149a259c2558b211bda099457149eb84622cc400c8b2f07d607141ef81c1038e27ac09e813f149a259c2558b211bda00d428189f293d708c45988019165e27ac5908e4f005229344fac4ab12cd27ae01a850317a90e361f583df0382071c06680d100660ac2143c24b15c508c600c859f165d011624f896680330a1c5438a25008a006453680350462016c7274231949a0e3414382308a1b07140e38067002901161438a87144a011429885d30bba143400c8a6d13d627d41c68a4c93eb0fac1ef81c1038e00a409d89f38562034a1c6c045071a2b8a4f5c5310ba61774286804515c600645368bd5005229341c6c24b04ca2bdc5178b30850f0114571801914da14c42ee85d3038e))) (q (q (ReplayFast.packedGroup 6 0xa1c189884b037101be037813f0a9212cc26581bb019604e41f583df0bae0f942e98665053e3a6c36b81711c8a1d7422a831f03720bea0b8c28504da05c209fc1bb019601bc09c813f03fa199400c829f006e167c10b8ac504b209b455c8abd199a391456687351595085e11481c7038a37b40e08967043a09b42558217121108764b381c7038a37b41f581c107ca174c2ed8b1f14d62a7454282df093e072c593821d162a3914732858b166a22d417d856f131d07f60dd80cb00de04e42cf828710961a8c5c38a851cca148c08141eb92ce07ac13284ab15ad07ae4b38287163e399424f81028377032c00480190ada06ec2cf828700ce259c081849f094a2c7a0ddc0cb00de002400c8139099612cc1438103028e1a8c291816b950a099453b41478d160b7474a4103964e099456d40cb80de04e400b8a350b3e292c0b584b30a92291c0818a3d049a28fc0a382dd0195051e00b8a470a46293c3458e948207005c332829f1d36032a037c01700de28ec0378103053e0c9c0a38455159d051e2cf8143957a09b45624137828606ea081c06f0b3e040a084c10904c20954568410995da092c56a4103956e0994562406f838601bc2658103057204dc004805f00c607f400c810903d6099453b8147154907ae08481c3150a2ac40a3c1eb112504de15c810300de12cc26581371096051c0e9c1d304ca05c20e9c5dd0bae174c2ed81d3063a29da189cb1504ca2b52029c26d00a50426084811514ad051e25f81468573040c03784bf09960a1c0a3c29f064e051c1ef83e508b618dc3d74287850e2bd41258ae0850f09641328ad083772c5412c8aec828f0a7c1938665003200cc2ee83df0ba6391422a875d0dae37243d7410380de12fc26580170382174c2ed8a4b148a040c51f8257049a290c51e866500320a7c4ed8e45006628dc2c58a511466072c2b78902820701bc00b81c3028e002402f806303fa28d451c8a3303d6040c46341478966291c09b884b146a032e2918a4e80df032c037814682af28fc1268a3c828f259c438801702ad01be065896700de051c2b6803b037508761f283e9075e09b412a8af50d2236e403387211d0a12520a3c9670d2e259c43883eb07ca2c7c7328af504962b8400c829f00120c8416f8da705f5032e4b38017028e05ac03781bb019609942cf8b27093e2c7a0ddc3df0ba60fa42b685010cc6130401c86a10aae0dbc31b875d113222a434b8701166905ae4b380170b3e055e34b8a4a828f005c00c803b006e00cc0a3859f08f9051e0e0806f0b3e05ac44886970905050e136825515e9032e7558a3c8147098c1368a3c80a7292c1308ae0802f028c09080530196259c0a180590d3e0cd400b86910a3e055a00bc0a3002e050c02c80cb12ce0cd443e82b90486051c34b81718ce22cca0abc17104c6055c000417189262cb20a3c05907ca0fa40a341438196014c0518121002e15e435085808197014c0518121002e032c2bc84d10b01032e25d80a300a60484065821c826f071c0e182db01e5032e4f181370f5e133426885b3000a098c54284b51659014e051801700a6032c0b8814312cd05c602c869f07ca0fa431a8db9028f372c2d28e84828712ec09b887d16322c440a382db0285051e02c887d1632071c0e180f30287148c53e413780b206ea065c6590d0a051a029c017038e070c0658a7d00aa014c07a40cb802e028c0908579162a2bb410e83eb038a07041f281c701ae032c02b8143026e0a94531810302e20bec58c82c9115e072c00a802b152905c632c8372826f0fac1f281370641050e0a08b1302e2050c143417182822c4c18b8171050d032e00b80a3024215e458a865901960504189837389a2394a189cb13050f148458c41438276050432c8e531cfe13241f740cb843a005c55581eb07d20f941d180d7014607040e381430206298c01482a50195050e0518017024215e458a8aed07d60f940e188bf046622f409bc04d05f5028e09b805b00b2015400b80a302860c4c143858f0a462be412b8b32850f2c541438afc828704dc02d80550146005c0a1828594fa2c442918b188287175c142813700b6176c0a184cf10c21a042d6896700aa01641b98a79049e29ea051c6a902860f9409b805507d60164178805b050a175c2ed86e5046219fc2d6877f026e016402a83130286028c02d801706e618d658a8b11093a2c3a1b9c13700b60164142821d0386163c31a848503d6246a0a1c3e5026e01541f5805905e2016c0048017028601fc0a482bd06e61a740b888688d3b2bcc589824f16050af633282ab0455050e10e83e5002e0f7c22b85d7026e016c02a81c111da016400481c50ba60fa403981430c7216d4268818706e60af41898665045a218c03e836a850b015c09b421d850a087404a8ab8843b005c55e824f0492087231acaa7049e092455481211549163e578824f16011606570824915e915e62bc826304ae2b422bccad5049a2bb2143c26904a62bb2142c017157a2b141318269043b2adc0908aba83fb14145ea4053826204d40234017802e014c10e805500b2016c02b8aa7155229cc557825303f908760298137808e00a47274053802e07140e18121026e2a9402b81b1035e0e4436e8ad114ba3ae457085810002238c2c685dd0bae174c2ed81d30942014c240888f15ad04de09b801700aa) (ReplayFast.packedGroup 6 0x21c60788870944b1dec73c45379a321fec29b4a2382fa3712505c0d9084a163a504c23318d927ce6ce838893d70a2c3f387c893cf087c5eb49e39aba021c3a249db80c609024ebc6090bbd26d66ae808d0e89263e38a836a930f05dc0be8014925735fc222491d9ab2111248dcd5903e114de2f786bd0a6d23b671281fa91c71aa415848c5881a0f9c1a782ae916f024c14548b589be1d12455cd570f05223e31e8eba90e70fb413b86e490e303bc00a486983f6310c0da46f786621bda431c36906d600dc115485f8a2a12fc2894835865e0052414cd6d06621922411c60503cd208637c836e8c6f1cb431b43818c0a103c1c0831d03c60c4c260881582ee0052406c2f30fba0bda402c4dd09be09f2054c5d30bba02a428947ed9006356c0b947dd80be090a3edcd7f088d0f4618783d08fa738f45d78c7b020e2fb23dfc119175d1ebe1f68349055d1e9e19883ec8f3f14241b7479987da09dc32446a3881a1a8a3bfc27501ed1d160fd8d5d00ba03da39ac01303691cc62a98cb08e43016411e471784e610340018d71055d0dfe0c7837e8dd7036c30a81f08dbf39e411880d48dbb087c15946d9959e0bb2351c2b10d3f0d241f6469d8c4210e43b946978302079a348c35b05651a0e37186488ce70d2415b4671861237ca31bc7290c910a8630082a08a6f0274279c53709e518d613b86b48c67106c6c245a59016110a2c7c61303e1162637086b487a30fdc68c8829111a0f4440584448b0310c41f64579881e0e022b6c1970c2607ba2a2c5f31a7114261f382b68a0f0acc15b827306490b3e1678d61100113ee20781e2898b070471944c38c1a3792260c00b0db112d63058d7489670c24284449f8a6a38420e8c2131c59058e0828162804300840e8438782c20e1a24ac7450dd50af61ff82bc82e3100c0b84493804e1f72241c6691c8911f62058d4288cf00942334383882631221c0c6010c650a9e01982a686e710ac42c431f87ee35a218ec1c110290c4e0e1880c81bf0d4c06f42df80761512162c6071b450af62f88804857317c466988048553079471880ce8543078c0f280871ba10a1e0bf81e6850b100c2f987c51ab6075c6308388843b18646c7421787e60c3c21f41fd8bda34e2087c5f1021d07ae3bd80d483a7182c41a401f8fa607ba003c083003e001a0ddc31b08b906e617982f7010e30320b9c3f7134505c62f981d882d700e42c48cf0828f18140f241378d9e3852087c09b03b1042627d85070bbd040e1c183cf070103f635386de81bf05745df40cb8cca0aa4115409580ba03f2023c685008d01be0308da6808f19643cf403f8382070c00dc211041623ca00bc915040a23f2001c00300de025400b810f01be028c0238067012a005c06f86650146011c004822b04fe032c116835d06b6043c02f803f010a040c1358a9d14d62a1400d8083164e19941ef85d307d2176c291851d16662cb43548e4d0dee1d8c3ae86d109c6140405382a10f4e33b2081c095002e043c06f80a3008e017c3328009045609fc065822d06ba0d6c01f808507be174c1f485db116e2c0453d8a9314c2020c291801b161201c43548e4d0f361bdc3b187a70eba0b1405340df81be2c141328ad281bf09ac3f64017812a005c06f8a411496028c33940cb819609b41358afc8197208458240958196005c04a80a301be011c031806500ba013449581030a462c041288af0820729ec1288a78819702540518047002e0fac1f281c31d3a1a0c342867f00d20bcc2cf88c4814700cc15e4095802e02547368aeb15a6092c520406f8006014e00b85dd0ba601bc06580530cca006414f80330076143c0b9810313c6028a081c137149628fc12b8a42814701bc02980190012032c00b884b014605c40848103162609b45964109963209b459941038a422a141368a7c8147199474940538196005c08180531486028c04a8a4a80a7005c065810300a602541894053802e032c081809500a5040e0848a3d147e092452140cb80de005c2eb83e50196051c09f8102828f17741ef85d30cca006414f80331c8a00ec2878bc50eba1b5a081c15713c6040c42581710d4605ac29081ba8207055c03381031492291c28e8a34820705ac081851d0375032e2eb83e5019604fe32c804d01a72f343b940cb81a60a940658009003201bc00b813f02ad034e0658009003201bc00b80d302ae019c02f814703a606e20ddc00104ca2cb20dcc8691491034e06980cb0012006403780170bba0fac1f285d30cb20134350869b098a1a14287813305f60c7c22a8a5515d2092c57d40d38196002400c806f002e07040e380d3027e055c32c8172827f017c0a240cb80de005c0e283df07ca174c1f481c7019606e400c829f006637b4722813f02e61b5436b86430eba11540a289e30376125c2d285a3098506ee269887313ae06ec251896683772c9c12c8af082e705cc45541b9819601bc00b81c7038606e4350869b098a190c727813f0daa0c5c15280fd028906e600b81571096175c1f281b882e3292451a8521149d032e03780170c7a198c32c86650cc2393c0ab80cb0481055e1438157149504fe2ee85d30176143a065c3190196134c09f83df07ca0fa447183c907960dbc0188183028a16dc4f1872f075904fe2d98496819707ac439406f802e175c1f280cb037604fc265806f00a6)) (q (ReplayFast.packedGroup 6 0x45c3df47958c1e1e540f64b4181760052437c32f10dd2a063328bfe938b2adc085811316c126a62f285e70bc626a2385c70b17a526b65408c5e8aff15fc65b4799881a1e6200dc5e50bce17844d640178036005a331c66308f1262e1e089c482330fd41f983f71315040608c8b41176a04045b04b41820e04345a0407980b600b403c4b6b8f9e07ba08ccbf3174204645a54ab797da2adc63d4b698c1e36bc0f74b558c6e1dca34fc3550d3d038e19680e2968f182c3134a5d968e2da45aa824d04ca29725b4cb4704da095c52e4b5596d609646604b47968e2d54124826114b92d56683824b17112d1e66d8cc704aa2dba0e8c62303a22f6c44e479f8b4e07ea01ac40d006a00e43cf4117968e2ed408b8b60968f047c0928b40967b0f9c1ee836e8f7f31ec3df8b5894d7017402f8a6a951320d41f646458c8a18f438a48bd87ee2a245244307917a0c4418348bd917a0c144604307860e26ea0a3c0bf028d2cee0b983f71b092ce6307841f166f18a43e781f08c8f103c0e086471d4a1e9a59ac4251d5927161dc89c49667188c5f08893041622724c7c60f083e3702334c669131d2cc63fe862a8e6b003c39a4b2f8c020e0a0ddc42d080e06ea596c2c519f6346a595c2b5006e3362581c5ff1c5e1d723ebc4030f8a356c0b887d701262c0a568c70315a12ca61f6838505e12c9e30081e4845f199411741af87360fb2079c0f3035d2c66009833317d10e6e1cd8b1895c7106c571411b82462d1c08d8b7e822b2f7c08a8b989537002c54d40f58016002407a4acb95962952591c02d00ed03ce009801101e52c861248000963f30ac61b824d18452c766078bfd049a305a58dc61d1b252c660b08b178dea0cda0edc3fb0bda076a58acd670f1923b630f88ec9047104c41142878c02104c06182869627079c5d182ae868b0fc41a24b1187ee1d3a45ac5d511691d461fe8750961f2f8c718818a826f105409b46f18de21a0a408c41507d91fd640883b10fea2b6a578c3fb15e12c366cc8803077a111a585c4dd04612b8e1d88ae295a30fec5688ae096133a3c5054a7d94fa1d7a583c013002203da582c7031aed29f63628a7c96071adc1594b018842313a57fcac90eb52bf6195834295f7155465840cd8026033257cc30912570fd44954af795c23674592433f867e1692568c16f15a12bd66418af381aa0b8c5be4a478866291a543c431150d2bc66cc880315df0ef4221433f88060cfa54cc2e915312bb611b82f095d70ccc1f64ae984e63644158803315cf197c11647cd8f9a22346c34ae59b321f4219fc7c51ab635ac19f838895c720443fa843e95c30fec2f6816f03ad2b6e20d844295af100c2f987c51ab62b5a2b6c4230ad92b6638089f295af05c46cd874e95ab39ac672877295a709946944675807619d222cc429062a1162568cda906892b2e006801100ed2b2615a82b1006621b2540ca8119152b1e019803106cd2a162088a8508b52ade0868b588d071b843414a51956e29440674ac18012061a431c41110c61d8255fce3915412af61b5803706d12ae617b82f300be2f4255bc00f0012033a55ac4110e2217fc3b04ab196fa10d4558845c956717f428a85d90b152ac617180d4955f2a840168366955b15e42db4aab8f861512554c25716f51d2e20d843e85030a043a54aa78c8e190c3994225844a0db2552cd930eda1874347c68f0e652a8e30e877295430d9c334822a953f190c36941a7834e068c00a46eb88461baa121c2f705e21a2c1214a4b8646292a54ec5fd1bd52a6e00480f6950b2a141624a99811a2b6254bc6031c2a1b0c53e4a238c0a103c5114a958ace177a549c3f3088920562bc831d881e0704302831d0982205427d4a919102268a334c3670cd20daa2c0c32d0b01218e1b4866510c52a3e20089a2900b20141f64a8d8d7a32e20d7c05d035d172602a80768b2b1844416883d0a5617242ca4a899ace11121d3c32d074d2a1e30f81ab03fd27ce4f9854494bb2dd45b4826316ed19fe52e8b5b18da0964645438f8cfe0e3a542c35f17c52a0e6bf844294c71c8c2ad801f8c26007a28bc51714c601641d642a58c0e36941528760950309346364a7f80aa01641784a7d9cf2338c06a4a7b814a0bc253cc40d0d460ac42e9835d0ec1294e206821f14a529de201810e94e7100c6b54a7181b23052537cba70fba07da536c49d172529ae19683a286fb100c1be4a6983f601746ae4a67881a05f406181de94cb01dc531802b03bd298e014807681a71bbc0694a618f8a05c252fca5f04c2095462d4a5f96ae09245aa4a5d94ba095c12a8b6294bb31c41368b5694b70d3c1f6435780aa0d5a52ccd0d16f609846654a5784c6316a52ac0570369294e01482ae94a300340da4a4f85ee0bc43458a4d80b2090a414c02b06d9208621b88288d2f10d46b643a783560e9a1eac6010d2d0df66b5838902ce2082165c2cb07aa0df2525c77b190529261fb874c948f1cbc3b94509881a14241b34a458dc6382a521c55517e520a637186e1105124ae495810e86ff0ca41bf4a41886e1b8c1798a3f8d1e1a7251ec6c50d96192251cc2b70ea60db251bc6db0e3e1a7251ac4451002355c37545cf8b9e176428a4a338b9a33ca518c27707d91fb61fb87ed0889208e0648822945f200c22247d59b021f52516c42503e128a60e2832f1ad9) (ReplayFast.packedGroup 6 0x13444224b6b8c062daa594c3f517b918d636386348a2f00a428b486994d221a258cc42f16512c4e0e28b18954b104c5894a51886e2a92331c73514a111ee331847a934b103c4d2444b853e112a59cc20b1671263e105898e95c70fc45714a7d882a29f26f6c6a10cd937ae30e8e0b0d6a33ea6f2c61d19f61dba6f1c61d1bb7102c2168dd98eee35dc5d74d3f883e34fa6e5c77b01012fee7388bfb16f932e665c86269aab1dd46aa4b49882a1b3c5a44ce38826338a541c0930be22a0a6e4c3b106560d125eacd8b18e5246e1fa841f0c1e2f542228107123520ae18180dd105537161fd810e9b8318643b84db788aa31d25d2c5eb0dfe2e926d7c5e50416317e1fb83bd18be1ffa6d5cdb3168d10fe180843e94c7065c5314d058c1a189a5c1c5e50c4d2de63ba82c483cf181c0f34a2d8c1e08245164b7196e22de4682824b17052de612e824716f1369e31b8e0491cb14e44724b6d8a7a229a53dc62316da25ba17bca7b05ed237e46f81ee9b4708342f8809b1505367630d8aec923b107c184891d1459366e308853b090a14b235ac27b0d69366620e8cc713ed31263108c489b1f1af46734d85886a35a26c0c3010f1935fe5928d7d9b66387a6bbc7b10edd2fee0728bfa9aeb357453482a09ae3182c6214cfb8e561c9c3244ce787ee339c22240a584e633ec18b82f11b2202941574d6b8c321de4216876e9ad3186c42c8bfb03f5355630c85f90ede1ec43b8483b8e020ef45d245ed8bda05bc41d4d49810e00c45fd4d439aba2a061ec81e485bf0b7c54082988fb70c3c3ed8d388f631a1c711410d995e2fd40868b64825304a43d881d898871784313400794e6001c0b84b538872310a576c5f70a9618e255bc60f156d28be34582dd036e08fa507c0e30e6528362ad85eb16a5277650789dd0d7a2832224c53d0891044e20f83f5041a179c0ec87c5022628ba563c42f04e60cb41768a29038e0fac563801514d62bb2551c42d15450f761f383dd06cd2d060578b4090bb02dc42e49ef861627ba052c66501492d5e0068e3e96872d0c5ab8b6304a231c25abc26b04a62d5a69fc30f152534b61fa8ada9a43107c2614cc18bca3302683c0ed086a33ee139831705ed33e630c876a99e710cc3b84cf18c422eba5c6c427171933be1e18df699db10a418a8da099c702f41574cdb878611f25d7c7771c352e361e184ae96b72d6c6344b73870e0fb23b6c26d04c62dca329c42d0ed912b63298bae894312842568b8c91df101c4774c0d81da30325dcc4e909ce2ee266cc41d088933563bb813696f732545bd8ca891df23bc0c98780999b356c3a447d58faa07c2665c31511dd33262048456998f03b45be4cc187ee38a25eac5e707ea2f525c7c4a5171d32e67138442996f14d43144c998c4a27a64f488509057179c107882a98fb17f42c54c6d8786116a582c5ed160920ee570883b0ae116961de870107ee1ffc66b888d079e1692630c0bf07a9317e6b38e7483cf105c0f34c23880a308a62dc77b1a59078630281e0989f1bfc61b4b7199aa33241288b70989310e43a24c3787ee33ba615c3fd1afa2c92611c32d07860daa1d1c32d0786109c1d14c178a6a209a5adcb67049631d252fca5f16b5305618a8daa97cf10ac5f348ef885223ba3f4c61d0bbd009e01387e8981f183c2118ab6981b10d46ae4a6d895629b2598c319183915be598888a88bb101422e44eb89d63262234c56f08d10e2e1028908836f0e2c0db4bdb8d521ab417b49b78c7a26da422c0590f41008e32980228993132432e8e52896f00ec2868bac896312c42484079896e050403c402380462112424c037109122965ed81d111492ff64f1811697d300cc14e8133188d21162768464802f005c4224be18812077a360c6a705121b025efc5fd110b22142c54bdd841a043a5eac41f0c1e38aa5e6c42f16a92f1e06d853d16712b6e1db8ada978b186c21581fa8fd3195c3f44873881a35b44394a5994b209541248b72977f02fc14c4bb78cfa2eda5d7c4ed004636dc3db4b5b98be31b41258b5a943f1024593453f943e239429f88e8943f150c2a08a1e975325bc49880a112111fa63f4846895830044560475b88161d6a339c40d07ce19ca5d2c87914912e86713862a973710dc3b648b98bce22e235ac6c30d692dae364870d0ec12bbe1f88aee96a72c943828cf8966b0fec0eb47d380be3802152c4150549196e5d287d289830704260458984f616221ffc65b1d250fae1f580030d6e0f7c15a41cf80ba073a15cc3ff05712a0e1fa8a8303b1036606c8b34850b0a140b883e71aa92d2e20f8b52945b03645164ab796d618a2089c60f0f861f146ab885103e2044c31443658c0e2f8c1b28b98938b2adc4e28b4b024a2fca23dc03508f52e66208876097271af45ee436987c20f641b44b898c562e1e7138446970b004c00680ce96ff0cc45e94b7b89da2ed24f3c40d0562279c15a4b778c0e1d825bac4d308da19225b7c405178d023604683ec865f0034197817b15410f5620783d490df158c4374b4396b231f412c8c6a8e170cc4385458183861602225c44b053a0a624d2c98703c5239e1fa81d88f7f178c2f088e68553181c6d280870551049e32d865f06d1048e2f385e30bc2269201ac03b006904761ff830b0571046e2088e070ec1045e08b811b024604740938b42822f))))) (q (q (q (ReplayFast.packedGroup 6 0x11a63dc8a9088cf10cc6aa4451880a2ec21ffc0dd01b626f214ac2950d3d0e7e43881fe873b34a45ce82551a250e5e1db83b312890d8e6428c8b093a321a0c3c3f70c662922083c85d17860242079c0f3020d033601880cd030d0cd630d81a703f50bae3a383390e021c6464642a98ef632c2153c41705510a26216840b0c063762122c015030a062c0588b26847b104c0f2422987c23652113c437062e368210acccf1b1a26dc68d419f8cc21aac324419d873e1d720cdc94d124e0c0449a419398d6092c5ac41638bca183429c8c98824b17d42dc4121826a2df2088c2331abd04362078146820f2ee45d940fb814227ac15e40f396f62ee427540cb94b2343466e824b1715029e65a824d18e902362f2844881070f046274079881a038a033cd1f1a4e129c6924059886e370202ac887111a1fc44058d1480870ef41fb831f1cae0f3c4fd4033877a30da016c6030ec1008e6728e6b0ed5008610f883480330e741cb83ec801f015464d80211966003c24c849d094e12ac6518caf16ca00646408e6500f22f5200cc0211966015464d800f09562d9424e8ca300b61264053400f801e091400c802316c900660198c73004232cc566826b04da09946408c8f0032319a011c00f048a010c0168022806700846598259049a094c5b28c6702423202016c021196600b4640803318e609641268b650242319a019c02d190200846598acd00b2006443e8c6704ca2d92016c02119662b34135825304be09a45b28c7318ce323c01680cb0325003e0108cb300aa326c0078c8104d6094c12f826916ca31cc6338c8f00662eec0b184ad17ea056465d403380862b3415381930045003e02180211966003c6398259049a2d94633802d097613340cd866f1945003e02180211966003c633826516ca21f4011c4bb099a146465d400f8086016402a8c9b004232cc3288acd001e212c65d86a70caa00cc5dd802309da204c6f488651b861afc13f836280b300846598c8f02221932007c02119662b34007800900be01640338bf516ca328c1368c8f0fc6020c147863a81071f8c113822b069218f431f8ddd047e09f40db40198cca0a7c00c8229001600241aa83491d8e3774321827d036e08f2021c04316ca00846598acd01063204136825904ca323c6398c671cca328c0798cbb0f0a0234007800919ca1f8c56e81b681e72b34291851b17ea32bc16d813900be085432a408d804232cc16e825918e5020e0218b6500421ce2021c08d19460084659804318ce097c0414043808628ba053c25f00f600b4633408d896e010e0218c67005a0234651805b00f502360108cb304a6020e640807f08a20504337404390da00860108eb916c900860108c73155e197c3ab8ca30cbe167c65786ef0085011e02e808d01e5010e28d8cba8043167c6578021008e010c6478b6504c214446334047995e2d94092810d033e3202021c02116ca0bac628804300aa326c25484b918420094038879b1b76119c1ff402180aa326c25c8c21004a2b344268c6709ce2eec07d8bf50106067465784e9020e11a4640887d197600840538289048a0cd425e8482804313a432b87ab0f52219c40986c10042011c122446985fa052470c40fb89ce2eec02a8c9b159a2134633865700b21a1425c8c21033e05646408cbb0fa632bc2678861048a13b43db88671bd203ec2348cbe8fa7146c3e944e78052139a3e9cec51945139e02c84d100f512e62cf8caf09721f4c3be84e717e912e625c8bdd16c90ffe1ff8cbe897312e443d8c6715ce2fd40cf8baa95cf32bc5738bab84ba3202573c2dd0a4232ea25cc6a115ce12e46514ae795ce1f4c5d54ae797ba2d945738c8e9757132c3374ae7959a09841338c67190200dc1d58ae705b20d3c6b64aaf8496319a3c2c26b1096320202acea319660154647878504da098c12b8b6518ce28be7028c728f0b01546478ea31966131c326405580aa3204566878518e62abc633803b0cd61f8c5d686550456328c02f828f17ea18ee517863a955f1e14639802f16ca3a8c1328cb28a33328c28d8cae805f00bc26385188f0b3a8c65987851b1521b61268cb28f0b00ec02a8c811d4632cc12c8b65098e114403d851f17ea016c557466f8cde32ba25bce6518e501563c28c6710da131c25b8bf500aa00ec03d408d81ee07cc046486d90da2d92557cca30a3a32ba25bc4b718ce1e16751825f196512de335803b159a21b45b28aaf00b212dc3c28ca30d1618ea557cea31966094c639486d9d461ce61358cb28cdf14745fa463b8a4632ea273c51d1945120e2918ca286c7139c31d8cbf0906315c1b18351191e2abc326c26d16c918ee33786510df618ea273cba3175632fc1ad8739191d044643e8cbb191e098c633802d0242091426384cd193632bc2738739197e2e8c436836306a23084557802504fe04446da864c89f3022c27c8e0c96ef2f8c2c38b7890f3179438088790ffd2a0620b8b76942707e40fb85cd150113fe27f84f51425382600680090369381601685189c03071467a83ea95d71be455940a5885e09cc1788237082a029467a81c515d5029620a842f04e60fac6fd80a49bfb0fd47144def877a32e2415c53d10552d4e3108b5294c7108c5314b0582de2c1234bc1c30d2d11a601284688c9b19346e14a6d894e29b222cc40708b133be2138cee97bb) (q (ReplayFast.packedGroup 6 0x28e3038da50162269424682a501f2028c658829197ee147465240a38c3a181c6d280b1134a12342d685650146291c3b982910f2e0aac1e48368852318743b983e307c2369420981c106ca0a4415840a3854a2f8c0e0876901463a5443983531501028e6d2838f0d160c9428580a306c92ba631180f714251efe6a7861d03822b3450d877b0c0e1efa06fc0df1461231e20c8e7291831c9c58a8337146233ea3dfcae9002500de15a82b3006e2f3a20cc18f030218740e08047164e353c3df88c10c0e36942d38e69167e1dcc20c8b69118d23063df86230ef6231c0408b69083e2302593c6230b4e39e432a877a962b18f4320863f066e390a566cb0f0ef6286a557c60f166d0a4614884370649060655786070c3a07040238acd0abe06042ef8d4f162a369229fc623072e0f142d885570a7e322258ac61d0c46154c29e8b3f148e2be61cb83c519112b3655786070c3a07045668ae91a9e004c5874ae98d8a28465088a8095cf0c2449f4acd955e0a9429e8acc854b2f8c0bb8e311b4a070413984371ada0d4c54082a50d962b7e41081b8959b011c56686231a9e154c07c8add87fe2fca566c655155d1abe357808f09c1286e0408acd072f286c1cb894c95a308c43b84a1b872e286a39bc737194d2b3604083c519212abe6a78a65808e188c29e8a1294370ef44a14a0782b227ea501ca1b140e1bfc5014a138ef61cc246ec5ad1c42176442f48c987820c1422348c19182237446c8535181d230e46188c102e623224fdc32d075927ae36686c70c910d3e1a7801491d3284c1ce416b8a1e05ac289487586a220422b8c6ff0ae11ed626684bf00790e7e5cb8a6d171e34ba0c5c435073d04be31587b5025d002e005818a869f2f3c43a42878ba20242009c0130ace3152122c333102106a630f84351aba07ec0d2887082bf33947358aa2822b04fc5744047808e229a07bc53511d1011e0238c3e8187183429a8e1e808f070c30f88411552104c6a78047086a09cc6ae81fb01de27ec71280c314ce077c01b82b707da30245f54047914e2aa40d487ad12fe2aa40d48d4f0c3e19bc21581fb034a29a45f384131082070c31180f713c62f84687815f14ca011c1a981150dfe25ca07bc42b14d2104c07b89e3001609145f041a9955e2aa46a784131082187c0e1889d113e226c2f181a9087219547398a691aea22a445082871132011c4f1860d0a6a077c1a78c310d6e35f45884287887235d4450865513d622a20d4c8411136104c30f8d5d03f20a1c1f181a50352228456680151c62030c53388a903be2264382816706560ec466b4acd816202442e8823c955f2aa41098b7d1a9e25642f185411082104c30f81c3087219547398a691aea258c4ad86ff155e278c02381df069e18346188e1f0d6e33344284aaf92c61a3c4a24287850e1f8a554cc45114d2a9663b8dce95231a0c55c4a6b89ee154a4afc60710da0c54139895e82bb004c0ae8ade92bf181c552480f8eea04da0fec3bd03fa2b443e283cf101d0bc64af82f094c714f4315497792ee084c4ae46f586560ecc568468f8c1a35fa1ccc3990dea1a3a530c3fb03b113c623084f094b311bc14c477f94d61dfa4f4c9e9089128be2f286291b663462142c7c505091f4653087d0942709b45544a0f94be19fc32f80d28a2317ec2884673881a0c9415a42cf8ce621ca018c413006103ce0798b7a842f0c2420e8271059e085a48dca2905da06d2317ce091511078e33785b682bf1d142608552823f11ac2dd41138f4e283a082c1131236041408f8b3880671c04019408798c6302c2fd81c10c3238746b5867909f218bc0af85de806317ec60381e3006210c419a808710b127ee5f18d491b4927ae382832b0762335c0b389e303bd1fee3fd849e937b10546aa495f82c2018c0da468d81f22fda165c7df1ac2106c1828233059516ae34685aa917b17fc71787588b57125c2d5806110fd21ee2ff875d0eb20f6c36486c30c6e369c5e9868290db102c6a0486787ea080c0cb861311bd219621987290ee51bde2b286f6831b1dc42d083d9031a177c355875e8f6f1a742af86210f6e21fa430c41d15f11eae215861f0f562f9a0ffc61f1c4a07fa062c3f115b502ce05980c500291ec63b187b0909b10e45fd48138762061a3f1c61f0abe18040e081f91a86359471243d59b6235244b24379882631620c0c55f0c0216c43888ab503020f541bc858a8fa718742af84391c4a1a740ff87b78b5a16c45a247ad8c3e2f9c2158da517c61eae6a481fa8f53183460b476b8ed639ca1d3c4390e5e0e9a3cdcd1906022c523c2c567034a05dc4af476b8b4e39e23abca1307af03a41eb41078e7210c430081f71aba068c2ea885d020e1a1239cc0e91bfd1bbe2f28dab0ffd1b06310866e8d7f18cc5be46a78bfe376a352c62105111a166e887ac8c6703a4319466f881210ac6ba465782ce0782081c233020519567398da517c635245be462f8c5e17ec4b28c0b0382387427c81528ca32f142d38d6a8c9b1374324463b9af61dd46b1463381ca37440f045198e2201b2288c4130d4a02c40f180c31b0913b61018a6289d707040f181e5167e054a1f2c3e507be3552274c41509cf10dc6aa44bd9086202225cc1fb096f17ec20986a51a92078a256c7030bd912ae20b8d54814b0c5c05244a787ee39d2241c6ff1179) (ReplayFast.packedGroup 6 0x3e40318bf68147011c02886230a7a1cc2028c02111c201440918061008e188c3bd853f156a14f407e85b10aae2b0a028c02111c2187409182730576018420680a3008e1634311877b0a7e14f42a980df09322b0c07e8ca901c603344108050819b1034110870f0a0e0f24066836c81bf188c023802101be15543bd861d024601840878ac3192a03f40c088211c16367c2d18ca7193e127450b418184421c3c6f64123804223840108623008e018429e862b109e355c1928915145a24da06fc543142d018e06d80dd1375008606f80631636011c010806301be0184567812306a602d641084e304e6103411086cd056204ac15b80b518d21264567858d05c20b745448c75091a32945db881d1b76124c64e80a709922d6a095c40d1ae5048e09580df80c60184311877b0a7e188c03080630ef60084023855301ee2b0c06f80fd8c3a1b14365882119f6382a06fc0210c1a028c45c804700c2018c07b862910b6202c42887c50c46154c3bd861d0576163455a8ca90b7a126406f80519c1632ac2d385a3189a327c02886770916207c3de80fc81bf103421b827315861e9c07186830ec608840078273081a0adc6a8809305fa0b74473844718de0ddc45940638146008445c80470246018c09b83530b6202043b5836480c7028c01088b9008e188c030877b02461b3c55a83250c1a189c42d880b01f201b438781050e121874301840d0b7a037c1968a470866060472684dd14620e3c42f85db018e0d3c28680630b59060619683ad074a063c1d78181060d037e45c860d0c4e216c40580df1a5a2242192c1c306490d4e31188e515f5048e0108047024601840108623008e154c07b8ac3064a03e46018bf2864b18743bd843916fa39cc4f18a690e8a2c1c54d859d179e023c2ef87550ce504ae02380210247188c2a980f71961043e23c866708f504163b1810e8043008403081050a32011c2d884a6820b0084030810514ca1c4455a86c50d96187467d8e0b0dee1a0a082c0470c46041407c853d0aa62b72082c61f038600842af806116fa041455a85ff0d8a1b2c54d85df19f6023c3e941058c46028c5be8061081a1dec73c80d50e562a6c5eb832506a500861d38021008e048c2f3810500c2130c29e862b10a2356c29f812a8987008402381230bce041426188510f8a2ca448b44c38bce04144e685410c550e9e02381230bce041401083f5074e130c48743a7808e0aa640487fd14c504ae4e7817313a90086091853d0bce011c22488510f8a18b44738093055201840b3862304e6070c2068b7d054a035c07880ef00420abc17e82e301aa04ac3bd42a9808e048c1fa85e70892216c40584c310822b6c4fb412d9c4a39ca091c0a3008e048c4d585e1178e2612091c12300c2188c096843504e6070c2068b7d054a28a407880ef10e2008406382af056e0b8c36781ea825b183403080a3008e0aa44d58c4310b6202c22383af076e0e9c4a941238146011c0918bc7130a011c05181230892018420681c310b6202c2f6843504e61e9c311853d0aa61a5c42a87b30146011c5be80d701e203bc010800114261da4223826102591da617e8a41147a279a095c85b101621543d9840d088e04ac1d78093147117b6030840d0146011c1548447075e17b42c084310efe2a1a2f6c3b712a514fe036870f0e121592154c3091321046e301811a821f18d467d40618552011c0518061021e224429f88510f8a2b84475453f8c1a011c62188ea821f235c030c0610b6214fc08780470bda179c22488510f8a2b844ad45ed8146043c4ce456f8bc22b843e288510c4e1c0c2e285ec8a7f2814087c53d021d130e1848cd8821f01840518047021e130c29f85b10bce041422488510f8a2b8448c453f8bce041448844c389860fc41de8ba10a7d15963418dea8a7f39d44c244c39a422602087c10f055316c4030410f808e0aa42f3844910a21f1442d880b09862b84062810e89870aa42f380470892216c4058d2d1082250a1b8c56f13350aa603085b10552028c02389ab0bc2112442d880b018a21044a942a981462652087c84112a10186030889d00c2239405180611172011c087860f083e18a442d880b15de22e4307841f11620fd41e08cb8821f018444980470c46155429f40618a7a10642af86230146159402387bf0ed2183c15483710bce18a442887c5021e0fec6e281d90126036c3ca818f0bfe157c30e855515862fcc2ef8dd315f22564030872f0d9e2372087c7690c1e011c05186230832157c3df82a906e2179c31488510f8a130c1e6810f03b2280404986cf00da160c69943718c1e188c06d84c30c561094211884f131a265c6ab861d148e1cbc0f685550dc6063c5f983710b591efe69087698aca247a3b2c5e70209159602386230aaa14f429fc84115f1129e29e82a98c4615541544307860e111a20cc6230b790e3e0e28a94869f0d3c05a801486cb183406f8627109e214442d8d571ab6202c4618365076e129c3c188d486cb1e0c468435384623a54155c27705690a961398e98847b107c577418196d2107c21288d08147028c0e0861d0abe18042ef80471a9e15e411e8b3f148e14fa06fc8d9119e22fc058c0e1131d028e20c81810c3a104c0e080470c46231c6a785530b7a1efc574860717c6028c3d8872f0e4e1cac2cd818d147a046c3b280df1501))) (q (q (ReplayFast.packedGroup 6 0x83c3b245178a7a03da1b0c36114b51436106886088a3109c228433588620cd2030c3f100c1141e0148978899f0c545b7429581fe0a52264c78104e610a418a83eb080e1eba261c41f11bd129e106892a891708343ed447b840e2472229c40d158d0e060e08380889f106c6cc444d9a5a23ca1dfc5e507ee32e2061c5e707ea32e2010ca7b0041027e0708eac812f05c44d0809f012e1ae435d8788804325bc49f80c30042178c0708b388043008448f43a584ea09dc27040c393f2030c01083a5138e37843c143a5818600842f1860d0c52213c6ab87831391033621280cc872328bc68c86bd0b8e312a1bdc5e30bc225aa19bc301126100864b7802101860dec19b8923059e250219bc021018625841bd83370bc6183465b884f10b620b440582b1071a249c49980c50ce2249405588948043030c4b0837b00420cda1c6c41d06022a4a1bdc37b12dd0e161f98ada866f178c3068cb7109e20b4158885b10160cda1bdc5e30186183465b884f105a0ac442d880b0caa0d964b0833792a634b448440218386188c01040ad817202b409642b18c3e291c54386db066d0086158802082eb1d0c0de84d70c1a178c1b88cb7109e21443dc87c51ab605c453987ff0712027c0aa81750df61eec2ae435787e63602061c9610416247c4b08213106e210432a80c30052225c44d8895113e22a41db8356818739cc0d2861f087229a45be8961106e1954420803f0c4602ac072885d072e0f1434283650562030c4b5868f128d030e1bd8d1906ae222c49d87fd01850ac673981a50c3e10e4055884108261dec158437b86a624b21b2c7190c46252c4ba870318b50d5e1fb879a86a705cc6d980c2850f180430f87e3016e350a055c61f0f0a0a1c05b80ab07ae38940fc42878c3e1e140be87571c4a0f5c143433781ae04520bec40f02fa077a17cc9f906062792167c60d145d0a1e6ae83e3050e350a142c4b3061e2762120c98703cd08b60d5872f0f6d042e001822d07d500a601488a6808f356c02340c985c211546538c6f04a631ea023ccd105090026203861d02be291c397868b13b6090402386e5171a00241b2404782161b92014c0210052330c02340b59046032405a41a99a36181c0d442b18ede23043b84047804200a402383be838f1db45ce41a9833a28f208ac60d1849011e023802101f210ac30f81c3160e00a4203808501021dbc39586a9118210ac0e1840708b6278c167410b84ee238a063c6231c42063c55b4047804200a40238be706a5021611882f880df1bd44b9404f8c3a1d8c2d64029804200a42148315080e011c30e804f0e5e307408a806f07d22aec0428ac50a2e09ac51d406f804200a418a804f0c3a291c60e8429080e1e0408a884104e6011c6fd8b19036e1a0c05182b117a1013e027861d004200a4214831504e6101c023878103520cdc0e385db038a2aec0428ab9018e1d8c00a8a7f1476042c53a806f00ba16b219bc407062a10a43c081a904e60cdc351869f0f4e1b3454882ae866f0f1c3c041a984e6070c0d480c70f5e0f1a027c0210c3a00a4214831504e6101c02386230aa60a540278a4708a237ec34180a30f020d5c42081b717a20454158ca7f1685013e010840700520c5414a82a50a7a188c2a982730576011c2c6878105620d5c4d88385189a0e340078aa305de31bc027837b0cf608d43f087c10e4a1b9c3748337069a32b21c6c4290ec61cac406438580ba37521abc315186a23bc4e242b18f0210a418a8273148206a41588a5314de0942158c315080e0e7214ac003010a08b635b838c82031c0c4e84029820200842038295084e115c01482b1008e1874523872f022e1df41c283910d1616b411686e4852b008401481010562011c0af8116845b176c5184117899a132c5a1410180520ac40108047089e1154080861d0e5e291c08b884b10fa1a2c00481ad0dca12bc31f84cb0459045e397861d141e0ea40d68116820311540af8100849f1cbc677422d845a35e208bc4cf1646095a080c4cd099619fa014c021008e00a407c861f08560d5c4f18841022e351422a8a0e80530084023853d0202196c4e28c7b0052114c637824f19121134561824704a60004653865f052a08b2080c455191204041d2861d148e2a8c390872b071e1e9417043a590fa0e92080c10116c20a740c042ab9d2a0aaa23cc6cf00da2e8c15943a78c3a291a1d2c2e117ca0e3e6378b21191109465b08c7b04a231ba158c6230aaa00841c780f90856187c03f82b117f90e762158841078e115a1c7c07f0562011c311855513890ac601080470c46115422785550a7a32241c780f91536187c534884100ee3514158438f8c4600842aa80470a7a2f9c56e42ab85561b921bbc61f03861ddc34e86091b990d9631f822c86a70ffc5fb4257935a0d4c12b8a5686a731941248c70869f0e744748b8b04b23432095c9eb02550c9648487d712fd0c1e18a8273080e337c60a42e1994e322412b8c6e834318f40d042b799120ac65b0825518dd06061308000826f10a41398407182a028c5ed86d0824707146ef410f984e0aca06fc5e50bc625c205ac2af1092028e15a8665055d018e6fd89ea80c30ff41fd899e80a3348c3a8402180422384031805100c2011c0518137094e2b3c30e80b51b25018e01088e100a20084023876b00c503360708aae80c7) (ReplayFast.packedGroup 6 0x183c00480f714f625fc4138930809f0e2c009c0130aba00a4004860f0bc6188c314885b1016013c09b83031c6236940e084170c0e033c5c2827901161fa42af8acd059a06b2027c0130aba188c02787770e61013e2f1855d0c1e18a44288d5b0052197a009c04f14f6002407e813702ea05dc00985e30c1e18a442d81b9901606b64b08931070a254a009c607082e070421b861d0e5e0e9c07186e104f20b9c00989fb035a2174120417794f6013c2f1860f0c52216c4058961083e2bbc4a441758bc6183c314824f10a104de2f1860f026d03f62f18a7b0c1e18a442d880b009e0024311817701fa05d46678af90a9e16c40dc88fd11f6031447c41b9872e2d2c4a689450dea256a0bbc009009e188c3bd8176809f29ec30785e3009e18a40dc8851010a093e3e283328373178c09bc62910a2356c32f404f8012013c3bb824e809f178c307800914f618a442880f706320d7c09b8c2d099e10dc51482730632132405c8cf5037203ac3718ccb174e36e402785db0d3e0c9209bc5e30c1e18a442887c5080e0d1c4aa890b1296108c5308137155d0d7e2f18a7b0c5221443e2884f105a101c00483a700161b6c1a3890b1296135c2958a61026f035c0498136868f2b5c484433392620af4484432192fe2c444b0430390b6202c42887c506060af44488d3f11f90c0e44a88f50a7e24a2166c42f1761097620980bd062e3644368841304e602f4051424f886e18746c9876f0e4e1b8c1398317082a03f451e8afe83770f244c58c9081fb105421b831704e628a407e85d300060fac35b80b91aa21d840dc82210e121a0a07ec437062e09cc07e886b1aa202e41108ade82ef10dc30e831704e62b3c6418a1b1b26103451488210146088467a8c6914fe09745b34175885e0c5c1398081074e1dec3718415014a03ac70082a51bf60ccc11140f7863209cc07b810f817a1322010ca2914f21adc36580030e2e1e9c67a80eb05ed002e1e184ce801325bc49f80210012002c087808500520c0a087c02902be043c44b820f11ed043e0148175021e04520afc3211a99043e2f184010d7a1d3c6a5888911221fcc050849e8017008400581c310822f9c0af810f081202ac0bb897f03331ea4498417786360e720afc42d0c3a102c3bb847d175e06ec3b78e9715320f1c723875a821f00840058623021e25fc498865f17521af43fd410f97ce10b430e81fb034a0f5c203831b185a02b41ce821f055e043c15983e7074a18f4330836f0556060c1bb400b927e0084004800b1bc6181c275400b923e008400484eb085a002c0cc815f12fe05dc36b895312620ee4119839082ef15e40e0831b017a299c6648be11d620d6c0bb835f179e188c4b986ff08e22dc20ccc021001213ac0058425037e25fc2f1874312a625241fe832b07661ffc3808cd71102059c0ee8be104e202f4498400b885a1cbc1d3824f12fe178c3a186db084a06fc20481c112920ff43ff87011102221c6b087f10f1e0b34589893104e2077419483ed03321ac413e8be1143e002a166c949063602f46648be101ee0ebc0b3826f068e1d0412f824d059913ae1c5891e88e301cc2de43918d7a0bfc6848d1708aa340a181c97f114e352c49842cf8c463104453428d851a024c5f042c7912a082448642bf840a242a0bac895041e23d2088c11111010456485820f115103de20480bd19c62cac5f040f38a8203da042c6071bc500264b78535001100e63cf876e8013021401c80f3001202744ff85e30721002607980390012021416788d481e700e4004802913b100e604280090072031c04e830301ba375a063c029126100e601c82cf11e100e601488cc8013031c0428021022a0c6c36b800902ea10ac30f8be714d203940fd81391cf63894079803917c105d618d862b10a2356c4ea8d1913710026042802106361b5c06380090c4619940e1842b0c3e2f9c53480e503f604e473d8e2501e611c40ba41158042045420482bf01560e7215fc021022a031c0048085085a16c44ea8cc90c5621446ad85e31a32273c4dc8d530dfe02f44e0874917c21adc3484115818e002404280210c461874216811503862f9c07281fb0b6205d630485a71cd2383455141158b1a05d2063c93f0c1e178c31488ab109d002632d80210c4618740048409022a1024216861d074e1dcc2de8579018d04562de860109d5031e0e085bd0b36180461487e903ca2c5c045859d09c10026315884f105a0084216861d00122f9c0fd80d70b4e045434e40098d42008415f87630012115400782c70e6e3222004c2bf00420b1c3b186a1127e032430e85e300121df40638664849f10b41e1824f095e0b2634589da858f188c2a742bf8c5621443e280210c460e9c0af893f057e0c6c2a785e3195631bc16482c7155e17b215fc93f0c4600841d3815f0a9e0afa112c7130306089208ac6db022905d6490817511e50afe63d8cab057e31ba332c62b10a21f142f6465f926234644bf465b8c46153c658462d857a2782111ccf5147a0ad41598277179e088c32440c7884a031a2f6c9b9057a26122cec6b307d90216010861d0eee10b43b787271bc6174c70d86870d4e102c0428e950c7e1ac43ad871b07da0d3423e455d8a82229a05ac41301690b2e1da82ca8aaf108c43342f98bc632da142c2f901fe0a1208ac5350229150e29e88e48a7f)) (q (ReplayFast.packedGroup 6 0x21040568e2512a601d41db81ee851718446cb41ef986e0bf40a641b99866229a0c6c2cb19c2063448f404f92fa008c0dc804f03de25bc4538537126107be011897d0372013c5108961127e0914510893f12de1d1c32f841d12de24c435e85ef11121f9c14581ef1751013e4b0897f009e229c10682078caa2422027ca21009d06e64b781b91262247c4b083f7083e3464446880b07820c2c22041ef80662c444a48889081e1f9c45b8c068373008c4be81ef0372081c15c42cb9826229a103c43d082e081c2738936840f139c44b8207121d06e601181b912f90a9e2f484d70a6613c20dcc97f123e063420b84e7009f06e402741ef83de0a9c15cc9631242081c45442a7887a247c15382bb0646091415c8207114d0ae644e877514e1091619b8960831b25841018908809f18642fc877507ca063402782318ee21dbc47f86870462091439941ef83de25fc0c6c6190bf235ec3ba84111c7615343ae875f0b721c3c4db8e9b19f2166c0c641ef857625fc30c85f90eea0f940f7804f87b21d743af8d010afe1c3402741ef87ca1dd42fc86190ee21dbc0f78231048b166c72041b9886618642fc8d551af61dd41f2878b0a9a087404081b8848310446aa41ef8c3217e46bd83e50a9a06e61188e970b7239042bb875881131ddc044411d8c6e087207dcae10776334a02ccc35157203d4183403185e22042011c97d0062206c018802312c21dd4498896f0bf2016449f8301083a06e448480fb05721adc1de875f0822252202cc77512620fcc4b784e700b2104420b86e10dc62524484833317520ef42f887c90fe6047448f8a21114e0c3c27981fd0d6e22f44b9411d883e04720dcc5f90382105c30c84670eea2de468d86610daa1aa43558cf90bbe166c5534151831e201c6c1887e804700c40dc877512c20f0449f861919ee008c0a88952837313a4018419587960b341e4412984e610bc12240a191fa256c0b78944813b2b9c44b403192fa25bc01881290dae25fc3bc81948137028404e809b11e906565468930814322440508894825325bc50a897f010e229c2f78909080629dc04d87c31aae065448f842b06e62f1406b84071c3a35ac3bc89cb187a116c5de82fd1b6e2fa4094824b18d106563bc8cc302ab1e0c49f40879ad6186470e81c10bf6302c043867909f235ba018c03112fd05461e48a08806325f4018896e800f0544003403192c200c42f781b902aa07bc0ca893f12620c0420e8d8e83df33840ca893f123e242420e81ef15e225220f7c241100623220caca21123d05560188155083e17bc49886bd0616339a0aac41f037e17bc1fb874319c20b2c484893f18be232440088031aae1f146ad81d703b20c844d184e512e616bc4bc86130f7207bc0f88155032a001a165c41f0bde0c5c4848c5f12920bb422983eb075e2a0a0dcc961006218644a981b919c20f4448f8439144224fc42c81fb01ae063c1b282cb10010f4601881b919c224244a9841b076e155c59d83dc876b16bc4b941b98cbe06e44464031806225ba14ac1c108260a92018c8a707a224c41da895308660a5448f8443127e143401889088887070c28882ed121225243e68b28852b0f4449885ef07ee107c62f8949065a0a546b6893f15ce11ec241861307bb10fc4b9429583820a5448482fd094d0ed61e889310c32110c48f8439076a24fc28683dd12110ed620d83d11262144448483b51b45110e20d83f7076e2b6c59d880112e6355c2b6843f8b5e25e209bc13712b10f7625c8858842b085413e43db8e4621e2158c8690d5e0ac4270417d9ce61ce45be81a310ba05f41eb43b9890e12243c44241865a08842068240874b17fc3888862803f108c391801e85431014636416584f20052089cd5907e6107421f410782260f9c4394089885a2a1404440b78e72041c07282a10d0a37441ed80b710ba069c0b242c1861223c2142c28505810be620980bd05f10c962ac85df074a0ad435b8753064a13ba1c8c55315850e1620685808707188421c89b486fb1d141bbc27500f21cd21afc91b1ce50d1e0048978864b117c2c540978912121c04b421595320ac207bc62301ed0226204842d03821ddc68d8be31b4a289c23e82151d2a022432983ed18ee34f2181c621087229a47398b7d0386102c678847d15322dca17cce7316fa38240e781de858f0a3c1ee42bd8c462ab2158caa70d3903de3bb80f6819b14d4066424f85da002c18b8e0101d602943bd42419ab61f141be4221881a160413a8433065a070c5188221043e18dc0d3869d140e21fa0d6c6e3157105de70181e6822b0c6c66440f79c7616da079c23919d9031e21580bd07062f842e68a691be207ea009c44f088500264b780f701e603dc009861f001210d40bb8d5d018e06b429b81150caa25fa08ac623114a03f408a41ad81ee229a0bbc0f7002605dc0d6860d05f2213c42d882d10160ac4453830f1526106c4a941ad82ee03dc31185530052004c30682f910a2356c12081ad12c1090630682f910a21f1415e80d1112202745da41ad8f5a197a0bbc0f7018d05d644a8213125104de44e853712c503f667882e31a9903de009861f181a0022027c6ab0da9004e48f801304160024311804f12c202142058777198a220a027c013009e033e1058960809f004c104860f009e00a4163855d0117209c454404f809e) (ReplayFast.packedGroup 6 0x16da03ec40d16fa03943108439038600243b580ad03fe23b4144831b043e02e415786cd07ce041434e88ff02a62a740c184f700fa0dba0a9c6230e2a0dbc015814d022315242de40ab96fa03947398621038602ac4b084050606085419683c308a2069c55e82c904fa1acc31f81531b7d02ae5be80e501ae10e43108a691ce6070c0558009035606944768b4112c21014144890912fe0b1c498895312e6266c138842105fe044210acb7d01ca10e43108a691ce6382410a884d106a2a82163c5fd153a157c0c18475100a162c1a8834d007a048422b41ff8c4600240ff82c6823f176408f41538afe054c61142c192fe24244b986ff02bf27cc498408f8582188421c81c3011e00a41be411f8bfa047c2c5408f8876188421c81c302be2df473983830e8a1144047873500122a744538b6d188a0efc4848371105624b221dc4050c4210e40e18b7d067639cc5348383160e11440da43bf926620ac4854333866625ba1bbc909106624c2160c6210872070c16081d116fa39cc5348383081e205458380e3001206d2160c6210872070c3118b7d1ce629a41c18745160e0ddc04782851496104407182c103690dde01483768677002430289650f560792156c60d0a721892103c99b12a1011e023894882fb0edc1df4047808e24fa083c5e71a09011e02382ad040e0cec00484390876070c311877b01aa39e4343810706760024156817c867704341568908820f103408342c78ef61daa156c41d04220c14306833a82fb2df40728621087229a4163817d130e0ab2163c90112161ea447a42ad8c4210e45348e731c1220d45be840f0af2191c10a866883ff01b438882ad0e1e104454b8621087206ac08283c903fe1a72156c6cf0182195423c8e7302720ab442b41ff81821b3c036841103861424163821f16920aac13a868903fd0fe62a480e907ae2d0452c4353834621ba0d5c439150e0e9c39781ab140d07fe0ff8e250b5a159c1eb4047927e011c46b8353008e0fe432a8994877f1c8c5d24353808e2264023821306120d4c42d880b1be6252a1a9c047129617941098448808f011c20881c3087218841c18e7316fa1d142c0808f0e6a0b06734860300110aa645c833b1c520fcc456411987e623d2023c119008e0aa445485791a9e22841a9889e8553107445485e50af212cc04188a0808f10ec08c81d105821074222850705520bf4305840d17060efc42883af008d111625982c107ee107422288090ffa18345c142c19172107445d821107ea18341608e288553182c1fb88b91c51011e02388908233046410982a90a0e182c184841d198225fa154c3090426107423089790c1633043058309042610742bc893312ea14f41544461801215e423042a987e60aa2230c4c118910aa62f08e2a82330c2420e81c3023200a423041198232084c154844488c310e4310837d86fa39ca1fcc3f50bce0c24109841d088a20243fe84488677179c6fe432b8426226210ac1c3070e08541f6428d87f2059c19d828c835f070c21c80d51cf22df40d78e7285030cac1fc880305021fbc57e40fb883e03ea140c7431002200c0ee8d5b0501114e12c8bf8850f18cc143418d8bd60632227c2991bf211cc326413982722df20d7ca99035d110e03a807300290b1e28482c710e90ab60ad82ac887f35143908144817302e436e4417830621321f4c13316f90f962e985d71aee16821eec98717c503ee10180fa85e32d04178412787860cb4093869b1d261a0467743d190ee1cfa1b2c76316fe1a0a190c32110f61b0c36487070d06369a19bc6030e22060c23a88848237180c5cc811b0e1e1b8c5e64109882210dc38781088643162443d88bd0e1a1b8c6d342c38c421b0c36481ef179a39e4341875305850bde47f886485e30a64289847509be0052111c2230d861b242b28cfb0e121bda111c6031732162408d870f0dc637aa084c70904461a0c6fb86b50472381a016cb6b0c061b8437187b10d062c0c717856117a61d9c016858b07d20422111c6030f621ad431b41ef8d861b2431b41db87ce0cc417b411382261e0a07dc3f501f505be0b78da903b504a621b831704e6105405280eb1c0204a46fd822304721b8c113416f82de07ba164c4331bee12bc164877283df1c0c6e4404f8ab612b2011c02312fa013c0f782f10ca2021c16542f186420bc44b5881b12e225e42168d6b0ef2021c38f89010806268c37f88871a7615ec1d78b0508b610144a342f185e20c862fa86790b6a1542183c8f3032e23ea178c81b12f2021c45382cb06e6035c4bf8743121206f44b9855b0bd2387436d8d0f09ae18442e542cb9872229a15cc403080223d2153c3fd080623e20f7c04f12fa2854027897d010e0a9c5d486170e8e19e42fa81ee854f206c4bf41ef92e635ac38f8779085a242437f86d71a76266c1d7888b08b61e4c20281db0e3227746a341b98ab615c20c6c55b08d1013e4b78961004625f4027818d16fa39cc25b81b9004625f4027818d087226f45be8e73096e063c30d890912fe06f42f8874309ae07bc4b38533054e25cc2fa843f01ae070c30884850a4e20bc4188787107e15642cc85df0e3e1abc34e42a78be21bfc0b98461110e22242bd87f30ae6072c15341ef887226f44bf8743144224fc20e8b7d1ce612dc48481bd01ca15342da89730dfe05cc440828b12f2)))) (q (q (ReplayFast.packedGroup 6 0x138c01c833900920aec21b806b022e053c0da8dad0c3a12644f682d705ba1b843b78bf718ea3794025864b08da32742c68acf0b46169c6528c53176e19f440e88251b76193c2498465046a31a401283750d3e0d8461d4117867201240358437029e020422e81b519060f241198c9080d7188c08b8327080a1ddc22a827d0c0a13ec0f280930b6e09f430e88a703820bf419c8049086e04bc0358a0f16da0b4c1b08d790d42132c0c08c888327182c1bb41178c4609443028a2309f60c74123877b022e229c1868930822f103c19c8049086e115c1ad81c11d6200e431185b718ba16f42468c79022e17243768192822f103c19c8049086e115c0e08eb117da045c173852318fd045e3118b6d022d091e19c80490c46091a128c3390092188c123827c822f31ec08b85bc848f088c2db412f96da04ba121c42312a508ce133826916ce134465a42258bce178c480421f914e24c46fa890883eb0b4c34f41cd839a20320dac6230aaa150c658419584c609b46348b6702760b7a0b2c89b11f637d4493407780ee2c8c414411b82ca090a04dcc7b04be329a01cc09b00720ce4579804881970d3c1d580ca81a30cb42028ddd0745032628b87308073026c01c858d0672012406480d51cf21b845be80ed01de39cc57a814f01a218dc0d38395044903c61ac819506ba0b94634824718e903461e48acb1922099c5b340c981360ce4024843508b902e63108435038635741898e7301de0b542c0862e81372df419c804901360b6c05c80ed0c46154c53d80f10072163421a81c301920d7c19340c988aa0c54064838f18020ada04dc0390b1a0af4311809b0ef602e419c804916fa03b42a98a7b0072163406883c3059239cc565825081a30ce4024809b0c461dec267811a813702e419c804916fa03b4311855314f603c407780390b1a1ddc1ee8339009210d40e18e7318f6246c0688bb5013627bc4ac411b817200e4154810990a21f1419940b98c4602e4310877b082200e42c681c3067201245be81090792065413d82e902361b245e641099ce603c40778411086a070c48d8815021238240da832f03e90426301832d0212218a0fac835157d06ae1f383310d060bca05cce730072163419c8049086a070c05c8b7d01de03c416a81aa81730ce40248b7d01da02e20d5c4051512114470440b9867201245be80f103ea00e42c684350c4630746f88acb03560b2405c871301a62d0a0d5c21f00730ce40248cc7068e25e428380390672012411982b904de0b042d88543196216c40d586a105920322160c405067609f65b6862b10a2356c13e42b980720ae4137427d858209f215cc3390092188c2aa82b91ce50b261778a3f0fb90ae625f84cb01de101421a81c31c4a169c34e82e905c61e9c1f684570d060d2c1a683490cda14143da427d9152228415c89a284df2f9c01c42338d4a00e210ac46b1c6a0a6424b84dd0c7a1b4a103c31704e61034465407d80ca01f201cc339009225e431182070ef6187c21a8038840f0ce402482230011054e0a980470092247c10282151211045655688da81ef2db4314409f87fe300a024c04702a6027c0248cdb127e03dc0cb81150f9e2d1a0cbc5e504dd045649f80470f06247a07bc0f70786109c68e8579022a09f44288d5b0cbe25ba07bc285123e213c6ab8a0b114d0126119809f02a624fc02380f70092247c21280df16d2065c4a94049813e054c49f80471a3a247c21282070ad6012400fc56d032e355c4278b470b82007a024c95511f61794024420784fa006c5b48851060e065c6ad820712a903de2c680f6858f14f445442a981be2d1a119c153127e011c48f82331aae213c142cb6d0c5509f66b8860b0c4e17944ba42338ada28b444d40b1922a15b44a6409f808e24fc04f89610162247a04fc579123e10944b985e1013d087e2c6814e842b163415e415392f206940a9821f042a002468e838a842b054c0d2893f042a08ca137c5e7136508ce004861d051225fa10fc153127e011c10f8209114d087e10f862301f203842d885431485087e10a80090c3a0a24212860f01c207c46ab884f188628aa024c4030c1e3ab40248b6883ff17942f08a2a82f304345994153808e054c4b0820b123d054e49f81a502a605e40ff821f016302c4484421f927e287410ac5e503ed07fe0d2893f02a605e40ff80b1042a03844d385e3131d02c62f380b0842b1e0c0708d57131e20042f0838d135614644c441ff834a24fc0a98179133a179c0fbc425013d0696023891e82f325e4086800882a724fc023897900520a14191862316660d1c525861d02a605e448f81a5135623ac29f8a18834b247c212860f12f200a41428b33034a0aa447041a58bc203620bccabb0c462ad454e85b114d6150c63d415392f200a45998579123e183c0a985e111d628644f883f308f5054e06c88a68093001c3e288511705001e024800703ad04fe0868016808f011c49f411f8c4210e45be854902070fe4237813f09a502e631084390bfa047c43440ab816e18cc0bc81f714aa0512023c0471291023e2158cc880fb16ac5e0869c808f188421c80470386023c5be8e7314d2035c072818f0156103403e89610636307422b82f91c120ebc544826f1212179c306897912a61084391823302061fdc3fc87eb0ffa210c16886250a361662056c06d0e22) (q (ReplayFast.packedGroup 6 0x183c1048623071615e40108d1d001216da010c8a9112a15e445084011346222c3fe8b6d1c3d003e001820b03d2258419c842d0eee2a140a98a2711b5001e3e28d57000e07c2005c00b038e2e2a005c00b15a63372005c2610eda33fa001c0030672012400086230016093c36c400b801e000c19c804900020c5c1398437002a29ec306800b04ba190c370880c801f000c19c804900020c5c1398b4914f6183400580bd052a23140f3400b868e002c01c8225001e18a2005c00300020ce4024810f0016065c18b840d007200540048a7b0c1a18a442788511aae0084012891e804325ec56b89048017133c2148317081a09cc01040018672012400186230016000417685170721000600185070c4600e4000800b00522ab41128b47001f213c42d8d57101602c400780258ada254a007c44d1225000600183390092133c18a82730852002c08586a3081a1a7c15780391572013428b86230aa6026c000400b800600a419c80490016003c1768acf0006188c012400f8006141c01c800b005206cc6a7800f18a60a1418388a3109e355c058853f0375003e001800b0c4600a4012400b8006141c2068339009209cc01c8429099e0c540058cc3016a35342648ab9050a1d8c4278851001e355c020856d12aa2b5c47d40418e46244a012c0ad0ef5005621b8a29081a0c5c060801507d60a9200ac40d04e60c5c060805f040e0ad4051804b002900764b6897b1a3224ba00dc94f0c5a23ea001c0030012188c5568003001b08941a3860b0212189a001c003001a009419c804900361a8465a8319108e2b3c31185bd0bfa157c00e8b67028204ec0ca82df192231a41e480a7065a21140178ddd06b2162a00ecacf04da09641328c9118ea31a416c81f48037006c001800d19061a8465a825304be31d47028c6880370ce40248003001a045c5b38c83108e020400d400d801a000c01285491962007409a84bb05210076001800d004a152465883390092014c2b58e3b08d616c464e801d01d604cc1718215197a146c652401d96ce007424c84e308c620643d180ff17ee0104038405380062d9c01283390092003418c8acf00a60b6c16a8c7500ae0b341258c6904aa0d546484057879209546484053829e0c642a48cb117ee051405d80810792148465e82dd019500360018c83004a1524658800d09a212ec65a8ca504be31a416f81310a3a2fda006c339009200942a4814b00062d9c02f8057001a045c6418acf0c46006c04085b70bfa11ac2b1817b0b161c4c078822b19220984634401b8792099c6484003804a00e419c80490c46006c6308003085e0cb4598877b08222ad43888b6b04460e9430686c303de0d941d7870b1c1619242ea823913f6063c5ab822b06de059c5e581cf00ca0bd434982fd0d42014c049806b00ea179c4ce8119098501d63138b6910a20f3420f87c503ae23f2035c06b0bce2612035c62710a2216c3e2880b03aa111c4c1400380360ce402480250072188c001877b086e104455a871116d6088c3618365036621bc03583c9074a0f9c19886490b76017c2a4807501d604cc19b801480eb017c221854905f6051411d8b4080d700e40d9886f0672012402f862300d5000e00d83390092009402f80390c460c6400181b310de01ae02b85ba80bf09e407384df015e024202bc5490886052c0a680eb1681014e2a48e34809703ac0ed40038036157c2fe80250672012431182230ef60c645b7804b0b621c4c23986a11b8e060c0bd835b0cda1adc00187e909be13f427b801501d60522025c05300ae1c2c025401b8c4616dc31185bd004a0ce402482230c461dec035805f08da01d434a86590532024c26883390092009418c8b6f075e3074202810d0446006c21b8039029602a406b8aa30e3e0f4403b82431d5901de3e280d080eb017c01283390092088c311877b06323074029806b0c7e190421b80751546203403b82e501c604c416f850a81c7168c5ba40758072009408683390092088c311877b0632307403584050c3a10dc3b180a900ea01cc72780e301ce2a6454440e380e601d4311877b0632006c0a4811b012612ec2b385ad031e247c3078b690c4e0f3421188510f8a076447d40d1930a05c44ea40a98296053407380eb153202ec7278a8880d7188c088405f8672012431182230ef6014c0128319183a187421b80d300ae2a8c20c854900d6017a03bc14b149a0bd2035c2ef05ce293c0a5405f8a162ffc5a14057886e1d8c39381cc80a71b8c3958aa2804b014c012857900d6017c1938339009210dc01c82a100ad017e64181b516da32c42cf84cd196a09ac5b3405782ca25e2029c053064e188c029877b004a2ad436186b708222dac3888339009210dc01c800300ae07bc071870b06ca09e4324823913f6362417a40578c46014c3bd8411004a2dac3888ab50672012421b803907920e940ed81ab00be3a4c03b80f5045635e2029c12f12f200942bc8039067201243118405030211541978165024e015c0688143147616ec02984cd0151015e0d8823700ae19fa0c0c039025e307401289790af20596142884f1aae247c2b68164825f0ce402480250c46088c3bd812f08aa16c4350807f0c4615542a18c89194e09b45b0412f804a16c4350807f0c4615542a18ca716c209ac63d411788521172035c5b10369012e3418aa2804b) (ReplayFast.packedGroup 6 0x354c4558880803b0074310804701fa042c05a866f12f207fc305897f07fa1c043a6888b0ffa2db431240fd927e0074088897f008e003c15387431262242413881bd041e229c02489791082254c07e8d86822300743108623022202d40f1411192fe0074023893112122bdc4b98ad9114e01244bc85b102c6259a00ec01d09d6042c167401d923e24fc212897f0bca043c00e80ff0012242468e8b6d013e2aba087c00f129103fe48f80ff127d042e68e800c8213242c2b7897481ff1e0c572897e81fb2c04440401d806e25e40fb801c81df027c34640eb8dde0b1a071c6ef1151037e0cb889113d2242a068c6ef121501de03b822881570ec405540cf84e22c02045c1ad0115031e04083210b6d02f621680a30816180c70a83210d921b0c436871b1b4e37ec16b8d4c81570fc43a540a98d921b0c67d40a7840a244a052c2bf1241025e3678856809300e404b858d001a39cc03e80a50092254a052cb7d01ca39cc0d181a702c6259c221811e812f003404b8d8d12fd025e4bf805f801a1a944b080971212179c0e9885110b61f143f7880b14c22cd45708167012603142f383f1001a254c4b983bd01a2036422383cf127e017c0768129058621fc49881a7050611d45758342812f00343528836811f051c1ec81e1017e02aa03acd8d001901ae00f892080a723cc6d7890a8083243c02089148097258c1058920804324341058928801b00244bc800d0006252400686ef00a50036006804b00d62524010803080d725bc025805300d60662006c091129225bc006838b00d6014c1fe8743003600c400681bf127e197c49884250e022204443888904e21af43f887e703ba0a3410d406b80a600c459780bd17c2059c0474053803625fa010c10f0041006e0048979012e01d40018031011208943bb800d168e213c4288d570f8a15b400d8943129e23ec03589510bfe038c0298934812f00244bc807500620224112800d168e025c03a8031011208945a388510f8a04a41994097909e355c0aa407580620224025c38b001900c64b08031000625244b780a90bc6003401883f10c1e18a442d880b077639d2018c0cf001b247c663800d001200c4310866f029d00c60d2800d00ea03aa006c00d123d00763778920801b331c4b081a5001a007431183f10c4239cc32a843914d2026c30680a9127e107471582fd01fe0912006c91f003a000c025894912c200341f880ed086a070c11280091a0e0c5c36d890910fe183405480310c52213c428882d0f8a356c0eb816912de25e44bf84d70a4a0e2437e8096809700740d28961001225e41f8804b044a182c49f8245083a02a4715404b92c2012c17e8225001225e40018b470e3a2e1a025c96107e20894004860d015218a442887c5121206f40ec81d715c2024c0b380a5009625e2052c93f0c52107406f897e80971834054862910b6202c42887e5109e02940258938814b0fc406c404b882a183431081c312762bbc26b85ff07a61ee41928a7c806f24f43778940803b007401b891f0012188c02585b6806f007401b891f00eb0c6c004830307d204e44b780a90dae25fc4988ba9172500de0778837034a01d448f8b7d1ce6195430680a901ae063c07e8655001200dc085800906f2059c4bc808f941a25ca03ac837003a247c025cb7d07d203940748684806f002430680a7009625ea012c90b0422258a00ec0a50222009448f8cc701520024306842b014e02440d2807516fa39cc06b80e9031e18944288d5b006e042400e4037811e0de4063815b072a00dc34e407588122f8c6678b0f024601d43568a10804b247c08880a50072331c004842b0c4635345be8e7301ae0394074818f004a042c21581c3080e28c41c38456804b182431081c309c200944348b5305ee15a2088c91f198e02940048623034a20dc5be8e730caa035c074818f01fe042e4bc8109815203c630680a701fa03c402540ff8caa0de40ad803703d503f64b58d7f12e100de42e837908260aac0d0803680831074020404b809625d2078cd7f104e24b2052c0a501df331c48f40a5923e069405286c1014a03ae6a682250c1a02a405bcc9912fd0296004862316fa188421c80e501d220dc3008655016e1a144348b3f03d500c613980a50061039e47b8211126d038e0948437082a09cc051875f0eba0a940ce86cb0de2294411340df87f6214419f885a81b3107403240d187f6179c1088064800f001c40140cd8c163262065c41d15de359c6a940578bd6015a05dc5fd05e102e62f581b88117104c04540438e02010a05ac409067502c607e8b7c815f080c5a540ad8a2e008a054ca7b0045029e1bd802281470f7c1f2409b81be008a048c33902a5022e0e081a880ef0f9c1cc4075838a057202ac3f100a901c610480d880d708142b740658c1637ba02bc705164a20e42b940538bc60332026c3f5061e07f2025c53509ae1894427882d107a14ac51b84b480930ecc1ed4041860200ca007c0030042003c59981d1008205d428b860d0caa04dc109808b113d01060e8833902a62ccc3108380801f003c48f8339198e054a01cccc7008d009627089d680430ce40a98021198e000c19c8153004210143108b7d1ce60c4c0778aa906760e044c380b903be30743314021923e003e00181e9040a082c0078021125223f44b181790f522562010c00f0006))) (q (q (ReplayFast.packedGroup 6 0x52001c0030025005600480011409004e4a480098026006c0044013802a002403a80010caa2cca004c015002e00a4004801f002620243fe8655020e2422009c65500be0ef41f88013045a25e2004c0210052005c00a83390002188c00f83bd001200b4453819312f208b41e28b6d00d63222016c41500da2dac37c8707005a2db41de8b890c560c24429878f0e7a1c7c34e8683013900b603686f90a0e1b3c20a83bd07e222e406c8065168e0f3c428885310b61f143f7878f10160d141a1873d088e059c10c871f05fa0acc34e8093005a239c4574009803e0ef4010800912f200c41128b4710b6202c01284468063007c0108015005217fc00b80370a2e0ef419c8b890c560bf4184885110b61f1440580c50062264459489fc806f0054014800912f2007c1de83f10042005c45c8b4701b2019442d841b1016111c17e88d30bfe0ce4018c95304e6290420a8439038637ec51e8ac90ec100a601089090ade25ca012c8a7061e24c2010c0170caa005200bc01f002e247c1de860f083e030c4844017802e01d400a4017803e247c11e88090ffa0a1200ac001002a25fc2f283fd002e006c6a78031001225e430587010e9a222c3fe80ad0c49006e0008836802f005401480171a9e003200bc97f002a1bbc28340158002188c00a801b004a003400f8037198e008400b81e10e02354c1de81670616015201bc20b000200dc00087011aa60ef4443888d0fe2202c01f8357126100fe024800d01ce24f40f0884102ce372449a40378bca01040104025802a006c2f280010c462ccc01280511449009600a80010036188c44e8d5311161ff4306853d02c6387c038895712b616c44bb401b8002188c4b1804b004a084c01f86211ce622a4606800d009218143bd897b1cf2035436f85a91c81005600d800d12fe179400a801f0cae169200fc00112c1006e4bf85e50002188c37787011aa625e4446880b00360ef440984471b96249c187889a803725fc6a9888b0ffa0004046889c802b00043118197002a23f4068890b0036241438083bd144a1cbc0c388fa802b00040308623006e289438f8015003e1c046a983bd15e22c3444383cf0fe21e3c1a1825f0e75014638f883a802b00543118001006e289438f819700c2258c49983bd091622a402480ed12f621fc543818f0fea255201bc00112fe007c6d7891e803f2bdc4ad86ef02c625742d88956802b000400a88fd11ee032c485401580020054018800900a50056028800100c200540248059006e1d0c0de8d53110222344058063003e24a2031cd2d03362c3201bcaf70002018c578841d006e08b449d406392b608b44ae405980a2005402481970002258c4998109128225ec1c688090ffa0ab42d88968802b014421c86210386065c19c8001002a22d40298841153a0f141cb82ea80a7065c00a86ef12f1014600080ff0035007e49b80cf1299006e02988fc802b258c45489330f962502000c01b0002003403b80151292006c000800d00ee030402c831907d6101c216827307da0ca41578219056a1adc66a8d1d198e065c03183fb003e0294053870107660142031c90b11f60ecc1fe8084803f00040068d1d003601dc66a8cc700c6007a042c70100a1016621680590dc603ca031c4eb00c501de000801b063235340878001001a006c68e8cc709d600040068d1d0053018c00fc97912fe242457b816312e616c44b34001803e00a400d8001080e070c1528621085a39cc53483870f01007620381c3054a09cc18a8a411cf22a9422c4001803e00740148623022a000200ec01d1291007e087801d803610b400f81c30c4239cc534801d080e00a43c083870549007600d801f16da2df406b8e73031e02c4310842d003a102405a8d7500ee03c44bc401d9552007200fc2cf003b006c00e80b1003d01de5be860507aa39ca035c5b10aa9007e04488a7003a018c4bc80b501be007c380815e803f37d4499401d803610b400e806b0eee007c18a82730116257a00fc06b0eee00741628d1b0cc2021400d8409038210b4311801f0daa2cb47468b9b00ee03d46238176803f01ac00e801b010a25e43bb8623123e007c06389528113018c283406b92fe247c2f2860f1aa6222c3fe80f680c71bbc4bf401d8672188c00e877701921ddc00d80bd078e11f200ec01b003a26a400480ad12f2182c31488510f8a087c203831501c6034456b8dc512e1007619c801b085a065c10f84070a0e0c5430580df01d618a442887c515ae2984035809312aa0164371801c80b309cc18a8407182a0fac031401d84e60c5402c401b803602444a4401b803a1ddc21680a308160ce400d80b70136007404489088137026c1a3801d051218744bc409b803a1ddc311809b015a154c07c809f1831026e2c6801d0eee102c31186031c2a026c43680f916da027c60c850502ed02de19c801d0eee10b4051840b016e006e67886a51cf2006c343847d1a9a39cc5be81af072a0e6c0148de710223a9c3ad40b7839213ac2f3893f03ee247a04dc01d0eee188c44180ee80e31794066401d803a01c404d80490636011c19c8407073a25e204dc071008e0074014897901fa353c056809b0c1602da07ec01d005225e4038804712fe2424453820f0ddd01c649f80fd021625fc2f28071114d03f607e893e80e301c448f40fd92fe02444a4891f09d6) (ReplayFast.packedGroup 6 0x2a2a005c21d0e521cb4000861919e602043ce8979086617dc0358683023a1a6407c809f09ba14540328407185a116c14e807f0726002a032c09f01f2016c032406b8c3233cc040879d111e330c02d804580fe0112034c0f90462385c0348e4e80cf00bc2c9405b8002353c21e404f86222582022c6a1008a2d745b1804f16bd011602d8c97008a328202dc05b13ea324a01fc5f304022c2401f400d801a268a032c02f17e1018e5c0804f1a69017629d896680b712944b3404f893a259a014c17f00510136106804c80631874018403d8482005201dc52d0b8e14a201ccd9b12cd00960128960805f12144b3402d8b3217142cb402b8b5e0052013c43514521a5c1bf818a803310ac30d81c30bee1de45588230802f39cc02e8b7c802702ac0a88ae280232f240e58c2e8017002c5a88c1104963012005c00b169e09345a6400b84ca114a002c015000203042fb854b000a0a7c147829b0742215c2898a33007619d42ee800b00ea051407484391511002e00085f70a9601b4002829f10ae00ec00880c10a261774147831b0056002a008c5af0b6611fa005c31b062e3384000854b0bee0304002829f0a26215c75185dd0cea0a3c03c843f0016131c027867e80170c6c14f800110ae030451983170cea0a3c28985dd00f210fc14d844b0b0616141b583e10016013c507400b826a12c402782e10016321c28e8bee80170f044b0400580da00042a585f70182338418b831b05fa002c2878857012e0fbc26a85d90baa1adc149802d00560014350869b01a616d42d9864506d225e40c48012800b0c6c00080c10a96002c1f7885705260c5c67080970bee143c26f80630d6e00b401582a30baa176403684e305fa09fc01c81350022126400b8005092216e402783630ad6095c1318027108a0cf460f4017893200ac00085af020a006400b8e511c9201e44b0871d005e247a00bc4990b5a0ea43ec805b0c8a1e841b6839700ce005c0178a0280331df400c85ac80230c6c00080c10a96002c1f78857052600ac00889790b66259a015c3c900f20f2a008c31b0002152c2fb80c10016143c04b831719c2137c42b802d05460a4c1f782fd007200f4015806500d606240c285b500221e82035c31700720da4544807312cd01962c6831b062e0a4c2c38c1b0c8a01e411f804f04ad00f6000854b0bee143c03186b70bb21354009803d06ce0cc43cb8966807b1c642da89668027000463e836d00261c74017890f1242246420e806a805f107c017897500e2242a009c915143a256c15380128073051412d8a5c805b00042a5800b10ae0a8c14985f70182143c2ea83ef00da39cc5be8439024203a406983ed02c20f5c01e802d12ce39f4032402d8b6a16cc0168df0801700042a580c10016186c03a814506360c5c0368e7303e603947518039066a11d4016403995aa00e203ac135090207e2005cea300da00042a580c1062e0c6c005861900720bdc2198075028a29740ab83cb065a01e43cc82750e5a02541d64075863601b400580010a96338401c8135052e39842d78585000a013c12b89d307962cf403c404f809e247c1018960807300042a583c914ba04d414b8e610b5e1614002836d072e00e458f8341129101c607d894a805f0fdc67585f30bd6240a005c0010a9617dc0608317087e01c40318aed0a26175c14982a3036e00bc0054071862e0004060854b087e01c431a806d0c6210cc5aa407182b221f40a2406d8002152c2fb80c119c20c5c18d86410c7a223c36683a110ae113c335865d0cce11b423b806c8073342c126803880db16e41d3823f025a0f2452e806d026a01ec560836d072e2c7458f80a100e223cc07088f680e3080c0e58919122605bc488406580ca0e7c53684a0804f31940138c9680db297c09e825680d717ac0414065873e0194254849b172901965c884a31a61018e2e8899880330064695404f933a000c4d7404b8c320f8c139827715a22e7a001c04b002a2424000854b1b1a000c02c891e80970054025890900aa25cc101841f09da013c4a98949086609044bf806187822cea02ac015123e25cc000854b1af600b44bf817d12a5012e00a804b0b1a000448f802d00a9012e0e480150b1a012c02c8d7b002901664bf8909002a107c02f89490e0233842c680011262152c05f81e102ce28344b9817f0b0e16142da8bbf12ce1adc023822f090a016418f405f821a000202cc48f19d20a0c5ec40559ce638244268b7d01ca10e430d85fb03c20ac2029c221167a0e12028c7790101007e2078c07003e2df46a48e72809715342dc402d8862216430d81fb1082152c01685b880930edc62740478c7a2a7a020c97f114e254c48f89090fa21baa011c54b017500060008022807f080469c40399a2233f41248d26806f1864092863880631cac522402d81ca01f421c81a3034e110c08140298c3621642628d68804310dc5cf401f8bf613ea00dc57d0b9d001e101841f0be60fd405784c3000e200200bc017137e1bfc4e140178e02040200ac00112f9003e20d800e8027184c0df87430319003e1fe8441186e170c140400d907202e2004c5eb18bd000e143808e8003000c009800f001a10e400480471452331c0008b7d10e2299c0e8400d8006004c0008623002a04fc0064015859e000a009c009002600e4004801504162442009c0090656)) (q (ReplayFast.packedGroup 5 0x25242d985af077a1c040b58973174a135430a8a8f1856015c38f8881110e0bf422f8773105a1e3c0a486db0e82035c031852e800f00244b080150002002c30d80070872203c3ba8b9f0ee212ac01e89311b3a1c7c36d89091292229c0128099077a01344b980190026254c190893f01ba085a00cc5b500b9002e48f800b0012258400a8001000e203c3ba89310102254c1db8113127e10dc0188b1b00421b8411184ab015222f44a4806f1211002e00a80010016151c00480151af6001a005c5b90016247c30a800912c2107c00a80010c32001c5bb803715da203c4848531114e01a4498802501321f52005c009002a1dd40034009803225e400a8087121200042fb881b0ef234dc70e8d6b12fe229c36d871f001219e41b98bc50a62035c022818f003a16545558930801300540438909103625fc2f987431ad61c7c70e86db000217dc69b88a70ef200644bc81bd123e002c004861312621ca401f8545127e1f0c3e386831aae20b441e857b00d2192c2c781ed079e064401c85b512e6156c14586ff0172164424a84d909b605b41dc4019802a0ed400a80871212000402889530dea252420280190013005400085f71a6e229c3bc881b010e2424005893101320102003c97f12c2001c48f8027006a25840138cc7060a24fa003c97f12c2107c025800915e2013c2b5802b12f2184c1e08006809f25840308972801300544bf8059121225e402f85af129200244b9404b92c2107c1fb88a7146a00d602788a6804f00540008e73002e063c0258949003e24242f98027198e24fc20e8df30fda339c40089730d6e20f42d785b5004625e41a9802f12a61c8c01640278782229c00a804b1292007c48485f31ce6186400084470916200440189310fbe1f146ad817114e605cc52489a10126059c4b986f90d6e014c2d78ab3006a254c39a89791892106c3918026809739cc0c7801500022c341de87011212111c6a78801100624c441e8d5b001e2a3c3ff895312e616fc2e088410b6a019c4bc40458c3217dc0e184391b3a035473c86871616177c379859b160e3a542b4857513c61452005c0010bee186431c854700161b1c366811d008a3874661804a808b00042fb86190c72151c005850100b6011407c809f00c901160108e170089002e0058cc300b600042fb86190042385c31c8ca5159e01ac017897880d7166c3f484f5008901a648f80db114d002e005800101f2027c032804b1c39019602d8bf6809723fc02586190bee18e42168d6b080e205c616845b0d0e169c28f8ec9078e04ac034400b8c3200042fb8639010233cc10e85b90e52002c28184ff08e60fac34189ed013e) (ReplayFast.packedGroup 4 0x1002a17dc00386190006021c69b8e1d1ad619e416586db1c6e1c7c2d385310a8e0dcc0c78979005e035c01d87910059000e00a8619000e00044b0800303d239cc5be8017031e0024484899307ea229c2a58cc701ca35ec49f800b12920014122800d12f201542da802f001e254c0d182f7034e008c5a0818308ea011c6de819f17bd003e1db87230f1a12f4016400d8006001c00489091326229c663893f000a091400a80010a9635ec4bf85f312c2107400740058012242400380150002264c453854b1af625fc2f989610006331c49f841d001a0014007c8410b5e254c0248972800b003400380091212264c45380050002030400589490006005473981e912c225e403e80550b6a00bc20b8010801b001c00180091212264c4538cc7127e0c144b0400b8012242400380150002264c453854b1af625fc2f989610006331c49f841d060a00ca004c003002e39cc21c8961002a000432a801f1a9e25fc4a489df12620ef43808009004a003c4a98841034625e4059890702ce003402189730d6e006c014400992c20054001801f12920ef432a897f0002353c66386bf127e25cc20e82451855000e4b080150c32001c00085f7123e304c20f8203114e24242a58003038218ec6a7814703c202fc02f897912fe24c41ec81671836))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27141 : (runProg 6 (evenMask 217) (s27141,get4 s27141 0) p27141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h20 h56 h60 h64 h76 h80 h103 h108 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have u39 := (R (R (R (R (R Z5032 u12 12) u56 56) u76 76) u103 103) u120 120)
  have good : Claims4 f s27141 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,Z5599,Z779,Z779⟩,⟨(R u29 Z1509 29),Z7086,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2362 109)⟩,⟨⟨Z194,Z3873,Z194,Z194⟩,⟨Z1102,Z6134,Z1102,Z1102⟩,⟨(R Z1763 u97 97),(R Z7432 u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2603 113)⟩,⟨⟨Z354,(R (R Z4912 u12 12) u76 76),Z354,Z354⟩,⟨Z1203,Z6458,Z1203,Z1203⟩,⟨Z1962,Z7559,Z1962,Z1962⟩,(R u60 Z2959 60)⟩,⟨⟨Z504,Z5060,Z504,Z504⟩,⟨Z1384,Z6823,Z1384,Z1384⟩,(R u108 Z2175 108),Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z927,(R (R Z5770 u56 56) u120 120),Z927,Z927⟩,⟨(R u29 Z1564 29),(R Z7200 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u127 (R u109 Z2424 109) 127)⟩,⟨⟨Z267,(R (R Z4744 u12 12) u76 76),Z267,Z267⟩,⟨Z1135,Z6218,Z1135,Z1135⟩,⟨Z1824,(R Z7455 u80 80),Z1824,Z1824⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨Z370,(R (R Z4935 u12 12) u76 76),Z370,Z370⟩,⟨(R (R Z1250 u84 84) u120 120),Z6550,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u39 Z1987 39),Z7699,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u60 Z3002 60)⟩,⟨⟨Z538,Z5148,Z538,Z538⟩,⟨Z1406,(R Z6886 u80 80),Z1406,Z1406⟩,(R u108 Z2222 108),Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3721,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z5982,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1628 u64 64),Z7259,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2508 113)⟩,⟨⟨Z289,Z4773,Z289,Z289⟩,⟨Z1158,(R Z6314 u80 80),Z1158,Z1158⟩,⟨Z1856,Z7490,Z1856,Z1856⟩,(R Z2757 u56 56)⟩,⟨⟨Z398,(R (R Z4977 u12 12) u76 76),Z398,Z398⟩,⟨Z1327,(R Z6716 u80 80),Z1327,Z1327⟩,⟨Z2045,Z7835,Z2045,Z2045⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5243 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6951,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u45 Z2298 45),Z3427⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1003 20),Z6054,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1723,(R Z7402 u80 80),Z1723,Z1723⟩,(R u113 Z2553 113)⟩,⟨⟨(R u39 Z320 39),(R (R Z4855 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1183,Z6378,Z1183,Z1183⟩,⟨(R (R Z1920 u97 97) u103 103),Z7523,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u127 Z2828 127)⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,(R Z6785 u80 80),Z1350,Z1350⟩,(R u109 Z2115 109),(R Z3209 u125 125)⟩,⟨⟨(R Z719 u80 80),(R (R Z5450 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),Z7014,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2330 45),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z786,Z5608,Z786,Z786⟩,⟨(R u93 Z1529 93),Z7092,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2381⟩,⟨⟨(R u65 Z226 65),Z3877,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,Z6154,Z1114,Z1114⟩,⟨(R u39 Z1783 39),(R Z7436 u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u113 Z2613 113)⟩,⟨⟨Z358,(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),Z358,Z358⟩,⟨Z1209,Z6478,Z1209,Z1209⟩,⟨Z1969,Z7583,Z1969,Z1969⟩,Z2979⟩,⟨⟨(R Z508 u76 76),(R (R Z5098 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1390,Z6833,Z1390,Z1390⟩,Z2180,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5807 u56 56) u120 120),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1581 93),Z7209,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2459 u64 64)⟩,⟨⟨Z273,(R (R Z4749 u12 12) u76 76),Z273,Z273⟩,⟨Z1139,Z6246,Z1139,Z1139⟩,⟨Z1831,(R Z7463 u80 80),Z1831,Z1831⟩,(R u113 Z2708 113)⟩,⟨⟨Z374,(R (R Z4955 u12 12) u76 76),Z374,Z374⟩,⟨Z1254,Z6582,Z1254,Z1254⟩,⟨(R u39 Z2000 39),(R Z7722 u64 64),(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u127 Z3038 127)⟩,⟨⟨Z556,Z5163,Z556,Z556⟩,⟨Z1410,Z6898,Z1410,Z1410⟩,Z2231,Z3375⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3738,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z991 20),Z5998,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1632 u64 64),Z7285,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z293,Z4782,Z293,Z293⟩,⟨Z1167,(R Z6334 u80 80),Z1167,Z1167⟩,⟨Z1860,Z7498,Z1860,Z1860⟩,Z2777⟩,⟨⟨(R Z403 u80 80),(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1335,Z6725,Z1335,Z1335⟩,Z2069,(R Z3179 u64 64)⟩,⟨⟨Z671,(R (R Z5264 u56 56) u120 120),Z671,Z671⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6973,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,(R u45 Z2306 45),Z3455⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,⟨(R u20 Z1007 20),Z6070,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1737 u33 33),(R (R Z7410 u64 64) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2557 113)⟩,⟨⟨Z331,(R (R Z4872 u56 56) u120 120),Z331,Z331⟩,⟨Z1190,(R Z6398 u64 64),Z1190,Z1190⟩,⟨Z1937,Z7536,Z1937,Z1937⟩,(R u49 Z2895 49)⟩,⟨⟨Z465,(R (R Z5019 u12 12) u76 76),Z465,Z465⟩,⟨Z1355,Z6793,Z1355,Z1355⟩,(R Z2133 u97 97),(R u127 Z3246 127)⟩,⟨⟨Z724,(R (R Z5469 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1494 93),Z7054,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2334 45),Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z793,(R (R Z5668 u56 56) u120 120),Z793,Z793⟩,⟨(R u93 Z1533 93),Z7101,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u45 (R u39 Z2393 39) 45)⟩,⟨⟨Z244,(R (R Z4733 u12 12) u76 76),Z244,Z244⟩,⟨Z1124,Z6182,Z1124,Z1124⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7443 u64 64) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2617 113)⟩,⟨⟨Z362,(R (R Z4924 u12 12) u76 76),Z362,Z362⟩,⟨(R u20 Z1218 20),Z6498,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1973,Z7620,Z1973,Z1973⟩,Z2991⟩,⟨⟨Z525,(R (R Z5111 u56 56) u120 120),Z525,Z525⟩,⟨Z1394,Z6842,Z1394,Z1394⟩,(R Z2210 u44 44),Z3335⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,Z5919,Z936,Z936⟩,⟨(R u93 Z1591 93),Z7230,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u108 Z2467 108)⟩,⟨⟨Z281,Z4755,Z281,Z281⟩,⟨Z1143,Z6270,Z1143,Z1143⟩,⟨Z1848,(R (R Z7467 u64 64) u80 80),Z1848,Z1848⟩,(R u113 Z2720 113)⟩,⟨⟨Z380,(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),Z380,Z380⟩,⟨(R u93 Z1287 93),Z6654,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z7735,Z2030,Z2030⟩,Z3045⟩,⟨⟨(R Z560 u76 76),(R (R Z5183 u56 56) u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1414,(R Z6935 u80 80),Z1414,Z1414⟩,(R u108 Z2270 108),Z3393⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z995 20),Z6018,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1643,(R Z7305 u80 80),Z1643,Z1643⟩,(R u49 Z2525 49)⟩,⟨⟨Z297,Z4815,Z297,Z297⟩,⟨Z1174,Z6350,Z1174,Z1174⟩,⟨(R u108 Z1864 108),Z7504,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z2781 u120 120)⟩,⟨⟨(R u1 Z408 1),(R (R Z4995 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,Z6742,Z1342,Z1342⟩,(R (R Z2079 u103 103) u120 120),Z3183⟩,⟨⟨Z688,Z5296,Z688,Z688⟩,⟨(R u29 Z1474 29),Z6990,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2315 109),Z3462⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3833,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1044 29),Z6090,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,(R Z7417 u80 80),Z1753,Z1753⟩,(R u49 Z2577 49)⟩,⟨⟨Z343,(R (R Z4899 u56 56) u120 120),Z343,Z343⟩,⟨Z1195,Z6414,Z1195,Z1195⟩,⟨Z1946,Z7541,Z1946,Z1946⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z480 u12 12),(R (R Z5027 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1359,Z6803,Z1359,Z1359⟩,(R Z2159 u44 44),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z748,(R (R Z5490 u56 56) u120 120),Z748,Z748⟩,⟨(R u29 Z1501 29),(R Z7073 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2338 45),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,(R (R Z5734 u56 56) u120 120),Z883,Z883⟩,⟨Z1553,(R Z7151 u64 64),Z1553,Z1553⟩,(R u127 (R u109 Z2411 109) 127)⟩,⟨⟨Z261,(R (R Z4738 u12 12) u76 76),Z261,Z261⟩,⟨Z1131,Z6198,Z1131,Z1131⟩,⟨Z1818,(R Z7448 u80 80),Z1818,Z1818⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z366,(R (R Z4930 u12 12) u76 76),Z366,Z366⟩,⟨Z1235,Z6518,Z1235,Z1235⟩,⟨(R u39 Z1981 39),Z7637,(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z533 u12 12),Z5128,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1401,Z6860,Z1401,Z1401⟩,(R Z2214 u44 44),Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,Z5966,Z980,Z980⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7246,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R Z2485 u80 80)⟩,⟨⟨Z285,(R (R Z4764 u56 56) u120 120),Z285,Z285⟩,⟨Z1147,(R Z6298 u80 80),Z1147,Z1147⟩,⟨(R u108 Z1852 108),(R (R Z7482 u64 64) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2742⟩,⟨⟨Z389,(R (R Z4970 u12 12) u76 76),Z389,Z389⟩,⟨Z1307,(R Z6670 u64 64),Z1307,Z1307⟩,⟨(R u39 Z2035 39),Z7770,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u60 Z3067 60)⟩,⟨⟨Z564,(R (R Z5218 u56 56) u120 120),Z564,Z564⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z6941 u80 80),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R (R u108 (R Z2292 u76 76) 108) u124 124),Z3417⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z999 20),Z6034,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1654,Z7390,Z1654,Z1654⟩,(R u113 Z2549 113)⟩,⟨⟨Z308,Z4838,Z308,Z308⟩,⟨Z1179,Z6365,Z1179,Z1179⟩,⟨(R u45 (R u39 Z1885 39) 45),Z7514,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u1 Z421 1),(R (R Z5003 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1346,(R Z6781 u80 80),Z1346,Z1346⟩,Z2083,(R Z3205 u125 125)⟩,⟨⟨Z695,(R (R Z5427 u56 56) u120 120),Z695,Z695⟩,⟨(R u93 Z1484 93),Z7006,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2322 109),Z3471⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3860,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1082 93),Z6118,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1759 u97 97),(R Z7425 u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2589 49)⟩,⟨⟨(R Z350 u103 103),(R (R Z4908 u12 12) u76 76),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1199,Z6434,Z1199,Z1199⟩,⟨Z1954,(R Z7545 u64 64),Z1954,Z1954⟩,Z2946⟩,⟨⟨Z492,(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),Z492,Z492⟩,⟨Z1370,Z6815,Z1370,Z1370⟩,(R u108 Z2166 108),(R u127 Z3300 127)⟩,⟨⟨(R Z772 u80 80),(R (R Z5538 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),Z7082,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2358 109),Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z780,Z5601,Z780,Z780⟩,⟨(R u29 Z1510 29),Z7087,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2363 109)⟩,⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,Z6138,Z1107,Z1107⟩,⟨Z1765,(R (R Z7433 u64 64) u80 80),Z1765,Z1765⟩,(R u113 Z2604 113)⟩,⟨⟨Z355,(R (R Z4914 u12 12) u76 76),Z355,Z355⟩,⟨Z1204,Z6462,Z1204,Z1204⟩,⟨Z1963,Z7573,Z1963,Z1963⟩,(R u60 Z2962 60)⟩,⟨⟨Z505,Z5062,Z505,Z505⟩,⟨Z1385,Z6826,Z1385,Z1385⟩,(R u108 Z2176 108),Z3320⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,(R (R Z5775 u56 56) u120 120),Z928,Z928⟩,⟨(R u29 Z1565 29),Z7204,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2435⟩,⟨⟨Z268,(R (R Z4745 u12 12) u76 76),Z268,Z268⟩,⟨Z1136,(R Z6234 u80 80),Z1136,Z1136⟩,⟨Z1825,(R Z7459 u80 80),Z1825,Z1825⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z371,(R (R Z4952 u12 12) u76 76),Z371,Z371⟩,⟨(R Z1251 u120 120),Z6554,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z1996 39),Z7706,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u60 Z3009 60)⟩,⟨⟨Z550,(R (R Z5153 u56 56) u120 120),Z550,Z550⟩,⟨Z1407,Z6887,Z1407,Z1407⟩,(R u108 Z2223 108),Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z5986,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1629 u64 64),Z7263,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u113 Z2511 113)⟩,⟨⟨Z290,Z4777,Z290,Z290⟩,⟨Z1160,(R Z6318 u80 80),Z1160,Z1160⟩,⟨Z1857,Z7492,Z1857,Z1857⟩,Z2768⟩,⟨⟨(R Z400 u80 80),(R (R Z4979 u12 12) u76 76),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1329,Z6719,Z1329,Z1329⟩,⟨Z2048,Z7844,Z2048,Z2048⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5245,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,Z6953,Z1440,Z1440⟩,(R u45 Z2301 45),Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1004 20),Z6058,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1734 u33 33),(R Z7403 u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2554 113)⟩,⟨⟨Z321,Z4859,Z321,Z321⟩,⟨Z1184,Z6382,Z1184,Z1184⟩,⟨Z1924,Z7531,Z1924,Z1924⟩,(R u127 Z2831 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5010 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1351,(R Z6787 u80 80),Z1351,Z1351⟩,(R u109 Z2116 109),(R u127 Z3242 127)⟩,⟨⟨(R Z720 u80 80),Z5455,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),Z7022,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2331 45),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z787,Z5618,Z787,Z787⟩,⟨(R u93 Z1530 93),Z7093,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u45 Z2383 45)⟩,⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1119,(R Z6166 u64 64),Z1119,Z1119⟩,⟨(R Z1789 u33 33),(R Z7438 u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2614 113)⟩,⟨⟨Z359,(R (R Z4919 u12 12) u76 76),Z359,Z359⟩,⟨(R u20 Z1212 20),Z6482,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1970,Z7585,Z1970,Z1970⟩,Z2982⟩,⟨⟨(R Z509 u76 76),Z5100,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1391,(R Z6838 u64 64),Z1391,Z1391⟩,Z2187,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5848 u56 56) u120 120),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1582 93),Z7216,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z275,Z4751,Z275,Z275⟩,⟨Z1140,Z6250,Z1140,Z1140⟩,⟨Z1834,(R Z7464 u80 80),Z1834,Z1834⟩,(R u113 Z2713 113)⟩,⟨⟨Z377,(R (R Z4957 u12 12) u76 76),Z377,Z377⟩,⟨(R u29 Z1255 29),Z6586,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2001 39),Z7725,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u127 Z3042 127)⟩,⟨⟨Z557,(R (R Z5174 u56 56) u120 120),Z557,Z557⟩,⟨Z1411,(R Z6900 u64 64),Z1411,Z1411⟩,Z2235,Z3378⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z992 20),Z6006,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1637,(R Z7296 u80 80),Z1637,Z1637⟩,Z2522⟩,⟨⟨Z294,Z4804,Z294,Z294⟩,⟨Z1169,(R Z6338 u80 80),Z1169,Z1169⟩,⟨(R u108 Z1861 108),(R Z7500 u64 64),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2778⟩,⟨⟨(R Z404 u80 80),(R (R Z4989 u12 12) u76 76),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1336,(R Z6733 u80 80),Z1336,Z1336⟩,Z2071,(R Z3180 u64 64)⟩,⟨⟨Z682,(R (R Z5273 u56 56) u120 120),Z682,Z682⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6974,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,(R u45 Z2312 45),Z3456⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,⟨(R u20 Z1008 20),Z6078,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1749,(R Z7411 u80 80),Z1749,Z1749⟩,(R u113 Z2558 113)⟩,⟨⟨Z332,(R (R Z4885 u56 56) u120 120),Z332,Z332⟩,⟨Z1191,Z6402,Z1191,Z1191⟩,⟨Z1940,Z7537,Z1940,Z1940⟩,Z2916⟩,⟨⟨Z466,(R (R Z5022 u12 12) u76 76),Z466,Z466⟩,⟨Z1356,Z6795,Z1356,Z1356⟩,Z2136,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z729,Z5475,Z729,Z729⟩,⟨(R u93 Z1496 93),(R Z7068 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2335 45),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z797,(R (R Z5698 u56 56) u120 120),Z797,Z797⟩,⟨(R u93 Z1534 93),Z7110,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2395 45)⟩,⟨⟨Z247,(R (R Z4734 u12 12) u76 76),Z247,Z247⟩,⟨Z1125,Z6186,Z1125,Z1125⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7444 u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2626⟩,⟨⟨Z363,(R (R Z4925 u12 12) u76 76),Z363,Z363⟩,⟨(R Z1225 u56 56),Z6502,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1974,(R Z7622 u64 64),Z1974,Z1974⟩,Z2992⟩,⟨⟨Z528,Z5117,Z528,Z528⟩,⟨Z1395,Z6848,Z1395,Z1395⟩,(R Z2211 u44 44),Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z941 20),Z5954,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7232,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u108 Z2472 108)⟩,⟨⟨Z282,Z4756,Z282,Z282⟩,⟨Z1144,Z6274,Z1144,Z1144⟩,⟨(R u108 Z1849 108),(R Z7477 u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u113 Z2726 113)⟩,⟨⟨Z382,(R (R Z4964 u12 12) u76 76),Z382,Z382⟩,⟨(R u93 Z1292 93),Z6658,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2031 39),Z7742,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z561 u76 76),(R (R Z5188 u56 56) u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 Z1417 60),(R Z6936 u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u108 Z2273 108),Z3395⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z996 20),Z6022,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1645,(R (R Z7306 u64 64) u80 80),Z1645,Z1645⟩,(R u49 Z2528 49)⟩,⟨⟨Z298,(R (R Z4822 u56 56) u120 120),Z298,Z298⟩,⟨Z1175,Z6354,Z1175,Z1175⟩,⟨Z1867,Z7506,Z1867,Z1867⟩,(R Z2782 u120 120)⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z6758,Z1343,Z1343⟩,(R (R Z2080 u103 103) u120 120),Z3195⟩,⟨⟨Z689,(R (R Z5303 u56 56) u120 120),Z689,Z689⟩,⟨(R u29 Z1476 29),Z6992,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u109 Z2317 109),Z3463⟩⟩,⟨⟨⟨Z174,Z3854,Z174,Z174⟩,⟨(R u93 Z1070 93),Z6106,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1755,(R Z7421 u80 80),Z1755,Z1755⟩,(R u49 Z2578 49)⟩,⟨⟨Z347,(R (R Z4904 u12 12) u76 76),Z347,Z347⟩,⟨Z1196,Z6418,Z1196,Z1196⟩,⟨Z1948,Z7542,Z1948,Z1948⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z481 u12 12),(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1360,(R Z6805 u64 64),Z1360,Z1360⟩,(R Z2162 u44 44),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z767,(R (R Z5499 u56 56) u120 120),Z767,Z767⟩,⟨(R u29 Z1502 29),(R Z7074 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2339 45),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z894 20),Z5736,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1554 29),(R Z7162 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2412 109)⟩,⟨⟨Z262,(R (R Z4739 u12 12) u76 76),Z262,Z262⟩,⟨Z1132,Z6202,Z1132,Z1132⟩,⟨Z1819,(R Z7451 u80 80),Z1819,Z1819⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨Z367,(R (R Z4931 u12 12) u76 76),Z367,Z367⟩,⟨Z1241,Z6534,Z1241,Z1241⟩,⟨(R u39 Z1983 39),Z7680,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z534 u12 12),(R (R Z5134 u56 56) u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1402,Z6861,Z1402,Z1402⟩,(R u108 Z2218 108),Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z981,(R Z5970 u80 80),Z981,Z981⟩,⟨Z1606,(R Z7247 u64 64),Z1606,Z1606⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z286,Z4766,Z286,Z286⟩,⟨Z1148,(R Z6302 u80 80),Z1148,Z1148⟩,⟨(R u108 Z1853 108),(R Z7484 u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2751⟩,⟨⟨Z391,(R (R Z4972 u12 12) u76 76),Z391,Z391⟩,⟨Z1315,Z6674,Z1315,Z1315⟩,⟨(R u39 Z2037 39),Z7789,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z618,Z5224,Z618,Z618⟩,⟨(R u20 Z1424 20),(R Z6944 u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R (R u108 (R Z2293 u76 76) 108) u124 124),Z3420⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1000 20),(R Z6042 u80 80),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1655 u80 80),(R Z7398 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u39 Z309 39),(R (R Z4845 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1180,Z6366,Z1180,Z1180⟩,⟨(R u45 (R u39 Z1886 39) 45),Z7516,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z2787⟩,⟨⟨(R u65 Z434 65),(R (R Z5005 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R Z6782 u80 80),Z1347,Z1347⟩,(R u45 Z2084 45),(R Z3206 u125 125)⟩,⟨⟨Z696,Z5436,Z696,Z696⟩,⟨(R u93 Z1485 93),Z7010,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2324 109),Z3495⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3861,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1083 93),Z6122,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1760 u97 97),(R Z7426 u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2590 49)⟩,⟨⟨(R Z351 u103 103),(R (R Z4909 u12 12) u76 76),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1200,(R Z6446 u64 64),Z1200,Z1200⟩,⟨Z1956,Z7552,Z1956,Z1956⟩,(R u60 Z2947 60)⟩,⟨⟨Z495,(R (R Z5045 u12 12) u76 76),Z495,Z495⟩,⟨Z1380,(R Z6817 u64 64),Z1380,Z1380⟩,Z2170,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z5547 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1506 29),Z7083,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2359 109),Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z781,(R (R Z5604 u56 56) u120 120),Z781,Z781⟩,⟨(R u93 Z1527 93),Z7089,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2364 109)⟩,⟨⟨(R u1 Z201 1),Z3875,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1108,Z6146,Z1108,Z1108⟩,⟨(R u39 Z1770 39),(R Z7434 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2605 113)⟩,⟨⟨Z356,(R (R Z4915 u12 12) u76 76),Z356,Z356⟩,⟨(R u20 Z1206 20),Z6470,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1966,Z7575,Z1966,Z1966⟩,Z2965⟩,⟨⟨(R Z506 u76 76),(R (R Z5069 u56 56) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1388,Z6827,Z1388,Z1388⟩,(R u108 Z2177 108),Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z929,(R (R Z5779 u56 56) u120 120),Z929,Z929⟩,⟨(R u29 Z1567 29),Z7206,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z269,(R (R Z4746 u12 12) u76 76),Z269,Z269⟩,⟨Z1137,Z6238,Z1137,Z1137⟩,⟨Z1828,(R (R Z7460 u64 64) u80 80),Z1828,Z1828⟩,Z2681⟩,⟨⟨Z372,(R (R Z4953 u12 12) u76 76),Z372,Z372⟩,⟨(R (R Z1252 u84 84) u120 120),Z6558,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u39 Z1998 39),Z7709,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z3025 u63 63)⟩,⟨⟨Z551,Z5158,Z551,Z551⟩,⟨Z1408,Z6889,Z1408,Z1408⟩,(R u108 Z2224 108),Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z988 u81 81),Z5990,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1630 u64 64),Z7266,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u113 Z2512 113)⟩,⟨⟨Z291,Z4779,Z291,Z291⟩,⟨Z1165,(R Z6326 u80 80),Z1165,Z1165⟩,⟨(R u108 Z1858 108),Z7493,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2769⟩,⟨⟨(R Z401 u80 80),(R (R Z4980 u12 12) u76 76),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1330,Z6720,Z1330,Z1330⟩,⟨(R Z2056 u56 56),Z7846,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5247,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6963,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u45 Z2302 45),Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1005 20),Z6062,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1735 u33 33),(R Z7405 u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2555 113)⟩,⟨⟨Z328,(R (R Z4864 u56 56) u120 120),Z328,Z328⟩,⟨Z1186,Z6386,Z1186,Z1186⟩,⟨Z1934,Z7533,Z1934,Z1934⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z455,(R (R Z5015 u12 12) u76 76),Z455,Z455⟩,⟨Z1353,(R Z6791 u80 80),Z1353,Z1353⟩,(R u109 Z2121 109),(R u127 Z3244 127)⟩,⟨⟨(R Z721 u80 80),(R (R Z5460 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1491 93),Z7029,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2332 45),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z791,(R (R Z5621 u56 56) u120 120),Z791,Z791⟩,⟨(R u93 Z1531 93),(R Z7094 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 (R u39 Z2384 39) 45)⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1120,(R Z6174 u80 80),Z1120,Z1120⟩,⟨Z1800,(R Z7441 u80 80),Z1800,Z1800⟩,(R u113 Z2615 113)⟩,⟨⟨Z360,(R (R Z4922 u12 12) u76 76),Z360,Z360⟩,⟨(R u20 Z1213 20),Z6486,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1971,(R Z7587 u64 64),Z1971,Z1971⟩,Z2989⟩,⟨⟨(R Z511 u76 76),Z5104,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1392,Z6839,Z1392,Z1392⟩,Z2189,Z3331⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5853 u56 56) u120 120),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7219,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z276,Z4753,Z276,Z276⟩,⟨Z1141,Z6254,Z1141,Z1141⟩,⟨Z1837,(R Z7465 u80 80),Z1837,Z1837⟩,(R u113 Z2714 113)⟩,⟨⟨Z378,(R (R Z4959 u12 12) u76 76),Z378,Z378⟩,⟨(R u93 Z1281 93),Z6606,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2002 39),(R Z7731 u64 64),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u127 Z3043 127)⟩,⟨⟨Z558,Z5176,Z558,Z558⟩,⟨Z1412,(R Z6932 u80 80),Z1412,Z1412⟩,Z2241,Z3380⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z993 20),Z6010,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1639,(R Z7299 u80 80),Z1639,Z1639⟩,(R u49 Z2523 49)⟩,⟨⟨Z295,(R (R Z4809 u56 56) u120 120),Z295,Z295⟩,⟨Z1170,(R Z6342 u80 80),Z1170,Z1170⟩,⟨(R u108 Z1862 108),Z7501,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2779⟩,⟨⟨(R Z405 u80 80),(R (R Z4991 u12 12) u76 76),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1337,Z6734,Z1337,Z1337⟩,Z2074,(R Z3181 u64 64)⟩,⟨⟨Z685,(R (R Z5281 u56 56) u120 120),Z685,Z685⟩,⟨(R u29 Z1468 29),Z6976,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2313 109),Z3458⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3823,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u20 Z1009 20),Z6082,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1750,(R Z7412 u80 80),Z1750,Z1750⟩,Z2574⟩,⟨⟨Z334,(R (R Z4890 u56 56) u120 120),Z334,Z334⟩,⟨Z1192,Z6406,Z1192,Z1192⟩,⟨Z1943,(R Z7538 u64 64),Z1943,Z1943⟩,(R u113 Z2921 113)⟩,⟨⟨Z477,(R (R Z5023 u12 12) u76 76),Z477,Z477⟩,⟨Z1357,Z6798,Z1357,Z1357⟩,Z2145,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z746,Z5476,Z746,Z746⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7070 u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u45 Z2336 45),Z3551⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3637,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z799 u12 12),(R (R Z5703 u56 56) u120 120),(R Z799 u12 12),(R Z799 u12 12)⟩,⟨(R u93 Z1535 93),(R Z7117 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u45 (R u39 Z2397 39) 45)⟩,⟨⟨Z255,(R (R Z4736 u12 12) u76 76),Z255,Z255⟩,⟨Z1127,Z6190,Z1127,Z1127⟩,⟨(R Z1815 u97 97),(R Z7445 u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2628⟩,⟨⟨Z364,(R (R Z4926 u12 12) u76 76),Z364,Z364⟩,⟨Z1229,Z6510,Z1229,Z1229⟩,⟨Z1975,Z7625,Z1975,Z1975⟩,(R Z2993 u124 124)⟩,⟨⟨Z530,(R (R Z5123 u56 56) u120 120),Z530,Z530⟩,⟨Z1396,Z6850,Z1396,Z1396⟩,(R Z2212 u44 44),Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z962 u17 17),Z5958,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1593 93),Z7240,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u108 Z2473 108)⟩,⟨⟨Z283,Z4757,Z283,Z283⟩,⟨Z1145,Z6278,Z1145,Z1145⟩,⟨Z1850,(R (R Z7478 u64 64) u80 80),Z1850,Z1850⟩,(R Z2731 u125 125)⟩,⟨⟨Z385,(R (R Z4967 u12 12) u76 76),Z385,Z385⟩,⟨(R u93 Z1293 93),Z6662,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2032 39),Z7745,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z562 u76 76),Z5208,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u20 Z1418 20),(R Z6938 u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u108 Z2279 108),Z3399⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z997 20),(R Z6026 u64 64),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1650,Z7311,Z1650,Z1650⟩,(R u49 Z2530 49)⟩,⟨⟨Z299,Z4824,Z299,Z299⟩,⟨Z1177,Z6358,Z1177,Z1177⟩,⟨Z1871,Z7509,Z1871,Z1871⟩,(R Z2783 u120 120)⟩,⟨⟨(R u1 Z415 1),(R (R Z5000 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1344,(R Z6779 u80 80),Z1344,Z1344⟩,(R (R Z2081 u103 103) u120 120),Z3198⟩,⟨⟨Z693,(R (R Z5308 u56 56) u120 120),Z693,Z693⟩,⟨(R u29 Z1477 29),Z6995,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2319 109),Z3464⟩⟩,⟨⟨⟨Z180,Z3855,Z180,Z180⟩,⟨(R u93 Z1076 93),(R Z6110 u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1756,(R (R Z7422 u64 64) u80 80),Z1756,Z1756⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z348 u103 103),(R (R Z4906 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1197,Z6426,Z1197,Z1197⟩,⟨Z1951,Z7543,Z1951,Z1951⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z483 u12 12),(R (R Z5040 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1368,Z6807,Z1368,Z1368⟩,(R u108 Z2164 108),(R u127 Z3293 127)⟩,⟨⟨Z768,Z5526,Z768,Z768⟩,⟨(R u29 Z1503 29),(R Z7080 u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2356 109),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z908 u17 17),(R (R Z5748 u56 56) u120 120),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1555 29),Z7165,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u127 (R u109 Z2420 109) 127)⟩,⟨⟨Z263,(R (R Z4740 u12 12) u76 76),Z263,Z263⟩,⟨Z1133,Z6210,Z1133,Z1133⟩,⟨Z1821,(R (R Z7452 u64 64) u80 80),Z1821,Z1821⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z368,(R (R Z4932 u12 12) u76 76),Z368,Z368⟩,⟨(R Z1248 u84 84),Z6538,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u39 Z1984 39),Z7691,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z536 u12 12),(R (R Z5144 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1403,(R Z6873 u64 64),Z1403,Z1403⟩,(R u108 Z2219 108),Z3353⟩⟩,⟨⟨⟨Z87,Z3716,Z87,Z87⟩,⟨(R (R Z983 u81 81) u84 84),Z5974,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1623,Z7248,Z1623,Z1623⟩,(R u113 Z2506 113)⟩,⟨⟨Z287,Z4770,Z287,Z287⟩,⟨Z1154,(R Z6306 u80 80),Z1154,Z1154⟩,⟨Z1854,(R (R Z7485 u64 64) u80 80),Z1854,Z1854⟩,Z2754⟩,⟨⟨Z392,(R (R Z4973 u12 12) u76 76),Z392,Z392⟩,⟨Z1321,Z6678,Z1321,Z1321⟩,⟨(R u39 Z2039 39),Z7810,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5231 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1426 60),(R (R Z6945 u64 64) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R u108 (R Z2294 u76 76) 108) u124 124),Z3422⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1001 20),Z6046,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1656 u80 80),(R Z7399 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2551 113)⟩,⟨⟨(R u39 Z310 39),Z4850,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1181,Z6367,Z1181,Z1181⟩,⟨(R u109 Z1905 109),(R Z7521 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u39 Z2803 39)⟩,⟨⟨(R u65 Z440 65),(R (R Z5006 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R Z6783 u80 80),Z1348,Z1348⟩,(R Z2107 u33 33),(R Z3207 u125 125)⟩,⟨⟨Z714,(R (R Z5439 u56 56) u120 120),Z714,Z714⟩,⟨(R u93 Z1486 93),Z7011,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2326 109),Z3498⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3866,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1091 u81 81),Z6126,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1761 u97 97),(R Z7428 u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z352 u103 103),(R (R Z4910 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1201,Z6450,Z1201,Z1201⟩,⟨Z1960,Z7554,Z1960,Z1960⟩,Z2953⟩,⟨⟨Z502,(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),Z502,Z502⟩,⟨Z1381,Z6818,Z1381,Z1381⟩,Z2171,Z3317⟩,⟨⟨(R Z774 u80 80),(R (R Z5555 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1507 29),Z7084,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2360 109),Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3617,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z785,Z5606,Z785,Z785⟩,⟨(R u93 Z1528 93),Z7091,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2365 109)⟩,⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,Z6150,Z1111,Z1111⟩,⟨(R u39 Z1782 39),(R Z7435 u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u113 Z2612 113)⟩,⟨⟨Z357,(R (R Z4916 u12 12) u76 76),Z357,Z357⟩,⟨(R u20 Z1207 20),Z6474,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1967,Z7582,Z1967,Z1967⟩,Z2978⟩,⟨⟨(R Z507 u76 76),Z5093,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1389,Z6831,Z1389,Z1389⟩,(R u108 Z2178 108),Z3323⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5784 u56 56) u120 120),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1580 93),Z7207,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z270,(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120),Z270,Z270⟩,⟨Z1138,Z6242,Z1138,Z1138⟩,⟨Z1830,(R Z7462 u80 80),Z1830,Z1830⟩,(R u49 Z2682 49)⟩,⟨⟨Z373,(R (R Z4954 u12 12) u76 76),Z373,Z373⟩,⟨(R (R Z1253 u84 84) u120 120),Z6578,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u39 Z1999 39),Z7720,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u127 Z3037 127)⟩,⟨⟨Z555,(R (R Z5161 u56 56) u120 120),Z555,Z555⟩,⟨Z1409,Z6893,Z1409,Z1409⟩,(R u108 Z2225 108),Z3373⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z990 20),Z5994,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1631 u64 64),Z7270,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u113 Z2515 113)⟩,⟨⟨Z292,(R (R Z4780 u56 56) u120 120),Z292,Z292⟩,⟨Z1166,(R Z6330 u80 80),Z1166,Z1166⟩,⟨(R u108 Z1859 108),Z7495,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2770⟩,⟨⟨Z402,(R (R Z4982 u12 12) u76 76),Z402,Z402⟩,⟨Z1333,Z6723,Z1333,Z1333⟩,⟨Z2067,(R Z7847 u64 64),Z2067,Z2067⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5259,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6965,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,(R u45 Z2303 45),Z3454⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1006 20),Z6066,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1736 u33 33),(R Z7409 u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2556 113)⟩,⟨⟨Z329,Z4869,Z329,Z329⟩,⟨Z1187,Z6394,Z1187,Z1187⟩,⟨Z1936,Z7535,Z1936,Z1936⟩,Z2893⟩,⟨⟨Z459,(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),Z459,Z459⟩,⟨Z1354,(R (R Z6792 u64 64) u80 80),Z1354,Z1354⟩,(R u109 Z2122 109),(R u127 Z3245 127)⟩,⟨⟨Z722,Z5464,Z722,Z722⟩,⟨(R u93 Z1493 93),Z7039,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2333 45),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z792,(R (R Z5648 u56 56) u120 120),Z792,Z792⟩,⟨(R u93 Z1532 93),Z7096,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u45 Z2386 45)⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1122,Z6178,Z1122,Z1122⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7442 u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2616 113)⟩,⟨⟨Z361,(R (R Z4923 u12 12) u76 76),Z361,Z361⟩,⟨Z1215,Z6494,Z1215,Z1215⟩,⟨Z1972,Z7597,Z1972,Z1972⟩,Z2990⟩,⟨⟨Z512,Z5108,Z512,Z512⟩,⟨Z1393,Z6840,Z1393,Z1393⟩,Z2209,Z3333⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z934 u81 81),Z5875,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1590 93),Z7229,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u108 Z2466 108)⟩,⟨⟨Z277,Z4754,Z277,Z277⟩,⟨Z1142,Z6258,Z1142,Z1142⟩,⟨Z1847,(R Z7466 u80 80),Z1847,Z1847⟩,(R u113 Z2719 113)⟩,⟨⟨Z379,(R (R Z4960 u12 12) u76 76),Z379,Z379⟩,⟨(R u93 Z1286 93),Z6610,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2003 39),Z7733,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z559 u76 76),(R (R Z5179 u56 56) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1413,(R Z6934 u80 80),Z1413,Z1413⟩,(R u108 Z2269 108),Z3382⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z994 20),Z6014,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1641,(R Z7301 u80 80),Z1641,Z1641⟩,(R u49 Z2524 49)⟩,⟨⟨Z296,Z4814,Z296,Z296⟩,⟨Z1172,(R (R Z6346 u64 64) u80 80),Z1172,Z1172⟩,⟨Z1863,Z7503,Z1863,Z1863⟩,Z2780⟩,⟨⟨Z406,(R (R Z4993 u12 12) u76 76),Z406,Z406⟩,⟨Z1341,Z6735,Z1341,Z1341⟩,(R (R Z2077 u103 103) u120 120),(R Z3182 u64 64)⟩,⟨⟨Z686,(R (R Z5294 u56 56) u120 120),Z686,Z686⟩,⟨(R u29 Z1473 29),Z6984,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2314 109),Z3460⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3830,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1042,Z6086,Z1042,Z1042⟩,⟨Z1751,(R Z7415 u80 80),Z1751,Z1751⟩,(R u49 Z2576 49)⟩,⟨⟨Z340,(R (R Z4894 u56 56) u120 120),Z340,Z340⟩,⟨Z1193,Z6410,Z1193,Z1193⟩,⟨Z1945,Z7540,Z1945,Z1945⟩,(R u113 Z2927 113)⟩,⟨⟨Z478,(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),Z478,Z478⟩,⟨Z1358,Z6800,Z1358,Z1358⟩,Z2156,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z747,(R (R Z5477 u56 56) u120 120),Z747,Z747⟩,⟨Z1500,(R Z7071 u80 80),Z1500,Z1500⟩,(R u45 Z2337 45),Z3564⟩⟩⟩,⟨⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨(R Z802 u12 12),(R (R Z5713 u56 56) u120 120),(R Z802 u12 12),(R Z802 u12 12)⟩,⟨(R u93 Z1536 93),Z7122,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u109 Z2409 109)⟩,⟨⟨Z256,(R (R Z4737 u12 12) u76 76),Z256,Z256⟩,⟨Z1128,Z6194,Z1128,Z1128⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7447 u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u60 (R u20 Z2648 20) 60)⟩,⟨⟨Z365,(R (R Z4928 u12 12) u76 76),Z365,Z365⟩,⟨Z1230,Z6514,Z1230,Z1230⟩,⟨Z1976,(R Z7626 u64 64),Z1976,Z1976⟩,(R Z2994 u124 124)⟩,⟨⟨Z531,Z5127,Z531,Z531⟩,⟨Z1400,Z6857,Z1400,Z1400⟩,(R Z2213 u44 44),Z3341⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z979,Z5962,Z979,Z979⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7242,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u108 Z2478 108)⟩,⟨⟨Z284,Z4763,Z284,Z284⟩,⟨Z1146,(R Z6294 u80 80),Z1146,Z1146⟩,⟨Z1851,(R Z7481 u80 80),Z1851,Z1851⟩,Z2734⟩,⟨⟨Z386,(R (R Z4968 u12 12) u76 76),Z386,Z386⟩,⟨(R Z1304 u81 81),Z6666,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z2034 39),Z7761,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z563 u76 76),Z5213,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u60 Z1420 60),(R Z6940 u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R u108 (R Z2291 u76 76) 108) u124 124),Z3413⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z998 20),Z6030,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1653 u80 80),Z7312,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u49 Z2532 49)⟩,⟨⟨Z300,(R (R Z4834 u56 56) u120 120),Z300,Z300⟩,⟨Z1178,Z6362,Z1178,Z1178⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7513,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u1 Z420 1),(R (R Z5002 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1345,(R Z6780 u80 80),Z1345,Z1345⟩,(R Z2082 u120 120),Z3202⟩,⟨⟨Z694,Z5422,Z694,Z694⟩,⟨(R u29 Z1483 29),Z7003,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2321 109),Z3467⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3859,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1077 93),Z6114,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1757,(R Z7423 u80 80),Z1757,Z1757⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z349 u103 103),(R (R Z4907 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1198,Z6430,Z1198,Z1198⟩,⟨Z1953,Z7544,Z1953,Z1953⟩,(R Z2942 u125 125)⟩,⟨⟨Z491,(R (R Z5042 u12 12) u76 76),Z491,Z491⟩,⟨Z1369,Z6812,Z1369,Z1369⟩,(R u108 Z2165 108),(R u127 Z3294 127)⟩,⟨⟨(R Z771 u80 80),(R (R Z5528 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z7081 u64 64) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2357 109),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R (R Z5757 u56 56) u120 120),Z926,Z926⟩,⟨(R u29 Z1556 29),(R Z7196 u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2421 109)⟩,⟨⟨Z265,(R (R Z4742 u12 12) u76 76),Z265,Z265⟩,⟨Z1134,Z6214,Z1134,Z1134⟩,⟨Z1822,(R Z7453 u80 80),Z1822,Z1822⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z369,(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),Z369,Z369⟩,⟨(R (R Z1249 u84 84) u120 120),Z6546,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u39 Z1986 39),Z7694,(R u39 Z1986 39),(R u39 Z1986 39)⟩,Z2999⟩,⟨⟨(R Z537 u12 12),Z5146,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1404,Z6876,Z1404,Z1404⟩,(R u108 Z2221 108),Z3355⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨(R (R Z984 u81 81) u84 84),Z5978,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1627,Z7251,Z1627,Z1627⟩,(R u113 Z2507 113)⟩,⟨⟨Z288,Z4772,Z288,Z288⟩,⟨Z1155,(R Z6310 u80 80),Z1155,Z1155⟩,⟨(R u108 Z1855 108),(R Z7486 u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z2755 u56 56)⟩,⟨⟨Z395,(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),Z395,Z395⟩,⟨Z1323,Z6682,Z1323,Z1323⟩,⟨Z2041,Z7834,Z2041,Z2041⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5240,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6950,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u45 Z2297 45),Z3424⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1002 20),Z6050,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1712,(R Z7400 u80 80),Z1712,Z1712⟩,(R u113 Z2552 113)⟩,⟨⟨(R u39 Z315 39),Z4854,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1182,Z6370,Z1182,Z1182⟩,⟨(R u109 Z1906 109),Z7522,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5007 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R Z6784 u80 80),Z1349,Z1349⟩,(R u109 Z2110 109),(R Z3208 u125 125)⟩,⟨⟨(R Z718 u80 80),Z5441,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1487 93),Z7013,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R u109 Z2328 109) u125 125),Z3500⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3868,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1095,Z6130,Z1095,Z1095⟩,⟨(R Z1762 u97 97),(R Z7430 u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2602 113)⟩,⟨⟨Z353,(R (R Z4911 u12 12) u76 76),Z353,Z353⟩,⟨(R u20 Z1202 20),Z6454,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1961,(R Z7556 u64 64),Z1961,Z1961⟩,(R u60 Z2958 60)⟩,⟨⟨Z503,(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120),Z503,Z503⟩,⟨Z1383,Z6821,Z1383,Z1383⟩,(R u108 Z2174 108),Z3318⟩,⟨⟨Z776,(R (R Z5582 u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1508 29),Z7085,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2361 109),Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27141 ok27141)
