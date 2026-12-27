import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s32959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 91269397528596) (lf 57349)) (node (lf 6509797401) (lf 9297978751853001097240) (lf 6509797401) (lf 6509797401)) (node (lf 1581121) (lf 1966192) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 135250333057036) (lf 7986798631) (lf 7986798631))) (node (node (lf 110510650499205) (lf 3416479) (lf 8781478932684030279718) (lf 110510650499205)) (node (lf 1062952877965025444) (lf 6715398554930970476572) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15772246155) (lf 7527091332868290822190) (lf 15772246155) (lf 15772246155)) (node (lf 132507192090799) (lf 882795697320525860) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96766755192968) (lf 131951059927056) (lf 9003056051943247773766) (lf 96766755192968)) (node (lf 29140480991253) (lf 131951999451166) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726246480931749908) (lf 9298077847537477845046) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461493) (lf 1130517868833275972) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171532435) (lf 9298239956233342550032) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 9372026940224896368670) (lf 12416622745) (lf 12416622745)) (node (lf 16980353237) (lf 131955757547606) (lf 16980353237) (lf 16980353237)) (node (lf 16175079617) (lf 82472499068936) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 8781695095570539806740) (lf 4630585349)) (node (lf 98967590576260) (lf 116558433779736) (lf 98967590576260) (lf 98967590576260)) (node (lf 117111478853765) (lf 98967589650476) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960349040712) (lf 1130512367651176462) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217707533) (lf 6420151563962208682000) (lf 7674728336952530599984) (lf 42334217707533)) (node (lf 131403384971407) (lf 7527091322972686172188) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 7822338317239982850094) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856716849) (lf 1130504672680280102) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190509587) (lf 7379481334988652527632) (lf 8781713156148537688168) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 7895990176750040891422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 9371846814931498893376) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372058511608756486326) (lf 1130531063107223622) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1677893641) (lf 86871619387416) (lf 1677893641) (lf 1677893641)) (node (lf 1466539) (lf 105564793733166) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 1130493675550572552) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 129751499767816) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 8781587010278994346006) (lf 1006706695)) (node (lf 1035927981531652230) (lf 6641539521041959993372) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 126457260597382) (lf 8265006130714777223212) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040943787) (lf 1130511268542185492) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938927759) (lf 6715317483540607893520) (lf 8707908134668730171440) (lf 96217938927759)) (node (lf 35737416605713) (lf 109961632350236) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843385361) (lf 9372080992216517935150) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507191877809) (lf 1130504673351368752) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108257235077) (lf 7084369458605781860368) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 9297978755151535980574) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007691) (lf 8855401031261475225664) (lf 1007691) (lf 1007691)) (node (lf 2056427) (lf 1130537660848177232) (lf 2056427) (lf 2056427))) (node (node (lf 1286299) (lf 105563317338136) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 139650057355316) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 1071941932593037320) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 1062946276330831884) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 7305793448880598712356) (lf 13355835527)) (node (lf 59926403915789) (lf 112160655638556) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 131952938975276) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091597) (lf 882790749182656534) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5435957263) (lf 86871082516496) (lf 8781541999571487998020) (lf 5435957263)) (node (lf 1080961229026328720) (lf 9371900838335818137628) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1080978823225868432) (lf 138550545711156) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9224480056519836713138) (lf 882806692436803640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650327059) (lf 109960827043856) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 9298077834343338311710) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 138552156323916) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 1108013062084804712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999886538786652302) (lf 9371720692151699734552) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523358271) (lf 139650862661696) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 107762541953036) (lf 15638241445) (lf 15638241445)) (node (lf 3391789) (lf 6493992582353198022670) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1161938600137375748) (lf 3408193) (lf 101165002326036) (lf 1161938600137375748)) (node (lf 4362280977) (lf 8265006119719660945432) (lf 4362280977) (lf 4362280977)) (node (lf 12953526449) (lf 131955757547606) (lf 12953526449) (lf 12953526449)) (node (lf 15638257863) (lf 698140415144149006) (lf 15638257863) (lf 15638257863))) (node (node (lf 900799099506311300) (lf 3539325) (lf 114360350015526) (lf 900799099506311300)) (node (lf 61026184060943) (lf 7895990175650529263644) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162635) (lf 8855256906177794457646) (lf 59928820162635) (lf 59928820162635)) (node (lf 1144046262788374758) (lf 11007123492) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 936845489248256136) (lf 6641602564839673528336) (lf 130855843250256) (lf 936845489248256136)) (node (lf 64325255864341) (lf 6715389548831227346974) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 131953610063926) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975260759) (lf 1130531062973005892) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6715326495144419672198) (lf 85772107743256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499755) (lf 100067101294636) (lf 499755) (lf 499755)) (node (lf 16980353181) (lf 139654083887216) (lf 16980353181) (lf 16980353181)) (node (lf 3195139) (lf 91268592222216) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 8560036930209727168534) (lf 2483200005)) (node (lf 1026919682631049348) (lf 139648178307096) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377182341) (lf 9371756731943835041836) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175145191) (lf 16845488142) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000833945388945089052676) (lf 7526956208386795044880) (lf 8560181059691454447664) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 9297978754052024352796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062970472298815690) (lf 116559910174766) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129454063665) (lf 1130512369261789222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 8264925050528321617936) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 7084360459103108497438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 8855355995265201438784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023657) (lf 1098987171132375110) (lf 2023657) (lf 2023657))) (node (node (lf 84122774184073) (lf 7084261376612771282968) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 116559910174766) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 1130504670667014152) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326217) (lf 8707908112678497615880) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 135249997512726) (lf 1543626759)) (node (lf 11745468587) (lf 7822131141761518780444) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 7527172396562072010796) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930637) (lf 10403086356) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 711647915559436422) (lf 85771570872336) (lf 108863999754296) (lf 711647915559436422)) (node (lf 11216124826914795126800) (lf 8855355975473992138780) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716473473078722576) (lf 7896071253637961613364) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177937) (lf 1130512369932877872) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136348821) (lf 8855256889685120040976) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 7822284265248361283614) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 9372026958916594040896) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 15838961772) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1286173) (lf 116558433779736) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 1490998) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 85221680726028) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 1071957873766367244) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 8560181053094384680996) (lf 7305658333200028598407)) (node (lf 97318390292645) (lf 138548935098396) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 8855392013067104190508) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127393965) (lf 936833944711200790) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361882121) (lf 9297870661063897497616) (lf 127556503011396) (lf 44531361882121)) (node (lf 1466419) (lf 9298239962830412316700) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 7379562420672666271798) (lf 5839167571) (lf 5839167571)) (node (lf 68727329300533) (lf 1130517868027969592) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832446984199) (lf 8855355968876922372112) (lf 47832446984199) (lf 47832446984199)) (node (lf 1405158271937331252) (lf 131951999451166) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 8389402717) (lf 9298113888429124780108) (lf 8389402717) (lf 8389402717)) (node (lf 2089201) (lf 1130538762373087342) (lf 2089201) (lf 2089201))) (node (node (lf 2080612377) (lf 95667712540696) (lf 2080612377) (lf 2080612377)) (node (lf 8523341871) (lf 117661166649416) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 114359611817996) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 96766553096206) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 8781541973183208931348) (lf 1138823)) (node (lf 10625612833327407104016) (lf 109961363914776) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 55531042086981) (lf 6715398563727063498796) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911015) (lf 747682759824424974) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 3441023) (lf 135251071254566) (lf 1006739467)) (node (lf 97318524510375) (lf 7084360458003596869660) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 105564793733166) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788341934) (lf 1062939682415673380) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10134659219) (lf 94567664025616) (lf 8781695128555888640080) (lf 10134659219)) (node (lf 99517816152213) (lf 7822194193255813709854) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 9298122883533751631926) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783987) (lf 1098986071620747332) (lf 17114783987) (lf 17114783987))) (node (node (lf 7896026205551489900678) (lf 7526974227183351070744) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548467) (lf 1409068) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 9372081013107238862932) (lf 6510338079) (lf 6510338079)) (node (lf 3326211) (lf 8707655911099364409352) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 8781442895090918227990) (lf 10000343173)) (node (lf 1324114368627269638) (lf 9371909843336049639448) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1026937276696404100) (lf 8855256905078282829868) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16175145161) (lf 1130534357884059662) (lf 16175145161) (lf 16175145161))) (node (node (lf 81604190059559036492267526) (lf 8855121781696298680336) (lf 8560226095687728234544) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 105563585773596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 138550143057966) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 16845684774) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108257235091) (lf 6715425569931664982032) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508519) (lf 7896017198347805163550) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 117660629778496) (lf 778333) (lf 778333)) (node (lf 16443580601) (lf 13959913552) (lf 16443580601) (lf 16443580601))) (node (node (lf 828746454143238280) (lf 8264852997332330070040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 105565196386356) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 1130512367248523272) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 828752495148040204) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 91270471270436) (lf 4764917767)) (node (lf 15772016811) (lf 9297870667660967264284) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 7822338316140471222316) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016824881924623630630988) (lf 1071941933398343700) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 783713206178758790) (lf 9297861653864642740240) (lf 8781587028970692018232) (lf 783713206178758790)) (node (lf 132503030849709) (lf 117658213859356) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353741) (lf 7527172400960118521908) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506789224625) (lf 16845766704) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7822230220957885309074) (lf 7527136352371890192400) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 9298023791147809767454) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 8855355999663247949896) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 16846274670) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 120956816408724) (lf 139648178307096) (lf 120956816408724) (lf 120956816408724)) (node (lf 12684992669) (lf 138550679928886) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 90170355646476) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 13959299084) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205138888510980100) (lf 3309941) (lf 127554355527716) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 6715389547731715719196) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747652) (lf 9298239971626505338924) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9298240007368015970476) (lf 1071941933532561430) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3288473609) (lf 98965710602256) (lf 8707908145663846449220) (lf 3288473609)) (node (lf 16308936883) (lf 95668115193886) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 7896071254737473241142) (lf 14430134419) (lf 14430134419)) (node (lf 16443662549) (lf 1130533261190987832) (lf 16443662549) (lf 16443662549))) (node (node (lf 118207768879251) (lf 117657408552976) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 8855392005370522796062) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 9371909871923351961676) (lf 6241820701) (lf 6241820701)) (node (lf 17114603713) (lf 1071931485486940168) (lf 17114603713) (lf 17114603713))) (node (node (lf 2080579601) (lf 7527082313574408159256) (lf 2080579601) (lf 2080579601)) (node (lf 12953575583) (lf 1671244) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 127553751547916) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 107761669537806) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1089541) (lf 3342661) (lf 127553281785876) (lf 1089541)) (node (lf 1315106070263537668) (lf 7822338305145354944536) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 11953940561512800755716) (lf 7895990184446622285868) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870068535266164902) (lf 1130504671069667342) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957888523) (lf 5756068777307456864272) (lf 8560118009296671146032) (lf 24740957888523)) (node (lf 131403519221927) (lf 8855247889082935050268) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 9298023799943902789678) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946257) (lf 1130537657895387172) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 9371720687753653223440) (lf 135255500439656) (lf 14161207443)) (node (lf 101716973625493) (lf 6715398556030482104350) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 9372080996614564446262) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 1130517868967493702) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 8264843990133075312664) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 138550008840236) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 85221278056456) (lf 15101321431) (lf 15101321431)) (node (lf 3482023) (lf 108860778528776) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 108861718052886) (lf 13221666949)) (node (lf 100067236438150) (lf 9372080980121890029592) (lf 100067236438150) (lf 100067236438150)) (node (lf 12027736550504451858438) (lf 7527136367765052981292) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040960235) (lf 1130493676355878932) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 85771570872336) (lf 129754184122416) (lf 87420906365067)) (node (lf 62125695688749) (lf 8855301932278463594524) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395921) (lf 9371900848231422787630) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074449) (lf 1071947981182058534) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86321931657349) (lf 7822230214356251344912) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 7084369466302363254814) (lf 65424633159703) (lf 65424633159703)) (node (lf 761883) (lf 139650862661696) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 1130533262801600592) (lf 1040507) (lf 1040507))) (node (node (lf 101165338624136) (lf 94568200896536) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074925) (lf 116560312827956) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 16845438984) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 891809487940616204) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 8707655926492527198244) (lf 11208302727)) (node (lf 24741897609229) (lf 98966515908636) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 9298077842039919706156) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 747682760361295894) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854093) (lf 6420178585559972954128) (lf 135252279214136) (lf 26939175854093)) (node (lf 106114751766673) (lf 139648446742556) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 9371864822732938641460) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662547) (lf 1071953478740197424) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 8855301925681393827856) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 112160789856286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 138551887888456) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 16846340214) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080563215) (lf 94568200896536) (lf 2080563215) (lf 2080563215)) (node (lf 1564735) (lf 117660629778496) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 96767425511436) (lf 6778560549) (lf 6778560549)) (node (lf 3260711) (lf 15838576652) (lf 3260711) (lf 3260711)))) (node (node (node (lf 84122371432583) (lf 3187075) (lf 135250937036836) (lf 84122371432583)) (node (lf 8707709976289488486564) (lf 94568469331996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249747592) (lf 98967723868206) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826572574823) (lf 1130494776941264932) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 97316511015049) (lf 112159850332176) (lf 130855172161606) (lf 97316511015049)) (node (lf 1089971177462849682) (lf 112160789856286) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327135043605) (lf 109963377180726) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549813) (lf 1130538758749208632) (lf 16980549813) (lf 16980549813))) (node (node (lf 100615582834823) (lf 139647641436176) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 9298122870339612098590) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 131955623329876) (lf 15101305037) (lf 15101305037)) (node (lf 16980517057) (lf 8559955857719852957704) (lf 16980517057) (lf 16980517057))) (node (node (lf 6509813777) (lf 7084369463003828371480) (lf 6509813777) (lf 6509813777)) (node (lf 17114325175) (lf 139651667968076) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 130852286480396) (lf 7047274535) (lf 7047274535)) (node (lf 3211577) (lf 130851414065166) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 9002758786880050085908) (lf 90117)) (node (lf 4362313745) (lf 105563317338136) (lf 4362313745) (lf 4362313745)) (node (lf 4362543153) (lf 2064508) (lf 4362543153) (lf 4362543153)) (node (lf 6912794663) (lf 138005219033100) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370117) (lf 3441021) (lf 107763280150566) (lf 110511187370117)) (node (lf 1433647) (lf 7527055294175667142684) (lf 1433647) (lf 1433647)) (node (lf 128656552321162) (lf 100067235512366) (lf 128656552321162) (lf 128656552321162)) (node (lf 132507192058031) (lf 1130511269615927332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114358941237384) (lf 138548129792016) (lf 9076870049835984470086) (lf 114358941237384)) (node (lf 64324987412517) (lf 138549069316126) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 9371864823832450269238) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 13154607172) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488007) (lf 9372026932528314974224) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526425) (lf 9372080983420424912926) (lf 12953526425) (lf 12953526425)) (node (lf 14832803997) (lf 138552827412566) (lf 14832803997) (lf 14832803997)) (node (lf 1144052859925168320) (lf 8781325793804024987656) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 9076897043945958047764) (lf 1409392645)) (node (lf 125356406571173) (lf 117657945423896) (lf 125356406571173) (lf 125356406571173)) (node (lf 125907571875973) (lf 7822230229749414133804) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621353597059760200) (lf 936833944174329870) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42334217674757) (lf 6641512492847125954576) (lf 107763951239216) (lf 42334217674757)) (node (lf 131403384938639) (lf 100066027552796) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 7896125293534955274286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722695761) (lf 882796796832153638) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 29139004497941) (lf 7527055287578597376016) (lf 9076870068527682142312) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 8855220868584682405918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 112163071557696) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023669) (lf 1130533262130511942) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 6346391613663047041048) (lf 3825410069) (lf 3825410069)) (node (lf 1466523) (lf 109962840309806) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 1130494775062216712) (lf 17114587295) (lf 17114587295)) (node (lf 3227913) (lf 130851011411976) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 127553416003606) (lf 1543577607)) (node (lf 1400875) (lf 7084261378811794538524) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789254) (lf 8855301941074556616748) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9224444023324234301610) (lf 891797948303196180) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 7084252365015470014480) (lf 8781695110963702595632) (lf 96217938911371)) (node (lf 62126769446957) (lf 112160655638556) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192721) (lf 100067638165556) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177961) (lf 882802294390292528) (lf 16175177961) (lf 16175177961))) (node (node (lf 117110136316053) (lf 7527091316375616405520) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730988573316399126) (lf 9371765731446508404766) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608356753915930) (lf 9298122889031309770816) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072701) (lf 1130538760359821392) (lf 2072701) (lf 2072701))) (node (node (lf 1302683) (lf 109961363914776) (lf 1302683) (lf 1302683)) (node (lf 8389107741) (lf 105565330604086) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 1130534357481406472) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 1071953475719790604) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3244399) (lf 107763145932836) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 1277980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035271) (lf 138550008840236) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057627309) (lf 1130511268676403222) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44533509398543) (lf 7822131135164449013776) (lf 9002902928456405270596) (lf 44533509398543)) (node (lf 8855301943827497320592) (lf 8855401011470265925660) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080987069898653840) (lf 139650057355316) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007157) (lf 1130511270958104632) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371475) (lf 8855337954478412857360) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772813337) (lf 9371864810638310735902) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 139651667968076) (lf 1810525) (lf 1810525)) (node (lf 2089213) (lf 1130538761970434152) (lf 2089213) (lf 2089213))) (node (node (lf 999903581552459926) (lf 6641611576436974796824) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 112163608428616) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 138001863180300) (lf 16443613413) (lf 16443613413)) (node (lf 3457325) (lf 7305649321597894688782) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 8781478922788425629716) (lf 1106053)) (node (lf 6509764625) (lf 8855301930079440338968) (lf 6509764625) (lf 6509764625)) (node (lf 869299194305118384) (lf 138554572243056) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257831) (lf 1130485979371716622) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803497552822404) (lf 3359103) (lf 8560226090190170095654) (lf 900803497552822404)) (node (lf 61026049777679) (lf 8855220867485170778140) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 9297978763947629002798) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762366017710) (lf 16845668388) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 114361021636744) (lf 7084324422609508073488) (lf 134154378182736) (lf 114361021636744)) (node (lf 64324987297813) (lf 7084324430306089467934) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 138550679928886) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975162455) (lf 1130533261996294212) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7895918115861830975622) (lf 6420169582758764707864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 105564659515436) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 139654889193596) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 8707610875103090622472) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 96767089967126) (lf 4630683653)) (node (lf 1368103) (lf 8855392002071987912728) (lf 1368103) (lf 1368103)) (node (lf 1026937276964864197) (lf 7084369473998944649260) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 132506789404873) (lf 1044920335231418382) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017446539126980612) (lf 83572547584016) (lf 8707755012281399296048) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 9371765730346996776988) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472097464516) (lf 117659421818926) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577312605488510992432) (lf 936839992360697894) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46732801122309) (lf 8855220860888101011472) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424645268) (lf 7379508364282998194206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 9298077853035035983936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023609) (lf 1130537660177088582) (lf 2023609) (lf 2023609))) (node (node (lf 101715094462613) (lf 7526983234382605828120) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 131953073193006) (lf 2056347) (lf 2056347)) (node (lf 15101321425) (lf 882790748243132424) (lf 15101321425) (lf 15101321425)) (node (lf 3178765) (lf 738668406630367244) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 8707908120375079010326) (lf 2617368583)) (node (lf 11611234443) (lf 7895918118056491204636) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 109962706092076) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930605) (lf 16845537300) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783705509597364358) (lf 7822122127965194256400) (lf 8781541992974418231352) (lf 783705509597364358)) (node (lf 11216124835161333661712) (lf 9298077833243826683932) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123709085556937) (lf 8855301945472603127860) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177905) (lf 936845489918836784) (lf 16175177905) (lf 16175177905))) (node (node (lf 117110136283269) (lf 9297978747454954586128) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 7896071241543333707806) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 9372081002112122585152) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 16846258284) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1946329101) (lf 117657945423896) (lf 1946329101) (lf 1946329101)) (node (lf 12685058221) (lf 117659958689846) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 85222083428364) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 13153894412) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3408241) (lf 8707755005684329529380) (lf 1122313)) (node (lf 130304007577771) (lf 139648446742556) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 8855401020266358947884) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007368016167116) (lf 16845553686) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3288473613) (lf 9371657637358869921808) (lf 129755526299716) (lf 3288473613)) (node (lf 3691421747) (lf 9372026939125384740892) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 7527136373262611120182) (lf 14430150867) (lf 14430150867)) (node (lf 68727329169461) (lf 12349300792) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84022336846697872777953286) (lf 9298077826646756917264) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405154423445291032) (lf 138549069316126) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510321693) (lf 9371900864724097204300) (lf 6510321693) (lf 6510321693)) (node (lf 2089185) (lf 666607512983797768) (lf 2089185) (lf 2089185))) (node (node (lf 2080612369) (lf 8855220865286147522584) (lf 2080612369) (lf 2080612369)) (node (lf 8523341855) (lf 131954818023496) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 138002668584972) (lf 16443547813) (lf 16443547813)) (node (lf 3178801) (lf 8707655914397899292686) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 114359142055956) (lf 1204359)) (node (lf 1351717) (lf 7822320290746845429784) (lf 1351717) (lf 1351717)) (node (lf 46734412128261) (lf 7379481350381815316524) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577781959) (lf 1130494775464869902) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3473791) (lf 8707908129171172032550) (lf 11476787339)) (node (lf 97318524510351) (lf 7379508363183486566428) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162573) (lf 7822284274044454305838) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 1130533259848810532) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013707411) (lf 7822194185559232315408) (lf 8781713142954398154832) (lf 12013707411)) (node (lf 134702322573477) (lf 8855211861385427648542) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098995421161226388) (lf 9371909859828724056118) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880247) (lf 1130537660042870852) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026205551422750854) (lf 85772107743256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 116559775957036) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 9298239994716249522262) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 101164197019656) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 101165136543766) (lf 11074084997)) (node (lf 1324114369164140550) (lf 8855446045267516456984) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1026937276964839556) (lf 9297978762848117375020) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1080992019110461640) (lf 1130538755930636302) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961376916589078724614) (lf 9297843639466133225488) (lf 8707800048277673082928) (lf 9961376916589078724614)) (node (lf 1450033) (lf 7822284264148849655836) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 139649654702126) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194349) (lf 1044926383417786406) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339626131) (lf 7084360451406527102992) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 8855247890182446678046) (lf 65424767508503) (lf 65424767508503)) (node (lf 761939) (lf 123158187999296) (lf 761939) (lf 761939)) (node (lf 1908921) (lf 16846028880) (lf 1908921) (lf 1908921))) (node (node (lf 84122707067016) (lf 8855148807692109463576) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575917) (lf 109963242962996) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 936833943771676680) (lf 876645) (lf 876645)) (node (lf 3244303) (lf 891802890870751244) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 6789194542823244169252) (lf 4765048839)) (node (lf 15771984011) (lf 9371657643955939688476) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 7896125292435443646508) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016382146554406048989228) (lf 1130537656821645332) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1187857) (lf 9371648630159615164432) (lf 127555697705016) (lf 1187857)) (node (lf 106114751783057) (lf 123155772080156) (lf 106114751783057) (lf 106114751783057)) (node (lf 123709085556881) (lf 112162266251316) (lf 123709085556881) (lf 123709085556881)) (node (lf 16174948529) (lf 1044931880975925296) (lf 16174948529) (lf 16174948529))) (node (node (lf 7822230218758660702340) (lf 105562780467216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 9371810767442782191646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 117661166649416) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 16375832692) (lf 2089087) (lf 2089087))) (node (node (lf 990895282651873428) (lf 6715389545532692463640) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091053) (lf 109964048269376) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 137999715434508) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 1044949469739221004) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 129753378816036) (lf 9740205143286557491204)) (node (lf 130304812916909) (lf 7084324429206577840156) (lf 130304812916909) (lf 130304812916909)) (node (lf 936859236700815496) (lf 9372026947921477763116) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298226494919463764140) (lf 1130537656955863062) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5435957257) (lf 100065222246416) (lf 114362497499206) (lf 5435957257)) (node (lf 12282388627) (lf 98966650126366) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 8855301946572114755638) (lf 16309182611) (lf 16309182611)) (node (lf 16443662517) (lf 1071957876786708536) (lf 16443662517) (lf 16443662517))) (node (node (lf 87421443301511) (lf 123154966773776) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 9298113863140357341214) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369933) (lf 9372026965513663807564) (lf 8389369933) (lf 8389369933)) (node (lf 2072817) (lf 6051198663690790535176) (lf 2072817) (lf 2072817))) (node (node (lf 4362330137) (lf 98966247473176) (lf 4362330137) (lf 4362330137)) (node (lf 17114341567) (lf 116561923440716) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 138004279394316) (lf 7449944167) (lf 7449944167)) (node (lf 3424565) (lf 108861181181966) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 872488965) (lf 3162439) (lf 129752305074196) (lf 872488965)) (node (lf 10773348927599370608644) (lf 8855355973274968883224) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11953940565910847266820) (lf 8855220876281263800364) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1908841) (lf 882790748645785614) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932939) (lf 5829855753602429288464) (lf 8707691961886615994416) (lf 42333143932939)) (node (lf 105015240155279) (lf 9297969746852769595420) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114897932) (lf 9371810776238875213870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946225) (lf 1130538757407031332) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7748434236364146507923) (lf 6641611572038928285712) (lf 130857722298476) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 7527055295275178770462) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672278) (lf 109964048269376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 13288824902) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910025) (lf 8855139800492854706200) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 139649520484396) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 137997836189704) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 114358336749576) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 8781541974282720559126) (lf 13221798021)) (node (lf 126456052433063) (lf 86871887822876) (lf 126456052433063) (lf 126456052433063)) (node (lf 118210990497927) (lf 105564659515436) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726091) (lf 1130500273425743892) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387275) (lf 6346382602065745772560) (lf 130853695766576) (lf 96216999387275)) (node (lf 35737416622097) (lf 9298023790048298139676) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843418129) (lf 9298122879135705120814) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074417) (lf 1130534359494672422) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99516339658901) (lf 8855247882485865283600) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 7527091324072197799966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778315) (lf 8855392024062220468288) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 1071971070926241872) (lf 2072827) (lf 2072827))) (node (node (lf 237595) (lf 95667712540696) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 123157382692916) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 1044920334828765192) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 936845484885409804) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 101166076067876) (lf 13355786375)) (node (lf 26941055082509) (lf 100066027552796) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 9371864818334892130348) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639725) (lf 1130494776001740822) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898509) (lf 6641539514444890226704) (lf 8781695115361749106744) (lf 44531361898509)) (node (lf 132503030833297) (lf 7896161312436369653788) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178546321) (lf 116560312827956) (lf 132505178546321) (lf 132505178546321)) (node (lf 16443662515) (lf 1130534360165761072) (lf 16443662515) (lf 16443662515))) (node (node (lf 17044108140563) (lf 9298023783451228373008) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651826838) (lf 7822338308443889827870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 116561923440716) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 1130533264412213352) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 7822194189957278826520) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 123158187999296) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 138000520839180) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 1062977062656868364) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110510650499207) (lf 3219847) (lf 8707908128071660404772) (lf 110510650499207)) (node (lf 1062946280693907620) (lf 8855211860285916020764) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1044949476249731208) (lf 8855247898978539700270) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826572574767) (lf 1130500274499485732) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697059465) (lf 1179664) (lf 134153707094086) (lf 114908697059465)) (node (lf 1482805) (lf 1294366) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 112162400469046) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443547861) (lf 891820488761327684) (lf 16443547861) (lf 16443547861))) (node (node (lf 118207768879239) (lf 8855391997673941401616) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639129) (lf 9371909846634584522782) (lf 12416639129) (lf 12416639129)) (node (lf 16980386013) (lf 138552693194836) (lf 16980386013) (lf 16980386013)) (node (lf 1974497) (lf 8707529810309797806088) (lf 1974497) (lf 1974497))) (node (node (lf 6510092319) (lf 7379517368183718068248) (lf 6510092319) (lf 6510092319)) (node (lf 12819226783) (lf 1736788) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 138004682096652) (lf 7449927751) (lf 7449927751)) (node (lf 3277113) (lf 82473304375316) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 96766955749396) (lf 155653)) (node (lf 6509797393) (lf 7822284261949826400280) (lf 6509797393) (lf 6509797393)) (node (lf 11806208975238779568176) (lf 2080894) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040927463) (lf 698139315632504846) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187435657) (lf 3473789) (lf 108862791794726) (lf 110511187435657)) (node (lf 26941189316623) (lf 95667980976156) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 7822239238048180518958) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 891802896575283236) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 936845489248256136) (lf 139647641436176) (lf 127557308317776) (lf 936845489248256136)) (node (lf 31339638464533) (lf 139648580960286) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 116560447045686) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298262528114529304756) (lf 16845930564) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118208171532423) (lf 9372080975723843518480) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992472) (lf 95669054717996) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353229) (lf 139652339056726) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 90169080578056) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 90170020102166) (lf 2483134469)) (node (lf 125355869642884) (lf 131951596797976) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377247941) (lf 8855247897879028072492) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621357445551800392) (lf 1130517865209397262) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 42334217805837) (lf 6715299469142098378768) (lf 8707746005082144538672) (lf 42334217805837)) (node (lf 131404458745999) (lf 7822239228152575868956) (lf 131404458745999) (lf 131404458745999)) (node (lf 990906280989769924) (lf 8855355985369596788782) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129722695729) (lf 1130511269750145062) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46731190542357) (lf 95667175669776) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 9297942726354516951070) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 7822338327135587500096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577896681) (lf 1071965573368102982) (lf 16577896681) (lf 16577896681))) (node (node (lf 31337759285257) (lf 6420178589958019465240) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 112161863598126) (lf 2056371) (lf 2056371)) (node (lf 1144037465621446814) (lf 792718755695558664) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3260681) (lf 134149546344456) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 129752439291926) (lf 2617319431)) (node (lf 3154485291) (lf 7526983236581629083676) (lf 3154485291) (lf 3154485291)) (node (lf 126458200121478) (lf 9298023798844391161900) (lf 126458200121478) (lf 126458200121478)) (node (lf 1941613) (lf 1130512368053829652) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 7379400270195359711248) (lf 8781713125362212110384) (lf 96217938911367)) (node (lf 62125695672337) (lf 7822338307344378200092) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396644407632368042000) (lf 7527136372163099492404) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057856721) (lf 1130511270421233712) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516339626117) (lf 100065222246416) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 7527136360068471586846) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827037) (lf 9371909865326282195008) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347516) (lf 15570526312) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269907) (lf 112160387203096) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 109963377180726) (lf 12953559221) (lf 12953559221)) (node (lf 133056612319460) (lf 1130537656016338952) (lf 133056612319460) (lf 133056612319460)) (node (lf 3211553) (lf 12348489740) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 8560172045895129923620) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 116558702215196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614601) (lf 139649520484396) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590605) (lf 891797948437413910) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1140957193) (lf 8264852992934283558928) (lf 114362363281476) (lf 1140957193)) (node (lf 1080969475564880016) (lf 9298122869240100470812) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1080987069898621072) (lf 9298239976024551850036) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 68727329415253) (lf 891813891691561016) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47832446984211) (lf 112159850332176) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953558553) (lf 116558836432926) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321749) (lf 7896161338824648720460) (lf 6510321749) (lf 6510321749)) (node (lf 17114833137) (lf 1130534364192292972) (lf 17114833137) (lf 17114833137))) (node (node (lf 999903581552459918) (lf 7084333434206809341976) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 1638472) (lf 8523341879) (lf 8523341879)) (node (lf 15906676933) (lf 108862053597196) (lf 15906676933) (lf 15906676933)) (node (lf 3506477) (lf 90169483231246) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 107762072190996) (lf 1138821)) (node (lf 6510092313) (lf 9298023787849274884120) (lf 6510092313) (lf 6510092313)) (node (lf 1613893) (lf 139654083887216) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 738675560569667598) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803498022609030) (lf 3383707) (lf 127554489745446) (lf 900803498022609030)) (node (lf 91277957943850287122169894) (lf 9297942725255005323292) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551710733) (lf 9371765740242601426990) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080995317913796782) (lf 1044925283906158628) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 7379472327789397770256) (lf 135253889826896) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 7527046288075924013086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364932) (lf 139650191573046) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 1071964473856475204) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551489900690) (lf 6715317487938654404632) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 94905178124558540946620442) (lf 109962706092076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 9298122900026426048596) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 7674638242969750470664) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 8560081966206000955414) (lf 4630814725)) (node (lf 56628540203047) (lf 9371900836136794882072) (lf 56628540203047) (lf 56628540203047)) (node (lf 954875284611965060) (lf 100067101294636) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638257865) (lf 1130531059349127182) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 7822104113566684741648) (lf 8781541988576371720240) (lf 1171471)) (node (lf 8781505959783715651726) (lf 7379562406379015110684) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062970472298815684) (lf 123156980039726) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13577312605488510795824) (lf 1130517866820010022) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 86321931657363) (lf 9297942718657935556624) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 7527082316872943042590) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 9371864829330008408128) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007273) (lf 1107994370387132486) (lf 2007273) (lf 2007273))) (node (node (lf 101715094462601) (lf 86871619387416) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 138550143057966) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305041) (lf 1130511267736879112) (lf 15101305041) (lf 15101305041)) (node (lf 3195149) (lf 9932275724) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 8781695096670051434518) (lf 4764852231)) (node (lf 15772000427) (lf 8264852999531353325596) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 8855337969871575646252) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722466349) (lf 1044920335634071572) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908618) (lf 8264843985735028801552) (lf 114361557975096) (lf 783713206245908618)) (node (lf 106114751783085) (lf 9371864809538799108124) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178579145) (lf 9298023803242437673012) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 1130517867491098672) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6641530511650192507012) (lf 9371765723749927010320) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418983) (lf 8265006123018195828766) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810587) (lf 112163608428616) (lf 1810587) (lf 1810587)) (node (lf 16980549869) (lf 15972810779) (lf 16980549869) (lf 16980549869))) (node (node (lf 85837127663780156267462668) (lf 131951596797976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 123157516910646) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 137998641561612) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 13288128524) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 8781541981979301953572) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 6420241642551826022428) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 9298122878036193493036) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007368016167084) (lf 1044920335768289302) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5435957261) (lf 94567664025616) (lf 130855037943876) (lf 5435957261)) (node (lf 12282405043) (lf 9372080982320913285148) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 105565330604086) (lf 16309199059) (lf 16309199059)) (node (lf 13724904574675183108148) (lf 16845832248) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87421443301523) (lf 9371864802941729341456) (lf 87421443301523) (lf 87421443301523)) (node (lf 1405158271937331224) (lf 139648580960286) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6241820749) (lf 8855401037858544992332) (lf 6241820749) (lf 6241820749)) (node (lf 2089153) (lf 792708304429219848) (lf 2089153) (lf 2089153))) (node (node (lf 4362330141) (lf 9371729699350954491928) (lf 4362330141) (lf 4362330141)) (node (lf 12953575607) (lf 138551887888456) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 1269772) (lf 15369543845) (lf 15369543845)) (node (lf 3211569) (lf 8781442890692871716878) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 8560226080294565445652) (lf 1204363)) (node (lf 29140078338053) (lf 9371846792941266337816) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953940565911115726917) (lf 7527055302971760164908) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16577781927) (lf 792718756098211854) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3506559) (lf 7674674293757002055728) (lf 13624270987)) (node (lf 105015240155303) (lf 7527082315773431414812) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551661581) (lf 7896071250339426730030) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 1071946881670430756) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 8855211853688846254096) (lf 129757942218856) (lf 14161191059)) (node (lf 134702322573461) (lf 9297933719155262193694) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 9298239977124063477814) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783959) (lf 1130538759554515012) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 7822122132363240767512) (lf 1253401) (lf 1253401)) (node (lf 1548443) (lf 117659287601196) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 9372081014206750490710) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 8781478916191355863048) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 8781478923887937257494) (lf 13221568645)) (node (lf 100617059360903) (lf 9298239960631389061144) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 9371765739143089799212) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 1130485979774369812) (lf 1925227) (lf 1925227))) (node (node (lf 9961448974183116652550) (lf 9371630615761105649680) (lf 8781587024572645507120) (lf 9961448974183116652550)) (node (lf 35737416622125) (lf 7896071240443822080028) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388905489) (lf 7896161322331974303790) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107217) (lf 1130531060959739942) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525670547) (lf 7527082309176361648144) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 9297969747952281223198) (lf 30239992635415) (lf 30239992635415)) (node (lf 761931) (lf 131954281152576) (lf 761931) (lf 761931)) (node (lf 135256306679992) (lf 1044949473161969744) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 101165338640532) (lf 9297870665461944008728) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575901) (lf 112162266251316) (lf 4362575901) (lf 4362575901)) (node (lf 942181) (lf 1130517864806744072) (lf 942181) (lf 942181)) (node (lf 3277079) (lf 11006148620) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 7305703376888051138596) (lf 9597689991)) (node (lf 1053937981860438154) (lf 94568469331996) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729796874309) (lf 8265060173910305767468) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873101) (lf 1130538756333289492) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9346855575561) (lf 86871082516496) (lf 129754720993336) (lf 9346855575561)) (node (lf 132504104607919) (lf 131951865233436) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178579089) (lf 8855355988668131672116) (lf 132505178579089) (lf 132505178579089)) (node (lf 8892402629997261095088) (lf 1130531061630828592) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7822230220957683957892) (lf 7822284257551779889168) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 7527172388865490616350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 123158724870216) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529086) (lf 16846323828) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120958896808090) (lf 7084324427007554584600) (lf 120958896808090) (lf 120958896808090)) (node (lf 16980091037) (lf 1572928) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 91269867290636) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 1062963868517138444) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205143287027277830) (lf 3277175) (lf 130852890460196) (lf 9740205143287027277830)) (node (lf 130304812884133) (lf 7379472334386467536924) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 9372080991117006307372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9298240007367613317292) (lf 1130538756467507222) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 44533509398537) (lf 105562780467216) (lf 127556637229126) (lf 44533509398537)) (node (lf 16308953267) (lf 100066161770526) (lf 16308953267) (lf 16308953267)) (node (lf 1089988771796639890) (lf 9298023804341949300790) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104664576181) (lf 1130534360702631992) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985504407) (lf 131951059927056) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 9371900839435329765406) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 9372081008709192351820) (lf 8389369885) (lf 8389369885)) (node (lf 2072801) (lf 7674512142180183867400) (lf 2072801) (lf 2072801))) (node (node (lf 6509813785) (lf 7896017195049270280216) (lf 6509813785) (lf 6509813785)) (node (lf 12819292335) (lf 131955086458956) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 129752774836236) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 114358739402766) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1409359877) (lf 3211591) (lf 130851816718356) (lf 1409359877)) (node (lf 99517413499013) (lf 9298077831044803428376) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 7084360466799689891884) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282160193960349040712) (lf 1130511268139532302) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740957921293) (lf 83572547584016) (lf 8781478938181588418608) (lf 24740957921293)) (node (lf 131404458762415) (lf 9371756723147742019612) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886871749) (lf 109962840309806) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913489) (lf 792724804284579878) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 6715398548333900709904) (lf 134156257230956) (lf 1220629)) (node (lf 103915996881045) (lf 95668115193886) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 7822320312737077985344) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 16845946950) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410071) (lf 9297861658262689251352) (lf 3825410071) (lf 3825410071)) (node (lf 1564827) (lf 98967723868206) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 698136016694919176) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 8781587002582412951560) (lf 3547567) (lf 3547567)))) (node (node (node (lf 882795696851320965) (lf 3318163) (lf 114359276273686) (lf 882795696851320965)) (node (lf 126455515504774) (lf 6346391615862070296604) (lf 126455515504774) (lf 126455515504774)) (node (lf 126458200129735) (lf 7822284272944942678060) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906726059) (lf 1130504671472320532) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365063) (lf 6420169578360718196752) (lf 134152230699056) (lf 87420906365063)) (node (lf 62126769446959) (lf 9371810766343270563868) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 9371909855430677545006) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194321) (lf 1130537658029604902) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108525703317) (lf 9297969740255699828752) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 100066161770526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778267) (lf 9298113881832055013440) (lf 778267) (lf 778267)) (node (lf 2089211) (lf 1130534362313244752) (lf 2089211) (lf 2089211))) (node (node (lf 253979) (lf 98966247473176) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 131953475846196) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 1130531058946473992) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 11811553292) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134610055) (lf 3178861) (lf 8707691955289546227748) (lf 10134610055)) (node (lf 59926672416805) (lf 105563585773596) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 116559775957036) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057823949) (lf 792718756635082774) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 26939175854089) (lf 7084261372214724771856) (lf 108864805060676) (lf 26939175854089)) (node (lf 864788446912544912) (lf 8855392004271011168284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 132506252353681) (lf 117659824472116) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880275) (lf 1130537658700693552) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836387863) (lf 9371810759746200797200) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 7896125284738862252062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 117661435084876) (lf 2056395) (lf 2056395)) (node (lf 17114783983) (lf 1071984265065775208) (lf 17114783983) (lf 17114783983))) (node (node (lf 122608365592727) (lf 7895981166252251250712) (lf 122608365592727) (lf 122608365592727)) (node (lf 4362592303) (lf 131954281152576) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 101165472088076) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 1071986461069115404) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110511187370119) (lf 3375485) (lf 96768163708966) (lf 110511187370119)) (node (lf 1062952877965025450) (lf 9297933718055750565916) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 15772262603) (lf 9371756733043346669614) (lf 15772262603) (lf 15772262603)) (node (lf 69826438324271) (lf 828752501791981604) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 114910844559503) (lf 116557896908816) (lf 135253218738246) (lf 114910844559503)) (node (lf 31339638579237) (lf 116558836432926) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544200348022960848916) (lf 7896125297933001785398) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443547829) (lf 1130512371275055172) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782161559) (lf 9298113855443775946768) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 8855446048566051340318) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 139652204838996) (lf 15101304989) (lf 15101304989)) (node (lf 1974465) (lf 8781316786604770230280) (lf 1974465) (lf 1974465))) (node (node (lf 1946361873) (lf 100065759117336) (lf 1946361873) (lf 1946361873)) (node (lf 17114325151) (lf 1753174) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 134150821412876) (lf 7449927719) (lf 7449927719)) (node (lf 3359035) (lf 7305649324896429572116) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 8781442893991406600212) (lf 90119)) (node (lf 6510092317) (lf 7896071238244798824472) (lf 6510092317) (lf 6510092317)) (node (lf 12953575601) (lf 131955623329876) (lf 12953575601) (lf 12953575601)) (node (lf 16577798375) (lf 1130484879860072462) (lf 16577798375) (lf 16577798375))) (node (node (lf 684626317392527492) (lf 3506557) (lf 8781541983078813581350) (lf 684626317392527492)) (node (lf 61026184060967) (lf 7822203199355556839452) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921925) (lf 7896026214343152943150) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452463) (lf 1130512369127571492) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114361021636750) (lf 6420241635954756255760) (lf 129756331606096) (lf 114361021636750)) (node (lf 64325255864357) (lf 6420241643651337650206) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 117659958689846) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 1044942876092203076) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 5829873772398985314328) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 98967589650476) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 138554572243056) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 8781388844198808289288) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 91269531746326) (lf 4630618117)) (node (lf 125356406513796) (lf 138548666662936) (lf 125356406513796) (lf 125356406513796)) (node (lf 117111747289221) (lf 9297969755648862617644) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621357445551784008) (lf 10403037198) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 80999653353768227677749252) (lf 7084234350616960499728) (lf 108863462883376) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 7896026204447548293148) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062963875027697860) (lf 9298077843139431333934) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129722499121) (lf 891803996086911014) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801155093) (lf 7822203192758487072784) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 9371729702649489375262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 7896125303430559924288) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577896633) (lf 1130534361642156102) (lf 16577896633) (lf 16577896633))) (node (node (lf 3825410057) (lf 6641539518842936737816) (lf 3825410057) (lf 3825410057)) (node (lf 1400987) (lf 1425454) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 1130500272620437512) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 135249057988616) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 130851950936086) (lf 4764803079)) (node (lf 7181033515) (lf 86871887822876) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 9371810775139363586092) (lf 1646665) (lf 1646665)) (node (lf 68727060930667) (lf 936833944576983060) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6420178585566483398790) (lf 7526974222785304559632) (lf 107764488110136) (lf 6420178585566483398790)) (node (lf 62126769446929) (lf 7896125283639350624284) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396716465226405969936) (lf 105565196386356) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057856689) (lf 891809493645049904) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117108525670533) (lf 7822239221555506102288) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 105563719991326) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 9298239982621621616704) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 16846225512) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269899) (lf 1245208) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 112162400469046) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1130538755527983112) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1062950674377408524) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3342703) (lf 108862657576996) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 131951865233436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 7896161321232462676012) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590573) (lf 1130512368188047382) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175837705) (lf 8855148803294062952464) (lf 8707800059272789360708) (lf 26939175837705)) (node (lf 1080969475564863632) (lf 9371909845535072895004) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8855446076609772716176) (lf 9372080995515052818484) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 68727329415221) (lf 1130512370469748792) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47832447049751) (lf 7822338300747308433424) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542169) (lf 117658348077086) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321741) (lf 8855392030659290234956) (lf 6510321741) (lf 6510321741)) (node (lf 17114833121) (lf 1130537662727225452) (lf 17114833121) (lf 17114833121))) (node (node (lf 8191210140077751713934) (lf 7527055291976643887128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 116561655005256) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 138001997414412) (lf 15906676901) (lf 15906676901)) (node (lf 3359023) (lf 91268994875406) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 108861583835156) (lf 1204357)) (node (lf 6510092305) (lf 9371810764144247308312) (lf 6510092305) (lf 6510092305)) (node (lf 46734412161093) (lf 139654889193596) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 1130493675953225742) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803498022609028) (lf 3408255) (lf 130853024677926) (lf 900803498022609028)) (node (lf 91277957943850287122169870) (lf 9371729701549977747484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 7527136368864564609070) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144046262788374702) (lf 1130531060825522212) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1543675923) (lf 7527046280379342618640) (lf 8707908152260916215888) (lf 1543675923)) (node (lf 101716973740197) (lf 94568603549726) (lf 101716973740197) (lf 101716973740197)) (node (lf 990909030104334484) (lf 7896161326730020814902) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086116386390070) (lf 1130534361507938372) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7896026202252887867526) (lf 7084252369413516525592) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 112161729380396) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 9298239993616737894484) (lf 8523620447) (lf 8523620447)) (node (lf 3318163) (lf 96766150443016) (lf 3318163) (lf 3318163)))) (node (node (node (lf 78582687194285503361908741) (lf 3391829) (lf 8707655918795945803798) (lf 78582687194285503361908741)) (node (lf 1324087980348203014) (lf 8855401009271242670104) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1026932878649892996) (lf 7896026213243641315372) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241481) (lf 1071941932995690510) (lf 15638241481) (lf 15638241481))) (node (node (lf 25840603766799) (lf 8264825971336519286800) (lf 114361021104176) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 7527136358968959959068) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 131953073193006) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 11141341222) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 99516071190675) (lf 9371729694952907980816) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772698647) (lf 98966650126366) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 116561118134336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007225) (lf 1130538759688732742) (lf 2007225) (lf 2007225))) (node (node (lf 101715094446217) (lf 7822131139562495524888) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 100067638165556) (lf 1548349) (lf 1548349)) (node (lf 123709958095056) (lf 891797947497889800) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244301) (lf 10066509836) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 7305658340891777351716) (lf 2617434119)) (node (lf 11745452171) (lf 8855148809891132719132) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 112161729380396) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792233005) (lf 1130531059751780372) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206245908614) (lf 8855139796094808195088) (lf 8560226100085774745656) (lf 783713206245908614)) (node (lf 97318524526737) (lf 116558702215196) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724066449) (lf 9371810779537410097204) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175145137) (lf 11812429872) (lf 16175145137) (lf 16175145137))) (node (node (lf 7822122132367603810436) (lf 7379562399781945344016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 8855301933377975222302) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 7822338331533634011208) (lf 1827027) (lf 1827027)) (node (lf 16980484317) (lf 15973179502) (lf 16980484317) (lf 16980484317))) (node (node (lf 103364630364308) (lf 138548666662936) (lf 103364630364308) (lf 103364630364308)) (node (lf 16980091061) (lf 131953610063926) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 85222217662476) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 1062958370958917644) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 114360215797796) (lf 79791760533807327459983364)) (node (lf 103915728511141) (lf 6641602571436743295004) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035209) (lf 9371909854331165917228) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855504637150434525356) (lf 1130531059885998102) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 44533509398541) (lf 95667175669776) (lf 134153572876356) (lf 44533509398541)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 7822284278442500816950) (lf 14295916691) (lf 14295916691)) (node (lf 16980549875) (lf 1130531062167699512) (lf 16980549875) (lf 16980549875))) (node (node (lf 100615582834835) (lf 116557896908816) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405158271937314840) (lf 7896161313535881281566) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 8389369941) (lf 9298122895628379537484) (lf 8389369941) (lf 8389369941)) (node (lf 17114734817) (lf 936823494652559368) (lf 17114734817) (lf 17114734817))) (node (node (lf 6509813789) (lf 7084360455804573614104) (lf 6509813789) (lf 6509813789)) (node (lf 12953575599) (lf 139651399532616) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041038983332) (lf 2056204) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244337) (lf 101164599672846) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 80273610948740) (lf 3293509) (lf 8781587009179482718228) (lf 80273610948740)) (node (lf 1315106069726666756) (lf 112160387203096) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 11953868503918762827780) (lf 95669054717996) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15503777959) (lf 1130500273023090702) (lf 15503777959) (lf 15503777959))) (node (node (lf 909820593553129611) (lf 3539327) (lf 101166881374256) (lf 909820593553129611)) (node (lf 97318524477583) (lf 98966515908636) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827885064449117683724) (lf 8855301942174068244526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856946281) (lf 1130534359360454692) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 9297933711458680799248) (lf 130857453863016) (lf 12013723795)) (node (lf 103916265447589) (lf 9371720695450234617886) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 9372026953419035902006) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 936857584546742342) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677910037) (lf 7895909108658213191704) (lf 1677910037) (lf 1677910037)) (node (lf 2056381) (lf 131952938975276) (lf 2056381) (lf 2056381)) (node (lf 8523603999) (lf 9372081028500401651824) (lf 8523603999) (lf 8523603999)) (node (lf 3457285) (lf 107761266884616) (lf 3457285) (lf 3457285)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 107762206408726) (lf 11074183301)) (node (lf 127005875364007) (lf 9372026936926361485336) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468229558448218118) (lf 7379562415175108132908) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7449976939) (lf 738675560972320788) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879765196806) (lf 5829873768000938803216) (lf 127555160834096) (lf 9961448981879765196806)) (node (lf 26941189365777) (lf 8265006121918684200988) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192781) (lf 8855392014166615818286) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194345) (lf 1130533259983028262) (lf 16175194345) (lf 16175194345))) (node (node (lf 117110136283283) (lf 98965710602256) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633258023) (lf 9371756724247253647390) (lf 65424633258023) (lf 65424633258023)) (node (lf 1007709) (lf 138551351017536) (lf 1007709) (lf 1007709)) (node (lf 1024123) (lf 1130531063778312272) (lf 1024123) (lf 1024123))) (node (node (lf 101165338640520) (lf 9371657641756916432920) (lf 101165338640520) (lf 101165338640520)) (node (lf 8389140541) (lf 1474612) (lf 8389140541) (lf 8389140541)) (node (lf 1594336947366314084) (lf 10402988040) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3375389) (lf 828759092217905164) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3260777) (lf 96768029491236) (lf 10134560903)) (node (lf 1417261) (lf 95667980976156) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 8855355984270085161004) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873069) (lf 738675561106538518) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140973581) (lf 6346391609265000529936) (lf 130854232637496) (lf 1140973581)) (node (lf 132503030849681) (lf 138548935098396) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353737) (lf 9298077846437966217268) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986913395) (lf 1130533260654116912) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957885309060) (lf 8265006115321614434320) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 109961766567966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 131954818023496) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 16510050422) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302559) (lf 7379472332187444281368) (lf 1302559) (lf 1302559)) (node (lf 9298023808193998979228) (lf 116561118134336) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7852564517) (lf 137999849668620) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 15570108428) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205143287027277828) (lf 3449251) (lf 134151425392676) (lf 9740205143287027277828)) (node (lf 846773498580123812) (lf 7527046286976412385308) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1044945627757707400) (lf 7527082325669036064814) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 747687708499165220) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 109960827043856) (lf 129755660517446) (lf 5436219409)) (node (lf 16308920467) (lf 105563719991326) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 9371810780636921724982) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 1130537659237564472) (lf 16980549845) (lf 16980549845))) (node (node (lf 118208171548823) (lf 138548129792016) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 8855401012569777553438) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305045) (lf 117661971955796) (lf 15101305045) (lf 15101305045)) (node (lf 2072769) (lf 81372987424776) (lf 2072769) (lf 2072769))) (node (node (lf 4362330129) (lf 8855247886883911794712) (lf 4362330129) (lf 4362330129)) (node (lf 12819292319) (lf 138552156323916) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 138004547862540) (lf 7047274567) (lf 7047274567)) (node (lf 3178809) (lf 127552879132686) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 2483101701) (lf 3227975) (lf 135249863294996) (lf 2483101701)) (node (lf 125906229502117) (lf 9371864807339775852568) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 7527082324569524437036) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621357445551800420) (lf 891797947900542990) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 42333143965709) (lf 6346364587667236257808) (lf 7305793455477668479024) (lf 42333143965709)) (node (lf 131403519221903) (lf 7084369465202851627036) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 112161863598126) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913457) (lf 1130500274633703462) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944596496403) (lf 7084333429808762830864) (lf 135255768875116) (lf 15944596496403)) (node (lf 134702322458773) (lf 7822203200455068467230) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 9298059838636526469184) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421687) (lf 1044943975603830854) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31337759301641) (lf 9371648634557661675544) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 100067235512366) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 738675560167014408) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 127552476479496) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3375457) (lf 8560226081394077073430) (lf 1105927)) (node (lf 126456052375686) (lf 6420178592157042720796) (lf 126456052375686) (lf 126456052375686)) (node (lf 117661167575174) (lf 7896071249239915102252) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040943819) (lf 882790749048438804) (lf 16040943819) (lf 16040943819))) (node (node (lf 96216999387271) (lf 6641530507245635469328) (lf 135251742343216) (lf 96216999387271)) (node (lf 62125695688721) (lf 7527172387765978988572) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750363153) (lf 9298239972726016966702) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194289) (lf 1130538757541249062) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516071190661) (lf 9371756716550672252944) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104703966975552176150) (lf 7822239229252087496734) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 9371900858127027437632) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 1098992668690514000) (lf 2056435) (lf 2056435))) (node (node (lf 221195) (lf 100065759117336) (lf 221195) (lf 221195)) (node (lf 4094009373) (lf 138550545711156) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 1130533257969762312) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 1044931877552914444) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 8781478931584518651940) (lf 11208351879)) (node (lf 59926672416781) (lf 109961632350236) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 117659287601196) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823917) (lf 1130500273559961622) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288473615) (lf 7526983229984559317008) (lf 8560181070686570725444) (lf 3288473615)) (node (lf 1080969475564880044) (lf 9298113862040845713436) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080987069898653896) (lf 131953475846196) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16577880243) (lf 1130538758212337712) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447000599) (lf 7527172381168909221904) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 8855355976573503766558) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 131955086458956) (lf 1663131) (lf 1663131)) (node (lf 17114718399) (lf 1130534363923857512) (lf 17114718399) (lf 17114718399))) (node (node (lf 855771350710796430) (lf 8855211858086892765208) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 138551351017536) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 138001057775628) (lf 15638241477) (lf 15638241477)) (node (lf 3375405) (lf 6125057700878335901710) (lf 3375405) (lf 3375405)))) (node (node (node (lf 84122371432581) (lf 3391869) (lf 101166210285606) (lf 84122371432581)) (node (lf 1062952877763674276) (lf 9371720694350722990108) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 7084369475098456277038) (lf 13758980235) (lf 13758980235)) (node (lf 13503521126143666995246) (lf 1130504672546062372) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 114910844559497) (lf 117657408552976) (lf 8781695123058330501190) (lf 114910844559497)) (node (lf 64325255864371) (lf 117658348077086) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262509879316) (lf 8855355989767643299894) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443416757) (lf 936856485035114564) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615985488019) (lf 9371900831738748370960) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 9298239963929923944478) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 123159664394326) (lf 14832804045) (lf 14832804045)) (node (lf 1843393) (lf 9076464691784659927048) (lf 1843393) (lf 1843393))) (node (node (lf 4362313753) (lf 8855256894083166552088) (lf 4362313753) (lf 4362313753)) (node (lf 9371810785588483047582) (lf 1835104) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7986798663) (lf 138005084798988) (lf 7986798663) (lf 7986798663)) (node (lf 3391803) (lf 90169885884436) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p32959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c8d5529d89d614a2946c3392519216e402885b0c3d4a6e2ff8519087101ce93c804710b201cc3d3c83d0f4d0d6e02b808a86b30d641cc835aa5330a0c0675297866208cc9138624a52b1a343b48692a5271f5c3d9c8730f654a46007800b03114a3e005818aa51b17e402782328f6b21943da432b80c21102193c32b07220c9a945c577251316642d7519380ce464a943c1770b4214a2942c13d0b061442666c191199a0f0460e4191876e0ec41d98c26831b0644009818ca50704440a64fbf9f7e3eec34e8fc2a50315dc2d74675802a452a338c6750b7619c293fc7370ae6028424d864f04ca49f644287e390de1f8a93dca250976285a93cc5f70c4549de3918510851f091414752758bda08a2939c5050ac107961ca838f0b3a0792938c3f506a549be088818aa4db083c501526b83f22692934c20b03f226b28a0c28f0e724502933c80510b549962f29174a4c700941308216a4c304440a9525f82920c92907c20f216b082c50146df8dbe0be2858d0b3216a1a5c858515b85d60e34907887c96fb070c8ad856094672df451981f913652df60f8820b16f94976065824b04fd49562bb8579086547be8f79254a4b7225c401c38d101e200a92cc33d24af22443fac8770fe9495692a899903d626c292ac1f103fa2932929d25324aa083c0fc89a8a4ab494c4d881f71411494e0f8820b04122d32928c851241210da0eac1c103a9055e0ab820f041608144c7524f8b3a16ba926c75d0d11492e1258016a44b011c9125249866208ca923c3ef081549163018436a467007c919524380a610e2920c2ed075948fe1ca83a704ed48f601c814ea47718442e2523983360ce40369237846648d6347879ea46711440229231842e1f2603887c9245f21ec3d0522d90aa1fbe43987eea4571884914c231244f1a3c42847eb90f21faa415d2091055489621b8071103621e43cf475f8ebe033a911c8b903de2352910c013002a032290fc45b089e36c290ec4c311f5394e77b83051ca5486e27d9219910620c643b8830a26f1cdc89b5217806a10c290ac5c50e7e1b742b05213917223d4908c1ed11a9483e44687fca41b0f74202520b876e1d12904c8791035481e2a6855f094948161988bc48e8b1cdc3a240f381ca03cc0788fbaa4071cdc1de8744a3fb1cfc8fe52018b9a115420c51ff8f5e1f2a8fec6d90ac147ee18285cf005208623fbc36b0fa621e43fb51f98222053a8fbc1e307fa0fec067514587ee45128fac57f083a129224dc3c10c9e1d220f1c1c303c5125e24b8535093547ce2b285a88b031cec2c086f70ea147c62b98649226d47be105820503f2261a0abc1571332080c504415783fa082455b415182a2003c0ab51ed806617ac047c31b044d0236047800b011947ae01c842c8f17184c220478980121e2c3c451e98c7e120a8cec0652339479e898883ea2db0b348b6519d8a4646728f2c5df0855478e2f08632a3c31a7c2f98624a3bf173c10b51dd8c2e08f28edc347047d476636080cea3af182c11e51d58dfe1cd28e9c46323a3182422151cf85da0d528e6c03902a51fe68dd87f8a39721e442851c98222063a3b0c73d0ec11fee43287faa38f00ec00b51c589d615828e1c45f236d47062f284a1086521c624f86cd09c11e3e3c788709c5f38c47178560a37f46ec42951bd8bda00ec21751bb90f61f228dcc463236f182422047d182260eb23c9c7930fa146d600b8097838e025a14ac29505220eb28d9d17d083520de04a80c88f8320dc3e051b18c1e46be30b82a886270c4c2f586db0e0946b631c8688a357185c22051a98c2a08fa8d3c4cb0b5d449e2be9126a34b0f440e951a3828e04d400b51a18262050400b41d38b06074a8cfc57f0a1d46763098444a337185c2225189838246228ccc579099612928cbc8150f5f21cc3d751878382461a430c87310c1465643d8812a327185c11f519180021744329918f88322184439881490672234419518d8f7221023f0c8810fc1462e43f8840906f223443e4835908e20da3cac795106945e60e09178a313161c8c3c3c903a9461640b883d0f9d460e1e39164a303161c89451798b1245e28bfc4190c4645f6409887b10a545ee0e181c7019145e61ea81d4a2ef21b48bac6390cd921a643486aca2e71fcc43b8882a2e30924154488b8b82170c344486d8b7216ec344486991162234434414b8296109c28a47998f3221b28aac3bf22a945be898887ca2db0f1c205516b86fa44ba8b4c35d22cf0e841585165849209f28b1c73b07a619a43a851498e6e45228b0c0550112003406447b991021ee28afd14f0809457606281e4a2b704640f1515989d2146a89ad1350d5d455e3258264a2ab15d43258748a2a70bb48a8c24907960eb28a7c87f101145361e6813b2249452e0ea81d1079a054a8a4c5750e8d451e0a181b8a28b070c0ba81e2909717a421846918f8e1a3e43c87d2819f1a3c2df8690819b033400880ce901b225c202879d8f3a20323c3c787109616da8a0d1410eb1450e0bc81b6a283224c3f4c86f0fd144fe14788690fcf22343f3513d8222005a89dc1c303c944e62758510a26f1ab43a4913590d621fe440887ea26722343e05131911a222a897c3c5081544b62db885110f2212a895c88b111a201a894c1c1224f0f440ea479b8f361ef20e9c1c1027a074a892c1c103a5) (ReplayFast.packedGroup 6 0x36c47d506183be07841cc839b0aa2046c8da45a58b4a00d408380889fc7168c0f345a5806a418404491d10bbe10c4217857f090a25848378fe3026214148b485a503be07841cd8551236945a62d786cf0aa218cc25487750b7e19b400b826b012d16963678017038e11fc04b83a9049e092c2b082df0eda1692830d06f20c2016c8ae5061a0de10fc8ae4ffd88fe025a5abce851d0e1582508c3f522d11e363c687da92c3258402b8ffd001e063c0c583f7142200c489d859d16ad25865088ffd12c241ba508c057142247447fe8035141241ba508d31d00ae3ff4007818f03160fdc837803520c200c4508913b0a8a16740e88d5504022b02990cbe3096e2faa98ed06f1ffa00d4830896180fe3eac4b0506180ae4182832d17d25ed418621f906520d2115483051b3a5ee173401591b2a61f012c98752f98bf208c297bc5cd0c414a4e025828504624a4c05b52ada55a4aea97ac49124014196227844920c94b3e8289079259e491295ad2b524894b9e2e58626a0db179421749b18bee1aa44d8504f8c0a1adc319876b10d93ff602b843f011606a47fe8be496af3ffc7da81cb158207440e78545071e0f2489d8d551a3607ec5ab4ffd811241bc8ae8a090bbe10bc24281071fc7457450485df01a61aec7ef91d70c160b5c3194fdf9fbe413c7f18ffd1f6641b402592e69fbf3f7c7f290511ffe3ed483a92e78122072c01192f6a5c30fdc963c59d22754a5e2be927f879a075291cc57d03a13eae07080ed1f5547c605a929304614576833844f20e1455e02692450c060a1495a51558532452e308823c9413419c2249062936310dc90488510c49266650489b103da26624cdc99b040e282a221c617088522360219238910317e494b407388a601ca43dc73723e121e60e0914a90ef17e499048758b924b82439c5f9245121be2fc931c90cb011497c484f878249fa423c3c122ad1aee30286ba908b1a6c97a483d808a4ada41dc053258d20e602992e689371cdc24d414b8afe052a3a5c7370e9507360dd81cc83b706f40ed482d87f645723aac7390ea91d6e39c875a8eaf1ce43ab480f8e6e45523a3c7370e8d1d2639b87488eb31ce43ac47bf901e1efa414c8471089201642388288f2320143c847a9900a1ea23c6c83d0f19208641e8820805f21bc017482790de209a3f9c8770fe51e164408784871b22041c64825910220922a1c88d0a851ffe43288748f5b21cc416479790f61eb2004c879001116de42785b68a8720e42a147859076150a1c6c7ff071900be3cb802e80131e14004478d8f1a00223c8c79100114b660e092d8a67f183c21e52c5809a4b1299ec57d249d4aee02992baa4c7174c931524580a649128b6c3ef22d9476e03191daa677182c8f151278382449a08dc1c502351b8639f86e0839f07040e741d183820742321c7410c8507860e181e083cf070c0f341df8386077a3a8c73b0ea145261e19148a353018c8d452ff8c264bfa95cc0632571458e2c291629fbf01340298fdea6730e841cd8354a66f0444913926ea66b05b400b53338f622042913c0b9002d0a062fc9227046509ee13d839305014cc638e8734a65f016c222532d8d2e1872995c09101694ca602d91cb8c1e11028a9c6390cd51f4e2fb87d3239649e2400c3f522a51ef63de838d108e2002993c05906911f7640287dc903710cc23847d38fa6206c1198439065a145c0c7532583b2024405953238c2208fa914d1e1050e48a2990c2870d3e48aa98fc05901154c769249227a44e188a98dc00d019546a61a891a8a6331a945ee46758b0e19d2417c881105d47f68fe8561023213d2939c067233514262849272a5a317e496853178bee10da98ac0d500e14c4e3078444a6230d1c8c9530f8bf24ada986c06108894c2e2e685f30d3e1882984c0e700e10d2630a8348a49b18e492653078c761582982c0f100e1499e3d492670c414c0e93387a8a5c31a943104521835e4b8228ec5210a394c06304844708814bfe032852308854bf62bf8510a5f7016c22046bb8d7618ca42fc87b10bd1bb62ea84f90dd94be619887f724914bde054828b0f5602d43d8c8790f61218e4398862a5eb097c2e8849525994bce3f582c8a5e3005406848678cfe1f744028866a5df097c24a80aa8ffb22343fe838ca5db182421e52eb8bb618e4358866ea5d3170c34652e7865e4aea972c60908ce1102971c71d06b114560d4808a8a27144c2a38514a5c300c404552df8e3a14aa96ec0b525b71ecc40f52d98b06074296bc5bb0d194b562ab85510a494b4e1d082a68fd71fac3e952d1865e08ca967d2ad24914b3631b8652a5970d141d652c984620a0c06552c786724a6c95d92ada55a208228ec51d0ac14b162fd8436a58705f40db52c18d121c442e2484d88be18ca40bc87b109a16da3c7c78f102d4afe02292498c02492203bc6390cdd01d603a800100ed0d261a4823ea57b18e434651c9835647221b6c40306d948be12883ac902748bc40952bb8c0608ca95cc60b23b548de0cf832f246e01d295bc28504614ad641092ad04614ace1fe92b18b46078a957c8590c45216e42d87dca55b20f43ed52a390424a8c30e52ab8aa2128a954c02108314a9e2e48622a54b1ea44028823086d4a869508622a54720f442c52a1a412214294fc287046114b623092168a5714ac2a7852ca357)) (q (ReplayFast.packedGroup 6 0x4bea9f2cff703b2410a9f1c4830ac14f8613b824d0cd54f7e01c906ca01b072c80653dd8b8619aa897c3ed06e244ba9edc03704414f661f581db0eae05643838356a7af178411153d598c2357c0528ad4a7a715f40ea53d180ca10fa9e7c5d926fd4f360d4926ea79717849e4c0330449169623385a48ff3086418387f8a78f010406e806ca27b017489e53c58c0608c23e4d37f01ce1f229e1c11305f13f9602f8fe4a5e301749788192a783007c07387c927514efe0728074a77b01848e553bb821623e2834c4f920d120e641c832f0fed26c602f89b0a77317e431153b783b22bd29dac7fd0fbe0992974c5c125d14ece35c8632a763101c1d653af8c0a18ca426c5df10994e7e2f6939ea72b00dc9ca53ad8b4244ea36dc6db05f10db60ca836ca64b17b401d9324a75700dc2f5831f044d4ea62e7937ea74f17b401d8432a74b01c49b5c7a726d519062fb8453003e173c9cd42558c8209529d1c5cf0be61a7c9b6937ea74317cc31153158036010498a539f807610c29cec01b0be603a434e939ba4ce01c2957c7a7255d4e6614592f8a63b00e498e53978042489294fc5fd253d4e562f08319044d4e4e2fe883c84330c1c10c539180ca46da9c2c5d908314e06304938081ab17f400d80d5270908662eb8218a71f006c912538d8bf6006c0749224a71711f432153898c1218ca9c3c2ed06ad1fe63fc836aa70b0a2c9c1c071246a08c29c0c46306551eae3d580aa92c3258420c537f804a096c10b537d80560c1410c52a188960144950537b8bd6089a93cc02d089649e410c522d859248b431253798a8a14a29bbc5b908814dd61e59164a6e705c408d537180ae06b40455345806601649a2536f8bc208929b6d1bb015149e68dd885324f14dae42c8624a6d3153c2d75367839622ea9b0c1a9010d4d5e02b808886df0c148fd87f906dd4d1630585e1264b08fc11e82271002089297ac5ed044d4b961e3840b25bb0e6c13e52db83b2237a967c03508d60222964c5ed04494ad602b81ad010d48060198220a3370164043519780b64b925e5c35f06b20cbc5e5514b82760f34256c5872249129e2538549095941d63479075257600549ab50778c06014c14392b4a0eb180c029868f2591419633186d49fcb0a8c308824093630a8c8a54863a0ca47c240fc3f706ad008e0118fe48f670ddc205404d809a4b1414492dc8cff0bb419045b38c2a08f2070d17d0c49036e08d80168153214c30e404983b214645b34023a0de038401187b3264e02a4026805901b6111c2d9860b257241e411e9025050601222d9c0230f6602a402c85b301b5012602492db253516ce026906f086a111c23890710bee10dc904885126c641cc2f2906f0bee013421b920910a24d8c839881f10c61eb44d890570d52187426385b30b96121483b874d0cfe41d431c86b30cd519fe144867e936341bc15991970d3a18742e5872f20ed1ece83780e1004626c406d80a9088e0164305823d050601343d9804d086e17fc9a247b3903e1ecc05a80911f6926c683880a9004626c406d5197a0ae455483a49b1809a111c2fb8437103e1ecc02c89b10c2a46a411e9025050601224d8d06f088e17dc21b920910a24d8c40f87ad086a01642389073006a17944d891550d9641d447d869d010a131c39a8a25090a4bd4285c50b086526c682b89b120e120761448924816f16fc3354049809202da054c0db0152419c23390708153186c06d80a9081a2074238505b890e150a4b0d17d0c3920760118059233513162e88091004e097c0559197083102de0ec80b68167123c90040a9a0ce118483140239fca4144011896101b6111c8379245103e1eb43d9881d0f2e012c82d80e11f6a02440138491015202cc0f784c4a0b711b4831496181b6008c23390668047008c7f2479187f20eb2011d36101b641bc223905120ce2584025924501c2207c41187b30f224c9402b81ad1f6a024405981d7031649bc08680231ffd1e46828924524122144025907120b6188c96785cb0e4641da011c0230f214d961c981d4a6c71724351861ca6c34d8482852d1809e4b429b0c0db08c2111c837907120c617e42e6862310a646548f88fb4a6bf21449049244a54317dc21b85cd25414d761fe85a322754d6e2e68622a6b315e42515357865a063a97acfff0346416a949c5cb0c4547c601392f4a2bb1aa431250698baa106a06dc0db17c93f7e01a8a098bbe10ba4b0c5f90c0641a20a6c28523e1038e071929281b7036c8378961029a3f924b0ca09006a4c7a0a6c14d20de45a4399915c829b41bc504896101b645a4046810720de416c070902503b2067401a915d0bbe10c4217857f090a1aec0458fdf00264c744d681df07320e3c0ea832302994d561e49124a6a70fc40ef535185de046a9a7ccab02ce320a9a6c05901114d2e179811aa693081c46453478b0e07427d5c5b10831036e06d8fe49aa7143c2ab84a481b73eac2d2906f01b628244b09067204a354c28c93458e5241e29a1c5510b5d4cce02c91549f5741bc06d89611f564094024906320e23ed4992802726664bd2504ca0900b64744831845520e141860f0854f20c1189e217842d0bd21442312c6270b6218929a0c59d03c14c967da93252049036e06d8be4a63b142c425516980b610fa06dc0db1fc9169602d91d081b7169403c906f1f6a) (ReplayFast.packedGroup 6 0x1e9c422806d1c7e06540cc81a51cc23b84948c34725213a466f0844d1d21464634d80710f461fbc8c84e379bf23c3412f94b49b3b071c0e291c7000e367471b80750f421e8c3cb87ef26ce37e49778f0ca6cf1a6c8c8c2c904be37b271bc043008e071c0e291c70386065471b919103124d9c1a38e43034a3b929b3c04323224c449b381a51c91464634d86371b9e464473053678d3618dc6ee8ee12323097c24a91909c6f010c0238e511e4a39c40d293111de5367602384471d2238dc6ce8f249d23111c6ce8de49c6f1a6c12f82c90fda217c4228efb1b3b185c19548678032157c2aa854d0ab637d46e88e9501ce1a6c74882c90fda1fc442f87a7108a3a0401c8e3710ce4efc0368447008e4d9a433c1c5038606540d281991cfa395c1a38188818f219c0638395074e09f4a5294a31bea36729b3c32b16ad3a462f886170c163a1474680470b92114c9cd4d9d838e070c5c2828901a23832063ce91018e0e541d3827d294a219ca51869b1bea071c0e192630f961fbca5d936701a236729b3ce91072a0e9c13e94a510ce528c6fa869b24c61f2c43087ef2976211406381c703864d9c0688e1aa6cf039c6fa94a50072071c0e180d1072a0e9c13e81c11c0a04049b354bda9620402748c395074e09f4a528867294637d474854b9808a4a7a748c395074e09f40e381c31d222e12063c395074e09f4a528867294637d4a5c8dd10ba600d434d8637003207040e182170f9621843f78653295a031c6e4828914da2c1c0f582c8818f071c0e180c6a97315342af94a5006a12ac1ca83a704fa219ca51869b0c6e37d40e381c32972174c93187cb10c21fbc4228653295a52ec0638e1aa9770a2406c82c8a97300d4a5a8e80a94737d4a5154b7806a52daa51cdf90abe07042a68a552946394401c94b7895652d478654a3839637e2433d4a5072a0e9c13e855f038a07042a681c7238e00dc25588671e1a37e4728849504be46ce0e58a7690cf15342af81c7038a471c25594a500660e541d3827d0c6e1a6ca518de11b3217444338dd5047a17c430591b31be1528e12f94a3296b125462754a384be1a6c6d580e729463a8c11e86170c163bec783804708a617249ce8b8d172e23b426d8efea9470a1c5c247eb850e17f402282c90fd608c2433c2870bfa011443382309d230a240688dc89beb3a44a518df49d23096c12f8e90a96752cc14482851d7152ce2af85550a9a156c70882871c5d52c60e381c301a152be0e381c301a245ec14180d3270552b6a568493091e3782a56cde9092a3bfa063c0fb018d52ae02385f70b9a4abc038536da6da477aa54d1df294f46ec429861ea94b07140e38016a94709746e8548581a645ea8d9c1c7038a471c6f08019006600dc6cc8dcb08b246cc31084f910b237f43d385eb290a06941118ddca90b071c0e18075278e034c0648dc88cbb083ca4242238636088a32ac6550cba1712a50c5e50bc61432a4fc7410c7e1582a4ec583012a15841cb81d4a937081c1068898a8eb06040c280168f0b163c39c81bb0ad61e1218fc31f28e9526612782aca92f1bd438085c4830f0fdc2d0818703c552562c6858f1a89524e23d84730c121112a48c3f702ea077aa47c5a102ee0782a46c5a102ee078aa45c3f70306077aa44c5570aa214a2a43c8c303de2372a42c20503f2290a03bc6b500ed520e2b786eb0e964864a3f54818c76120aa3fc4e909fd51ce2c49472a8eb17ac114453f8b1251d2243c53f090e13f2157c6e309fd0aae157839b055551f609e92d8a8cb0f34a32449b8ace502424d547b827a143aa3cc17b036d51de2be914ca8eb04eca39c3d52249213e12282b7109d51c60188088a8df017c11c546d8572091432680a504c9511ea238882a8d719eca34c3eb0b2e1d62a33c3ef05a6102aa32c13b039d518e3249461896e21a2a2ac5e70449514e1f794548f7f0efc2b686eb0f7e2224a29545f8ae61d229dac24527691b7636e84f4a8bb0ae4a0647df8ffa1f7c131545b80c608e2a2cc5e704450c0618081cca8af04740e7545585a645aaa29c64f0ae61d2aa28c5730935513e1ea81d2a89b1cac295544b8dd645caa24c11d09f9511e41884fea88b08d493846578cbe195c2e2544387c21d5a3d9c3ed0f6551061de86eb0e8d209641a851a8a7721a4356853b104a21aaa1fc67b10f550f61e881cf025a04e40ea854900f2005c925941b01f2025aa1dc4d30af216baa1cc67b0eb150de1768324a86b134c3349410a867154425454318a8620c424384faa85f12a4a16c4a5285717942185429880a453c3a45257a4ae1d5aa13c1430a2145ce1de91730e8d509626985aea847166c2d7542189de046aa0fc3830815506e0e7941b04f95076a0c8276a83709dc09c94198bce089aa0bc6450e9150562758526a82713746005411a68612a2a07c1430649503633d8868a7bb16f49ee540b897621eaa04c887105216a2a03c319006e089aa02c66304f921a64348758904b209424c540387da0de420554018b3a45129ffd27d04c54fde39c870d05d64fda9f6c3fb27d94ff6309843ca2e745cc1864149829244929fdc64f15d14fe65b481e915a94fde92d875aa7eb1c343ab53f38a9e14329f8c2eb0ff915b61dc856d014a4fbe09481cca7db030496353eb81820ab29d7c86d275d4fa6019808a906b20d444a53e78c26))) (q (q (ReplayFast.packedGroup 6 0x11c78d4e7d9bba3b947708e7d008e17643e454bfa70252ac5f242238d8a176c2a6855b093e11a49ef822308550536025814ca7af47fc05552c1899e45ea957c39507464f5ca52803706493d5e04d86390d6a3d5c96092aea9573c6c2268f02a90b007c00d8dd0a583176c33686050ec61a22957c0411e890c7e01b831e9eaf01047ab8f44a32318143444f579eae156c3028395074e09dc04d85e70c720e8c39686e10b893d5e04d86390d6a0e541d382770bce370630292c08083026c1d381c5072a071c0208dc123223d5c8e382771dfd3d5e22391cb1eae36bc2258daaa32336dc020845b1e61370602084471d9e46446e084531bda46bc7a788670d3e3a24713825b275238fca5d51af8abe15542a6855b16ae46bc7924dc1a3223b3c6cc8dc11b3e46be34f85f30b9e529c9d45191808236dc0e381c5238e3d5e22c8f0290cf0e9c1ce81c7038603448d7832a8083219c6db8ecf008237b40e381c5238e005c01b8e49290a3d3c9858f0290cf026c6db8867008237b4a5581c7038a471c78185cd0c363c6c30791cb002e49348c880371eae3bac72485f5034a4abc9df54ab8082071c0e291c71e0636dc7678ded01ce006ca5554b79bc23bfe2f28efe80833b3c6db8ded00823a22a51c2832961353e9de810490cf36dc76794a31bda186c2af81c5038215342ad81c71e62010474491c7002e3c0c252847b006e47c4248850f1c92206455f8d4f024a1ea49df4041a7824e8c02280411e9e3abc4338e26a96b03d40738de8a95b37446f28641808e1902a51c09b0d6a1a547678db7038a071c6f68f4f0be64e8c74491c7002e3c0c01b92f71c92521642c87a703424efa06ec0dd01ce37229e3c10b22f54e6e0298876809b024406c804ca6cf072c52e52ef8d66499e306924ca367107c00b51918136179c31c83a30ab611dc30785c5249a1cbc3704f3f80724a0a77fc49f00ed3a468df8df49cc307140e08037029d391e31c923a9c6f17946ce4df58bea188a6cec49f085d3156388872d0dc12ebe2248be494df182c31947f18d8a18ca3e7c331175d088e33886f70a21066634b861e81373b3c04d8f4880db010c0cc806c813752941ca83a704fa026c2a680350062157c2558ded04be1f3c24a82231c911f3e01a8f028137026c6db44c5812203640554241839629e2111c1c12365047e22386248137026c6f640c78c0652ba04dc0c7294a00641ca83a704fa039c04d82230482011c08f84c51c5652c414182a31d66180c11894af0faa11348dd8f0724c600ec74644c5808e1a942e484530bee4e6a08fc04701ce097c00c80910fe21314783803b00723a3472692630f8e1f2c3e780090f5e1e9c053811f00d91316073844d09891fc635285c908a617dc9339314848300643f880e704be3c7c3528a6f0f421f543f682c90506315401c8e432962387c98793c71d4e06640d28611048239941a38ee498ab157c2a684ab1df6125422c890f18ae136c6244a6f8b92157c0e285550a9a156c0e391952376498c5ab91c71df6125422c84188fe3039c12f855f038215340e381c30c1e1104223845d095629bc6ce80d122f60a8c26c87f1092a29dc58681ef18a91fc678387f11d45367612f8e1b1c561254352890f09b6315a537c0e7098a3c1c352936b2629088e04d80e704be01aca528019072a0e9c13e855f0a9a12a41118493295a3cd401d86a520de4ea43e387cb0f9e1fbc3d382c9050652c40828e23008237d49e342238abe153425480e704be01ac1ca83a704fa088a3f8c0450bf252ba35bc44708b64ef478f42238216243a04dc0e704be031ca528019072a0e9c13e855f038215341d182230426174c9bf87c70f9e1e9c39687f109521adc02387c900da11342288eff1e7e00e41948e47061629bc60f809b023e002235bc55f0a9a12a42e9937f0f9e1e9c3e587af0f8e039c12f806b00320e541d3827d1b3a111c35b806d1bea04149de8f1a9beb00640e0890f1176124ca56809b0072002408f8e468d6f001c02080ab09261ada6cec5d326fe1f3c3d387cb0f5e039c12f87c9262a001c0558493295a388c78b845f27791fc611185d326fe1f3c3d380c7294a00640e381c3237236743e49315008e011470f87f11d4d36762e9937f0f9e1e9c07380191e36011c226806d1e0600e472481a50e663baa35ccf1b08a23cc235bce23277a3c5a111c0e704be031c1ca83a704fa088c476872d0c0a157c1ca854d0ea22e6435b8b970d4e19248378b8f0956133c2ef86328447097c06394a5072a0e9c13e855f038a15340e391c7006e17849eb84ab1b3a37d41118751171e2e64a5686490d722e5a6fac25f296a3b826cec39507460d7c396832490cf071c0e187f185460342262c4950989031e1d3839d018e0ab414194a5072a09f40e381c30fe2367400c88670d3638dc6cc8035006637846fa8dd10ba20b2410b8e3fa3761fb271bc69b04be0b243f6885f237621149318e37007600d46cf4e379b5600cc74048678abe15346fc8dc104be52da3f8c3a7073a031c15482ad0506529400c87f11bea219c2e982170f961fbc71b82c90d363d3a71bc3a7073a521415647f1874e0e7406382a9055a52941ca827d0abe07142a681c70386471c25587f11b3b034c06447f1806e071c0e291c7050600640e18d9d1c6e1a6c8c88e9104be0b243f687f110be) (ReplayFast.packedGroup 6 0x37c412d8e8c80df01bc6f04121824e520a06ec71d0a49031e2af85550a9a156c6f2825b16ad026e71582851d6502661428ba680df096c74040419d9e0e9c1ce81c70386037404c8db3296a026c79d804105523aac0688287020a2492020cecf01ba01041b6806f0c16026c1d3839d047a4f1c156409b8fae026c31c8ecf008203741b6806f0d62181434680991b663c5c0238121074e0e7420b82a7018e3aaa20bc09b1d9e010406e836d00de0e9c1ca86b7082e09da35bc6b10c72176c35b866c882f071c0e286b1238e105a3ebc0dd06da026435c8db28e4b180c9124099957e0264090c1c5038e52148e38a6e81332afc1b680991bca114476780dd296a026c020806f244a17c42fd85ff1bf23804358924c81333b3c02080dd06da01bc04c849102421c9455f8efb08a2026c3eb86b1271a3c323ebc0dd06da11cc6ab4725890a026c2ed8ecf0d2a1a8478686390c0a1a243b1866a82432afc00d8ecf01ba52d404c848500820db4037809b074e07141ca81c1038e471c13b92eb02424f5435084b31d2a3c9402387d68243071c0e291c70abe15542a6855b0e4a04845ab4725838e07148e38451173a096c3924b9d8c62312a55fc099038a071c6cc84911b56471c5ce8d9e813303741b6855f038a15340e3809919a2367c8e384a5157d02ae3cb80aa957f36bc0e381c5238e36ac2248abe99a302645cec395074e084c13b8d991d9e048612d8b90813303741b686b91d9e0374a5a804106da01bc04c8de5008e07140e38b9d1ba2471c5378de100e21e848ca8120973b011c04d85db1d9e0e9c1ca8213003e09dc038879f0f4648243d6831f1bf218e4358866d0d6e49146ea409981ba02645ce8395074e084c13b81c5038e2e3c5c691b3240d2e7676780dd00820db4037809b0abe0e9c1ca85550a9a156c5ce827716ae1c96023801b296a176c9c680711d2a1e7c31c86b124121c925cec0dd06da157c0e2854d038e471c25281c7038a471c55fc47317c5105e239933a863f1a842634099882e1e7c90487a11d9e096c12b801b01ba52d404d804106da01bc2ed8abf01324e3418f8e950c721ac4392c66d0d6e491473b46b78746156c392923a863f4e348ca82570036157c0e2854d038e471c25292eb1e1a048635b84188133465412d82570abe07140e0854d038e3a148e384a51df610642ea8f29063e390c530809902412afe76780dd296a0db42af81c50a9a071c0238e85238e12949dd44179d9e096c06e94b500820db40378417008e01140218ea71d0a3994a5292b9006e3b9472181a500e9105e767801b01ba52d403842a39d2a3bcc9ca8e5080df157c0e281c10a9a071c6f88dbb1e6a3c7c00d94b508a2011c5ce806f04b63a348e384a508ea3c1c55f8099002e00dc72681210f4201c2090d1950f12048420b406f9be236ec79a8f1f296a2e7402384510036157c0e281c10a9a071c1518e8d238e129423a8f07157e312400b8037043a39346688123025201bc409841685472e7402384510036071c0e1938d00e21f247ae87a10b621e5c2628e2b295e03441518eb2973b011c228801b038a071c2488f07238e3a343ebc7c90d6f16c4912436d80823d141b680dd01361adc2ed863924761ac430b855f0a9a0e8c2ad9193109a1c4c25286e10dde19aa35bd1b70c6237b406e8f3101ba157c2a691c3094a3c0c76784911e9e1a845fa436d86da36da273c071246a4a7a1b6cded06da4c0476780dd296a0db4304809b0bb6157c2a683a30ab6139c25286b70c721ac433585c50e4b1bbc39486e08d6f006c757804500e21e7c347929f1e9d139e8e1836d886a03740208ecf074e07141ca81c71be236ec79a8eb30036039c022836d1eba139c78391c704ee3a3412d88ed020a1adc3e485b1295d139e02280e70036124422b80710f421e7c8ca868f083216c441e8231294638aa1b6c04501ce006c0e281c70d420a1c94f87d70fb61fbc3d382c900e2096c22b8e8d238e3c1a111c10111dd03760208f451b6e3b3c1b683a71eae0e7415680dd0c1652cc5d340dd89ce3b3c1b680dd074e3d5c1ce82ad038e07141ca822304ee471c537809b0d8a176c0e0854d0ab61c9411e94b3002e087401b850f1c22011452b8b9d00e22ea43cf81290d1e39449c98e049c23375475c8ea7009a3842392c4630c65139e0e381c5072a0e9c1118277238e026c36285db088e4e24a55436d872a0e9c111827701361b147ab839d06da111c99d82a929610db69c081c7038a0e541d3822304ee471c5378f571d9e0e74a5882a90c1608fc19687251dc2156c2a6850d1e064c143d287fb0f4246547a984e7272a39841b68eea8e4b182c11f81c50aaa0e741d1855b03861cc439293ab06ae14940dc818a94df006c0108de084473b3c6db80f11eae026c6db82231e221b142ed83a7073a39f453782a89cfb3d5c76794bd296239f2788c4cf25823c42724ce49255e242c15c8958a55f0ad415e89149c93241c724892a9e233b3c06e83a7073a0ab473ec8ef23ae52ca111c73304453926161891e84475314957822289cf41a47244223813653140e381c5002e00641118db71d9e139c2238e8901e239f2273c09b04461b143388db70eea52fc08084e69cfb118c73e94c10f4246ec10c8f11279e37f2a62c09b0d8a1d3433854c39ba23a5474280e70bf64892a60c0711dc3)) (q (ReplayFast.packedGroup 6 0x18e42e286b10746156c11d86e10de61bbc113923f0cd908ee2ed8876821f011c06f80710f4a1fec3cf92090d1e1e840208ecf04463d2400485db0abe0e9c2aa839d0a9a156c6d982ad1b82182c03192250b6217ec6fc8e2f1ce21f240488cd10f12089c087823b05f60a8c196819f06d536ce06f804100be36ca6e0c4351c2252cc9e24db38e4a48942fd8eb89b5f176c31c86b10c0a17143448c558746156c62a49878832461410b48778c721ac46e0483b88d238da393c20703f6261a273c1ef131d088e005804082c717649be40d5890a3eaa05ac04510ed01be23d8be4809b17e4022922880130104004805f1d5e0104004805f009a3d2403780d502c6017401f80df0bf2088c00d8dd91bca373c05a8df9273648dc2e58ddd0e4e37f2111c5f9008200fc06f80710f3e1a3c97c8223050e489476342238bf2037c9128f2482c7010401f80df1da637c47598f5d0036139a026c06f1e92013406ac0d51c36058c78f404d801201347a486390082017402f806f007e037c111883b1bca3a9c732801b00e21e7c34792f9251a0a0c7948f2c9077037c020803f00de002402f805d1e9218e402682231076499c05a483b8bee4e3a111cf1f1be23acc736801b0c0620ec0388f610f3e3bac794404d8082002402680bf01be23ea05acdf11b9e37547008453107501360048f490d6a01ac0e18db2801301bc020803f01be3d24004804d1e3e3b1c70f8de50122058c98a879f0f4e1a3c3d88859261e3a9c05a828305123c9430892bd0d6a088a41ec3a30ab61d3437042239d8e457478b416388b63c5c2238459238e3bea026c041007e037c02684530bee058c031938f0bee114c6e492a522f5058e2298163003637646e491571ba9058e22985f701be489203bc48500d3173420c404d808200fc06f8ed31be238ac00d8e1b00e21e7c347804d1cda018c7598603107901367a48ed31c5637c40208e1b009a3d7431c80df007e006c038879f241200242f3806f00d6056494d80691ec2184491d807705061c4434940c78c721d74359868a80ef386c01f801b00e21e7c3d8932a801301bc020803f01be3d241d3839d038648fca4280d500e21e843cf91bb2412031c03b8283054e0ab403180091da63a346f88e2b1cda1f2412d80910f1216c457781630871002606f8041007e5214038879f0f62482491f85f70872088c7068dd11cae024405881630011088e06f8041007e01c43cf92090bee10e43d887a1044638546ec8e5d01221e240b180b0844719042fb8f4927821aa49cb94b71bd1031e78f8ec7018e477c74240d5a47e36bc70d8f1f1bca116c22c8f171df63bfc8d74077a90a48fc03780df00ee03541118e1b018e2e4270dc4531e89088e06f806f290a01dc06a923f0445334670692c51d29088ea428b91174e530c12d82b919a103566d78ec71da63b642f9922480ef01ac037836d290a48fc020803f01be3d2431c86b51dfe03546d78ed31d8601c42e687a1232a106434684850b7201da06ac06b06da3d2435a80df044648fc06f806b020203521b6c0df238501be06f804100d6018403791c281ab23b415c890080df010403380d5073a01841d382a7007e002c7a48e231c3601bc7598e771d3a37541b68ea29c37117471b406f808200fc0378ed91eba3a546fc8f0d06db11649e0406fa90a48fc020803f01be17f43ed87a700e2386c1458b851d5601bc22c836c9d573b4c22c8ec28bfb17f494f823105163852734c45d238d388e31c860f0d6a1a3270dce2b08b2386a0b0ce231cd237a4755917b003602441428160a2f701d498a917a81ab010403080df00d6477476980d52387041447d40d59bb201040308e1500ce3a7401f8f49246a03548e18ed8a46b111c22c91c71d854776020839d00c20e9c03382a701be01ac8e194b30445471e24f91bca3870e740208061074e019c1538f490c72183c359868ca36f3aac1428e229c23384474e51b3874e0e7402f82ad04751e3e01d8f108ddb1e3c376517b8336373a7abc6c70c1603927a9c0f900813d3e145934f16393cee0198f1088cf119c2924f358d8e176c9c44f298c1a1a32788c27128a93c1e07e917a9e0701f400b4eeb85063baa779c28503b22bc2775c68f046105860b0879e911b0cbc3fc46018c022232770c45917c93a2634882169d03113421b4e7d889e2f92730c07b002d071e0e281c700ce005a728c04500e1218e22a8862811f023c1138e4d86321442117c1cb14c505863d8868f045e02c40b080089c87390c5588a4703e6264a721ce3f168e07a45014e3f83fe07b44d64e05801603426f0c1ef1689372e56181ed16b1239647281e9119936ee2ba83c30e9136ce08580cc9b5f3b4c2298ec69b3336644a94dab80ce47726d2c45b0b9e4e721a4c3490a51367e6ab88c89b3b52cc4924d99919a081c0f688e49aaf07b447a4cd1a95a37c25ced3a91c7e0b2255fc45127191f5e14392f3253d1ade578841783da295a078c353065e2e7a072c5db0c65037e02080df1bb2039406b8da500aa385206fc0f101d6037c6cc80551b910e567818f4508963c6a120c5e5006a11ac6ce4041808252940198e89008252941ca83a7006609dc20b80311d9e090412d8dca84830e541d38041294a00cc13b8ecf038209046f644178382070c5778a5503d207ac4dc807f11d9090612d824086db) (q (ReplayFast.packedGroup 6 0x1774193525f8dde129a926c41d233d060e0c19444a48b178c336523f80c60aaa829d27d0e893ede84d905304c23eda91bc321235e089291ad27d04cd48be2f3866c8eb71c343ad4db385da1bf43798db2a4531d0491752258b7e19b2903c18302fe005a8eed1c500c60a9a178c73f05e147161569323054d470e2bf91c4a36f002c0654255812609528d9c6ff1c6d46be19085eb064937561768dd49fd70c8c2f38e149fc33fac1308fe0900b00c40a74499900a12623f3c5850cc21d4219bc3e90fce0cda8bdc57f0945017e02f83568b673eac2d98356a2af1df417051518ab2152c2874f258c0a3c9229dc4bb057e0fa433d853aa26b218442a506982f25112345c6110d153f8e2a880969fbf1cac6ee4fab85da0d4a7b0c1e300ba44ea7aec3cb028b05140e74f53810e00c40e74f4590fa3cb689885b09e53015c0c44f258c0e1d8202fc61500bd3c7e44785b09e370c441d64f1780ae063a19fc7f5067d3c3602c85b29e0f016411f4effa17642dc34b90b89df7111c3114eeb8b26248262ac3fb22a1197e32f8c549dcb05dc0da4ed98dfe3b4e0a183269d9f18343904daf879636bc1904ecb8c6211e2763c6050b893b0e1cd827e9d73151c2ab84aa9d6721fca0b423d8a8a50ca02fc05f04793abe3a0824d07593aae1e5821f0dfa0c8a19bc33705193a9e0b993349d4701540444e9d8c9609141314e9582da5082746c1b926ae06d2742c1c505de4542740c6fd0e69387e0628e1e9cef087409f83269ce3084c1904e6d899a4192732c5a3228939760498df49cb304cc0a280169caf1bbc2894e37879a497a717d47503c538ae23f8df49c4f16e496b4e2387420e4c1914e1f8186005a70dc12f002d2df60f18b7d031d1bb637687a29c2b0c8c1928e11806e0892706c2ef002d373e2bf841d1b9e1432704c3cd071538066f6800b006a111423c4dfd849e0ac2178c2f1075937e66d783288f9721843e54df583c644ec02e80ca9be300540c74ded88f64cbc2384de980b208e26f2c21d04f50c3e18783ac9bbb168c1fe87608d0f1a1c2e24dd98b0607526eac3f7075905261e681489ba3192425d91351b91373e2ab84a29b931924a2f4dc18286144a6dbc41d0a2536ce2e28713046e0d526d7c3a104fd3676188827e99a31b9440b47138e261c6c2e2481f85da207a62ac3cb05a2087c12482788d031a0434185c496af0fa4a2e4867a8ca50f218fc46f063d08ee11d88668a6b0704a4e44878a6a121a537c57b2869261e2ec92788ceb003433a492187d250e247fc58d22b10db62f9836c844707c411148778b9637d2434c2bb255d21360238e8082430ef4090483d841e526a036c01d00d920ee16d9404905b01149cc481d80964ada2fec5970bf916c61f285b08fe300b49c240c78c1a031a3e4c05327891ec62b794408f4b182442647a3805641a23d0c057279905262c1814880a3014494d4755a2be480a18ac1c31059074e1e481d282270c5408943958bd20e52377c03b25911b6e2368fde8887019c22146b9807649d2358c3f1291917f61f587568b63164c9fa455f8dfe144229ecdef1bda158219bd1310eb21d5429e83370ff9142e1f0867b057a21a2231c5450a9e117e37f9426874705d41fb83528717161c0ea434187fa3f8a19fc34107160cfa089c1130db50e7602292f8872b00e4285436d8b924cb218fc60b269a135431942a380ae04440d4818e84770184783422383d207d446641c7801611020adc49f0ce1037e24f866a8163298c04dc1ed15f500260048db7013602c402a8f5281630e741d3804100b20a9c7678e2701323aba04dc223294a026c2aa855b00b6016403e805500ae149c06f839d074e0a9c0e188ef113a235447f815d038e397204dcecf0082037c1ce8059074e015415388ef0162016c7a4809b02b623da0e3ce59050a38220adc3950482056c2278f1a816301047a48daf038e0e7402c83a700aa0a9c0588e9c838f010402a839d00b20e9c15380df1b3905862ec802d130d056e8db8eca821f00b42ec821681633b6402a8e1505162e9a004cf490012088c058810f295620ec35c410fa3ba3b3a082c339190503562ed87f08163002408280b108c62f92058cf490012088c08283a310761b140878ecf0bb63bec02080df007e01c43d0879f232a1a3c058805f1d4e4a7c79286390c0a1a242e2868d05460a0c33580d5046102c62aa810f0a9a157c2ad8f490012088c082883b1df6379476783a301be010401f80710f4246ec9e78b570f4a1fec3cf87b10d1e176c70f823b01223c942fe82891d4e02c4305822700c646cc17d8e65065a0dd43c48ee502b60daa082c1c704463b3c087804101be058418f803f1e9200242ed806b1bca006c038879f0d1e041402f8ea7253e3c9431c86b10c0a16c2082c0df074e0e7470f810504763c94156881c838f0104035806106d9058601f8f17038e01940308160863f121402080df1d9e088c7a480090bb601ac1d3839d08be0c7c30481c700c20a9c0828921296618e4358868b18aa171218fc041007e037c0878ecf00123d246f28daf003601c43d187ad063d117e9038485008200fc06f810f1d9e088c0048f4908be379400d80710f461eb411d831f863e3c92087c10f003637b22d8c6890cd60a8c2e243a3907629ba151c75d1079043e7a480090446043c11dc5db0c0a) (ReplayFast.packedGroup 6 0x3ccaa95ceb11da24c3c7145529a73e132c9d3481d8c062074348810eaa4f097410b552584ba3ed28f4d1e90ac1548ea9189810c9e25a2a91c64d0c9625aaa90c3c9039d547e34c863704c2194a915c5f92455145602b80310a294c2635087d68fef1fdc95d524380364c228c7c6032485211624a8027231e2112a8ec2830f91546e2fd8786843700b410d46798cf21e1aa8cc88f10fe36eaa8bc2ed1d55545624a8fc4aa270f246ec55118aae1524286550f98d2193c6b3550d840a293a4b1c599282912fe25f8963096225a225fc4bf097235424afc4bd0986257a957c013255d542e5329509840a23f25ccc64d17311d561d882c30c961d52a50c57722714c1ea50866b0e824c1a99ac2eb2669541e1fd85a326ba54160f1816d1c3d53ae37c94eaaa070d8420255018ad623229c5c6592715496e39c824524b62482a23c7b10dd6511aa3dc3eb03b540562c1947a84774ef411d4675838219d274ac3b5202913ce0988e9485ef0bdc27947d380a61f4a9ecc59727b141d602e9074a7ef0f949fb541b87a2506a5e5c15917954cde02e9336a9ff0f9463f494f9ff226841008a3a88431bfc210894f0a21526e1f083dd07b6323283ecf9708aa3e7a7fcc1ef03ea26227f3d07d1fce3fe41438fe8a0fb423ca4d907ca9fb0f043a352df82fa4b7a72bc1430dfe395c76c54fb8b1e164458254f9a8a229ca80ac3bf20292ce659c85b116a53b661c08ed8955b04bc5564b7b8b1e16442c68b7aa9ef17a421954f58b1e164447554f387fe0eb2a78c6170b8953be8d4852484a7094c32154db913210b2a6cd4d91f2e536c7cf54ed8aae152428854eb879e1d42a74c399071e0c8aa73c0451101539608a814ea9c70f2c13e54e18b121d42923c3c5248d40561e18c449fa740540e58fd2a747116c9d142238b4e088aa6fc45921c937560e18dd4a9bb396489254d9a9b243a422690f4a9b7112c7cc54d988a6116486e54d78ace159469254d58bce19ca556c4f115592a36a288a8ca447532c91146558c2e1952a69c5670aca259a7eac25d04b63f52a68d1bd085647ac2f48326a99f17742f08322a4af082c1028988a0ff163c24d434387ca495c1a14df9a066436419c907e916f15ac2b385651589226601d8df8844747bc11185a723de226c10088b68447088c0f78898a99b23ac0fa88b4a99708140fc8a3a9edf0f3ca4b87509edb22740fa88d481e73dbc07980ed01ee3db2a64c3810371531e1e68e0d1cb20c929b9c5e727912ab61779372929f04dc00b48c5918a253c1028aac918b083c10388c4a98b4d24a61c8f5040a29729a4c20f269153062f286d4a97f37741fe92ff03c552f6a5881fb296f081c51d54b58ad215ac2b28adea9670e3c3b054b18e4e2bdaa57d0f3220a114c7cd4de187f21d82521ca431bc22aba521c1fb040e2912393c1ef14b9139e39384e70e4e26a41008a428e4f083439344e783ea139aa56c5e50855386e0188e1b011550d6a1a8af69f5705bc7d554ab876a0ecc1db8a7c862f016c0198088861f0c5c18747918e7a0bb43c854a59282081454f54878352078a41ec5a7107a055c4618201114d37e61e580391bf1197632e9487040e07ec45b543991de50e2a51c5690ace34aaa4ec3cd038238341d6544180b60422a1ccba128822e2a847c289050a423a477d43911dd526e14590baa90b235457b82bb15e1517e7de826120ad51760fc8af6a88b07ec10788d4a8830adc47a543d8ad2159c2b28d68a4a7169c929943d03ea083446e49bb856a26eaa1ec89b03f6229aa1acaf1056a2bba477d43511dd50e616082bb170937c60088df0a86b0ad447654338b0644a2962c01300160552378c6f12589506613e80372831509e8d081b8a83f2484a0bd16f1b91503e8b78748a80b0bac3f0434d82f208d41ac4295869a0a525ddcbcd17760d845ed4f8d8272073a7b7c0f31ede03ac7c651b7801a46da064c00d001603229fad2c91e2d021e0198086a7df0eec2b893eea7ab08e46f4806303614f3e2c393cd827207429e3d3c7040607dc52653c7956e07ac5a6480d901a16c29e2c3b706c21ec48a7d14f24194f0637f940ea7773d14407539d82ce200a9cdc17b00aa06da717c5a11c5d1d6e1e884ac8e8b0f943ad42598772096418382fd0e890e8e1d1829729210c361d8830ca73305d40da5397876e1d229c9c4f102360e942b052158c264852715c5511c551f8612283b907191d2e1de874a86071f841c6830304c54e3e43691528dc315fc25586e109514e362f3866aa713005400980caa70b109c01e47178e2e1d82370c41d09c913ce27986e0a6fb143c28886fb085d4d5e375856f024e45ca3adc5930eb54d3e1de8dc8a69b44d4329533987e2507a99ac15f10054cbe1798356a65b18242e2478d80a61e343e4532b89de13b417c42a1875a09561508254a4b30f8c33d859327ed200e1f2870d24b216c23a2c80311121d1202fd49102ea017c1d1530584ee179c98253238bc2089a148c29126714c160198226a6031c740be92e31b5614aa97cc5e104f54bd62ba812928954bce2759286a5af00ec97a52c9801e004c04352c58df61712960c55109491a1e01b91f88d0b1a1434352b78c221a22957c00b029d4a961e78feb0ea14a6e1928037064549e691b803306411fc622387f09bfb18346fe8016a4eb093c7fe52678bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x79c2ae854b01fe12ac04c844b1eb638b47378df3092a4b6a04cd5371e11012611484470092026418b81059d6e46f2078d53910750266768810d00b23ac402a8e29021a0e7c1d4805500b20a9c04c4049873e043402a855300ae079c02c8229088e0ea41cb80f1011a03fc0828049089639ac10f86ef048209f210fc39f07520a9c7528e1d1de63b12024c229021a015402c805701e2111c04680ff1cd604141cf855303ce1d0439f8559043e3ad470985e10b8a181c29780491d7d087e082839f07520a9c3a0873f0aa60e942ac821f1c5a385c2f085c50c0e18141ae852f1c662934718421f8e821cfc0ec821f050a0a2c76a8edb0bc23b1a10fc39f07520a9c1cf855303ce2bc2082c39f07520a9c2a981e71c423aa47338ef31d9103c61cf810d00aa015c02c82290e820ea439f83a501e238847548e6705123c842f0821f0b8a0a9c7648607050a0d740828f2e8513043402b82291cce0164754839f074a0a241af832f06a62f22078c10d032a0bec02b805901e20a2475888391cd50a2611484470a961564a9b8eed273e47b472640f181e23d1c10fc10d00f2016402a844707520e7c2f086bb0da20ac4272877f05c903c60868079073e01542a9805703ce016411483a9074a1564153821f01e2181c302835d0a5e0e041448edb1c2e3a7c7a78e5e85130e7c1d2835d0aa6079c1448e5b0132382a144c2891c2638645e58e328513386c7508ebf1d7614641998289190d386e7a78ef51ed22f2e28c8bca81e30e7c1d482a70aa6079c7168ed51d6a39bc14280f106fa0764a4240f19cde3ad41cf83a501e23bba10fc39f0752043402a8059054e01e43a0873f0b8a178410f8ed522d650e241dcf0908923cda086c447006602241d4855d021a39a43c6c0fb012d043601984470116022411487410752157439f83970aa60e7c2a583a50ab2005c086883b1cd203ec1108e1b023606b40b79279235e471413e85c527aa0904a9b8f1d1e8e3b4429e8f051c523ac4302908f004e02443c64e69888e00cc04582290a96156418b92d708be4e7a727cf1d1e8e113ca96483b8452111c2ae854b1e7603fc25491bd062f3c1478e84491e6508a6223855d0a964ddc7348db9062e393c1148f3b01fe12a48de8ab68453111c7348db90066016c04583170752157411480fb012e005c1108aad22d108861d483970442089c2f3827c8453111c9bb8e691b72393c55b844726ee39a46dc8e4f0066016c04583171dd210d43a083a90aba0eac1cb8553073e152c2ac86ef0bda4b5ca98852d237a4a9c90a860f028620ec8b8851123da08a4aa38ed11df23ac41438baa9c9f00cc02d808b062e3ba41d48397073e3c2437785ed25ae54c429691bd28ca4a9c307814310763ad47af8e4f1be64cb476a82a904fa0a1c1208f370d42072c545532d81fe3ada7a0cee90bda4a9c75a932d0ddd3ade2ae854b0f1e12a2734d54b26ee111c22d8f41086a3c1437785ed2a6246f412b92a70be2183c2428eb71ea254c42f885ed1cd2187c0cc86950d3e5524aa6c78f1e9539a602291bd090a1bbc12b885310a2217c3478e69269b18dc34b86529cd310d47348f390f1e3892734ce691e953ade75b8ebb0c6e1a5c9a681989e834ddc21a84471e0a4b5c9cf86ff1e814ddeaa5845926ee111c22a954d1b712e7e6e18da307520e7c1548b9f1b4d553639f87410b8a183c9538033062e089412b80d31e663d4407d80ff1c523b44758869f00961f5a9bbd54b08b2111c9bb805b1b714b6e06b92daaa973d1c774c5e11dd12e7e1438b9e8d271d0439e860f0d261b0434442cb90aa1fbc20182caa9e3008405952a78e821cfca78465190be334432846258e821cec33584851b36009c03440df8e821cec95386250d2a551caa491e11e7a037c7b255498e821cec76b80df1d99551e354869d1db549460239250aa8b112c3d155438e821cec34a86a90d4a36d406f8dbeaa8354c4a9985cb1e823b7422d915caa67550422d86210d5254caaa0cecd1e32183c79e8f678d3e187a712cecd261e4a7c79e8f19277a38927a0c5c90b963d9c7a08e691e554c0e31093031ca1490e75a80451daa3d7c94f87db0f4e490c6f9553f8c1e3c82349c74107520e7c39e860f277a0a9c349532da65a37caa9ec69b01ea1f5a996d5310c1e3d7c12b80451daa0ea41cb80e704fa1f5c73486a11e6d3ba63a0873f26591b363668ee8a62b1d042ae83ab0aa6152c78a92151df91f4e00d8453277201cc42c81950f4e1f4c98a805d1c5106960d28e4aa78f17240394dcd803600746e64f43892a106275bcead1d4a3aa47348eb69dd31d0439d8ee89df33c747828f510c1e54c2774c271245d06662e481989ceb3d1c2298db8949b0ce428c8a4c9b331c3477c8ebf065e39d25a6cdb91e3a11347824ab79e0a11547994a4d850e321a4ccc65d278e3662273c4e7133229340f981e9156d29365a681ff149908a61d4839f05520e941aa8f431d9a3ab47748f3d06621a7c1438c8920ca4754114553b819a025aa9cd539089e115477e55399e32112c78055379e3a112c782553583524982a99c69d1d92183c76d55318e821cfc2f685c4a6b70a0c34948758e821cfc43a85c50be2183c9ad91e11e1d4b9e7b2930b1e1521d62f385eb10ea17e475b8ebd0d4a4b9a43ac87525263d9aa97c5f70bf23aa2a96cf4b0482) (ReplayFast.packedGroup 6 0x4c5495f8ea480d3012401088af00d11a1e79980430d2e17cc05486370b921cec34386d318151a1e37185590a9614343698bec815317cc34b85c9009202a2312c5f300861a5c31288530086465436680490d0e172436246cd8e7e1cec42646c59e2629346ff46878be618dc39591950b921a1c35ac6d7102d1a1e78a8a4d1c05189602185c9190d13de02182211dfa17cc34b85c900924bdc4299195149a379a266c2211e3a0124312431f863e3c121cec28707390c7e7998043009217244228dee84530a0c1438dab1b4501de1108f1c808708842668efd1e46379c01382291e421b3476480431e4e01249858853232a2332021c0431b624dcc12b8de7004e08a479085cd0d9a3b2402486b5098e12140348815232a1ebc42984c51c4226c49dc8ea88087379c01382291e421b3476480490e821cf4073804326163c9c35a84c700ee12147548069014f204c72840778d6a4ada021c5cd1bce009c024885310b246543cb87a700ee106c9df807104ae13dc0ca80070086029c73381c9024a1a1c72242298d9a3b246f385e700921d0439f82290d8a0c7c6d888651d52182c2e2486581ce1d0439e80451ca21e7c347929f09cb4644793431f80920ea41cf873d006611bc18f84e510ca3c9a266cee9099a3d1a439c0e7008a4e0a266c7410e7e133430785c50bce3d2a349d1ab0d2513364ab84cc8c4b11945f244cd90e618942668ed719a245f403b44cd80921d0439d88751eca48bc9b9886f1bf6370c26684d501ce23da43ac0492616214c8ca8f4b00ef0124a2a886f003201da439c04907520e7c7858f0f1d8a179c9538ea505520a1c4398ba3008a11946d646258092189466892e70bce4a9c43a4cd18b9a01249d08eda8c4b012442991950c4a3b5c6ed8027119b01a424286c9098d18967a88853232a1734024869f119a2fac2328f4b0bce131c3128485255123361d483970d9209f2437c7410e765352263c7410e764e3218cc0ed098d0a066af8d4d0c561712117c7410e76179c1388672844321bc6f1886f045e390401b82811e020ccc1108ec51e223c2c2498bf084432334437822f1c824eac01b82811e02012415980ef04420c64668825704be51547854cd19dc63c4c7808f090bee1aa41659292845f21bc1cb854b023a378c892822e97cf124c6f1486f90de0a047994a4d804e3d0a437c28106661d0439d886f091e124452685e11bee1b0c3354a4d8abe0a0421a847090df0a04199804917c610d43a0873f08e21784144484d8bd64eac18d91510e0917fe02c92b5068e03ec07f91c51bd10a0602485ff10de2f9c5268f051dda3d642e585f72526214c42891950d1e4824aa2884d1c9636e41408eb123524a847354bed99a2301a140c05325a20a048c78e6b065a145c15146c1834e270a14cc6c105312f9e2ff8be6909b17dc4264be79eb21c8c7aa48af8aba154c2a585590d9a22ba5e5c1f9116521be2ff872b1eb118665f68be70dd62eca2ffc8cd086a186434a886f0bfe3d1c5e58476990f012430e45ff8c321a542ff88cd00923d1c78285cd190e39ac9518050990f3c1430c8695119a3d1c43780490aa610d438385590a4a17fc39e92f717de2fa4428870d0d1e4aec5e283471d6122be4578f4a90df186434a85ff0e0e233421a80490aa615647828f470a4a3bb42e6886f0c3a3ac44298851232a48240288e6b00c6321c7a386950c3a214c39e8bef17d21c2440b86c90d7a3d2c31b8f50990f01241d484db08ee021c01981a91c961e8c7aa85eb26f6089436486d329c5186630c855e8ddb0d5490246198c32233421a80490e7a3d1c7828f5108ee00cc64391ed1eaa1b5c4369407044e392c17d86ec990f173402487410e7a3bb443792b71d6121be029886e979700cc78285cd0bfe01242a5855923da14347aa861d10a621448ca92092a8a01447258e6b063254d2345ceb50e0e0e7c1d28eef06aa0cc45e742998e821cf414c868a92af1b347a548e59b7e1b346d34619949a1c1c33b88cd086a255c30c85b90bfe01242a985591e0a14942e68bcb11ca3d2c34b861d10a621448ca920900a239ac03183472392392c3d1872f1ea923962e680490e8215742a9854b0e7615644724bcb949a3c142e689570b7217fc02487410aba154c2a5873b0ab22f2c335853d090a009c8bf4bcb8e0e233439a8049149a3d2c1b68853232a3c142e693ab1c9600ac20c84951bdd29364668f4692c303fc0464073834e01ca4abc5ff119a01247a38f050b9a1aec2f385eb1e963d5434b86370dae44b430e48e58d9a19ac29e8ed1090a009c34f8960919b0a2c2af48af892a14f2432c2a910772fbc5f5867b17451aee3a0873f0b89157e0248be4851717843a0873f051318b42e242298e821cec362866a80930a2411495310c0e182c96b82fb088e4e7c024828b272a3d646dc852f9dda3ac40d38864845301241148b4c89cb18149d943338aba152c25243179e3a36e42288f328517152c2ac855e85130a2402482291cea3c82144c2290092087e6dc815788a63c72086d1ef0446239445740f182ae20f4457895703fe233204cd21f1b6a114c78c4049845200cc024932325ae0264a9b8f208133012496b803326460e7c08680550aa6015c0f38059013203c410f8e6281e3112c7a340998452012496b8033264603c411385e7073e043402a855300ae)) (q (ReplayFast.packedGroup 6 0x23e30d80e9008654c42f886ef04ae17b402487410aba0eac2a9854b242a183caa380b3011e04347608ef504423a82086ceb1008a220476f87d71ed10416026954d0085021e02684af008654c421a8087020a1e3c6df8df7021a2afc7b2410d8c0a11e203bceb700ee4e9a043c435095e010ca9885ed0e821cfc043860b2476043423c80430dde12bc8de906500920a04aa38bea85033d7c55f8df2821b10d4257874100861cfc2f68087247654c4305804d0dde36fc6d38dbd2a8e366c0778289021625d2043c0432a6217b4043810d1b4e550c3508dbd0c0a370a086c0870d2a0124074810d0d521a8418c8ebb0502006c3924319808654c42f880490e7a181475a8df300364a64439410d81d2011c0438695008654c4024873d1d3e376c00d810d1daa551c038879f0d1e5474067410d8c0a0cca043c0432a6201240438319021a3b543028ddb06672afc76d410d8092010ca988087063210d402684af0be21bbc39e810d0c0a18347ad8eb5011e37cc4398283019e0a26331847923790436086804d008617b437780490e821cfc83b8f651ebe0a248de866317d50c661d4839f1b4e368c6de86050552370c1438c9d0c5632ba043c049010e0c6418fcda71b4641dc6e143198092011c086936b01d201c400d828081d303d40748dda8503376c83b8dfa821b3aec55f8dd6810f186c0219531009218340438047021a3a7c07a808f2749043602195310c1a079c768804901ea043472841e78c36023a086c04926d5023e02185ed0092006c6e694070165021e02195310c1a4b5c0248da31b8e014c4408da9063637149af8876809b010c377864507520e5c13e804d095e010ca9885ed00921d0439f81051d6e021c23686051b36370c24986990501021e02184af1d6e4e9c08292d7075215742a58559011e021c23c80f900f6025c2104087895e154c2a585af011e010c96b84af1d6e4e9c0a481052a620e5c2a9839f074a01dc23c93c123aa1c6c38c808727ea01540f3810c81c3475496b408f808612bc75b93a725ae17b43a0855d0756154c2a580e0809b191425780432a624b5c2f687410aba0eac2a9854b00d6013404781051d6e18ac9d3847901c301dc90a91d4816737cc6eb8e0329ce377a047c4af008654c40478ee90c1e1b52047c0432a6218a403584af009211e45f2404d80d612bc02186ef04ae54c4047804d1e82038418c847901650c66302860b1ea23ac476880452a79038635386991daa181476d404d80d612bc0219531020a038434c822f08f2183c026422f8c0a3d42070c043095e3adc9d38077020a023ca9885ed0c5a01ac3a0855d0756154c2a58479254e48543458f62816701245f5408f8d46300203bc0430bda00ec2a58559011d01a6a038510809b1a8c34c8f5e8087010c257806900d601dc774804d08f646aa053c0a70831013602680771dd201a4021804901663c2475a80210ba2123c022841910321ea403880771dd201a402180e91be502ce026804301c22f9c05940e1809201a402680430d460384a7840b58bf203d43549302809b3d2c05980771dd201a402184af0666012439f85e7045e131c4378657254e183c02684911be637ec6ed8dd70b9a02d2026c0770bce4a9c02184af066608bc774806900923c2418f8ec5009a3a92110c28710e502ce034806b00ee3ba402184af08f6010c257833300922f8a034c043095e0ccc11080490e821cfc03485e11dd23bf405983191e46123c1404319808612bc19986c3098d02ce11080691dd202cc7648043095e0ccc34a86a7098e3c8a059c06904423ba46d893cb04ae3bf42f08043095e0ccc02487410e7a08bc7918de70ba2123c526881510c202cc34a869909c902ce3a0873f259a3b1c793406984423c7403480b306320c7c7a58043095e0ccc3a0873f0bce131c2e286950be2183c4318dfa863f1d0439f8f0b1e1e179c30785c48633010c257833300921a7418c8f0b0bce08bc4378de3254e3b1412b8ea501de0a1c91643198be6010c34e80490b9a1874429919523e20a2e2ae85530a96156429e40b380d2010c25783330e820ea439f839f1eb63c242f3822f1be64a9c2e28ed509223ad43078f5f05520a1c5d2406980d20c647a38f050166016c95385eb2326185c22293310aa6156498883488167010c24786a30c8a12bc1998049063e0a2c75885f90c1e1a8c2e487410e7a18844299195016600049ad922a863f3d44021848f0d46010c25783330d7e2fd218cc043095e0ccc0248dad091e11ec5f1406980d236e2145c6d517e901a67a380430d320124034836d10aa1eb46f18493063101a614585eb1e8e010c24785f30b9201247aa831f082a4654034431f891e17cc2e486990c6e01241b6865110a50a2e7a38033044a095c2e4804300920a2c6f1849306da44d49a6428b8066089412b85f30b92010c024848f269a217c034c85326c5010e0348f330086088402487410e7e0c7c77e8f210ba2178414593950d9a391479587a3102217142f886050c0e3c9c79786370dae1e1a145c2210516178402487410e7e1714773839f074a181c3058f2f0dda3aa218fc0692a9502a602b936080d3088478e80691e661d0439e8f510c1e1af43444069863e3b44799862509ee13342f980430d2e36e405491950d0e010c2e4822100923bb431088510d1e01a478985eb254e) (q (ReplayFast.packedGroup 6 0x10c74180f704b6378a05ac45b003e02d207bc3a905660e5c02182770d522e34a9c80f70abe1acc5cb455fa3563c3c0218e831d4a0a1c0748de289471ccc2518f09156e010c7418f0b04ba0ea4159839704f22e32251c54b0aba128c159873300863d2c2e8872f0bde1e5c3d186a50f3e41bc2af802d29511e7e3d1804308aa1e7c74547a380860ea4159839704f21d0439f8e8f1e6e097424786a71892315c22486d52a7e17123cbc7410e7e1e5a3cfc6a50ba200b412e936c8f2f17c42e2478f84be374a300c01f0c011d6e6c28cab0cf63602392c5e9254d03ae14380eb01d11c6e1838bb28ddb123c5e340e984b62e72070c0e901c11b462f38e4680e3003c947406d80da01c46a846cd890a12c499046c58d8a1b347e8848f1f951b36249849521c91b168838fd9092243aa360c2490d151af606094908d23092416782ac8d170fec9f54687897a0d24490466f8b42069232bc2bf07d25032328c58f124118ae1f4925a8c53192c5ab46258ad250240434621835a14aa16ac3ef05aa102a30ec3c90f6517ce130825b216517ae3268b568abf010c837825d1d9914b62b784e9024e511a283c4911fb513de41491f2834b03040d244e5a81e51a226fc0c1238913361e4840a898f03049ae44bf897e12dc4af44c587ee05d49c342f98dfe3702150c2f9054110661e28418893f0ff4a4644979b9219244428827092d11a61fe8df488bb0ef48af87b0884302140dc441985da0dc419244158e0e0db62c794428693479c2d44333859a460a18fc5990a49043608690a686371664293431987e24eb2165d0ab20aa09847dc42898ba6549a0cfc19f24910a061fd948c845f1514892422984b63f62110d0a3089a429a0f3c7230a4906961fd913a833f1a4410c413785a644ba086d0bf0a3240aa082cfd120de096c85740f18b7216fc33740e9824e048c53240e19772296409289bc81bf01642904047808e007c91840b38b9e1882047c1ad1e2d021e1e0864b0ad21d2203bc25b004a124c93191ff098901ce36a827b189901c625b8d4c80db12c425e8d5e80d301a4036903903b23fca036c44f27c901a681e81d91fe901368c685a88093127c2f1842b0a0e140c364874d260e16ac26f4043809a3ccc02192d700921bfc02192d700920c6c77693ab273e4e9c235846908ba127c6dc8f471e3a3d2c6e681a5278d012602192d70dde01242f694070a9615642889529273e4e9c267875b06fe0e040784049808601a49cf84691e8e010c3778069274e0ea41cb849f04fa0acc9cf848508d211ac12b9531009201b44728dc50b9617c4949873510a6183442f934d1b8501b60218069273e11747768f551e3a37bc2e5801b00e501a6776804300d2107422e846908d60e5c96b83a5064a04dc0a18e372a6201b40388f471b72185439d873d00ee067c7aa8f1d1d6237bc73585cb0fa501de4e289d11312273c38d8719078626fc4e586d30b62505c4e64071808654c403686150c1a01a4234846b009201c49218dbc80e3010c034846b2a6201b430a860d08ba17c42f6804900e2037c428868f00ee3aa479394b91d9101de02195310be201249284071863e36c2036c04300d211a4070406980864b5c1cb83a5064a050ca9886ef00920ea48e3827d00d23d1c03891d500861bbc8e383a9072e09f44b080490d821b4c02195310c1a1bbc8e383a9072e09f4159804911ca01b46e140719e8e3bc48ea860d0da63bd4036c69717d501a602192d7072e0e9419281430dde471c1d4827d2a6201243688eed074a0e7c303860b06aa1cf41178bc5138620ec1b282cd17a50136021806900ee013496b873b0e7a0e940388bfd00da46cc6018c051792298ca8c85b080db010ca98871b00d901c602195310e3201b6034807700e2186c070804280d301dc03680430bda152c2ac91ed00d101de038861b095e010c37785ed0e821cfc9cf93a71d6e01dc91d808680ef12bc02193a71d6e4e7c038861b0dde01dc043d5471cda300203bc4af00864e9c75b85ed00da14b4038804d2a624b5c37780490aa61cf42ac860d0a4a3c747a58ed11d623d6433186a900a630244408c0d0e1a3bb41ba8bce80e301b4021855f08da3d1a036c04d008617b4043808f280e02cc03680711dd23d043c78f5a80e3010ca9885f100923c8c7908e450f1e1814305801d1bce3b2479382211d5101b605980430bda023ca0392d70636021c02684af2a6217c4377825700921d0439f80711e463cac722878f0b9600746f380e91d921aa405a95331d52215442c923b0fde1e9c79382c9297601b41418e211cce0d1ca374071811e12bc0218077008617b49538eb1008654c4307954725ae02cc2f692a701d2154c2a587410aba0eac90a808f0636021c25785f1009201140f380710f4e2164aa040b38086021c02686ef04ae54c40248dbf1b621e3c774860f1b36369c6de95471b8603bc114922c811f021c02195310bda1d042ae83ab0aa60e7c2a583a5020a023c6d88da9254e48543078da306aa371c1988b9e811f041404380430dde095ca9885ed00921d0439f80e9011e182c30b923b1e423b247738f272a8e0b2c8f0408f820a03a404380430dde095ca98808f1e823c847648ea90c0a01149848f26811f041404380432a6217c4024808f1bce3b247738ea900361aa4439804511020a1c797860d1e4d) (ReplayFast.packedGroup 6 0x11c3a0855d0aa6152c39d85591dda3ac473592d10faa46ec8fd8e4b263a3c140878257248a3d2c10fd2630a7903a60218e8b0002001c074861b0e7e152c39d873d0ab23bb475880df0bf21cd497f8f1d00a6261c782803506b606540d487f70a22392c1968431285647ec1b785b91e961f1c8dd84010e421a3c429878304620664944828323b23d42074c001000e03a402d861b02af1e2c39a40e98002039e77680df1d623c74735819d1071001e0008f470e5a039c00340df81be3bb2003cf4701d21b3c003872900021cb40ab816b874a010c1cb832302b70e941cf83551dda3ac43e78f5882af010c1d2839706460ea42ae839f0a961cec3058f071eae18cc13f83570bbe145425580991e9603de07b8157183e192461241578c9e192c66a40f799ae309c3268ce4800f36e47a380e900021b3c3968007095e011c07b831708ae1e9478240f780860e941cb83231dda1c6c7aa400780863a2c367872d0e52001c2ef86330c163bb47aa8f59060e14ba003c043074a0e5c367872d06461d042a5873b0ab2143407b85db1e6a19ac0038b4d090a095c30c81611e2503de2ac86cf0e5a152c2868043074a0e5c1918eed1e663d5400f873b0e7a0c1c2eb82190c322f045df8bbd17721f1c5a686e50d263d2c7a886470cf103a67a3800100860e5c1d280e90e5a0c8a074c0011e8e03a407b8ed108063bb207bc39f072e102c5d840eb8062015c088818f2516054a074c72d01cf010c7768e8b01bf0c1c7aa40db80863b0473d83071db9026602180991cfe3a641848e388133394c183830b1c79013e02180e91cf6376c1308ed680532d841e08b0c8037182c78340078d8619b2002c0431d360c1472a400180021ccc7a340018036001400080070e5e1cac0758be502ae3d6475886930bea3d4434f885b0739000600d8005000e013c34980430e5e1cac07580510002380c75f84431d350006349805101d6010c2fa861f10a600048dd80291cf1014634f8f50800317d4075869310a621448dd868f261e0264074805101b64ea410b8dfb00024a7a06dc0431d2e3a6431b86b481330ea41598397008609dc3a0873b0d920a2c336937f0b720cac707405180863a4c9d48df6809f001400d8007009e1cbc0758db9095e54bc021855d0aa6152c2ac8e8b00a21a9430f885323764ea429e4051aa5a54da027c0050036001c397872b01d63d646dc85590aa6149402180e710a621448dd804f1d0e4ea46f3404fa4121a3c15980511d6254ac73580fb035a41d2014d3a91bad006e0028007003646ac10f8be480370acc00d802900b20ea41cf804e800b0014768404f868e06b49b892911bd2137c046402981322f9200dc0df00b20ea42ae839f074a156401a92cf0bfe1e3406d4005800e011c07b84090da61cac00d85f917ca00a40028db8805317e40218397008a114c00f84591eb23c7478286931ea200a44168231251a38a41418e6b01fa0174171887124b900a639d87d50d1e46ec42882170332095c0ad8f4a800b154c2ac896101fe06540d681af05ca0b9c294828304ae013c3ea87d923761ed410b8001003200140148ea31caa38d470381d9067205aa027c7c90462013c8b48e668037001c395873317ca154c2ac8eb1050e39d400d8f1c850f01644b080ff035a4b3c04cc0992a6d03de39780ea800f2f943998f471e66001c76884090aba152c39d873d089e01cc55b8f1d01ee00d402d87830a421b2c07a40f78aa6152c2d740ef8fc22022075c0430b9e172c74c40e7a772188c2fa8ebe80e736e422d8f3280374c4403940078e661d042a5873b0ab20acc07b84a3003600d407385e5285641b433684850d2a1acc00380df01571cbc28840078aba154c2a585590a7a010c2f78e8b004a096c0758f371d6a03bc14387d70592001c05587ec81d703ac75845ef80863d7c74b8ebb0b9e110e9d485f9294d03d625480b481cf011c15984a301ce2e4205ac54b0ab2189a059c72b0a5102662a98559264e01ce2948442808f010c745401b856603dc25187330086006c03980b5008e41bc7478da108b62e32023c047013202cc4298851237648248ef8001003e4c5c6d840b3a2ba3ce478c86a50bee02ca023cf371eb636f479080f50ba6114402340b580e60acc25187410e76179433686b3016a3cdc6de8df31e422afc7af40b58132312a039c2b30946010c3a0873b01d2179433686950d6601cc8378da11d0e374c55f8e9680e7096c6f98deb1b36379c07a864080371ccc07b801b0566128c2ae854b095203a40398f371eb636f46f986a7092603d462b890f1a9e1b52039c01b01d20acc2518043016a01cc2f78d9a80e71aa4159845b01ea01ca2f7c6a901d20acc02180ef00e6116c6dc40e98086039c3c78e9281cf097412d8df680e701cc6a7890c816b10d4159804320de3ce46da8deb0d4a039c9d480e90f8e0a0c34780b51b563ab205ac0451c49006e15984a300861d0439f873b0bca19b433986950d6619542f7801b20de36d46f58f3d1d5a039c14380e880370acc1d4839f0552006c0218da31cf23aec9d18dd68037010c2fc8797016a368474b8dd308b60a1c00d8872816b173c12d80b51b351e5e5c68b8508b60a1c6e145ef80863a3c79b8dbd1be63d7c75a80f504b61faa251c04307520e5c13b40f78e663d1c79984a301ee157e22a8be481ef)))) (q (q (ReplayFast.packedGroup 6 0x4ef430c48398172468c9a3482da342005c213850e8f7b4f3c3de48278002158240cc43d087e16e4005842e902b1bac90d471989c24cf2293d2870a4e1c641954813810a05dc943872b036d20462be85ae8fef15e48d347ef865e421232cc6491b7514362d0941489db15fc37b95110a1a45ec27686590b891fb603091d08ea315ec3a847eba6ca025a2f9cfd50be51f5e2ce920703c51f4e37293708f9f093c04b47cd85d6512a3e5c39922cd1f1e08782248f7b15e42d7855128fa50b429e47b592a2231c0f688de8f5f073c0e8838f0f5b15140f147a98e2a37723d2c3e922811e8e267810a8f3f15f49444797a9d2521c19342178122085a3c7c3c128a2193c9ff478d8c9644da3c5c56928121ec2369c57d0b3a1b4c2d746f18de21d062c191a322710d3e8c994ee86970d3c1a583ac845f08bc0f1473f806a016c230808889ff15c409484fe8e4b0f54a70471b83c2077c2a280e68dcb003c005818e8927124c2e992630f96547a0e6c11d03991b463688a3b1c7e2bda368c1e903e62972366c085036d17ce2f98fba8d871354253465586ea195235ad4652835043e021810e80db1b3403646b38386315234bc3632669188e15c862286d30dec1b440a9806202a210fc00f043d086e2ec821a8b2f165ca3d423b80c208ea349c043268919e6232932886070ee4181425984c20962339cf6116f919b630a8dfc8cab0fd46d946478b264fda320d4ad29b5189e1e694dc8c470f0474e461faa624c9230cc5a3297d0c3e021830e84eb4ac413a935c8c1b0bcc0b792708bff0f4413b4217804a4f5c10b45ef89b2493a010c5d900410c361b082eb0619175e37c91628abb163c32b455986f64c0229ec4d3073914be2ce81e28a431674a1d44dfa50215dc9f944a985d64d5a251c58f0eb10cde39c82450cf60cda183d059060e426a234c56929f9110e175862a88631ef42b6440989b24a021d5d05d2136096c7e343a5874a3e4c0d18f76874b069c0d09008832f065c0cd81a11ff5065e7bb81971f010e7e0d3819b20650e762bc941086d305f4971435588c214921a9c60926190ce6050809f14fd0c86a91890f122a192448b4317944a130c455430b944a12dc50b42f985f246f476c42798022002c13c430987f64b1a164c25127150a661fd80c103bd0a2e2d18468850f0ad490642798b3a3a9c05e81e084eb02e489e423387924f4a10fc0150026531a10cc249054e459436882768333144479f850c82d71674963913d03c5056e95c931108e1055e1a38de8803f007c0228e890465043e1368275075903d62cd80ce814f020c78140218042115c05340e9a276039e1c781d481bf0f14a3340db87aa4f4a05ac24922e20e3c13c409980c210fa039c4410b7e120a027c2d70555012607d8ea2808f0dd48e7402389d2001e2b79446800b00d4216400197ca001400380490002001c00280230b9646ac30d8f1d0bee39d42278e4f1e66011c8dd88530c3e06643528f5105323b42023c0431d1615742a9854b0ab2087a011ceed004636e47aa8047009346aca9b404780863a2c2e7861b0e821cfc2f4931d254e48ec2e28e4b1c9e3d442f891fb0d2e529a011c45308b23d5478e87251e0900160038001000a2f940398eb11dda008c6dc8043075215741d583970aa6152c1d2855908b23a2c7aa8f05263a01241908e4b1e9609fc29e830504c22e1a011cdb900860e941cb86e30646114c7458f1d003e037c10c815b0f8e4bfc34792d11cd5001600280470da61b2c000800717ca0ea42ae854b156e00d40278515263a008c044808b01f2025c25491a10859008e02185530ab2016c02a852701ce008a027c0350aba152c07a40478002010c0038005008e14541cf839708161a5402780991dda100c73d8e9f1c76173c2fc94a723f5026602183a5072e0c841cf8bc317620d543918098809f0e5c2a5912500860e940008321073e102c39d873d009e2f7c5f08bb114ba02641de85750dc61d1c3bd887d17b644c4a5e82010b622704a468bd8809f0cb41cb854b224a010c1d28321073e102c776836114b21dec1038bba808f0e7c1cb840b0aa60e941a981e3008e3bb4758832f1cd5011e5e18af503f61dec5e64005800e000402380e9073e0e9405a83530aa615640028723009e01469f38526809f010c1d283970646128c1cf83530e821cfc39d873d0e4216e4306866d009e2e5c5c3805101b5001630d87350ab2154c29484a300861d041cb873b074a4c7492283211dda013c39e8b8917362e545c3870d000903a60008007008e02d4021874107520e5c39d80e90e46043ca9b8ab70d2609dc922804f1da201445cb410f8e7a2fbc1cf83a506a62f142a985590a5236645f440e980020e7c1d28007008e02d41a98043072e152c39d8559064614340748bc50c323bdc75e832f1ce503a600080070c3654dc02d8156816b010c1cb83a50a2a0c8405a80e901322ecca9b92ff02d503a602183a9072e1cec39f83a50a2a0c842ac854b016a143c38285e304f216e402b8441009e54dc5c640b58a2a015c1cb8553073e152c39d873d006a02d4044840b284a1e0a023c007000203a4023810f00860e941cb851506423bb47588e4b23f60c143e387cd0d1e1fec14383310e463d62143ceb10bf23bb41cf83a5257608cc78e804b25fe38a41aa80f906d60da41048930821f) (ReplayFast.packedGroup 6 0x15c02d94149bef46ac9f383589be71a6c88449f793ee07d45994def88e211e401a94f69bd74e4429240b78b7202da6f3c7350b7a17043194de3a162377c887869f2225377e34d86a522211f460e287d09bb74f8413d4a1d8ad2159c50e4dd784fa179c13b4dd380860f1c13493b087770ef41dd8aba99df33bc675840f19d136e66dc8b469b9b11c401a84788c8310ac2f486409b8f13ac2928065253937161f083db16851576261855c9b8712e45614dc18ad615945594dbf8ad615945674dbd8f1634da6dcc0af192136d6294852502f6472a6d9d39f04f5149e0bb85a10a4d36c601a906c9b5b00d401c81b29b5300e40aa4da792ea12dc4b24da3a35642226d0c7050e6936762dc84328d7f1afc6ee4d9b84fa09ec01b924a8c5f18bc2194d998c7e1ab604a8482857f192415f86ac9aff25d433d89249aa74b7c8d583689aa325544ad87b11265353e2a393789a9b0e846ce4ce58ad215944be4cd1898612e46af43258e461cac1924c879d5e19aa62bc0431e3531561f083e929fd06160c294750c5b492c04b45c58c5a18bc2e24bef97de338a626c67b1abd31262a48096984f2e8c98d815282e305ec0b84c258972358a60fc2ab19212fd66958d250f6233125f7cd0d1afa12a46c54bed87363d849254be98b420fec89d81e30302387a4a4c4b91a450cce43f87b11a5d0c46199831112922ee60f788c892932fd4188c3110666532a25fc4eb0afe117a199c94917de2fb4188918112922fbc5f584bf24a61df45e084b712622fa43b694f522da1cbc3bb889b17720ccc4714bef862249a44a4c4bf171a25245f7894917eb0c444704949897e2e344a44bef83f6254a0b8c171002d2f0647381f5116112fe1888bc1097e3db25f6c1f511552fae45481f511bd2fa645181f511b52ee60fa878b11d112fea3284be927312dc4ba44bf9772074c5e091810eda1df43bb84bf12fe249c49c897c897f0c445e08bb90eda1df43bb94f5230212fc491892d123624ac526c4b70f1512fe5dc838306222f040e9876d0efa1ddc5f494f5230225d45f584f7149a12fa5f5c895110e51ac4c287b1127d2f8e0b8812d036929365269521225204b42a48be3049654ea5f4c8e311b2236c47588e716fa23a25e0cbb90622082c0fc8bc128ca26948c081f9041626ac2d3876d0eee26dc4da8b870efa28ca5f3d24b07592f060fc820b062226b45dc877717721df40e9876d03f246041888bc116c22c6c5af8b63165a2df45ad4bc186222ee43b6877d17812f8e00b80a728f12f060fc8b6b03f22c745b48b8716d92ee6188894912a6278e0fd88e0929307e41078b470623070c2d0818717720f448c0831107f6092489d81e3018645e4a3a8f5d039e44a401b854b04ee09fc1d682d127ba4f0a188cbb917820c444a4876d12f125268bc897713c60fc48c0951322f250f40c3877d12920dfc26682b3124a25941f489750cf626f24a4c949124e24e64b3893912f60ef44f8d4170ca125262c78be3129227c448d4be3928612a449a49f18b1e25243c9893a929312a43c584b71291278e35888aa8623082c5e083110d62195e3b68a288623082c5e08bb90b1e16841f881e303023d8418c86b122f246041e881c30efa289c4f18f5d2496461ca90854b075a0c4492e864513d249ec32b8a2493c71ac48c08be313e227dc5c389e297c71ac44f495130d6246045f18a19170e28aa5f1c6b10f6221f48988bdb8ca228925e6c953178b083445544a986c612a25e0c8fb041e2f523c9c651096e0d222dbc7930b6d2eee2c78651097a479c8f94bb997722eec102820f15612eee4648bb9040e254a5dcc6b1113b495c45c820111392ece8f386509747004c005815281b33f4485780d91fe92e7e1fd824907a22e5411788611c3e3a9c7f1913a845f05b4096822e867f0cfc44849578af216ac265882686670b3412483c7066609dc2f3940712ad2e76430854f025a4d2a20fc41f094d2e6e9e28d06972b0f447c64b8d870645b2423d27d108d2e261e4915726712e1e25c86490ab92df63288b4da2de1ec23e0c7c10f6109be134826f07592afe2e085c30d1b1a346ee4ab78c92192c6294a4d827254824e8c4d72501273e12592068e970fbc1e38249259645b21c4c56f0dd61d2a1c3c67b0c9212ec15f887b0d5a0e241c3913e939b47ac91c430390fe1cdc9cb920b0a720c0a4e5ce1f24e926fe4df8d7e938b12e424d49bf9446082c4b842f5a2ca09dc10c82f5021d0e8e17683a2937b163ca31498785da017a4b0d275002d257e1fd95050611255e96b851292630b341bf9246921b0edc15e887a91ef107ca4946138afe109c6a943418c2611148ce806106812396432913a8e3f0fe438f8760919b0f4489248c7883a133ca8884a4908b0d8422e427587fa09d2280d2190a011ebe9a38587279e04b4422450d8f5e523c09c812d10c910ee2c181d10b4213ac09a8147115e14d4a3a801708761432457c5a10b0603a2440c3d1039d1ebe0bb87ae90ef14d44264875a8a20ad48a7487389e20604099935090e33a9c0ef471b90ca1c6a437d50f0e9121160ea838f10ca077c07488451d4d219605e922690c7524442d922690c30fec70f81de90bf216c1fb8583227615443f5884c90b702f4a45485590724d72426d1a325b121162a887ea907302f441c47ad87e21eb49aa4619a6ba)) (q (ReplayFast.packedGroup 6 0x8043a58ad5096e16a441f8e93a26239b23a5c58d0386159c56a84b70b5220fc420913110fe194454281a50532154c3a58a7928a23a2a747c5b119053a2e3bb8ad69d1301cc1008ad09d0f0b4c1f882491cdd3a0e16994029ceb1df45ea4e7383c20a8c0804e6b87ee44ec0ef85451cd539be06091dd053139b62d88aa29cd7217c0bf8879020200c40e84e639a6e514461d4e558b6233b2720c58d1b0901ce2d08a170b42082c4b281f500e616843378af89c67021c6274c7ba316021a2d0cc7b0b42398c2d08c7b1c6622ac1078e378eda280a719cc7b0b4238cc4558a29040a163c4c991790936289a719c31113b1383e44f820f13a932de10788aa98f731ec2d0876d041a325e1058952991319346a34c7b841a168463d8c5718fb1df44a44c7b841608042d083110b4e31ec27188c922f219c4190910698f7082c2d083111cf645e43be8e0e93cf163c69c45a193ce16840d2807298ef103c87549e793ce271a626c1fb14052fbe589864f16fd279e4f38e7497d7318c3248c60964f0fd492049e7841a07d44f34a33828e04d44f6c0bb017e005a17ac3f503820f4412482cf05ea1a424f5ca7128a22aa24f3cb4700e60fbc1698319079213343b694030eee1df41bf89e703ea544c736858f16d212dc73749e785a609242ff49ab85a6092449885fe863308040fa8a4683cf12dc24d407380e61db40f3428f851e26ac0f78990851f08040fa8a4483cf01cc0f38319051e279c10081f504162a0c58d892322f221cc0c38ca718ee544c64084a919410c660f38073143e08040fa820b159a2d8c4b6917910e6061c6ba8cd92a26340c2548d6a851f079c039828f120e285c18c80ad0b1e082c71b82450efa25a464b82b90f49241e5f581f9041626aa147c1e7142e0804483807306320fc42d081e30302219405683e90b1e079c5618e550efa3134a9087590062224c44a87e9105227b44f582b3051e2e3a4f6c2d913d7042c25785a8920f241c0f38a16920f079c45ec1f516b1079e03981e7117a27b410081f504162a3c593892f22f221cc0c38cc118fa544c64684a9197122f60f38e7313d627a473583110b1e082c45e890722f2126c49649eb83ce39cc03989eb146627a425b858f04022a14a89887322f232c4654878b18f128ce51981e713d128ce0fa81e7163927ae4f5820103ea2a2c5919179030e544c4398cbf191232dc2548c7a8f27169c5198bc083cf271c0398e731d063a1c3c9917904162fbc18889851306390448c82c503cd2fbea89818722f221cc5f747938b1e45e4105879306220c844ba84b716ae23b23c9c58f2a26061c8bc856710e61e4c7194e879d0e07d45b64e878b1e159c3c981f51ce62da2741c0731ce63a0c3bb80729d073a0c514858f144a289c4c983c3283d3a0e3bb820b0402253c0c38e8311820c4446788bb11a623441f1867b057226f2741c2011d062b6456a8ad714f212dc33d81e69d070fc41e382d908160dfc56c858f15aa2b5c54b83bd283d22f6100820b117939fe1008a849cf7080473cc20b117139d60fa820b11c139ce3be80729cdf2dac24d8b0e9cdb2e0c5ba8b3709522d0a735c4b7097224aa734c64d27f5365e3278d969ccf12dc56a45ff879217fca0c95209cc712e44554e5f848a4fc26acc4b11ab1396e1f48739280939568bc95132879394e1e38e5185b2500a727c911093625da726cb7f28a22c4a725cd8728a23182723c3c3077a290251ac9df28a228d2722c6490c9a2c52619c6490c9a30ca720c4b90e9d027e04f80a114f10ce619c88d3014a246271fc4b7097222c25aacb5f097a2d524a4c94912a5377e92591b4918f07149c948698afe231a3e9c1ad0fa51f1e2f387c6856f0adc06988689b4f1a9c6ef4c5799a2369a18ec31d18ad35361e58d4c8faf0fdc3eb43bb87620eea6e2c3df1b89096639b825881d706a407540e1832a038271ec3dd07b6320271dc3dd07c20f7c5934e3987ba0f844974e378622243a71ac20d03f626b2612cc2512f138ce6848d8719be12a46bc4e319a6a12dc6914e298c924e5a126c24b049a120a70eccf528a230aa218c24508612ece5d991f280e701cc0fd820d135a01cc10689e900e6083450b8073041a38748bc8a1d041e22ac51387411c51213605c884c9c5321cc0c38e291c5b27f41b089f29c5310ec4fe89f31442276437582eb07a2515c8b94e1d80e62f361068875840e264a143c3b3050d1d062d084eb115e14d405e884c88770edc43a41e787820ae443d40739c4a386c70e8bcd140601cc0c388731c5101ce2d081c109d6160c21d80010ac222bc05c80bd00e6079c3a04e299a6e34bc67684a9198d306e69b8d2f0f16331a439c5a110e6051438d947510ca306a712ca031c4307d45a34e1da2f2386e5018e1984022ac2218c3bf03760bac2184145879a051263ac1f5168931ce639864918e9325e4b4896d0cf6248a162c975124a19ec4bc42b798760adc1628c969c2f19ec69a4e139a6e348c4278c3a979b483c5e64e0f9c1e08344a8895b12ba41fc4854e0f916622d444f907f1151306e89d839b189203a2129c48104a521a616388690582306a666d4ab077633325f3c03508651b7e36f8be68e9f260c25b896c8bc7178c194465b8e9e196c9f14e0b8bb64be2703c5452555380e1d0811b249537fe12580969bfb00d4018850e9bf7) (q (ReplayFast.packedGroup 6 0x3e0a73dcf95033640d273ace5b111d39ce1bd92c29cdf0efca364e6b89d2209272ec2b92769388e71182b09b9f133c6e746b98d7251642554e59810a133c081471fa5d21c7a1b2c3651019261e1b983f7130d149e293948e836337540d846b5859e092435a4939859e092449c471b90ca1c6c0b98dde901b0f844064e4f8e9a3faa719c2eb06c24e7249cc6bd12711c5e2b9942887f30fe438b4e0d80f2005a6f8c2f9070202148a34dd5825e04fc00b4dd39e8a5142182c78f060a001a694c2b3021514ee33d84e4870f15cc324838701ae14ea67fc9fd0e1a288a099c8730265329616791648ea30b0c163889e84ff4e9c13f46678cce1d4263ac4410656510257fc98f140a04a44f749cf8c1e46ac155496b88f6182423949438cf628a22f1c5db0cd616fc07243a19bb60e842f1491b8ae638a2487c943098633fa3a5cacb14ee192c5644673994a329c0438c14864b19cc0a2c583028a0a3c17a80730c4e0c643a58255879a1cf41fe85a31ba64acc7b0935d1be21b94706949d1cb209541928ddc8b07160c339c2f50c4e083410589508c4f1db41474583851e1d8c0a2828f0e7a0bd4039862707fa168c18c92b326ba3d84372818f04ea0464106876d121e160c3398d9924ee37720a2c28f0e7a0c64313935d12360f346ea8093028a273a48dc31922f2082c10682f500e6169c48d89bf126a25444b5852d2a26259a48dc28f0c4e0c648bc820d05ea01cc3dd876d121f349c6958cc50a5a349245ed2b326ba05fc0a288648e97083463a462785ea22f218cc28f05ea0834100876d155d0a3e17a8d6305ea0c64147820d040245e455743198eee0a3e2c7891b05ea01cc106820103ea082c1478d2729462d145578d2b12a20c6467585b10d2e057c3868891198a1e540a491591a490c66694858f0f763494718852d0b52331441f862722621944647428f84160bd448d858f00e60a3c18c8e4f0e96357457f890f1ac12bfe4a185b10d2e057c3868891126a1e540a4915912cd243e57f8e330b6233ea3a5cd6d19fe16c434b815f0e1a224466a8795029245646b3431985ea358472e82f512360a3c72783c90416163c2b4874b1cd6315c2d4884110fe021c18c890e9cd715a42c78923124222544148c570b511d2e3a58e6b1c66194464f4e33911e21fc7194e5d85ea246c6af4e4f84022b0a147c1f505ea246c2c78073051e241c5ae8e4f167616c434b815f0e1a22445968795029245645ad4e4f87922d845af874b161a021c43e91310ca23a0c58d48258b62057c412491b841a0bd43be8d2290bf0c741278016909b057c38691588f77216c426885e8f6f21f4a18888286e31edc3dd83710a8504ce1e882db123605140e79129026615144328e72903f0f2c0e183f706ea0bb4a1b929b06463abc755831d0e26207a17ac20d05e9392615e82bb13010ade15b8e489ba70f446e94d9b857a29ea546ca8d14d91b262d183fd1cba4d7217ac20b0402393c17a8487a2f22ac217ac0730d92393c698858d0ace0bd471884870b510bd63b482f4974753e455d46c99c9e1b244a982f51c323d741e581f5039e09d45a346c99c9e07d40398e1907a21b245fe893322f237644ad852d12a91b261e882f500e650cc8bc81cf174639bc9598275022200c43648e311a62163460d46c985b6366c364810a9cdf2ca45a58b490a5a2d42731d409269d393e3b682f49ba74acc9ae86e5266e073a4fbc2d90999273e90392b285eb083417a493987f639ba313c0c1034a216c2a285510fd6189a48dc3d11eba44a40e7885b0a9604cc9258dd4903f273c40f448790820de643f8e6286e320c424342f585ea325c17a8371041625e21b8c2f506f21ddc10583710efa163c49c8e4e86e301cc5fe820b0b1e159c3be891b127216a44988370904b1c34412437182920f240e0883f108244c441785b11ca244bc1b882ed039e374c08e83230dc651fc493865112f5246e105807317fa1df41e4858f0ace24e42d4883f123644c416685b1280623ca48dc83f2262246c49686511301246e420887f107e44c44fb892b269e246a728cd090ca224724fbc65112e90de617a8e7a86330b34a0142f5980a0c6473a856700e6163c1bc82f513ee12dc69885a9107e44c472a49f79a1235042d8870d0d2e057c4488ccb0f2a05248ac8d3a93573cb441f42f586f2163c18c8e750ace38847188d350b5220fc420913110fe194464880c105ea45e473143798b1e0c6473a856700e607d41bc89ab13ee12dc57f8e510b5220fc89885b1185a126c3bb8d0a9ca301cc5fe4b078eee32ea57fc3f122520b64a908545099a3d848e481e293ef34246c085b10e1a1a5c0af88910f2a23fc6bc814919bd26ae2c7856700e627dc25b8aff0b5220fc89886510b622c644d58b0909361ddc5a04aff80e62bfa4fbcd0916ee16c4386869702be22444fb8795029223fc5b8437983ea0c642c78e750ace01cc3a58b071cd6544c1bc84b70b5220fc8988651182e126c725c77719610de61e48d8118c20de43bb9403056632bc2c78567048a35e47258d8709d2220c442849b0782193c29688310fc6099466f8491028a0bb4a249236960f1d2c1e4858f0ace2da425b85a9107e44c43288e83096e2c1c24d8e509cd70b4c0608e6a9ca31ddc592474b8792394218cc31904022b6218cce89063239d470c858d0ace) (ReplayFast.packedGroup 6 0x1ac45fe876d0eee1df417084c50dbe0814495892d125e247449185b122de196236fd46515091b26492820522962a12361c133029631e436486c30eda39b2364c9e91c1239fa361c9e505ea323a331c4d50d850a363dd8839026a077c78b810284ab070c5ca83d1045e45147b08bed0dbe073c1d68ddd27861da4974414b976e052c12a8e6705190d061a093131bb918966ea94c8851b052c3b6828c891329e43128ad6851b09540999465298509560a58133051a1db4501876d0912095470c44898eda21cc70c436d897a346a146c28d0eda052a19ac20517890afe1028ace851b052c2d183fd03864d749598f610d924e24146818f0f220f3441e428d80e606c6704883c829704cc15f814b051a30141f4858f036205641f8916b05b21ac472b83350eae2ff4448879511fe2fea0d8c3f122d60df49a980b9017a03e40d84335930e0cd43868bc8866b1ac45fe428d9a720db45569495130e0a346f894d71c621bfc1a48488851b169c1b68783155a52544c3855d0bae395c6988d2f0912224c3f488910f2a06ec1f48ced1a6a30ec386867b077e091415c88ff0c560cd414644898ca216c4679446987d22ae45398aaf06330ae418c436d9a721bfc4de8aad292a261c3b9836d0cc637c4244436d8702395c6768d2f187634dc244870d0b621354447889110fe1e542348dbb11fe1b8c322815906da07840ef8e070dde53a2244c56b19da34bc6918d370b6213a444788950f0a21fc4148dbb091216a237fcaad1a61052e09982bf02961bfc4df820512f126fe10286b117fa16343be856b12ea194444a8829243a16a237fc2bf0266052c29fc20512a5052e4de946515b251943be877705c2052c4648ad515862e1c56b414b8efa1ac4262877717fa052c464853f112a20a45e289be82970df41f881430dfe118c8a38db702963d8404442e18efa0fc4170916a937f1634a5a85a8933f267c2d449bda8ca2ac24cfc83f108244c443f85b11c3a33aa2c4ce1312a50afe0998e97057e298c2c49189051e28a48c4828f0eee289c8c483f106fe1df44fb8bdb111e21fc50b945113b11626501828f0abb382455842bf9d2e04cc2ae8777057d157615f8c97131e229c507858929d61dcc322855d14150afe15f8a03192e0afe1f8837f1cf20afc1f489930efa1334159899f116622c433d8651137a223c454887f2302021c44f499f933e285c5138b871449267e8c08a2713b228944a1c64b0ab90afe1e285a7133e22d451c877d0ad228dc26182bf137e210e2c685a8857f130c420884310fe1e6404389e12302287c4a182be9cf30c947048e78937f26fc75dc38b00e5233e3288ad49177233c468808711753abe04389fe9d2f08044e34e0393aa021c5054d9b99da1b2e0c38d308d874d1c13a80310072042c36586c28e370edc43d413382662eda2e1c88122522e5409685490e3513ce05e80b909e6468430988648b07160c4f943198b1e19ec3269460826704cc2e18d9b063251947014e6787020ff42d1935d25663d8405c816d1baa3a5c00b43199cce081c73682550632262a736c28f13d1399e55680729c07081c5424d9b8266081c7048a8499ff399c56148bd857a299a0a2c58f15b104ce2e181330b460ff40a2935d25663d8405c8dd51d4e01fca6441459d7a01cc12a814510e9095645e825498e30ad46cd441f856a0af46384265899e107c432413384ca04ca29fc6511a1216c4571426584ca081c29f8a6284cb081c8bc8eae8267081c099946514c504ce103820d04ca170c67f8a39133e15a41db813310e6382451b8a31143e12dc2c694091b9133fe103820d04ca170c5138cff1c060edc2c7820d142e507c5124e03a302262267fc13313251e3e7368ad08cc70f2c33182db1c050ece1038ad886db02e405e8dd51d760c9a132c26528ca081c5314265841a28a41068a2713b2083475e8bcd079a05240398245056a0ecc2b4858f142e288c51094510c9e10ec3c784e910fa220c442835f0426126c89888310fc60db41328cff0922512433f4ebd9c122f32757c20d13252ab6556813f1d5d3aee26a925e9d5f2ab40bb807f03652f162618ad4906b130c25c8a1a8e231c342d8883511fd1a3610788c88b87083c5e2893685174acc0b6935d093e168c39e81c30b0e51f414580950ac213d42e085c30e221da43464bc5978a51949a4471394fe16c453844c587960e040e183f705da13147558eaf0e253ade4bf85b1128d38a6a048e28978b083c5e24eb5841a083c4514eb1a50621a6018810084b30ee41f38258860315d439b83b9014a21a4a28887d110e1ff43cd8300915f1354083482d8afe20b2434c64f014a48d4a284809a57a16e48ba47df82de4cba17ec3bd2905098e20e91f508fa129c922886884b30914325873704c60bf412c8e5c85ff20e445742638e6e1f7c17f905304c50c0e18188089d5b0e4408d4ea9801e002c0c94ea581fa4d72750d07d1f353a7e01c842e9d3b4ba471387049c0b00347024e618102398274dd30d08f11c5e1db83670e2d2136088923c8e8b213441a87449d333e240d0900084ff52b413f424d849a1582701c27b04fa08741cd824b1d4e078c0ef854f017a37547014e9780fe06e23d9c2d90f652ab6a478aad10c921362c9884c939f273c2204e8981765262098c2f302625082741c243054d39ee73d81a7033a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c844c0418386fe070c1f783c505da48a432a821f03050c2e18b830b083216a441f8841226221fc34285b11d5e2802185ca371472278463d884285ab073444e426785f6073417a83c504ce0abe1bf946684cf07341f9891c839b0f1417d837d0f4a07341f88133291a45aca2982d507461db437f821397fa084c1338ad5040a25d2133cbfd010e21f44439131105216342d48335061616c44a242138b1a1c4c44a88290b520cd448a84c31221073637f82fb0f1a514c0e684c50f4a0df41e283f30eda1df472b851b05da099c5b4858d010e211c43e8883110a44c441887e31242188c5298b750426072c27482af0645099e2c6874307e628f45898b1704ce2484586888f0d0e21fc5f289f1010a133c3718e1506460f3c2f6847a8a371e3472b877d0eda0beca2981cd098a1e941be83f30a362c042c6808710fa44c44908b048a3716345898b1716122c44490870d09d22244343879517ca1b3428d478d8dfe26f21e0c3c10f1926f61f989bc8f4b1bfc17d87a50266037c3bb8ad7040a25da3d2c76d07e60bec4df94530eee1df472b84c5039a2c545bf8b83150e163412282b907d20c6433d8be50f4a2d8404284cf015a040a4dfc777137d1c4e389820512210fce0fd81f514360fcc5014a1b83ea07e417d83c506fe286c17a94671155198633085a894371bfc1df416782ce1c4225ec4bd1581283e6358ab718d927de6398c5a89130cd42448ad493e34524a7e8a3c93d70b045c849a9a2de53f24d0d193047e182c23c498980ba48fa4b0c299034a1544060807f0f9e3a9a4a7c2e70551250e06180c50d8524ae176817506e641a4a4880c3115337540da485f9a5a16c46754835840a370a3f3c9eb15411c8626189768e03093c05d8ffc8dfb133c8fa46f5a3263c1c30a852a8de72c044958aee852f0a5c11a89608833163c72040df86fe037a0c1c3c507f6070c176818308320c8c94d885e8dab46c498646c188a243d22c2cfa71f0214647cc423d847a078a1e7d4cf1c290b2637e86f30e460b221bac37505da08643c183cf0b0a393ca75468593a616c44f04681a07a146487946619c7e20d445446579dfe195c34d869f2229195e88d86a5222d0bc647985b112090b263428ddc809f135416b83cf0cc21f9c38086f50d020b2402786d50c16525a10cc0c107f6070c167824907961b041788218868301941a0430b9b12130c4bc42f5839a1b7c09987210efa250c0f782f513121c843bb82f5129e1db44d086572312163450e830a8caf1ddc41f8841226221fc32b8eeb0b6228d472989fe9343462450e858d143e286c775889510520c2e18585a8929f250c0fc876d05ea088ca668777029222cc672877d044616345e08eeb111e225443f8829010e16a444f8e3f2302241a4a1c2f51341235e2c684c306923baa390c2f5189a0bd42dece351351168625b8e2885eb253c17a876d23120a3a17ac20d03ea169c17082f5168915762de85b90e4113de2b4856b133912fe5b8808716210736039813316ce07d40f78a2328ca2b42039c55d0dbe04cc039877d039a12142d083f3a8ca0efe0f78a62839b2da424285a106fa07341e284f705b2102c1f9946514760efc5ca8658877f1ddc5b541cd8eee12142d0837d28ca0f143b684bf04ce07341f183e90ab22d0a133cb13162a2c5c1e189f0839b06ec2b38245014a0efc46b8e4d16fe221c39b879b039a099a46bc319108e2e0a27bc31109ee1db44fb84b7097e0814a7a88d70bd623aa27bc48528ca1682133d4510782193c13344bf947a294c52783e9063101ce2ae86df128601cc3be81ef0eda12fca328a60897f07bc2c8914b147e12fc50782d90f222f9456a84bd15b2233c44a84f714c9283e8a58777097e52d40f78a0e97672bac3648aec941f283c56a4a3fa29607e45dc46cd82b21b32507cad715b214ec53c40739286157403991891ff126965ed8a289287157436f8133134a250c57c877d22960df43b684bf0eee28fc16c92e50f2219145f28a8716d2283c6dd8b9590fa44c43288b04950f2dfc5c18bbb16e528fe3bb876d125e2dac5b683e90946223c43f8b69010e2c3a4a1c3110eda28fc46f8b0d16c61ddc3be8b6112862d7a51fd14b1379283e25e8a531492163c5d949f7aa1a239a4dfc8e9040a29424deca47040a23824d5c07f1c1924be4978b6c934b157409980732312253a4c3c9b504022942423c2450572211c043492f8cf62da2495c08716052476470820b1359099e43e88850ffa1f8c1748e7104cd1fa6a5b8b468e4f15a42b58a508abb15740998b6703f634c22aec1330aba1c9c0fd807328ca52da393c1fb040e3824523455d82662d1c2ae807328ca1c9a2aec133168e07bc2ae453b8c960f0429d47a38ad6159456e46df898a31e200ec413003a13f2262c4c502661b7a3c8c0850f451b7e58e81ef0dbd1e162b484bd0d9216a44d58c108dff04eca90406d884201b2364c569010e12f4a0443eda29a152c09d81c106fa0f141f682ed0c3a09bc33f46c39baa06e2313c56b0aca2a1a262cc7902661b0c4f486271c121312361c1330d8627940fd89a48d87083464844c583ea080451f42e19c12139a0a5ca6d05862a2a099c13302961b0c1708c7928ca261c5568c9107e21db43be877722d60b645428cab195e305c6418cb1277632ca170c13302961b0c63c86c91922) (ReplayFast.packedGroup 6 0x17e32a914507ee0dec2a2805f07220752346ccaf0cbb0ec41618cb30862320a32ac1a5053203042a2855102e605b43f593cd002d188e161897a878b1ac469c4371809e338a179cabd0b622a7a111c3f705e5084e11182132a12084c56743358eee25da109c21304460cd410282070eda254a19ac21304460cd2109c2232a16088c1b88205042622dc1e286b112e216343bb877d18ae197411e43c5840e081402781cd121624cc4a8858f0ada1ee442089490b510dc6111821306e2188c099865515621ac44b88ac715ce12e42c783c48cab0dc411182130b1a2ac4561877714f22b5c24d88351191188e140841906e2084c55886230eee1df467f86548c47013c54b43718d1a088e1b882230c46081c3b68d2e8d9709141f183008c472b3c111c3710446081c3b68bd484470dc4263849f042622dc1118e650c461db455846238266188c53c8aa3150a0d8421d876315ad188e0998401150629dc550821f056a202c9e2882915961d9467f85a886e3188c10381bb06e2084c6be8d5b1a5e13dc0998c5d19520fa4122877d0eee0c641808d868d0b44c42d88d048c470dc45674533856a10c61b0880c86e3084c45b8a63040e0dc435884310a66188c34284f70eee1b0c3df8c5e8d8732ec63683e90efa0c646c946858d623572311c6b118de35c43df87771b2914ce35884fd809e3372218c6b1083213a42188129000e14cc27e8623096e1ddc3be8d868c4704a427480070c4513f639c812909d2001c0dd85a9107e21042a187b9105e4fbc27e848b0c471ddc6b04533886204a4274800709131ddc6c544318d621064027813312c20a6406086bd05a6056408484af08621c446614431809e30a466c849b0eee339a1b8c3711a7214cc365804f0912348c61d8c550e7233b42188c908a670a04698448982660a0466443718912013c66381290e7213a42c681bb0a66348c61d83710ad914ce2d488411a4630ec3dc856c891316340278d2d188e333c2b687bf0f72352c42085a9096e1dcc6a443c58d621e2c3bb8ae4843f0ee45418aaf15420ad41b0920c842736fc1e28489040a081c109821f0eda255210fc3c5091208141098207093e013c3b6821e847b013c49b421f92e213a44998129000e1d8c4ad4213891208141e2896f042612241e2821f0efa08f227fc00712ed08f610382050376013c0e68d51121624cc74a895b0e7221f4094800709d22ff40c382811282315472f891e843f081c102877912a5084e2448205078a25bc1e284890a66013c102820712a6188c25786b112e213a41f8821f042605d411e86451b76220c41889370dd613fa311c2050d6225c402782050b1a16a4420887f0c4619763c589768c4724f449d880f121114ce1e284890eee081c29f43358ed21d8c3b6849f17fa163402785bd0a660cd43c544898c461df424446558f162b5a244c6230d622ff431183c50b1a0cd42d4884110fe1ddc24488ba8c470f14a6245bd917e083c54845339576083c4684335866a23221e2c3c514c62fec3588bfd09ee04cc09484e9000e1ddc60142f382ea06dc02f807f05e6218a298c9211b0d13de4b080c105a604021e2c3c514c5131669b80231a610fce6a580231a890f161038bd486eb0ad49e2433f86c20a1a150d2e905410abe6768d311cb63c7a111c58d15a106c652b814b856a295209bc3b129362b6406280df112e1e74202836114b5037e4678a84818b22f40a5404f818a15ac2b28567067e037c70480c50ad615942b3833f01be013c2d384e705f60bd41e282af0445037e192899102922862027c33f018a15ac2b481370292013c06f950104161ddc4ce40df85f60cfc17a80df009f04dc0a4833f018a15ac2b4804f09ee083455d404f85f60cfc17a81b1018219bc2638137029203142b585330a62169c0278375179a2a7c4c78abd104a2ad209bc33f018a382417d82f50aca15ac2998531132a082c10695011b82131c337813715c22b6c4128aa4867f395c0628563229a0cfca80820f09890cfe17d833f026603142b1914d0aca15ac1f98e57018a158c8a684c5a96a1ddc6e043f383f60fca19fc0c528a60cfc2b1914d0aca15ac1f981fb1cae37021f9ce5714910cfe2b1914d034a118c6df40c583060cfc06281b1064a49b40c1833f018a06c419288aa867f03140c183f3067e0c9426285bc8a372f3450144c5818a0cfc19281831406031417d82f5034a151493f8bcc8747133c0408102867f03140c18e09179a386a062c2fb018a0cfc0998961053205cc1c083a30e021b0a1d1c0c5067e0bec09983a312c203041e7c2d702010e8e2d380c5067e0bec09983a3098e060c3c143a387020a640b981a50a8a1af406084c70df253ac3b980f1235a4a9411f87ca86ff29d41038c36867f519419f437d96fe12dc5b0433f87e6060c3f4430b96a2081c52840c5a8ca031216ac5a70f0503161c0818305f619740998e57018a0b249ae9507027e0c9c0198942857f04fc04181b8818b060c17d865d02660feca46892b039a2ff41c082d50b621c344488795057e23fc0ac81df0186031445442bf857e255410388ca85ab5294103820f118107360e688d3040e25720e6c205041e2af20c1c2fb039a0bd406f818284cf0cfc2d841838eda1df417d81cd05ea099c1e282d51d7610645fe81490eee060c185820b12f225bc7358944843f)) (q (ReplayFast.packedGroup 6 0x2b62098c007003a32ca02fc57f228a524442d81750aa202e409886b9002e468403f9384805f1ebc003804f003a04cc017805f03aa1df426a8ccd045e34dc109820715c908bea46948f073213ca109c213040e29f42998aa88427081c57641d5800e00bc02f801d02661ebc0ea8213045e163c298888f047a06ec1458e5b1a221ac467a428b98da1ac4622423d95761ac4572422f878a3612109c04f0322107c6c5858f0a62225c3ce920d06c2081c55441d5800e0074017805f02661ebc0ea8d0b0b62223c56b81bb1cb6318a0eac02f1b15017e00e8cb0805f001c00e81330f5e1ddc3b9805f005e03bc3ad8cab03aa2a9c1038cf083ab106417581d51a8a30fc55a8d41077206ec31541d587c60ec41b08d850946225c103879d18e24832077c4eb0a4d00be003801d019e04cc3d7802f01de07542b58aa283ab16346868cf90d0e3422077c1d50a6e14e42b580ef157a0bcc73a8a7281df0f8c17583b106c231c4218920d01de29fa0eac58d03aa084c6238c430d0e30da109c245077234e470b8f4d0c8d07562c681d5040e0dfc53f868714f507561d882b508620eca0dfc3b1086100be003801d02661ebc648802f040e29b202fc6f7010a373c20e84cf12d61994276402f8cba081c545401d834a0a64380854f02e605b44164007837e084c003805f22f200740178e65287a1db43b481d5045e341469783bd07b60d8411e820f122508f63279429041e188a117c967041e34920eac97d041e34f20dfc02f009e336a02fc213000e4acc0b6935d10ca04e4a90807f005e45e402f8d7b037e06e41af8d2f087631720dfc213000e00740178d5a80bf084c32a8ca9005f00bc1098007003a127c8bc876d00be2ff40df81d5041e16220eac58d193e305c4e28cb0837f084c003805f0eda399401791790266254c492897712220dd44a2405f800e084c3b6802f0266399424f917900be32ac6988d8318be0dd4683405f8426001c959816d26ba219403f849f06821db40178133003a056473291790b1a017c0df84af021607543d8887d106623fc38386bf05bd07562578d611ab212dc7658d86837f15942d4878b1092318c6858d3702d31e7419f405f8b1a084c00392b302da4d74432807f093e0d043b6802f02660074732917900be305c65881e70f1632bc25784b11d96327202fc58d1902323c71e8ca706c21e2c22e84af1a5100be1098007093e131c5fe858d0aca0074959815926ba45e43b6876918ae16a441f883311fe1c1c6ee829f005e017c3c5822e80bf001c3b6804f041e331a017cc570b4e138c338858d047a254c190878b2166245c1618980803b1ebc095828a800f017c109802f000e00745c4820f1a5d017e003801d12dd00be003821302560a045fe804f22f250f46be816919b60ef402f802f041e06fc697877d1a0a16c4447887f0e924d3ca8741bf82562fca0b4c007042645e46bd402f803a001c109812b22f20a045fe891312ce25f4a28887d2262017c75b4007803a084c01781bf060a05a40038bfd042652341c781d50a8e061c3588c550266163c94387070eae223c43f87b112ee08be1078d36800f001c1178cd1041e31f2117c1330b1e15942d4878b107e44c42d88d0b228a05d41fb837b0a8a07548c38391045e10541ab4305837e00bc00e816904260a045fe858f0aca001c182805f041e0dc43be8c570b521e2c41f91310b62342a1b8c58f1292267a02fd14500be15149e64305809e2eda003c4e9047a25dc3d8800710fa047489885b1128a0dec9cc41bf8426161c0df821581ce52320dfc169042600745fe812b037e2e240958133042a1312117c58f1b79085608e9346837f083c274812b02664d1c08e84fe82d345e4109412ba79e04ac0b689cb1d4d04ae1fd886103c604b4117854f1d5900be00e8213025600bc0b486b1050234b44ae8c47193645e44278d4a82d304ac00e821317fa1634612917906e21e2c6c5402f803a00ba095c01d042600bc0954165823a001a095d1891a71017e8a28175173900be1078978803b084c286801d18ba35dc1098305003a00bc02f865502661ebc1dc812b1afa0594342887c82cb0fa40b2831928a2363c3be8d3c82cb50f46928d690efa021c437412b860a00743bb8d2e805f1954654401d860a084c32a850d08321ebc00e813318761df43bb8c4f18c62934630401d860a084c32a81330a1a10643d7801d0d1a00bc6c280a30f6221f489889211a621df46c040a39a861b0c6b7402f8a1a1ddc698401d860a084c02f86cd179213a42b286550266143420c87af01a607240eb81950df21bfc2d88711111e224c0b48165105e21fc72d82110f6206fc3e28d610f12085409584130146007401746ff9a72358c6c5877d03ce362237cc5650a1a10643d787771a7216c444a88290b521dcc71846cd8426017c32a8c83060a084c32a8c9107920fc41178cb30e2205643d6935302722192182c213060a317402f865502661ebc28686cd1a1e32d46b2836122f210ec6c646cd80be195409987af175245e468282b507620d842188d91087635aa182cb910426017c32a81330a1a0c1434691791a0e0ad49e28d828d1b19542868caa860b017c32a81330f5e13a434682b5048a45e43668cfb1a160c1421d46cd856a0ec421893c51b151a3602f865502661ebc34687731966327c6418dd31961) (ReplayFast.packedGroup 6 0x2c72123c04f010e1d1c25f86eb166508f61f583e7193508be5998b370ca21b7a111c007161d087e0278c2084270dec1a683f50fbe005a0ead4b103f6081c520417583f61fa20b4c1ef0fd1052e75c919e826f0bac1b08802826308141038932822730e43248c44803b0ce44b64007800e51f400e40a5a262037c56c40a3a656044c8cf401d94c6007410288fa805f05042138512803b0074959935d01723a9c03f84c7000e51f402792b302da0ff42d18f611cca4d7439e81c30eda509c3b4876307ae0a847ef401d82620294051802f003a001c077947d00be33f46898c2f154e163c0a581368263029400380ef28fa081c56840a582d200bc0988133077a1634051801d00be02940ba8cfb026e30ac608877d283e30c209bc133077a04dc3be8c83283e342209bc1bb18aa04dc63f4175840e05a2052cc351a0632340528847040e345c3be8cf682d300bc051801d000e1d0ca3e805f15561f9c749887c826304c40a5c6bd014613dc1038cec8263028c0b480068147001c077801d005e028c098813328fa2b440a5858f077a05d46298c19283e31ac3be8207187d05d61f2858f037604cc1de82eb040e05d4a28830110fa09148988c950eb21df43ad41759a4e328c3be862b1ad9052e0dd8c6f1ae21b2c65e41318146001ca3e8223040e08f2051c02f026204cc1de8569029616c4447887f0e920f9417580a30e8605d4a2881d50efa2faa0eac131026600bc0a585b1111e028c17583e502ea1d0c1bc4175805e1cdc09983bd000e51f400e887f02ea06ec1c6874303aa1df43398245189d075661c87e1191d05d63a18175174651449a7877d14f505d653b8aaf010e1df4564414b826204cc051802f003a001ca3e8ad902961df46b18c65014a36244238cb2829706ec6238d2d0d96326a09bc245060104c609880a309ee34e2051c32d005e1d0c00e800728fa10041db80a3026604dc2d88431111e225c103887f0f3a05d40a58a8c82eb087c53b413786c2081c53f8acd08762a3a051c007005e15a400e947d009e03044b08131079e081c1ed83b70e862a7453f8acd15d639a41b082c3285100be00e80070146017c017817503aa04dc1178213060a0fa418c828b0efa1dcc67a4137840e04da0eac05f01de30ba09bc02f000e028c0ea805f28fa2aa414f8773026d05d602f8d0c805f017c0518c2d003a028c01781750376145c02f8207042604cc117824707d20c64145877d055d0a2e68a877719e5091e645877718fd08be67587771a01084e02f84f719d905d6003805f28fa29c40ba821280bf1af402f421395521ddc54f4175800e51f420081690266017c1238a8082d351f435e8aa2805f028c003947d005e0a0c02f8d1915561ddc10940a3800e05a4051817505161ddc0778c3e82eb081c003947d14f1028e00e816902ea163c0ea82eb07ca001c1dc822f0376081c11e83050c56396c44787570e0e4bcc05187770ee63502182c0ef160e325211ec66f09ee34c2117c169000e51f4117823d0eee03bc55a422f82d205d40ea800728fa0d8414f822f050e201c89880df0ee62b5a14fd47d044508bea3e80ef1511088e3378ad083ab04cc33784fc82eb05a4003817501de31ba0bac00702d205d4111802f03aa1df43b98d4a8447001c0b4820702eb51f457380ef89d6204c0774169800e51f40b48283026605d4111822f040e30ec3bb8c62845f29f43bb8a730762052c218422382ea16c44478739000e51f40b4828302660bac1f183b90fc214cc0dd8223045b1df43b98aba8447001ca3e816907c60a0c09982eb02ea16c444787390fc206ec1dc8533003a3a2c234417598ca001ca3e816902ea0a7c0eac28302660ee417583e3003a081c244856b037634b46a480a50c9a12dc7378e5d0fca150424c4175a8fa2b620b4c02f0262295c01782070262392c648413182620bac2d888910fea1c341f28007034a0a6406089610aa205640b9833d06be1f3ca134131809e04cc32a84f7152e081c663405f86f6088a017c007005e33043bb944f1936081c547402f8caa2b6427b81d4803b013c003805f026205d4683822d0f5e013c003801d0266017c09881751b0a00bc3be8c5f02d2081c69841698f1e2ad40b48896805f08b43d7804f000e0074099805f005e04c40ba8d8507d21d6c251888f18be21fc72d808703762b8a116c00702ea04c400e8caa82eb03bc267822e8263013c003805f005e007409987af026205d4182877d045a30b4123caa30376145c10382ae845b1df434a83e9077a15a439b848505d61c342d8888f112221fc3fa87490e8e1ba4373833f14f206ec1c682470ca621743c3822d06760d845c5433f8b62223c72d81bb0a662ac2182c305000e013c02f8bc8860b001c3d7804f003a017c0178133077a04c40ba8305037616342b485b1111e21fc72d91490e921b8c3228dcf18961a1c63043058b1a145c2b4878f111e225443f88290e921d1c32286e31b9e2b54179c4bd0b5105d6003801d0f5e2a140ba877d040e32420bac0070f5e013c00e805f005e04cc1de8131150a3a3c2c68569111e21fc8a487490dc619146e78caf0c961e14609413182ea04c414fc77d03a9084e1038cf683ab081c69c4131809e001c02f8d0d000e013c02f802f02620074099817518ca0f8c17581bb077a1cdc12287fd10fa021c6c441758f5e))) (q (q (ReplayFast.packedGroup 6 0x39cc68440df800e45e4a3286b5234a0f440e7811d10ce07ec05280df03f605140a581751ce62d9a0bac2bd07ba07ec5b58b3d108a2d920a5c1fb0b1a0c945b54145963e2c943d886eb0046220c59087f31ce60c3458c40df96c22c6c5ad8023057a4f145ae8e73167502960fd8b2e81472ac40ba803d800e170c55880070b862b5400385c3007a399449c822901461d8c56b8a85123622243ce82bd060a2a8a051c0070b8600bc530403d800e170c56a80071272170c017803d0146246c052887c8147001c2e18ac2807b001c2e180df005e159c00385c3028a33fc49c822900be0abc2d4402f800e46045588007230205d424280072302037c0e1822903aa0bec9ae92b307fa399405c8ea700fe00bc5588007230208a449c833715a900be0a08427005e00f40a580a3021d0cde54282bd159e4f1455142678e1a099a192c5730b410c662b787cc86170b642ff430587620cfa17ac3c91d7509be021826e847b0f7c11e40738a2e01ca179c3c70f650b5617d82f4851f065414742b9832a0c92150c73b0cb506160c08184848f134c3de41d581be05a63a182d481bf037c1038d23040e34dc10381690ec6001c33483d3194a458c2b5872f060a34d44f3836d192216a441f91310ca234e206fc24715862b5c06f81fb1561037e00381d5148e0ae42b2800707a619a465285810ec61e8c3138ae100be037c89582a08573001c33491630ec61cbc15c830505e62b52182c085084239640db811104c90bce0a282f285432acc1508aa4857320fc89880070cd20f4c652876300be0abc06f8aea855f21243ce883f2262037c1578abc85430ec415042af87622a3c55582a1857a0cfa0eac22903a9091e00382fb0452290c2eb8abb03f60c2a114c9390265088e239835308f5001e15081ef055e001c0e98a62843f163436440a7814e450c00b41e7a9b22f92003c1e7000e31720f3c1e70efa0aba108c87f0609079e108800703ce07e44884211800e318400381e70422088c2c8821f055e0e0c1e49467083e46241148c63077a507c60b422998b22df460a4223800e0abc3b68c648423001c0f381ef14f1079e11180078542001c0fc88fa809b25b44908922805300a4a2f825f2a4900a683982292171001e157876d055e1df401482af083e01348c48431000e013c2ac8211037a164412383b905721cdc0f38bab180e2f3c1f3824522b61ec20f3c08703ce21f45fc8ba52262248215cc3b917a2302c60784431759091e5df8bbd03ce2ed2108c21116022be4a7d81e684232d845c1858f06ed0136003841f0422091c026859103de299c1df8a60809b2c142c7804d15f1091e01482471ce60da496f80852355091e12381bd0422107c15c83eb063207bc5328a690832296a18cc591083e0abc169879103de299c53486c914bd0ae61238211055e107c15c82d303de06f45768a8f15c22aac1f384188573091c20f87910b2207bc5d98be4848f08441dc841f00520abc00382470ab22c143798b0115ea2bc443e82b9066d091e169879117ca2c142c78b030d922c02108c41f000e013c10882470b22104c0f78a9903ce2a52123cb3516662cb459b858f03cd0846157841f296a013c1088413048e1b7c18c853b03de2a6218cc1ef1539091e2c882d30f221052108c41f296a0abc003804f166a2ccc59b8e47048e163c43e86c922622cac11782d30f2101b62c7868717c900a6157877d055e1db4108859100da00a42b38319067a126c60381bd087613a4604433d8632107c60543198422164401484b703ce1934157841f067a10c45d68b57181d0846036833d083e00a415780070eda07242b380d3080206545bd843106ee51440f3887d17022ddc5b88b23226213a410883e90eae128c1ba87c50e121c2c33e8411102d01b6157876d009e001c014841f00da0cf4157843106321b7a218c3c906fb0e0ca3343198b22013c1f38bbd03ce0c64673433d809e00a420f8007067a0df42c881ef08622b740f38ade886307bc2c881bd0862159c574849b087613a4571443ba8a221f439b905b06e910c60f78591077f079c56b437d809a16345258b6f0f7e2de2026c04d149e079c528404d8ace12141df837d009a2dca1dfc7bf03ce2dc21bbc48517060df45bf85eb16490cf6036859103de2a6c0f38a9880db2cc42c68b3503ce2cca026c04d0ad900a6157877d055e0efc8c4841f287a00a40368d6d1ade0f248c4876d070635c4a33853b194501b602782af067a4624a1e83c900da359c6b4876d070635aca33853b194101b6157876d0b220abc8c4843106ee3584011878b023a01b2218c2af079246241c19467086234246408d030a763402218c1671ac50cf68c4943d19aa335c1e491890eda0e0c66c94670a761b7a014c41f055e0efc8c4943d000e013c596802916b62d845ae86eb09d2091c011858d110604743c5883109f6103419e441f8eee0aba20cc2eb0e6e0ee43d8887d0ffa091452b441583de2a643648a92882707bc54d43e38252008a1dfc007077e2bea1e7cb4503f225421e2c95503f22d221d9cb5103f2256a1bfc58d0b222d2a157c2af17a90de63278c8886eb2054a28437186c22bd219fc3db2a050cf62578b610ce22d7c5aa864b010a11ec0dc873122390cee3258d74860b30843d88c5c86030db469a42af83f60a860038afa853f2db43ac828b925e) (ReplayFast.packedGroup 6 0x6649ae8275022200e451187150f5220241328eb90c32149212ac03706fa021a0c0c02f067e05d4011821f06ee098c5f24087806e1db40c0917904aa083c1068769116622c42b48301115a37641e88e0f07a6021c444879d060a22941928677062e0f02180c8b30f6222243ce830117fa0c440c383d3060a2292180c58d062e1e2a116c2c1058e2c4a0c0d445006f0bec205802f02ea161c01b859f0e2a0c041169179034a4acc9ae87690f5246049a381811012473413284ab0c324b52180c7150b3e070439e84eb2386149423e847f1b8e1bc48d1860f296612b2116c40b0eda38841df4037881605d42c3802f03820bec3b6822d0b460ff48bc8855034a4acc9ae8f612302198c9a38341022249840c791cd006200dc192871f101213d413284a7293e3a9494a80291e4a536461b422d881605d4017876d06fe10443b1822d07b246041318be5060215a42d4884110fe380c0fa8b4f0d922c2a131c4cf04c508b63b6822d1a6110462058175005e1db48bc9347023a0f6420881f51696008c5a4441186ee008c50343d987b22832205c76d0816167c188800724a60ff48bc935d1ec2061c208841309d621da209c007216a229c4aa84a91281102e3b6840b04aa42d44a9441192b6082c506440b8eda2ff42c69253000e46048d28949078a1e2c3b183b284ab0ff42d182fb0e7a001c5cf825487f336e44a943e587ca25ec1608c6887cb0b1c161891287a71d4445882c113bd0e36684837587da24ea1b6c02f12e90da6003834306d20db44d1889b109e4624483436d800e0d0c1b485690b2207e444f8bc1010e221c41491890cc10da65e589b486a749ac4504343a31205d2186c58d0b1e28c2185d5110dc10bce26184b916bd0b46168917085a74f6c0e842afa9b22f4a121c99b0402083455c412795fe049c1008a9083bf10fc9e8806103bd049e09181271565089e8b4843f0433018408041ef82de4d2a0ccc02f033204cc4f98219009d06660ba802f06a606640f78855268e047418541ef861a06640178e36833305d401781992312280c1a9819902ea4d1c08e8023005e090c510802f0a2e060c0cc817523120d4c9a3811d00460a640ac8227034a15448c087bb0dfa07bc10f89c284870d4c0cc8175268e0474011838b071e46048c481830a2e00bc1ba836d095e133c0ef8159044e090c4ed87bb03dd090e2b4821f058620ec1e0422794561eec1574199861a0d4c1de87430e6e0bec0c1858d02ea00bc1b481bb07c6090c06081a50532153c2a28343077e0b4c1798eb1071a06644ec822713f906662b48175005e28b44f0821f0331089e7a280868333066492686e313ae26a4113438d83060bcc3a18175005e0f4c1fc84cf13b6087c50943438532056406083fb141628dc51582d307f227fc17583e50b621c341a1888f04563a0c1c643f985e60b4c0d285510a8a0a643809403240e0e4c213868b22ee12aa121c353061a0da40dd83bd0ad2060c01783f9140628a44f489a5111e21fc043874913b219141e382d91ca609f44fe824324b10fe60c1802f14490da6017899286a700bc1b48353005e0fae3bb8a2687a703041698106861b00bc43a4183861a08b41f58175005e07d4106820107a615a40c191891c122ca20c1c02f0b4e139c520818305a90f4e1e9918922f20f621e9c5a707a61de427343eb82ea08b41e48132845b08b4186852d02ea145c0fa820d07d646245a38175231213540178d2f051b0e2c1c7828d268d0fae3be830d07cf08041068ab087b307d41068b5087a707d44c3422d861a05d4106822d23121dcc69b422d8402083411643c985ae030445743bf805e280a0c1c93103050ee602789f286fb00bc71a4377935e07ec502437582ea0e2c1c9838f268e047428b802f06d2008c1b68ffd03be040c1518031240d0db641c8a2086d345e45134353805e146a19fca0d03f626d219ec9a303f6275219bc99d040e2832192c5a307f10c3601789c68617008c51042f39ca63a1a157ca2f141628dc09b8d088453281c1038996844f27ec2d88a1483df27844ee89d5026e274a0eac98b040e27920bac02f0572271a052c2d50266269a017c0a3000e0b643b683c7267200bc0f78b6d01461df400382d90eda0f1c99c877706fa0a2ca7d838308160f640178759111e2dac43f80a51b75052e15e8ba481bf037c69741459c2e34e206fc31919d9028e5ea8207005d01ce70b8c9080db1d746da403d820209ec03f8226805f01b42c8803d000e298c8d2802f05b6219c08584af22f251943be8c1a80db00f4017800714c6170c3be8b46807b001c01782db14c6219c08584af03f646948bc94650b861da45978b6b29f61e2c5b2402f800e00bc0368ad5005e001c01e806d85b251941c184cd07360c2a01ec007005e00f403682fb07060f1c16c93390eda01cc0518ad70ad20ef456c867b09ca029632292e481470b64528872714a6391c32892e51d66223a039c0a3150901b654b8007005e028c11482d90eda0e0c039803d05e6033c36f806d010a06dca2d92f11fcd01b636f8a690ad201b456c40a3800e2e34017403d8eee00be01780a3014a00f45ee800722f251948948cc71a4612dc2c885631cc634da01ec03d168e0296051800707a2073c08e91a528ca45e4433803d005e07ec05280df16fe2dc43d886eb0046220c5bb87f3061a)) (q (ReplayFast.packedGroup 6 0xbe021820d196e001e021820f040e059c021820f005e001c0fd8037173e238201bc043041e00bc10388c9000e4694021820f005e25bc027800707a200dc04381330086083c017831112e21ec4011887d023a44c489285b10a8a45144a24037810e013c0998043041e00bc003831112e2081c01b88d3234a46044bf8c2504c5021e0438043041e00bc0ea4087808600bc2008087298a00bc021820f006e38e4003831112e216348d2918129a6315c16283490945021e021820f0261013e021820f005e278a021c04f1d2e010a027c0870efa013a043c0070182010c102802f124a00bc02182051202021c09383f1005e054c715813b000e010c102831112e2028c09983e30b4e1944447887f1b76191437088fc82a7010c102802f124a010c102836d0276001c0218205005e0c444b880a30b1a0f0ca0f88f88277010c1028131806e00bc4bc4127808608140178007062225c4051808702660f8c2c683c30ad6072401b85a7039a247c4ac89550ca2507c093888f12a2231443f841d1b76452432286e30615021e0438042824f163434340a38086028c10083eb008608040518a0281832e3402740a38086013c102802f0669021e01781c92445013e021802f0a7d010e5318043024e028c027877d010e00dc12a4087810e0ee449889f2810f0d0c098831704522ff413195131391013e01b818f051e082c0518087009e0f2447a404f8146021c0fc866f1a6200dc0c7828f2302013c6638127006e063c147918103f2021c051866f034a15449a3811d02d20a6408880c10a5a1a5c0a987bb0dfa04ea0a9c04f0086049c69d8c3d02a6087c1d18d1c82d3013c3a180371a920ae4623821f0dfa3482051c043024e05a43be80a28263271c10581f506862382051c03704aa462405182d5026227a41a1822917fa1634512822f142d028e01b80a304ab462414740a386861e4c16a8743006e0d4c1b4831123020c3448380a3045f0e1ca0f83bd1145028e01b80a3136d05a60218127010e04cc0fc8175031e05a40c184d5048634bc2548d9a82d3049c01b816883f3325c0c7c0431405021e0218e24809b30f469d86291925010e0038043171a010c093804d031e1df452b8a67000e15a4017831117fa235c043418f809a059e01788c8809b010c0178127000e0c445fe91a52302013417081332a420474011896f02ce356c017800706222ff43be818f111e21fc9a78d78831f063c6bc85b1070e32120b3d1450a8a461a026c043051a001c8c08043024e01340fc81670efa0bca0b3c1f9000e4604017831117fa15a401b816716c62c6c46b877d16bd059e0fc8007234a00dc0b38b75163e2e1c3be8b7082cf1df40fc8569005e001c1888bfd0b1a16a441f9131006e098ca32822e809b095402181270efa001c8c091a5005e0c445fe858d006e1d3c164896911be01344b38167111e243c43f83ed0f6224d2164c007230200dc017874f234a0c445fe858d0ad212dc4bd88e709d206f40b3830107190956021877d000e4604017812706222ff42c68569006e09544b48349009909560938007234a095436f8043005e0c445fe858d0ad216a441f9131059a24841ba82c8859b00bc01b9465127d0956017800706222ff42c68037077a098c4bd897f283e249a021c127156200bc003831117fa16342b48037234a460412a8b9f078a0f3c16681f90972010a166c007005e46044a482f484ab001c8c091a5005e0c445fe8255026625241664255a8ba0952180c7370f621bac3db42f5805e001c1888bfd234a255413194651265010e13185a9008620fc8988b38859b098c6974127824e1dcc3be8d36824f0b3409382f515ae0c041058a268603034c2c78007234a4604188943d17fa0c041468cd10b5220fc18a91310a6232fa18ac8d719610c06069800706222ff48c091a5287a351c1d982e111ae326217ac777090d0b865cf8006859b0b3456b8777059a230c0178e1a859b45e4166834312ed0b368bc8d36859316c47284127806e362c3bb812684eb19bc4fa413b99d233cc10f8c2a80872e7c12483d1038209d4594813b06e619fc0218b26857300dc69f83f3199d0a365c6800684eb0b3430e4265935a19bc5114255805e254a121c2ff051908a635882f483ab1dcc4bb418f806e35f2098c0371451049e01b8d3881470ae401b81f91169021e56c8037806e1cf4043804f0146070c2d183fd02664acc9ae8315098e3a144008e1f0622063c1c082c91ced028e043876d0b4e028c01782e102e9028e043876d0b4e2664a329252810f00dc04380a3098e04ca051c087005e00dc05181fb041a269a051c087005e00dc3b68b2903ea27ba043c0370eda028c0438127000e3ad401b876d0146021c09380071266082c4f74127806e04cc8c08b9f0b05021e01b876d010d028e09885bc810f021c49981f91651021e0fd820f11b500de04380370eda0f9a043c0370eda1cf404381c30b464d74051883d02ea06940cc81d504521c543b487a90ec6061c1218fe5066e09540938207057a26349e28994824f049c4fc4255a38611f496a860f2529049e175898f066e0bec0938a0502a23a7437592f520460cc480140a38eda028c01b93490eda028c29f825484c716343c542558eda00dc5584087806e1db4a5e4037806e021c0178175041a4d1c8bc918104aa168c0d292b30cc6) (q (ReplayFast.packedGroup 6 0x296017812b128a0bac1b0939d11c1028e021876b014e1dd401780a1025646040268d3719da16c4199888e814351f402180a1024e03241af8775014e1dac02680e70276028c0b380a481cf010c3b580a70eea0662026c04d17c10326017859d07f6078c0d59238809b05cc02640a59b8a3424163845d03ee2cfa051c0c905e102860218775014e1dac09380a50e3251f44e680e701e60ec40b69239023a06040b38d0917ca07dc2608b090146028459f4181864206041b081bf06320f920c0c2fd128d05b60b6818f02cf07dc11681be81e719c4079816710fa44c42d8885f1a1233bc61990ea81e719c468f81831a5631dc69e40e78086029438c81270eea029c3b580e702e603ca073cd211a9634fc4ae8d49188e34b426083bd0143103c0508496814b010c2be802f024e4d943ba80a70ed651f40cc82e7014a0f840d2808300fa05d40c08677037a039c15441bd847e006c2e085b90c2a36820d2c02f037206dc09c812d037a0f8428b8181032619dc4c440a580861dac0538775024e00bca3e81991b160294041817302eb16744af417382ea0692052c517005e010c053876b037206dc09c812d039205cc05241c9832606f670f8308834b25344c1897f12320d841ed86eb0ea9066669c8d371caa45bc0b3418f83ee2d020c0c5930eb2223c43f813b0f6203240c081f716e106061d882c7281606fc5e3413b827605b20b3c16717e905b64a58e3311d1059e3d8934f1a7505960fb8b3c81e726140fb8b82814f51f405340af83ee2bea053c0430eea0deca00857d005e145c0e080a723024f3c05782e701e6488475181b702f220dca178001030103ce3b5816707264f4a057c043014e460405785930eea0dec01783f52802132c0b2824f1ffa48e49e980ad07220b9c5ea816d01e606a41ab87072886223c43f813b0f6207dc57e416d92062354064896f0f824f62064c88f10fe1ec447e40a780861dd4a00876b0afa00bc05384e1024e4d94173816701923a8c07988fa82cf0dec1fa816d054e0ab4445886d275e1c1439a8351036a06dc09c8088814f02bc2c980430eea0dec01783f528021dac2be85170382449c338936524724f4c09c812d07220ebc1cb80a720d20b4c173818f015a20dc47d81a501e606a41ab87070332510c447887f02761ec40b383e5060e480a0cccbdf168e17f40cc888e834b1dd41fa85ab0ac21b7427a83570db2056439a861b034a04ec0de81f716d106f616381f71ba22d620d2cd37168e165c3e1819990fe2fd43d894511879063e1fa8097054e0ab431f82370d11060e6a38c450c9a34aa0c0c5ab12ae47f436e8de709e905d60fb8b0482db0fd411a92d320d105969e787f7014e153c09681ee815f010ca00876b014b2db448281f71a7101365c18d4b03ee2612017c02f008651dc63c80430efe02940219477005e02bc2c9804d0ef6449c99e82b7095e0594a3e8cdf0b262484285888f0c9608420b2c3e9183a332c325940c809b01340219477005e05940b4c1f7165d0596a3b8cc6815f010c3b59477005e338a052c04328ee00bc3ba8ce0809b010ca3b8937005f00bc0219401046601340b2876b0ef6449c15b9239027a324c65c81bf19090136021802f0466500428b80af024e0134052877b056e48e409e8d7d037e34120b3d50f0c96192462840a5809a049c28b802f014a010c057823328021dec15b87b1278a21f468491311dd63432026c1270a2e00bc0528043015e08cc3bd933d095e059491c813d1a7e164c02641658086029427481652471054e07381e2824f449c02140af8ede02ba052c02f014a049ca0082330eea1dac3bd91271916326466082b7037d049e0038cad014b02940178043280208cc3ba876b1a6e0aec6c581bf1a1502be959816d07fa4d7439e857d0b3a07046fa947d012a158436e8abf09e9029600380a5125a1dd449440a581821dec05280c1005e50043ba876b129639240df8984814b0304119877512b500be0178afa8147008c5ad402f814600bc093813d2471028e01781f7124a0304052896f0ef6028c3d8887d226200bc1ef8595080202bc15b845d12ea06f44908259123102be274857d07a2059489240a5800e1dac4b9402f814a1dec01740a5805e1df401b40878ade1bac245848d0a020e22017cba700861dfc017804301460ef45a7876b16a6164c052941f168900be021877f005e010c051876b02a60b8c15b80af010d054e69a9181234a165417d8d390e860e1c490916f17e904ce3258649187100be02180a3005e237446c88e703a61dc447188eb0b262d34490402f808600bc3bf891e805f1654021877f0086028c1de802f12b2507c05289508147028c0988133027707dc5814133920604c63ba8042824f001c0fb89728147028c066c77f008503060038972814b460415b82e30ea60334067807307f23fb2051c0430eea34da043c0cd019e05147f6404f8ece010e0038bfe806f001c699402f8ed62572003c043040e08340038993006e00bc0ba8007008608340fd8e09009e029413a89a6809f00bc01b8007008608340fd8265005e05d4043804f230200dc0038043041a27a451189d9056a0bfc0c38a21278a27f2043c0071c6a010a027d179000e010c1068a26806f00bc0ba8007008608340fd84010b4e060c0cc89b309ce38248bc93472302269c08e81810679) (ReplayFast.packedGroup 6 0x5bc0c0877504b307b456b4181876e06020b7c171224e05bc3b5867b047b07b456c416f82e20b3c893841682cb358c33d8c9e828b05c416780230156075c0a1912703ae372a0a1c4d3073a0a640818e05285503be0398145193502ae02182d9028612bc26984d917aa0b6416782db015604f402180ef02de1dac159877502ca0a2c11e8b250e362c6a11ecb6b121a2d620b7c1691a69050e0558143008604f4945816e83b708f40ed417185b22f52055c19902e2008c0dc804301561022111c223020505c60cc817100860964269861284b30b6c16c819902e2003c0058043004606e40d980ef04b109ae1398c8684b30dec0c9872f294103be0eb80ef1a6909361d3824c833315dc02141718086008c0dc81710157153c0554171a8764df401194c909d623340b7c2d9025f05cc5ea406997c21c345e1402380861dd414b804301f203fc042807f00f20b246ff89ab004646842bb84ef0a22143c39786fb036a10bc153853c804703e407f8043059237fc4d58297010a0004433807f05b60b3c16c82b302de047409781af02224d040b8942b04d609cc14c87d10bc60ffc2ac8df702e634dc5f2802300d22d3c1458e470301008e6928d27004633120b8c085008603e407f82c91bfe26ac0b78111022a04bc14b886702e2066402f40f3911e225c43f879d080a03cc48d8259165a07b454a4259860a0dc40f68a5a81e7337c3d880f282e303fc02182d900fe021429e842d02e106662cc80510a5105c629e86c51a4505be07c80ff00860b246ff89ab038a0a5c433807f059e0b6415a82ad036a06640b7811707fe09bc6d780f9008603fc04282d9059e0b6c4338297056a14f415681b500fe0b246ff817102e6096469b42c98a924d0a0ccc199249e312475342599a462f940678d350c9209648898be10cf62e82156c08500fe01e41c0872b0e6606b483082b902e645a415642b99a9e4a2215ac04301fe0a5c07c808510ce01fc03c82db05b250ac14c80b70bc611041539061036a5134156838102e50ab668d8069168d0a9e139826b010a000407c807f059e0b6415685490a9a37fc4d58ea7054d0ab6139826b010a000402180f901fe0b3c16c924f0b5e15442aa8dff13560a9e0b7811729e50a662bc92c128750a5e3b58042852b01e403f80fb0c5a26aa147d477138d0a3607d935c83af075c0214265812e26aa110c2211f1d03bea3e80ef05f205b2131cf8f214e114c85b41d78ed6075a12cc4b31a4509562ce857d0272219407441d797ca075c04d87750a4230146018bf10cf612cc48641d78efe2f5206dd4ad1b65026e3bf93ed01b632a42ce809b09a64a0204dc255138e09643b5826527da075c1468cab01361dd4658891b10fa44c40b387bb04c50a369f68cb284eb16742044265a7da324412a80db138e4fb40ff8ca927da1d0454240db84aa271c06d825927da098a06dc0db04ca061c9f688730eea320c65884a918f109969f68caa81b7096406d825527da27a42968c79252e098e0ff8a8481b7096412a89c727da32c40ff80db150909669f68c9084ab1dac9f68cb30a420954a0093ed19064fb412c877f19220994655850d155a2a1463c836105d64bd41314265a7da1dfc648940102ce223c43f891b04c71dd46584259a7da148412c857701de51f43bf85ef05f205b46484259a7da32a212ac1d70135093e48584dd188508fe3248c4e846b1ca42334233852e0ac2117c1c50c1a0a543ef422d8b72489204ec339013a2b32114c9f70452193419d42299b2e35ca10fca770c962b2a10ace45161a192c5b0421197de2d7a107ca7b1cd22b22106cfed03b240c2105c2330085081e0b98384840b080c0ba42019b4e378c35086a9224107ee1db942883f311b490b41f58b3649542d74007800e13220eac0071881074e55c81f3149d073669b81f303fe29420e4c5990fed06fe2ce92c70a6a05aa0decaa303d62cf20ddc1f3160106961c792dc83330e6c1258870831f0acc1d5825d04be3ec20c1c0070d8e19c43ba8bfe830312cc43d40878aea1cdc0dd808682eb001c5694173808605b63b5805e82d32da40b2c1ed14c5026e64f93ed16b1017e531809b0eea36140a5816503da05b466e8d8316ce32ac6bb805f057a2e6a0b2c3b50aee07b40b4816502db4fb45b341658ef61d6c0b241698a422d9a0b2c165095e360c655890d1ab9059692785af16f22d74590858b283d052e3bd8d8081371dd404d413ba7a210fc8b492c50365026e602813b14c6026c0b2805f27da059c0a58d0b037e0af45d641679dd63a3a0a5c52127da223c43f891b02ce052c0df41678a42017c5e3416581360ed4670852127da164c63c941f19a501362ba812909d2013209dc77b180101860309312825715e42524087825213a43d8887d110e150c3cd808727dd03ce5b881ed15b90326739846525bd00be01780c917f902be0578bd481cf00bc10a8bfc815f00bc5fe8043015e0326a46838f27a5029e75080a7220a115c87440a788b6537a052c0071aa9028e5a685fc809b1bac280402fa8ca010c3bf804d014600bc09580a5198d028e021877b009a028c021802f014e07dc59781750e3204e404180c90371029e0268936814b05a449b40a3998e0136021877f009902863bd8042809b010c3bd947d008602848c0802f02561dd4053876b009a028c052816702c9))))) (q (q (q (ReplayFast.packedGroup 6 0x1664022834e811b023c1a3808d069e055e2cc8042811b0d1c031808f02ae06b408c8189011a06b41a380630232062404784eb23b616e40ab9311257237340ad947523361c04219408d8cde0232047d2732572023c23c81db17c9023e1a381ad011e055c0c692c903eb4fb402141dba5720d1c22387d30045074ea0e81a48257021497d8620804752bc011812b1f31070e8d8844081472c046068c070146302a0c7d0c10d32430a0c2c57b008506060c78fb682df02bc0b4c16917322fda0b4c64b047d02be6af8b970c9e302a04ec0d3015d007612b809d003905961ee824506060a1a0b0c3cb0032379410e83a104ed053e8d489b10ec1051604284d9021504ae2278f9e8047116c36040198086008c16d82cf05b2449c0a280190da21dac07781ff15aa026c33d8ad8810f19ec602404d82ca357a00cc76b0031007e269812a803300642ce801e80432b0c0f481ff1689006601082cf05b6033c00c90ec80430b3c16d80cf028a449c011802101fe0134043814f17ca1154224816121b6465c8654161834606740b085152042465c8084161a09a465c81d414f8046449c0a282cf05b6033c010804d081202040a7901d23f203820a7c1a321ad021e86881a3033a405c820811100621454204814e809b008407f82cf05b6033c8848021059e0b6c067804d17ca115422490f9232e445a026c02101f203fc16782db019e00640a2912700460b642048081059250ec3ba87331bfe3984721934102fe06146f680b702c2021c0ff804c82c3123c2488fdc80430b3c16d80cf003205a4257802102c22f94399847a804300840b0c4571f4500860a28e7b095e00648938023059e2f9420480211b56018c8eb8474804339ec06981610342069c80590810222053c0a8821d1f92417c248802082c339ec12b8f9503463df4088814f02a208747b88f87092205820b4c2cf05b6033c0a281c302de05a473d844703024e447d181a7089a432a0e1c2cf05b6033c88482cf05b6033c26c8be50e6606067d18459222d05c60f08e4282df3e740d390d082d313645f2416781c203ce14581f301dd038686b819d208d01162a39368807750ac29e40198032007e893802305b2390a00cc02305b6070c2ce801901fa134c26c92c703c207948de839b01e60fdc13f906d0aee003437284eb05424c1a00cc59d224e008c01d92810b5e006401c884d238203cc0f1401982ce1cbc39587330eea0b3c16d876b019e167494085210076051412b801f0796207c3208329088e0e6417781e3258e2194a2d80f900322264211866b0c6a01140d08f9f1d323e147d28fa70b9e477c2fc86d70b6d01160708fff1d323eb48099019203a01146d240e19ef23dfc7b985cf1d22477a00fc59d02ce1ccc3ba82cf05b61dac06792810a4200ec0e18145224e008c16c825701a60e1419683f7030e078c9638347068a05fc07c886502d210ac1358e010be2038400f8f7b1ed63dd47b984931ef9007e7ff8e992036174c00f41698b8e16e4211832b01c23ddc7ff8e99201e48cc80941678a4200ec2ce8145250205a42f28167017203cc963416997ce10cc01c83a482cf05140b381690fad059e0a2816702d300e401a83a482cf17a42ef85e500761dac39a855d01e638ba01dc5ed0076495492741458046271a0a1d0852122146481340f3871e3b0a055c1d303fe07a45a740879a4a33ac69687451a4d01365668ac7158a1d145504023859e050c0218167010e008c0268381036e05a40b785630a9a152c0ac82bf03720b6426c876b07fe05c407983b70796051489380ab05b60acc08180ad227a092c1d68d4d0c8a47043a4847b10fa221430d91330f321aac1458597047905a626c85791cb24a24978408781e605c402683cb02ce010c0a184d900460b6c16782d906e60bb40db815902fa040c04380ad1c760604a1d839d0b16191413883230dc6482c43e91332262076c14f40f382ce010c0b48171224e03ca0c0c04d07020b3c0b380430286136401181031c0a02ac2ac82ed04463aac219416f809a059c0a1804309b202ac01182cf25120e0415f81b70206088c9789517086505a602683cb02ce010c0a184d90156008c167857b251229bc26c81030446381421994f70ccd021e26c8103044638140fa85b90bbe3a6a026c167028a010c89380ab05b60b3c16c82b30ed61dd402685990ab250ec5ea949b0d6e021c079c25916d5021e1db80f315f651ac602404d80861dac89382db059e0b640b980ef02d20b640218775224e05cc69b8167015601345a38cc71a5e2ac40438d22809b05a40a182d9008613643ba912702e634dc3b58167059202ac1ce91990c8a10340268b47198e34bc55883bb0ae21392026cccf1a7e2af402687b082d30b64021912702e634c20b3c1450086050c26c82c9224e02ac01182cf05b2500413c85210bde151c2bd876b02d2204c0b98d371a62059c5fa916f10bd059e558865910fa44c40b38d38828b010c0a184d90592449c01182db05b2051413c85ef0a8e204c0b481731a6905a61c08421057e06dc0888dd510ca37fa043c595010d051616d82d91a6a010c89382db02d1050e0a182db1801050e02181d705b205145a3814503ae449c523877503ae2f9416780230156050c0a2816f05660ed4578876b16062c14a1f8af882df12cc5ac414597ca449c1598171028a) (ReplayFast.packedGroup 6 0x68c86a42bb82fa1c746a742b78afa010a102cf8f0532428a060d0b7214609c485340378efa136c26b80c1040a00dc104809d138d081626b803709ae136c10240078bf61a8400340dd8b320372156c68122190a9609b89c704122f52145c40317a90a061568bc306c62ec2051c0a319bd09a64f58bd484cf3fc47f982711fed074e15b81d282eb09a4697413780861dfc5ea828b01a60b0415d8203080602740ba81d914f2295c2ce940107f60a043b78a5b03c62ff4535815904ce200c09b822b05d2296416886b30cbe1a0c35d428b97aa0274163826d8406299a134c2231a45001e00382d88393072402140079056001a100c145040109262f781d683e340cc864851921b107ae2cc857709d6528428785e90e5e1c8c12e8355085e4c746fe825c83bb1e04021410f938e07c457d40d98c5e524a063c47121e644142fb8f310046031c84486112666016485780d90c3e41ba06cc5cf1df6214c8dd937f1fa1031e23890f30046031c02991050bee0a0c11887db10420b6c28b868f10a21f643ff8f311e661a5413490af0d4a441c2f2863925de443428c903d1df616d42e785cb20de442c8f6874d248a43348a98331083a1274250870f062647f43a9810f0492077415283f50f0603640c6814511e5031e8798053220a17dc06381eb20dd031e23890f3220a008c34a8269215e1a9488384710bca373479892d70dde04c41369153083a031c3af830e818f031c798873506261d7c3e342699e621a54171828b20de4b5c377827f079609a47e88407063a073c80981cb0efe05d2145c053220a17dc0f5c5cf03d60a2a172d2ad05b10b8e02991050bee0a0c118868f10a20b8c83785cf1df50b8e02991050bee0a0c118868f10a23cec88385c91df50a56347828b90a23bea0f5d2090c060b620d6c4cb23e9011e1fa804682370e6c98281a480a30e0c00ec11b003a07ac02881ad148d0146028811b03d623220ecc1d9147507ae00e811b051607ac0e9428b803a014447080511aad09de1018b46844b1ed41018276841b09dc0fb8a4483d340347e541d9917206b60fb8a5c825707ac6ab4129806a037c21640f1a1f6442c5d790ee81bf15dc9be40518086046c1c0805102da2f52062c12901be2ec2028c297010a010c0d6805101e2021402181af0b3201e400e81ad01fe137407d93e7139e52246a788c7052a031414540f1835a5132062c1ad0086021402880fb09ba03fc4d581e900fe01e408d94890a5604ac14a82e1239616e4078822503b22f540f680c483b3415c7de820d01de07b453c8fe104c2076481740518b32011402882b885170a2c13f80cf286a42ea170c9ed0f9d07a60f480432876153c03f80850af206bc3978511007700ec12741e9823607a46cf82b783ee07ac52e41e983d2007408d81d283d3007447041d3968e080c523411b808601ce0d79238803b010c0d6859d03c60e3c9e98073003a046c1018381152d046e02181ad035e046c1c088f080e706b4021859d03c60fec039809f8ef609fa039c1ad008616740f18073013e0e040e9409f835a010c0d7811b0b3a078c1fd94390ef6078c1fd92b323ee03bc80393671f8501ce0d781ad0086046c2ce81e307f646dc9a0401d835e06b4021811b0b3a078c1fd93410ef609fc03991b7008606b49a0859d03c60fec0d7811b0ef61dd417d92b31d461fdc8fb81d311de00740f48671056e43146bf809f00990ade1908203013e1d2a0f4c67102de3f0200ec671045200747e04073835a010c0d78073023716740f18399268201fc07d8865008a046a039c1ad25662f8402182fb035a16740f183fb268207a402181ad0b3a078c1fd81af01061dec13f81d3056e01cc52e41d387360e3c0e9407383c60fec03991f7200e072c7e14205840a0302003c447000d0b7e223841a85b7111c21c4075888e01d216cc447086d0b5625a8be4859f13045f242cd88ae2f92165c45317c90b162288be4853311345f2427188962f92122c27121e9007619c801c814f0914053424d87520932127c4d30531075612781d4837f051c0df4255825a0952121d47d04850afe0c28f6e83f3177c0fc409b8136010a15ac00b11ed0ab671689c0854f15f491c803110f10a868b492ed00dd098e2ef8e9e84432f9411091e504c50a7e0f989c6850f4a742758dea84ff0b7c00c82e484f30b0c15e8b8484ef2d140f58aae84e717847084271a086146488c424984920f1c1f783ac84d703bc10482c4831304440c4871d24dd0856535867b14ad084610a8210840346f4a688ed30a061c0c2178dfd228d063e1008de304d6063a137d255251109ae6f1869d0d464312033c61700ce1664222401d803a316a094cbd714ba04a45d8418b80ae3c5c970818a84bb06e41d289c6822b045408c8258814b4abc05242598366029212bc55b0aae147428f835c834306847d1419b890602540804013a08e066c7d1400f801e004c04540a7a1b6433c350909880df029c037424b89662f92122c24b048a4252125c6a90d3e4342122c69d213904962ab84f11bbd048e0918125184508fe165823f1f6609747e7423f84b6097c835423d8aba3a02011c47900462f92111c40f17c905963258164843b13ac98341e9a36e3a8a0edd12705cd056e1a3894e814b065c4e3408f969607a455a408d811e023495c834700c64c444d08023014a)) (q (ReplayFast.packedGroup 6 0x46021877b002e065417480cd008600442be86d08023005c00881f3008d004602185990b5e064c9e983af03a24a5c0e084d9000203fc2578019026250ec3388067019a0acc01f8d3700ea186c16582ef139a3a7c28485b905c6004422040758d5e4454435872910fe0a1c6e48bf480cf033469a8131052e010c2cc801705d20064159806728764a5c6c38075170208a41ef809e80eb0f84057809e80cf005c17493f880c706ec5ee401d80861dec00b801d03e604f201fc0430c8a14f416d401d803a0ba40988b6a803b00741748a470e86018c00b82e900320acc01f8067042201d41f08bf10ae607ec1b38af2813f337c38b8d5e80eb0ba414b8b6c80cf010c2be82e909a6508c58282e9160200641748b0f0566005c02180190e8600fc0c8836500ea019c29e4075802e0ba45b2852d165d019e00c8743045a010c1c58393071e15f42699423268e005c17482b3028e04d48d68b2f167a0d9c0b28b1d146608ca031c01d00be0ba4523405fa52e010a00ec01705d203340ff8b46802f271c00b801d0142018c03380cd00bd019e02184d3059215e4042807f094a50ac1ce40638032395a02fc27f0086134c0818701017e1892023c2e915f500fe17480cd168d0076021877b0086005c2bc84d32512033400e8085056a09fc01f9347025a27b472c403f80860074a1d85530aaa02142bc84d325120ad4066827f00321dd41eb8e5905260a6c4f683ad0fa2045c0d9401d808615e42699289048e05cc09e4017819a010c4e3801d008e005c01f805f09b203fc26e80fd04fe39cc0b9806300ea025c8d58066812f079c836830080eb010c3ba82da80cf4ff499f93d11421018e005843f03ce00e41bd825c80bf010c164803f002e033400c877b06f61dd413f83d700be03e405d80bf284e0baa02fc3f502061f3c04289ab000208ba01fc0cd00be1b3c13f801707ea010c164837b0e520d3414887df00c6040c739825d007e27b401c949280c703e4132403f8032010c36787750ce20dec1fa87290fbe040c739825d0fda27b40b98141007d017e00b8043019a006426c80ff09ba03f4394827f07ea1dac739837b00be4ebc0db829105623d5c3ba83d705b600047a4834a802f010c066801928fa005c031917927a648e411e839102721dec1bd827f0ce241a44f68e73020613648e9807480c7005c021947d00c6136403780230f3e040c91c930d02723672031c0430afa070406689cd00de079c26e80fd23564f4c13f8391071e0e4c1cb82b123964cfc008859904ae47a200bc04301f203fc03f807927a608f416480170726025a023c01d138e011c03c80ff01f2010c00c80450592018c4d58dd503dd018e1b982ed012e1f3c1cd839324f206a42d94047938e00741b98043051e06dc12e914702fa05e4023806324e645546ea813f0032008c0c186cf0c16094c15f829d01b20b82031c25d0032010c26c84dd29a24f440f3818302620a74170404786e6010c0db817d228e033403184d909ba53449e881e70e52011c13f406386e6033403180230d9e09fc1fa8729239d018e1b981b702f2097409f817d228e0bf4a4982f1086500fe16d82e0803b018c02189c7003a00fc26c84dd01fa019a039c64d141d019e021923927a60e4c1d7838f22f251f48f5807306be033413f876b0e66019a03ac16f05c1019e00c867105d20acc17781e7055e0b6c108822923560f6c1588677080a44aca34403f938e010c031801d00e60a3c2be82e9019a00640699289008a16bc16982f50ef61dd4399872f0e5609fc338806f00464a14141842d0866019c2e385b9088a00fc032816f223e027c2fa8efb10a2216434787a7046201d47c5409f9f52424c83d8601209500760318043138e081c00e876b00861364944857b0ac61664204835f05d20334159809f05ae0a741c080b31b8a07ec05840b3818a34da04fc043019a027a00ec0430eea081c03189c70e66010c059877b003902ce2cc81eb09d606ac059401d819a007400c867106060a741774303819a007400c8671085a10ac00585b908820a74180d115059743dc1658fa085ff16648c9834f06350bf604c8102840f018c4e380cd0702081c5ea42f59d5236b4179c73300dd0bc62dc930d020503de157836101ed0bbe7d090eb1dc24452170d1eb00d90a76174801905390abe6848c3319f501b67d090eb053243da031c9c700c601b40c940b1816234da131d1b902f71ca4292406d80861664066877b04fe1e7c5f184d901fe03f40db825d27a605ec09c838f0726005c170855709020d3c03682b080c7271c021877b019a09fc03180f901fe0b243e789ab032608f6096923883270ba4058813d819a2f52034d201279608f49e44063938e04c406680430ef609fc1748019036e09747548111032627b40328063020613643b5813d05de0abc131904f26de01a40b694e91c450abe39a855d085e0aba177c25d0e5a0e54157c0b1055d04f63bd828f027a4f4c1c7839305624ebc436888b1d9e3682034c0190ce2033415782db0e52447c0348bd8825300148d08128853b0b6c107c20f042101b614e806d1b6a19b4344420f83da083a175c1b704ba01bc0888da885d3010c3bd81f5019a09fa171c5bb084a120a10fc24b1a45083e1078a790c9a087a16dc0cd00320b4669b81331886192c1bc8d5e858f001408542c1a036) (q (ReplayFast.packedGroup 6 0x9e04281bb000a084c03f804900ba0044069803d018a04b43968729043205d485d90b91fd23ef485e90bf0c6e17440488027092a1b5c6af8d612a36192c3d54219a14643b487584030d3634d20bac40302e9084e0dd8051010a00440a782c7041a033409a420da19243345d790c6826b0044163820b0806081c06280a1026a04b487291071a5e01d41118d5e8417429c8578baf2145081e10390e521ba39f48744207840e43cc1389104840f2ebc2af90f4840b41bc5d790668403021417c41ef83de13ac0d480de80870924021403f807e010a0fdc2ff008504a60948042802f005c02141ef92c6010a0f6c31b0085037e06f804281bb037402141eb8402010a0f3c2a70085062e0c5804283cb4d64021403b8076010a0f1c79f0085077e15c804283b7204402141d1849e010a0e1c26f00850116022804283830b2402141bf84ea010a0a2c145008506eea1d8042835b1484021401f803e010a0d5c9cd00850696123804283370e7402141938a7a010a0c8c4df008503d607a8042830f54a40214183a512010a0bcd2c7008505b6a09804282d748e40214165a516010a0adc1e50085054e9278042829f4a04021414b8b36010a0a4c59d0085051e3b88042827f134c02141398b5e010a077c5ad008501ce2d58042809b15e4021403d808601fc042804909ba50ec0088a09209e04b401e90b9215a3ee484f84950ed61ca402682ab00360fd47448212807b010c04284dd025a00443bf807f0092100c01e82f9264609ec039403d8086021409680110efe01fc01e936f00e708fc5c5403d80860214096904f002201443bf807f141201e40208e0b04f6069401e86330ed61a4c34880730c0e03bc870908722060cc46774135843e34d2096c11701c904ae34d8d5e8243010c042807f048e50ec01d846302d9045e09880b6821318ec0cd406180c20422088c04309a60044085846d049d040e18f804281ff0764095827711a9027e02d93128133027c04c896481ef11dc0f340e98c1e039e220801100b6086206ac0110211032e008860918e9030e0088035021502f68df8efa817317945f340998496027c4ba409592ca08941064073879609f40d28fab2495017626e804280ab014c17240378db653045f3401d803a010a017d0970e56043200ec01d013200bc9e9859d071e078c1e683d503ca0e5c00e80992302161c10581c1268e044407f933d0996134402e80370cea030c04a80732872470c11680d5020500de00e8099079a4d1c1c7859d03c6044407f8f6103ca032c99e84d1099646041c980550416070c01b83850ed6056c9d781e6806f00742c3859d2302026402a83d5071e078c1e69347022203fc99e84cb09a23d841c981e50196070c05e820b05a602e401b40bd845a03540f34037803a02641c7839303ca0f349a3859d03c6044407f933d09963d84065816b01ee053c154904f006d02e6152812d030223b204cc01109a60e2c12187af268e042c1c78675006205aa00ec01d008615f407382552471007602192970039017610581da803b271c1058127008616742be805d002202648bc93d3247203a41c780bd017205ac8d180310216137408b8187003a04d466f80af1af204846c3413583ea09e45ea4117870a045c2018280822f19c40b790d480bb010c3b5820b00ba049c08b412d880623d208bc26911f501760218117025a017407b412d808607949e941178afa16740a940f7808648e408880f7015103f65c78223172503de021923927a60e3c07f83930b3a15f4074809900aa049c07b812d01fa045c613412d8086049c04c80f701fe015470f80fd006f049c02180f700aa00dc0e181e681ef082c36982e6806f010c02a8127041611dc01b91b705ce271c36a80f7030e0e1208bc04327a60e3c2ce857d01d248e48bc8055024e082c0df91a30aae13ac06182dd020611dc0d689d100c2271c338826b02de4312081c1df018103fe8e68505037d03f639989c701ef425c0d38f8e81534cf4021405580aa02a491c40558b3a4d040f18055071e3d4a04cc04301324f4a075c09b1801026600880430afa049c169820b071e07941ea852f01320e1407e80f701d60a0426e867103022e2a04cc1e5071e14bc00881870f7605fc153810b09b2134c04c822081ef0f54008838501fa271c07580fb09ba19c407b816f213503de33881a701ee3e42075c011021603ac91c40fd8022134c9a380eb021503e656182031a45036688390eb175e43da062d04f008502fe26c8042817743c4283910e8167004408540b1a1d6445413890f6813f0b3c16a8d5e811f25d43da864911a223a40f68d3680eb37cc8574073812a12aa033d0e51f360a648794047840a429a01fc5ad104d00763bf80179a6200742698d5d008e0f840a5801d09a615f4894801702921dd401f80671b0633742b981fb06ce51f44e340678d2a01ca00bc01d09a613640a586950afa44a400889cd0eea19c401f8073002e4292023c76b1b09007600e92810b3a51f4023403f8586317a00ec011003a4d1c0858031007e00ea023c29f16cd007600e803fa67a00445b381f3028a271a00ec14b0afa44a400889cd003a357434a824b044642843ba82c30ce2283c873401d8d2a319c6b282c30c9a092c85987750ce1005e1118d768023004400e801705d204f40f98b668033023c0f981ff1495) (ReplayFast.packedGroup 6 0x6140e0803903ca078c013808f17d20262047c08f220d01fe0e0803903ca055c0f18027019a028403f88fb097603e203fc07f12ea080c5314095810a01f401580950c36020c0ab803903c6009c06680a101fe2fa40bb8099a3ee09fc0c780ae812b01f401581c1004a00e40f28157004e028404c90e4810b0094042809521d1023e0e9808e812b465c0ab807d005601140bd408582ae01f40158025008a021411a815702720aec01c80a108e207040f28051012a148c0e081e502ae04e40c2804503f602ec88790cf211640fc1978bcf178e19245e840bb97e2123c05d4095808a07ec01c8051220a434c8469119222a0cc4376408580fa00ac0e0802500720794022815703c601440138d5328e2149c0fd81b5010a148c8cb9115017a026424781dd012902f6867908b1fa6044a042c04502ae149439490f480fb009402880572736016c03e8059291e354c05e808521e902f630d8267219240e406d93b6805701440ab80270056020c0188ee5017a40240b58fc5039622e406b91611fdd02f6028802b006206d4772816b0106354c0198157004e065405e91930a46465c06480d101be03b4846811394b60cc488c40ed83963f5a06fc36f08020764101921081a3407c8008331037a23ca064c16b1f6a3ffc82881cb20f20cc452d40bd8062403c05e81cb1f9902f602880311dca05ac0ab8027019a0762015c157004e0224232846f019243d401290dd032a01440d490c902ae009c04485cd201e00ac06890850bf202f40b190671df6214c42b91950ff60b7c27c90fb26f60bec1b583310e4643f205ec5cd017903460d48157004e02240be80512192403c2e681771e0e37a42f885b901a2419c05e91fa81a301440ab8027279222048b680fe819300940ab8027011211bc2328051036a03449d580ed0192037c86440c982ae009c064808881db03b486f85d5220103b62e685cb21c5037e84290f50bf240e414a92d081a3055c013808901a211940128051032a0324864852b21ba036c01687f90e4643ea06dc7ef2071034623290668193032437a402582ae009c01281651bf64b3a012c035004a17b40c381c2804b055c013873f20ce055c013873f00a243240ab80270e7e00d40ca80d1201e06a40f69039008a11ac967884b00b23f3487d8025210903460ab80270e7e07e487a803500a204748fd8e8d237611ac429803921e643dc351811e816b37e419783312091024e35486a722290216394852a80ff348c4a984bb1a6901360ab8199043900e60c1816500fe00e40f18157019a021403780270352077c391804d012603fa012c0251119024e0d481af02ae009c0188be903c21e5c9c48154809b060c0b2807f007202140378157004e061402680a1019a078c79d85e722a602bc04981371f7e03b485740af92ea09b45ee409382ae009c47d40858e52077c03f81a9008a4a1c06680b311f62bec0fb8bd480ff01fc0288ee503c603340e981e31dca055c013921280ff06cc0bb807f02ca060c8e080c303c6033407f407f85e606e201cc039238101e609d815502ae045429440438262012407b91bd00460174021825d27be0c040b7801104f5010e03c804901ee46f4011805d002201fc06d819900e603340428009012e0c046d6814108524c1c8a980b723b619ac0808ddb02c213ac31e838f02e60aa470280431a69021600891bd0c8a09ea03fc0cd0092008c02e8671060201e416880af03ae083a03cc04901ee51f40d54049812601e40248085034a00f40138157087e153c028807f019a282410690150269024e03c8049004e02140d2803d02ae10fc0b5947d23d6081a034d117221239f487c40498092009c0ab85450a9e033422f812e8093004401e81070092024c03c8085004e055c21f807f00760b1c05080cd0262081c09680d917aa055c0a4801102e6538c10740498142009c0ab8049019a04845ea404980f20214013854f02520524008803d020e03444d58157087e014402483f50fbe1ca4103404980f20214013854f025201240a48011007a041c0688157087e052c02880b5248e04c403493750183178c103406980d219c406c8029041e044a05ac02702ae05cc0668131010a009c01e807902ae10fc03f8d37040e0044062812d00364c8c06c80b502650126066802702ae01240908bdc8093009c0ab854f010a01fc03c81291a6a05cc6ea80df15aa357c6bc822303d100f60398027810a01e40dd8027007a01748dc8c010cf2004402e92fb022e195a01ec02703760214008814f058e041c9de8049014200f40c780918d8a357a01ec085002200f2024d197004d00f608b8c74804f033403f80850376009c0f7821328fa0174008803d040205cc024812d0255012604880c0807b084c0dd8051010a01240ba828b00ba00f486982410d4a4352048c241237a02420bac085004e084c02e81bb00a201fc0088a09025a00f417c840302574c8c048c27b00522e2a024c07f010a06ec01381ef042651f40cc805d0092017402880850022034c01e8241237a07ac0c0827b02e60752024c4031a69009e098808500a206ec109805d000a00f40668026807b004484b90c9218e09c486980c5025a435c86a95150255009e04281bb000a084c02e8011004e0304201803d21d24c645ee90eb0d3e045c8768297235900f604281bb000a004401381750181)))) (q (q (ReplayFast.packedGroup 6 0x81c02d804927d1003600c80250006003c142804b01a6003401485f104621f548dd8067004e4ea487440298016000c00d92fb040d000e00d91970036028401491e3004a01244e38019045602b4005801101a6082c142802b20c6437430187c901c605343ea800323760a2414b90eb019a07cc8d68c1e8057002c050802923c6009400c804b175e0814016872d0e521ccc07890fd033e0832014c025003208ac05680a100160044304860504160aac7f38caf0d4243e45d790ec804b006411580ad001600448578285004a00a430282ab174d00a6012800b002242bc87280a10032478c837802921e6041440e4029804a465c00d40258032002c872801b040e4bec005822b015a004403e868f10a242bc88285f90b9a183c7b39108803702b40124019801600646d180190036157c01491ab211900a60568019232e0092013c5d904b601fa012c00b01a9006e00c91ab21050066050800b0022081c105801b0032420c99d860b20c6039406c80770025006600d800b004e0124008820701422ebc842933b0c164c7c31980e50062177470584a7047e006200dc00b004e0124008820701424394844933b0c164c7c102863301ca00c42f985dd1c16129c00cc51301f9004e7e88fcb175e3f32007c011216e157c851400d810641c2005c00f033202fc008800b001a10d411393e7004a055c275929d1bfa0d6a006c00b027e003436d8011048205b432b800d017e04fc0058035085e0174044400d801605b409f80bf0022000402489c7001a0134058400d817e004c062800c8027002c02480fb001e02fc00880590e5a022c4348512801b0174007800b003200343998049138e01cc07d801105560a5c066872d0a26004c0b3401980e613ac6fd8262801b002c07d816d002205e404383f70136006c7f3400b82da04fc05f8011020200a4005800d008e0004015400d801e04fc05f801100f2089c11d85bf0d5a01ba005c02902da004400585df0bca195a005c0290022003c0b6813f017e3a7c217800d00165204a76872d0cad002e09f80bf1d3e003c008842f0016010412e806f10321ccc09f802902da02fc0088019138e000401c805680530044080800f027e017405f80851b32031400c89c7007a46f401f8e9f005210bc13d800b008201bc02180cf03ea01c40cb4043809e05bc180403f827e3664007805d017e10a44368e2713da052c0e2803e807b021405f80c501ed003e05f803d018a003c02e813f017e04b401e400f807a010c01e80bf027e003c215816d011e00ac02489c70e6600ac02f90d70d36435202fc1a300da1a6c070805f203901b60ce82c100be4112015c06d0d3600aa047c03d017e04fc007842b0022011c3998049212e271c0248011033a068c815900500bf00c4930805f23f1010e00891972702040201ec043007a05b400880850cad010e01e80bf027e003c215816d002203dc0588043138e013632b8087019a04c40264029827e01740989152801f017414b886d0b7205b409f80bf0022000403c808f0cae17847058733026202540368049001e271c0f38029100a29e49338123203502560b6813f02d1023e8f2865681130a5c436408780ba07d414680ce810b02fc074403f89de00fa03cc0bf01cd01be0ab84eb007d00ae87c802b21d9019669a81ff15a9013609f805d004300cc0938021015619240e6403d827e02fc00040398cee195a00cc13f017e010a00bc01700310056a3988cd0ce1004e3d082a300620fdc0bf88e4801300540f34001814200040048131016e4bec00940238346404a009c131001236c40604009826202dc004825d27be000403780270e5210f49c881de80030004270400980021ccc270802300de00e4a56400182620a5c3228001010a03bc9c78065002600f402680090e66010c07b8097138e4f7c03880eb00ae021c600405783424072004c13127ba02143228011001201cc01e8109007e004c03c804d09ea0004077806504ba141402b404d810a19140088009007a000409880ef00ca0134a5680578bc603da01ec64500220024042801300f204c40398671024e033401e80fb00ae062c0268805011e04940b080892276390a047c08501f6004c01e86450022002403c818b000204c4077806500e619c401f80dd049a18ec794866b02b6375a03cc073002a0464a40803e802704c404280730ce2049c0668013007a03ec0b84013800204c404280ef00ca0a5c9c780730c8a00440048671024e4f74084803f022a01e427a8259002614142ed80f68027096474f80f70e52033414b80f70e6606dc4e38013073e16143ad81f5003101e60008131010a03bc032864500220024026852b295a1ca407b40658c8a00440048671024e02dc97d843d08820424026800b00ca147405281b703660e0403c40858262004405b8c75010902261c7811a810b02140968206810b030c83640838abe418a03fc491042d01f688290af1fea4c3c84440679f96157c7eb4051a3ca10ac002842d0b72071c011402780ce009c7cb8baf1f3100e60b28819054100ce10881f305a100ae14c8fa2804f019c16282cd21b900960ab8027032a0144012807d0056078c0228085012a00e4044855f28e2149c01990cd2026037c83740398c36055c09c8185038200e40f281e3004e01fc06680a1010605dc047408382ae04e405080cd0106) (ReplayFast.packedGroup 5 0x4c9c8ed8244802b0adc9a380148047002c008809f00c1007e00f866a801f006c4e3800f03fe04f2007c023052e00a401680a1019a03ac0fa8011001e42ec15e8ab0805b006c4e380a1019a0192014c297014200a2011c00b0151000e0058045004605640f6802d0062000c0008f9b033a43345fe82ad02be4c9c844860300a9008e0118035001601140f68bfd0e560ab201ac02d0002002c008808d215e4224301805305b2208c41087dd10b21ccc882929f2212031c08f40338016011439581028047002c81e90cd001600c40018f9b0046003600080810036002c00681bf015247e2006c001010201ec00d800b24de055c0ed81890019000e03580028063006c4e3402d801643ca015c14b1bc1009e013902d0d3a40c2013c6a10d524132012c73f08c200d400d808a8043080c5ea401b80220514000400f842a2b52002c027138e006c975800f019a18c400581310e66001415b80a9030600cc86a819d034e00ac82287a11f4100163998027001e03343188025138e004484b90d500420b440fa8004804b1ccc01389c7001e0334318819d005609cc01281bf0da10096007800b02a20bec059846d010247e4012402b83460044160900508060b42014c1f5019d00360068102804f003c00881448037000c0078631052e033c0fa8049024e006a012c6c5208a409481b8faf04c20092009c01303fa082455840258fe2461410d401391ea07fc45c4005800a26ec4dc400583fe06c2000c0cd0002000c01a8013085e17a46d880250e4a049c00580510332054c02489c7001e00140148e7d004e441a014c027222900160008003006a004c21785e91b6200943928005024e002c028819902a601244e3916921ee009e0508032804b002c000801300a206640a980030092006e4e38019819a1b42009c0110016000400180350076066c08381ad009203344e386d10006012405089c7001603340988297035a00148b4800f0002049c9a39265146603cc034400f818a000c00086db035a001400787a10142000c02489c700021b6c0d68005019a1ca439980e1002e000c0248001006a4c7c1ac80050b4a002c00881f1055a04340a184030d4202d4679400f8002000c0fc86db001e153c39692fc801f000400181bb0db5003627594e4800b000c0008157001a06ec002400d80160592001c00b016500060058003014200440e880010d8a357c006820b00260364353825f00ea18148f180cd0e6609ec10684031871003600580cb0007002c10380030142004400690af1fea44149de81d12212000434f8090801b002c050800f03a20062001c0030019006600080930121000e00d800b0006)) (q (ReplayFast.packedGroup 4 0x52001c0110016042c066801b0142271c001800f000e1b440008127022204c43384007803602844e380010006002c0e0846d001e1b4415b81db0306052c399872d0e5206440048e6105ee1714321839304a2073c07987a101c1000e0508131000e006c4e3800f019a000c000807b088a16fc2dc800b03820094008801f0051001e00d89c70016055c0ed800f0031000e000800f0036002c008800302ae07240c18165008a11c40ed89c7017237bc0c2803703da040c9d386d1031e00cc0068707028e0c9c0514003819a006c4e380070006003c0088017002a02840b587a1004e00bc0ce902a804f1aa40314015801e006c36840078006004400390a921fe1a8406680a1001e006c03189c6800f0334050800f000e1e8400d89c7001e002c00886d1002a00a2003c01b0006009c05089c7001e005c000801101a600ac816904d2052014c003402b8056049c00d89c7033a0574007801100c62bdc57782c3005d00ae00d800f1c85009e0508027019a006c4e3800100f608e4786802b001e005c07991230a3241343d083472042068c86d4027804e3c1c30a80cd0036271c007818d048a005a013c0a1019a009c00d89c7001e00440058029831e018a013c0cd001e006c4e380170006002c00880291c86018c00a80a70f4206740134029846e) (q (ReplayFast.packedGroup 2 0x406680070012001407f4007800e000c06680050042298a003c01d000e271a004c10f0005001e00080cd00250016066809c800723ec000c01b138e002405080030016000400382b70306008c008810b020e05ac04081db029603d4002886d1466206a004c0a10006001c0939179032649940e84007819a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32959 : (runProg 6 (evenMask 217) (s32959,get4 s32959 0) p32959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h70 h80 h84 h103 h108 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have good : Claims4 f s32959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R (R Z7220 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u16 Z790 16),Z5000,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1606,(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2590 49),(R Z6094 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z180,Z3875,Z7584,Z180⟩,⟨(R Z1147 u70 70),Z5103,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u109 Z1917 109),Z5523,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2817,Z6362,Z2817,Z2817⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4795 u20 20) u84 84),Z7784,(R (R Z400 u70 70) u80 80)⟩,⟨Z1315,(R (R Z5204 u20 20) u84 84),Z1315,Z1315⟩,⟨Z2161,Z5678,Z2161,Z2161⟩,⟨Z2990,Z6540,Z2990,Z2990⟩⟩,⟨⟨Z551,Z4899,Z551,Z551⟩,⟨(R u124 Z1455 124),Z5309,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2361 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3310 128),(R (R Z6772 u44 44) u108 108),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z7279,(R u1 Z39 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5029 u39 39) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1753,(R (R Z5435 u39 39) u103 103),Z1753,Z1753⟩,⟨(R Z2651 u20 20),Z6136,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z263,Z4737,Z7644,Z263⟩,⟨Z1190,Z5129,Z1190,Z1190⟩,⟨Z1967,Z5552,Z1967,Z1967⟩,⟨Z2850,Z6408,Z2850,Z2850⟩⟩,⟨⟨Z466,Z4816,Z7833,Z466⟩,⟨Z1354,Z5229,Z1354,Z1354⟩,⟨Z2232,Z5716,Z2232,Z2232⟩,⟨Z3051,Z6580,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4921 u20 20) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1493 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z5976,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3352,(R (R Z6864 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,Z7373,(R u1 Z89 1)⟩,⟨(R Z988 u81 81),Z5060,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5459,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2720 113),Z6196,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z334,Z4756,Z7673,Z334⟩,⟨Z1215,(R (R Z5149 u39 39) u103 103),Z1215,Z1215⟩,⟨Z2049,Z5586,Z2049,Z2049⟩,⟨Z2876,Z6452,Z2876,Z2876⟩⟩,⟨⟨Z500,Z4838,Z500,Z500⟩,⟨Z1385,Z5256,Z1385,Z1385⟩,⟨(R u45 Z2309 45),Z5739,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6620,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4941 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5351 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),Z6014,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,(R Z6977 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,Z7522,(R u65 Z127 65)⟩,⟨Z1114,(R (R Z5079 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1848,(R (R Z5484 u39 39) u103 103),Z1848,Z1848⟩,⟨Z2774,Z6254,Z2774,Z2774⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4776 u39 39) u103 103),Z7737,(R u16 Z362 16)⟩,⟨(R Z1250 u84 84),Z5177,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R Z2079 u103 103),(R (R Z5630 u39 39) u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2942,Z6494,Z2942,Z2942⟩⟩,⟨⟨Z524,(R (R Z4860 u39 39) u103 103),Z524,Z524⟩,⟨Z1414,Z5283,Z1414,Z1414⟩,⟨(R u109 Z2328 109),(R (R Z5794 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,Z6666,Z3263,Z3263⟩⟩,⟨⟨(R Z772 u80 80),Z4965,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5372 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2552 113),(R Z6062 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3528,Z7083,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3615,(R (R Z7241 u44 44) u108 108),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u16 Z794 16),Z5007,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u128 Z1650 128),(R (R Z5404 u20 20) u84 84),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2604 113),Z6106,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3879,(R (R Z7605 u44 44) u108 108),(R Z190 u84 84)⟩,⟨Z1158,Z5109,Z1158,Z1158⟩,⟨Z1927,Z5528,Z1927,Z1927⟩,⟨(R Z2834 u103 103),(R (R Z6374 u44 44) u108 108),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z404 u80 80),Z4800,(R (R Z7799 u44 44) u108 108),(R Z404 u80 80)⟩,⟨Z1323,Z5210,Z1323,Z1323⟩,⟨Z2180,(R (R Z5683 u39 39) u103 103),Z2180,Z2180⟩,⟨Z3011,Z6548,Z3011,Z3011⟩⟩,⟨⟨Z559,(R (R Z4905 u20 20) u84 84),Z559,Z559⟩,⟨(R u29 Z1470 29),(R (R Z5315 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2365 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3319,(R (R Z6811 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,Z7326,(R u1 Z43 1)⟩,⟨(R Z934 u81 81),(R (R Z5035 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1758,Z5442,Z1758,Z1758⟩,⟨(R u124 Z2659 124),(R (R Z6144 u44 44) u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z269,Z4742,Z7654,Z269⟩,⟨Z1196,Z5136,Z1196,Z1196⟩,⟨(R Z1974 u70 70),(R (R Z5559 u39 39) u103 103),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2859,Z6416,Z2859,Z2859⟩⟩,⟨⟨Z478,Z4821,Z478,Z478⟩,⟨Z1358,Z5236,Z1358,Z1358⟩,⟨(R Z2238 u108 108),Z5721,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6590,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z593,Z4926,Z593,Z593⟩,⟨(R u93 Z1497 93),(R (R Z5333 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5988,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3359,Z6869,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R (R Z7381 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z5066,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z5464,Z1819,Z1819⟩,⟨Z2748,(R (R Z6206 u44 44) u108 108),Z2748,Z2748⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4760 u39 39) u103 103),(R (R Z7698 u44 44) u108 108),(R Z348 u103 103)⟩,⟨(R Z1224 u20 20),Z5161,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2055 u39 39),Z5602,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u128 Z2880 128),Z6460,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z504,Z4845,Z504,Z504⟩,⟨Z1395,Z5261,Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z5749,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3182 u64 64),(R (R Z6634 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z671,(R (R Z4945 u20 20) u84 84),Z671,Z671⟩,⟨(R u93 Z1529 93),(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2523 49),(R Z6030 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,(R Z6988 u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3826,Z7533,Z139⟩,⟨Z1122,(R (R Z5086 u20 20) u84 84),Z1122,Z1122⟩,⟨Z1856,Z5490,Z1856,Z1856⟩,⟨Z2780,Z6262,Z2780,Z2780⟩⟩,⟨⟨Z366,Z4782,(R (R Z7748 u44 44) u108 108),Z366⟩,⟨Z1254,Z5188,Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z5653,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2964,Z6504,Z2964,Z2964⟩⟩,⟨⟨Z532,Z4872,Z532,Z532⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5288 u39 39) u103 103),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2332 45),Z5800,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z6696,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4971 u39 39) u103 103),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1568 29),(R (R Z5376 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2556 113),(R Z6070 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3540,(R (R Z7111 u44 44) u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z7261,(R u65 Z24 65)⟩,⟨(R u16 Z798 16),(R (R Z5013 u39 39) u103 103),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨Z1729,Z5419,Z1729,Z1729⟩,⟨(R u113 Z2614 113),Z6118,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R (R Z7616 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1175,Z5116,Z1175,Z1175⟩,⟨Z1937,(R (R Z5534 u39 39) u103 103),Z1937,Z1937⟩,⟨(R Z2838 u103 103),Z6382,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4805 u39 39) u103 103),Z7804,(R u65 Z434 65)⟩,⟨Z1341,Z5215,Z1341,Z1341⟩,⟨(R Z2185 u108 108),Z5696,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3026 124),Z6558,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z563,Z4912,Z563,Z563⟩,⟨(R u93 Z1485 93),(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),Z5852,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3327,Z6824,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,Z7339,(R u65 Z63 65)⟩,⟨(R (R Z959 u17 17) u20 20),Z5046,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1762 u97 97),Z5450,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u124 Z2671 124),Z6156,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z321,Z4747,Z7661,Z321⟩,⟨Z1200,(R (R Z5140 u39 39) u103 103),Z1200,Z1200⟩,⟨Z2041,(R (R Z5564 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2867,(R (R Z6424 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨Z489,Z4826,Z489,Z489⟩,⟨Z1369,Z5241,Z1369,Z1369⟩,⟨(R u45 Z2297 45),(R (R Z5726 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3093 124),(R (R Z6602 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4932,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5341 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z5996,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,(R Z6948 u70 70),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R (R Z7494 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),Z5071,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5474,Z1825,Z1825⟩,⟨Z2755,Z6218,Z2755,Z2755⟩⟩,⟨⟨(R Z352 u103 103),Z4766,Z7708,(R Z352 u103 103)⟩,⟨Z1231,(R (R Z5166 u39 39) u103 103),Z1231,Z1231⟩,⟨Z2070,Z5608,Z2070,Z2070⟩,⟨Z2885,(R (R Z6468 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨Z508,Z4850,Z508,Z508⟩,⟨Z1406,Z5266,Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z5757,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,(R (R Z6640 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z4951 u20 20) u84 84),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5361 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2528 49),(R Z6046 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,(R (R (R Z7009 u44 44) u70 70) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3848,(R (R Z7546 u44 44) u108 108),(R Z164 u20 20)⟩,⟨Z1134,Z5090,Z1134,Z1134⟩,⟨(R Z1865 u108 108),Z5504,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2784,Z6278,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4786 u20 20) u84 84),Z7754,(R u16 Z370 16)⟩,⟨(R u93 Z1287 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z5657,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2975 124),Z6516,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z542,(R (R Z4877 u39 39) u103 103),Z542,Z542⟩,⟨Z1440,Z5294,Z1440,Z1440⟩,⟨(R u45 Z2336 45),Z5806,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3300 128),(R Z6727 u70 70),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u16 Z782 16),Z4982,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1582 93),(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,(R Z6078 u70 70),Z2575,Z2575⟩,⟨Z3550,(R (R Z7130 u44 44) u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3641,(R (R Z7272 u44 44) u108 108),Z35⟩,⟨(R (R Z907 u17 17) u20 20),Z5022,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1735 u33 33),Z5425,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2626,Z6128,Z2626,Z2626⟩⟩,⟨⟨Z255,Z4733,Z7637,Z255⟩,⟨Z1181,Z5123,Z1181,Z1181⟩,⟨Z1948,Z5540,Z1948,Z1948⟩,⟨Z2843,Z6392,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),Z4812,(R (R Z7821 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1347,Z5223,Z1347,Z1347⟩,⟨Z2209,Z5707,Z2209,Z2209⟩,⟨(R u124 Z3033 124),Z6572,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z567,Z4916,Z567,Z567⟩,⟨(R u93 Z1489 93),(R (R Z5325 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),(R Z5954 u70 70),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3335,(R (R Z6849 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R (R Z7363 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R (R Z983 u81 81) u84 84),Z5056,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),Z5455,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2708 113),Z6180,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,(R (R Z4752 u20 20) u84 84),(R (R Z7668 u44 44) u108 108),Z328⟩,⟨Z1205,Z5144,Z1205,Z1205⟩,⟨Z2045,Z5571,Z2045,Z2045⟩,⟨Z2872,Z6434,Z2872,Z2872⟩⟩,⟨⟨Z496,Z4831,Z496,Z496⟩,⟨Z1380,Z5247,Z1380,Z1380⟩,⟨(R u45 Z2301 45),(R (R Z5731 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6612,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4937 u20 20) u84 84),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R (R Z5345 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R (R Z6004 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,(R Z6973 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,Z7507,(R u65 Z117 65)⟩,⟨Z1101,(R (R Z5075 u20 20) u84 84),Z1101,Z1101⟩,⟨Z1834,Z5479,Z1834,Z1834⟩,⟨Z2768,Z6242,Z2768,Z2768⟩⟩,⟨⟨Z356,Z4770,(R (R Z7716 u44 44) u108 108),Z356⟩,⟨Z1241,(R (R Z5171 u39 39) u103 103),Z1241,Z1241⟩,⟨Z2074,Z5624,Z2074,Z2074⟩,⟨(R u113 Z2927 113),Z6478,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,Z4855,Z512,Z512⟩,⟨Z1410,(R (R Z5277 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R (R Z5766 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),(R (R Z6648 u44 44) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4958 u39 39) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1553,(R (R Z5367 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2532 49),(R Z6054 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3503,(R (R (R Z7017 u44 44) u70 70) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z172,Z3866,(R (R Z7550 u44 44) u108 108),Z172⟩,⟨Z1143,(R (R Z5094 u39 39) u103 103),Z1143,Z1143⟩,⟨(R Z1869 u108 108),(R (R Z5513 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2792,Z6352,Z2792,Z2792⟩⟩,⟨⟨Z385,(R (R Z4790 u20 20) u84 84),(R (R Z7778 u44 44) u108 108),Z385⟩,⟨(R Z1304 u81 81),(R (R Z5199 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2156,(R (R Z5664 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u124 Z2985 124),Z6528,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z546,(R (R Z4882 u39 39) u103 103),Z546,Z546⟩,⟨(R u124 Z1446 124),Z5301,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2357 109),(R (R Z5819 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3305 128),Z6758,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u16 Z786 16),Z4991,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1592 93),(R (R Z5389 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),(R Z6086 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3582,(R (R Z7154 u44 44) u108 108),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7224,(R u1 Z4 1)⟩,⟨(R u16 Z791 16),(R (R Z5004 u39 39) u103 103),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u16 Z1623 16),(R (R (R (R Z5395 u20 20) u39 39) u84 84) u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2591 49),(R Z6096 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z182,Z3876,(R (R Z7590 u44 44) u108 108),Z182⟩,⟨Z1148,Z5106,Z1148,Z1148⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5524 u39 39) u103 103),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2820,Z6364,Z2820,Z2820⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4797 u20 20) u84 84),Z7792,(R (R Z401 u70 70) u80 80)⟩,⟨Z1316,(R (R Z5206 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2170,Z5679,Z2170,Z2170⟩,⟨Z2992,(R (R Z6542 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z555,Z4900,Z555,Z555⟩,⟨(R u124 Z1458 124),Z5312,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2362 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 Z3314 128),Z6775,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z7290,(R u1 Z40 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5030 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1754,Z5436,Z1754,Z1754⟩,⟨(R (R Z2652 u20 20) u60 60),Z6138,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z266,Z4738,(R (R Z7645 u44 44) u108 108),Z266⟩,⟨Z1193,(R (R Z5130 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1971,Z5553,Z1971,Z1971⟩,⟨Z2852,Z6410,Z2852,Z2852⟩⟩,⟨⟨Z471,Z4817,Z7838,Z471⟩,⟨Z1355,Z5231,Z1355,Z1355⟩,⟨Z2235,(R (R Z5717 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6584,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u16 Z577 16),Z4922,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1494 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),Z5980,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3353,(R (R Z6865 u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R (R Z7377 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z1042,Z5062,Z1042,Z1042⟩,⟨(R Z1815 u97 97),Z5460,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2731,Z6198,Z2731,Z2731⟩⟩,⟨⟨Z340,Z4757,Z7674,Z340⟩,⟨Z1216,(R (R Z5157 u39 39) u103 103),Z1216,Z1216⟩,⟨Z2050,(R (R Z5590 u39 39) u103 103),Z2050,Z2050⟩,⟨(R u128 Z2877 128),Z6454,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z501,Z4840,Z501,Z501⟩,⟨Z1386,Z5257,Z1386,Z1386⟩,⟨(R u45 Z2312 45),Z5741,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3158,Z6624,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4942 u20 20) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2515 113),Z6016,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,(R Z6978 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R (R Z7524 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1117,(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),Z1117,Z1117⟩,⟨Z1850,(R (R Z5486 u39 39) u103 103),Z1850,Z1850⟩,⟨Z2776,Z6256,Z2776,Z2776⟩⟩,⟨⟨Z363,Z4777,Z7738,Z363⟩,⟨Z1251,Z5179,Z1251,Z1251⟩,⟨(R Z2080 u103 103),(R (R Z5631 u39 39) u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2946,Z6496,Z2946,Z2946⟩⟩,⟨⟨Z525,Z4864,Z525,Z525⟩,⟨Z1416,Z5284,Z1416,Z1416⟩,⟨Z2329,(R (R Z5795 u39 39) u103 103),Z2329,Z2329⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6668,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4966,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5373 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),(R Z6064 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3531,Z7086,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z7244,(R u65 Z19 65)⟩,⟨(R u16 Z795 16),Z5008,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1653 u80 80),(R (R Z5413 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2605 113),Z6108,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3880,Z7606,(R Z191 u84 84)⟩,⟨Z1167,Z5111,Z1167,Z1167⟩,⟨Z1931,Z5530,Z1931,Z1931⟩,⟨Z2835,(R (R Z6376 u44 44) u108 108),Z2835,Z2835⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4802,(R (R Z7800 u44 44) u108 108),(R (R Z405 u70 70) u80 80)⟩,⟨Z1327,Z5211,Z1327,Z1327⟩,⟨Z2182,(R (R Z5685 u39 39) u103 103),Z2182,Z2182⟩,⟨Z3016,Z6552,Z3016,Z3016⟩⟩,⟨⟨Z560,Z4907,Z560,Z560⟩,⟨(R u29 Z1473 29),(R (R Z5316 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R (R Z5837 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3320,Z6813,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R (R Z7336 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z936,Z5038,Z936,Z936⟩,⟨(R Z1759 u97 97),Z5443,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2660,Z6146,Z2660,Z2660⟩⟩,⟨⟨Z270,(R (R Z4743 u39 39) u103 103),Z7655,Z270⟩,⟨Z1197,Z5137,Z1197,Z1197⟩,⟨(R Z1975 u70 70),(R (R Z5560 u39 39) u103 103),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R Z2862 u64 64),Z6418,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z479,Z4822,Z479,Z479⟩,⟨Z1359,Z5237,Z1359,Z1359⟩,⟨(R Z2239 u108 108),Z5723,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6592,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z594,Z4928,Z594,Z594⟩,⟨(R u93 Z1498 93),(R (R Z5336 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u128 Z2469 128),Z5990,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3372,(R Z6887 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,Z7383,(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z5067,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,(R (R Z5465 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2749,(R (R Z6208 u44 44) u108 108),Z2749,Z2749⟩⟩,⟨⟨(R Z349 u103 103),Z4761,Z7701,(R Z349 u103 103)⟩,⟨(R Z1227 u20 20),Z5163,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2067,Z5604,Z2067,Z2067⟩,⟨(R u128 Z2881 128),Z6462,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z505,Z4847,Z505,Z505⟩,⟨Z1400,Z5262,Z1400,Z1400⟩,⟨(R u109 Z2316 109),Z5752,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R (R Z6636 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4946 u20 20) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1531 93),(R (R Z5357 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),(R Z6034 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R (R (R Z6994 u44 44) u70 70) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z7534,Z141⟩,⟨Z1125,(R (R Z5087 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1857,Z5495,Z1857,Z1857⟩,⟨Z2781,(R (R Z6268 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u16 Z367 16),Z4783,(R (R Z7749 u44 44) u108 108),(R u16 Z367 16)⟩,⟨(R u29 Z1255 29),Z5189,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z5654,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2965,(R (R Z6506 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z533,Z4874,Z533,Z533⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5290 u39 39) u103 103),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2333 45),Z5801,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z6714 u70 70),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u16 Z779 16),Z4975,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u29 Z1569 29),(R (R Z5378 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2557 113),(R Z6072 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3545,Z7113,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R (R Z7265 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z883,Z5014,Z883,Z883⟩,⟨Z1730,Z5421,Z1730,Z1730⟩,⟨(R u113 Z2615 113),Z6120,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,Z7618,(R u65 Z232 65)⟩,⟨Z1177,Z5117,Z1177,Z1177⟩,⟨Z1940,Z5535,Z1940,Z1940⟩,⟨(R Z2839 u103 103),Z6384,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4806,Z7808,(R u65 Z440 65)⟩,⟨Z1342,Z5218,Z1342,Z1342⟩,⟨(R Z2186 u108 108),Z5697,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3029 124),Z6560,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z564,(R (R Z4913 u39 39) u103 103),Z564,Z564⟩,⟨(R u93 Z1486 93),(R (R Z5320 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),Z5858,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3328,(R (R Z6832 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R (R Z7346 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R (R Z960 u17 17) u20 20),Z5047,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1763 u97 97),Z5452,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2677 u84 84),Z6164,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z322 u39 39),Z4749,Z7662,(R Z322 u39 39)⟩,⟨Z1201,Z5141,Z1201,Z1201⟩,⟨Z2042,(R (R Z5565 u39 39) u103 103),Z2042,Z2042⟩,⟨(R u128 Z2868 128),Z6426,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z491,Z4827,Z491,Z491⟩,⟨Z1370,Z5243,Z1370,Z1370⟩,⟨(R u45 Z2298 45),(R (R Z5727 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z6604 u44 44) u108 108),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4933,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R (R Z5342 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2491 49),Z5998,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3385,(R Z6950 u70 70),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,Z7501,(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),Z5072,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,Z5475,Z1828,Z1828⟩,⟨Z2757,Z6224,Z2757,Z2757⟩⟩,⟨⟨Z353,Z4767,(R (R Z7712 u44 44) u108 108),Z353⟩,⟨Z1235,(R (R Z5167 u39 39) u103 103),Z1235,Z1235⟩,⟨Z2071,(R (R Z5617 u39 39) u103 103),Z2071,Z2071⟩,⟨(R u128 Z2886 128),Z6470,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z509,(R (R Z4851 u39 39) u103 103),Z509,Z509⟩,⟨Z1407,Z5267,Z1407,Z1407⟩,⟨(R u109 Z2320 109),(R (R Z5762 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R (R Z6642 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z720 u80 80),Z4954,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5363 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2529 49),(R Z6048 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,(R Z7010 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3854,(R (R Z7547 u44 44) u108 108),(R Z165 u20 20)⟩,⟨Z1136,Z5091,Z1136,Z1136⟩,⟨(R Z1866 u108 108),Z5505,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2785,Z6284,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4787 u20 20) u84 84),(R (R Z7769 u44 44) u108 108),(R u16 Z371 16)⟩,⟨(R u93 Z1292 93),(R (R Z5195 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z5659,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2976 124),Z6518,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z543,(R (R Z4878 u39 39) u103 103),Z543,Z543⟩,⟨Z1442,Z5296,Z1442,Z1442⟩,⟨(R u45 Z2337 45),Z5813,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z6750,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4983 u39 39) u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1583 93),(R (R Z5383 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2576 49),(R Z6080 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3566,(R (R Z7138 u44 44) u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3642,(R (R Z7273 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R Z908 u17 17),Z5025,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1736 u33 33),Z5427,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2628,Z6130,Z2628,Z2628⟩⟩,⟨⟨Z256,Z4734,Z7638,Z256⟩,⟨Z1182,Z5125,Z1182,Z1182⟩,⟨Z1950,Z5541,Z1950,Z1950⟩,⟨Z2844,Z6396,Z2844,Z2844⟩⟩,⟨⟨Z455,Z4813,(R (R Z7823 u44 44) u108 108),Z455⟩,⟨Z1348,Z5226,Z1348,Z1348⟩,⟨(R Z2212 u44 44),(R (R Z5709 u39 39) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3034 124),(R (R Z6574 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4917,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1490 93),(R (R Z5326 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),(R Z5956 u70 70),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3337,(R (R Z6856 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,Z7366,(R u65 Z71 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5057 u20 20) u84 84),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1800,(R (R Z5456 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2713 113),Z6188,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z329,Z4753,(R (R Z7669 u44 44) u108 108),Z329⟩,⟨Z1209,Z5146,Z1209,Z1209⟩,⟨Z2046,Z5575,Z2046,Z2046⟩,⟨Z2873,Z6436,Z2873,Z2873⟩⟩,⟨⟨Z497,Z4834,Z497,Z497⟩,⟨Z1382,Z5249,Z1382,Z1382⟩,⟨(R u45 Z2303 45),Z5734,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6614,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4938 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),Z6006,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,(R Z6974 u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R (R Z7515 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1107,(R (R Z5076 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1837,Z5480,Z1837,Z1837⟩,⟨Z2769,Z6244,Z2769,Z2769⟩⟩,⟨⟨Z357,Z4771,Z7719,Z357⟩,⟨Z1243,Z5172,Z1243,Z1243⟩,⟨Z2075,(R (R Z5625 u39 39) u103 103),Z2075,Z2075⟩,⟨(R u113 Z2928 113),Z6480,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z513,Z4857,Z513,Z513⟩,⟨Z1411,Z5278,Z1411,Z1411⟩,⟨(R u109 Z2324 109),(R (R Z5789 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,Z6656,Z3237,Z3237⟩⟩,⟨⟨Z750,Z4959,Z750,Z750⟩,⟨(R u29 Z1554 29),(R (R Z5368 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),(R Z6056 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,(R Z7022 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z174,Z3868,Z7552,Z174⟩,⟨(R Z1144 u70 70),Z5098,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1870 u108 108),Z5517,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2796,Z6356,Z2796,Z2796⟩⟩,⟨⟨Z386,(R (R (R (R Z4791 u20 20) u39 39) u84 84) u103 103),(R (R Z7779 u44 44) u108 108),Z386⟩,⟨Z1307,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z1307,Z1307⟩,⟨(R Z2157 u44 44),(R (R Z5672 u39 39) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2986 124),Z6534,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z547,Z4885,Z547,Z547⟩,⟨(R u124 Z1449 124),Z5302,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2358 109),(R (R Z5821 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z6759,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨(R u16 Z787 16),Z4992,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1593 93),(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R Z6088 u70 70),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3585,(R (R Z7181 u44 44) u108 108),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R (R Z7231 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u16 Z792 16),Z5005,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1628 u64 64),(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2602 113),Z6102,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z185,Z3877,(R (R Z7598 u44 44) u108 108),Z185⟩,⟨Z1154,(R (R Z5107 u39 39) u103 103),Z1154,Z1154⟩,⟨Z1924,Z5525,Z1924,Z1924⟩,⟨Z2828,Z6366,Z2828,Z2828⟩⟩,⟨⟨(R Z402 u70 70),(R (R Z4798 u20 20) u84 84),(R (R Z7797 u44 44) u108 108),(R Z402 u70 70)⟩,⟨Z1321,(R (R Z5207 u20 20) u84 84),Z1321,Z1321⟩,⟨Z2171,(R (R Z5680 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2997,(R (R Z6544 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z556,Z4903,Z556,Z556⟩,⟨(R Z1460 u84 84),(R (R Z5313 u20 20) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2363 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3317,(R (R Z6799 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R (R Z7313 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5032 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1755,Z5439,Z1755,Z1755⟩,⟨(R (R Z2653 u20 20) u60 60),Z6140,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z267,Z4739,Z7647,Z267⟩,⟨Z1194,Z5131,Z1194,Z1194⟩,⟨(R Z1972 u70 70),Z5555,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2853,Z6412,Z2853,Z2853⟩⟩,⟨⟨Z472,(R (R Z4818 u39 39) u103 103),Z472,Z472⟩,⟨Z1356,Z5233,Z1356,Z1356⟩,⟨(R Z2236 u108 108),Z5718,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3080 124),Z6586,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z579,Z4923,Z579,Z579⟩,⟨(R u93 Z1495 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2433 u103 103),Z5982,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3355,(R (R Z6866 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R Z7378 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z5064,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5462,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2734,Z6200,Z2734,Z2734⟩⟩,⟨⟨Z343,Z4758,Z7678,Z343⟩,⟨Z1217,Z5158,Z1217,Z1217⟩,⟨(R Z2052 u39 39),Z5599,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2878,Z6456,Z2878,Z2878⟩⟩,⟨⟨Z502,(R (R Z4841 u39 39) u103 103),Z502,Z502⟩,⟨Z1389,Z5259,Z1389,Z1389⟩,⟨(R u109 Z2313 109),Z5742,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3180 u64 64),(R (R Z6630 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4943 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5353 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6020,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3470,(R (R (R Z6985 u44 44) u70 70) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,Z7525,(R u65 Z129 65)⟩,⟨Z1119,(R (R Z5081 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1851,(R (R Z5487 u39 39) u103 103),Z1851,Z1851⟩,⟨Z2777,Z6258,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z364 16),Z4779,(R (R Z7741 u44 44) u108 108),(R u16 Z364 16)⟩,⟨(R Z1252 u84 84),Z5181,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R Z2081 u103 103),Z5648,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2952,Z6498,Z2952,Z2952⟩⟩,⟨⟨Z528,(R (R Z4868 u39 39) u103 103),Z528,Z528⟩,⟨Z1419,(R (R Z5285 u39 39) u103 103),Z1419,Z1419⟩,⟨(R u45 Z2330 45),Z5796,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3292 128),Z6676,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4968,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2554 113),(R Z6066 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3533,(R (R Z7088 u44 44) u108 108),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R (R Z7250 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u16 Z796 16),Z5010,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1712,(R (R Z5414 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2612 113),Z6114,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3881,(R (R Z7612 u44 44) u108 108),(R Z192 u84 84)⟩,⟨Z1170,Z5113,Z1170,Z1170⟩,⟨Z1934,Z5531,Z1934,Z1934⟩,⟨(R Z2836 u103 103),Z6378,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z406,Z4803,(R (R Z7801 u44 44) u108 108),Z406⟩,⟨Z1330,Z5213,Z1330,Z1330⟩,⟨(R Z2183 u108 108),(R (R Z5686 u39 39) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,Z6554,Z3018,Z3018⟩⟩,⟨⟨Z561,Z4909,Z561,Z561⟩,⟨(R u29 Z1483 29),(R (R Z5317 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),Z5841,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3325,Z6821,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,Z7337,(R u1 Z45 1)⟩,⟨Z954,Z5041,Z954,Z954⟩,⟨(R Z1760 u97 97),(R (R Z5446 u39 39) u103 103),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u124 Z2662 124),Z6148,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z300,Z4744,Z7656,Z300⟩,⟨Z1198,Z5138,Z1198,Z1198⟩,⟨(R Z1976 u70 70),(R (R Z5561 u39 39) u103 103),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2864 u64 64),Z6420,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z486,Z4824,Z486,Z486⟩,⟨Z1360,Z5238,Z1360,Z1360⟩,⟨(R Z2240 u108 108),Z5724,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6594,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z599,(R (R Z4929 u39 39) u103 103),Z599,Z599⟩,⟨(R u93 Z1499 93),(R (R Z5338 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u128 Z2475 128),Z5992,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3373,(R (R (R Z6910 u44 44) u70 70) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,Z7384,(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z5068,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5469,Z1822,Z1822⟩,⟨Z2750,Z6210,Z2750,Z2750⟩⟩,⟨⟨(R Z350 u103 103),Z4763,(R (R Z7705 u44 44) u108 108),(R Z350 u103 103)⟩,⟨Z1229,Z5164,Z1229,Z1229⟩,⟨Z2068,Z5606,Z2068,Z2068⟩,⟨Z2882,Z6464,Z2882,Z2882⟩⟩,⟨⟨Z506,Z4848,Z506,Z506⟩,⟨Z1401,Z5263,Z1401,Z1401⟩,⟨(R u109 Z2317 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3195 128),(R (R Z6637 u44 44) u108 108),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z696,(R (R Z4948 u20 20) u84 84),Z696,Z696⟩,⟨(R u93 Z1532 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),(R Z6036 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3493,(R (R (R Z7002 u44 44) u70 70) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3829,Z7535,(R Z162 u20 20)⟩,⟨Z1128,Z5088,Z1128,Z1128⟩,⟨Z1860,Z5497,Z1860,Z1860⟩,⟨Z2782,Z6270,Z2782,Z2782⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4784 u20 20) u84 84),(R (R Z7750 u44 44) u108 108),(R u16 Z368 16)⟩,⟨(R u93 Z1281 93),Z5192,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2970 u60 60),(R (R Z6508 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z539,Z4875,Z539,Z539⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5291 u39 39) u103 103),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2334 45),Z5803,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z6719 u70 70),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R u16 Z780 16),Z4978,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1580 93),(R (R Z5380 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z6074 u44 44) u70 70) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3546,Z7114,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,Z7266,(R u65 Z28 65)⟩,⟨Z900,Z5020,Z900,Z900⟩,⟨(R Z1733 u33 33),Z5422,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2616 113),Z6122,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,Z7635,(R u65 Z233 65)⟩,⟨Z1179,Z5118,Z1179,Z1179⟩,⟨Z1943,Z5536,Z1943,Z1943⟩,⟨Z2840,Z6386,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),Z4809,(R (R Z7818 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1343,Z5220,Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z5703,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3031 124),Z6564,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z565,Z4914,Z565,Z565⟩,⟨(R u93 Z1487 93),(R (R Z5321 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),Z5862,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3333,Z6835,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,Z7349,(R u65 Z65 65)⟩,⟨Z979,Z5052,Z979,Z979⟩,⟨Z1765,Z5453,Z1765,Z1765⟩,⟨Z2681,Z6172,Z2681,Z2681⟩⟩,⟨⟨(R Z323 u39 39),Z4750,Z7663,(R Z323 u39 39)⟩,⟨Z1203,Z5142,Z1203,Z1203⟩,⟨Z2043,Z5566,Z2043,Z2043⟩,⟨Z2869,Z6428,Z2869,Z2869⟩⟩,⟨⟨Z492,Z4829,Z492,Z492⟩,⟨Z1374,Z5245,Z1374,Z1374⟩,⟨(R u45 Z2299 45),(R (R Z5728 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6606,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4935,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),(R (R Z5343 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2492 49),Z6000,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3427,(R (R (R Z6952 u44 44) u70 70) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,Z7503,(R u65 Z115 65)⟩,⟨(R Z1091 u81 81),(R (R Z5073 u20 20) u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1830,Z5476,Z1830,Z1830⟩,⟨Z2763,Z6228,Z2763,Z2763⟩⟩,⟨⟨Z354,(R (R Z4768 u20 20) u84 84),(R (R Z7713 u44 44) u108 108),Z354⟩,⟨Z1236,(R (R Z5168 u39 39) u103 103),Z1236,Z1236⟩,⟨Z2072,Z5621,Z2072,Z2072⟩,⟨Z2889,Z6472,Z2889,Z2889⟩⟩,⟨⟨Z510,Z4852,Z510,Z510⟩,⟨Z1408,Z5268,Z1408,Z1408⟩,⟨(R u109 Z2321 109),(R (R Z5763 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3233 u64 64),(R (R Z6644 u44 44) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4955,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u93 Z1536 93),(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2530 49),(R Z6050 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,(R Z7011 u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3855,(R (R Z7548 u44 44) u108 108),(R Z166 u20 20)⟩,⟨Z1139,Z5092,Z1139,Z1139⟩,⟨Z1867,Z5508,Z1867,Z1867⟩,⟨Z2786,Z6288,Z2786,Z2786⟩⟩,⟨⟨Z372,(R (R Z4788 u20 20) u84 84),(R (R Z7776 u44 44) u108 108),Z372⟩,⟨(R u93 Z1293 93),(R (R Z5196 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2133 u97 97),Z5661,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2979,Z6520,Z2979,Z2979⟩⟩,⟨⟨Z544,(R (R Z4879 u39 39) u103 103),Z544,Z544⟩,⟨(R u124 Z1443 124),Z5297,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2339 45),Z5816,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6756,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u16 Z784 16),Z4985,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1590 93),(R (R Z5386 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),(R Z6082 u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3575,(R (R Z7145 u44 44) u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3644,(R (R Z7274 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z926,Z5027,Z926,Z926⟩,⟨Z1749,Z5432,Z1749,Z1749⟩,⟨(R Z2649 u60 60),Z6132,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z261,(R (R Z4735 u20 20) u84 84),Z7639,Z261⟩,⟨Z1183,Z5126,Z1183,Z1183⟩,⟨Z1956,(R (R Z5543 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2846,Z6402,Z2846,Z2846⟩⟩,⟨⟨Z459,Z4814,(R (R Z7824 u44 44) u108 108),Z459⟩,⟨Z1350,(R (R Z5227 u39 39) u103 103),Z1350,Z1350⟩,⟨Z2229,Z5710,Z2229,Z2229⟩,⟨(R u124 Z3035 124),(R (R Z6576 u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4919,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1491 93),(R (R Z5327 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z5958,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3339,Z6859,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3756,(R (R Z7370 u44 44) u108 108),(R Z87 u70 70)⟩,⟨(R (R Z985 u81 81) u84 84),Z5058,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5457,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2714 113),Z6192,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z331,Z4754,(R (R Z7670 u44 44) u108 108),Z331⟩,⟨Z1210,Z5147,Z1210,Z1210⟩,⟨Z2047,Z5576,Z2047,Z2047⟩,⟨(R u128 Z2874 128),Z6440,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z498,Z4836,Z498,Z498⟩,⟨Z1383,(R (R Z5250 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u45 Z2305 45),Z5736,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6616,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4939 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z5348 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z6008,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,(R (R (R Z6975 u44 44) u70 70) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,Z7517,(R u65 Z125 65)⟩,⟨Z1108,(R (R Z5077 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1845,(R (R Z5481 u39 39) u103 103),Z1845,Z1845⟩,⟨Z2772,Z6246,Z2772,Z2772⟩⟩,⟨⟨Z359,Z4773,(R (R Z7734 u44 44) u108 108),Z359⟩,⟨(R Z1248 u84 84),Z5174,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2076,(R (R Z5626 u39 39) u103 103),Z2076,Z2076⟩,⟨(R u113 Z2933 113),Z6484,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z519,Z4858,Z519,Z519⟩,⟨Z1412,Z5279,Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R (R Z5790 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3242 128),Z6658,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z769,Z4960,Z769,Z769⟩,⟨(R u29 Z1555 29),(R (R Z5369 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R Z6058 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,(R Z7027 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z176,Z3873,(R (R Z7571 u44 44) u108 108),Z176⟩,⟨(R Z1145 u70 70),Z5100,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u109 Z1905 109),Z5520,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2802,Z6358,Z2802,Z2802⟩⟩,⟨⟨Z389,(R (R Z4792 u20 20) u84 84),(R (R Z7780 u44 44) u108 108),Z389⟩,⟨Z1309,(R (R Z5201 u20 20) u84 84),Z1309,Z1309⟩,⟨(R Z2158 u44 44),Z5674,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z2987 124),Z6536,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z548,Z4887,Z548,Z548⟩,⟨Z1451,Z5303,Z1451,Z1451⟩,⟨(R u109 Z2359 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z6760,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4994 u39 39) u103 103),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1595 93),(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2588 49),(R Z6090 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3589,Z7206,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,Z7234,(R u1 Z8 1)⟩,⟨(R u16 Z793 16),Z5006,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u128 Z1641 128),(R (R Z5399 u20 20) u84 84),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2603 113),Z6104,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3878,Z7601,(R Z188 u84 84)⟩,⟨Z1155,Z5108,Z1155,Z1155⟩,⟨Z1925,Z5526,Z1925,Z1925⟩,⟨Z2831,Z6368,Z2831,Z2831⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4799,(R (R Z7798 u44 44) u108 108),(R (R Z403 u70 70) u80 80)⟩,⟨Z1322,Z5208,Z1322,Z1322⟩,⟨Z2179,(R (R Z5681 u39 39) u103 103),Z2179,Z2179⟩,⟨Z2999,Z6546,Z2999,Z2999⟩⟩,⟨⟨Z557,Z4904,Z557,Z557⟩,⟨(R u29 Z1468 29),(R (R Z5314 u20 20) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2364 109),(R (R Z5833 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3318,Z6802,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R (R Z7325 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5034 u39 39) u103 103),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1756,Z5441,Z1756,Z1756⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6142 u44 44) u108 108),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z268,Z4740,(R (R Z7653 u44 44) u108 108),Z268⟩,⟨Z1195,Z5132,Z1195,Z1195⟩,⟨(R Z1973 u70 70),Z5557,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2856,Z6414,Z2856,Z2856⟩⟩,⟨⟨Z475,Z4819,Z475,Z475⟩,⟨Z1357,Z5234,Z1357,Z1357⟩,⟨(R Z2237 u108 108),Z5719,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3082 124),Z6588,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4924,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,Z5984,Z2435,Z2435⟩,⟨Z3357,(R (R Z6867 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R Z7379 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),(R (R Z5065 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,Z5463,Z1818,Z1818⟩,⟨Z2736,Z6202,Z2736,Z2736⟩⟩,⟨⟨Z347,Z4759,(R (R Z7690 u44 44) u108 108),Z347⟩,⟨Z1221,Z5159,Z1221,Z1221⟩,⟨(R Z2053 u39 39),(R (R Z5600 u39 39) u103 103),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2879,Z6458,Z2879,Z2879⟩⟩,⟨⟨Z503,Z4842,Z503,Z503⟩,⟨Z1394,(R (R Z5260 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z5748,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),(R (R Z6632 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5354 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,Z6024,Z2522,Z2522⟩,⟨Z3488,(R Z6987 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,(R (R Z7532 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1120,(R (R Z5084 u20 20) u84 84),Z1120,Z1120⟩,⟨Z1854,Z5488,Z1854,Z1854⟩,⟨Z2778,Z6260,Z2778,Z2778⟩⟩,⟨⟨Z365,Z4780,Z7743,Z365⟩,⟨(R Z1253 u84 84),Z5182,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2082,Z5652,Z2082,Z2082⟩,⟨Z2953,Z6500,Z2953,Z2953⟩⟩,⟨⟨Z531,Z4869,Z531,Z531⟩,⟨Z1425,(R (R Z5286 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u45 Z2331 45),Z5798,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3293 128),Z6680,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z776,Z4970,Z776,Z776⟩,⟨(R u29 Z1567 29),(R (R Z5375 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),(R Z6068 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3536,(R (R Z7100 u44 44) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R (R Z7258 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u16 Z797 16),Z5011,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1723,(R (R Z5417 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u113 Z2613 113),Z6116,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3882,(R (R Z7614 u44 44) u108 108),(R Z193 u84 84)⟩,⟨Z1172,Z5114,Z1172,Z1172⟩,⟨Z1936,Z5533,Z1936,Z1936⟩,⟨(R Z2837 u103 103),Z6380,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4804,Z7803,(R u1 Z408 1)⟩,⟨Z1335,(R (R Z5214 u39 39) u103 103),Z1335,Z1335⟩,⟨(R Z2184 u108 108),Z5687,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3021 u60 60),Z6556,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z562,Z4910,Z562,Z562⟩,⟨(R u93 Z1484 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),Z5848,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3326,(R (R Z6822 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z61,Z3708,Z7338,Z61⟩,⟨(R (R Z957 u17 17) u20 20),Z5043,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1761 u97 97),Z5448,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u124 Z2668 124),Z6154,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z308,Z4746,(R (R Z7660 u44 44) u108 108),Z308⟩,⟨Z1199,Z5139,Z1199,Z1199⟩,⟨Z2030,(R (R Z5562 u39 39) u103 103),Z2030,Z2030⟩,⟨(R Z2866 u64 64),(R (R Z6422 u44 44) u108 108),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z488,Z4825,Z488,Z488⟩,⟨Z1368,(R (R Z5239 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2241,(R (R Z5725 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6596,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z605,Z4930,Z605,Z605⟩,⟨Z1500,(R (R Z5340 u20 20) u84 84),Z1500,Z1500⟩,⟨(R (R Z2483 u80 80) u108 108),Z5994,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3375,(R (R (R Z6925 u44 44) u70 70) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,Z7492,(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z5069,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,(R (R Z5473 u39 39) u103 103),Z1824,Z1824⟩,⟨Z2754,Z6212,Z2754,Z2754⟩⟩,⟨⟨(R Z351 u103 103),Z4764,Z7706,(R Z351 u103 103)⟩,⟨Z1230,(R (R Z5165 u39 39) u103 103),Z1230,Z1230⟩,⟨Z2069,Z5607,Z2069,Z2069⟩,⟨(R u128 Z2884 128),(R (R Z6466 u44 44) u108 108),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z507,Z4849,Z507,Z507⟩,⟨Z1403,Z5264,Z1403,Z1403⟩,⟨(R u109 Z2318 109),Z5754,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3198 128),(R (R Z6638 u44 44) u108 108),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R (R Z4950 u20 20) u84 84),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u93 Z1533 93),(R (R Z5359 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),(R Z6038 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,(R Z7004 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z163,Z3830,(R (R Z7539 u44 44) u108 108),Z163⟩,⟨Z1132,Z5089,Z1132,Z1132⟩,⟨Z1863,Z5498,Z1863,Z1863⟩,⟨Z2783,Z6272,Z2783,Z2783⟩⟩,⟨⟨Z369,(R (R Z4785 u20 20) u84 84),(R (R Z7751 u44 44) u108 108),Z369⟩,⟨(R u93 Z1286 93),(R (R Z5193 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z5656,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2973 124),Z6512,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z541,(R (R Z4876 u39 39) u103 103),Z541,Z541⟩,⟨(R (R Z1439 u20 20) u60 60),Z5292,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2335 45),Z5805,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3298 128),(R Z6723 u70 70),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u16 Z781 16),Z4980,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1581 93),(R (R Z5381 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2574,(R (R (R Z6076 u44 44) u70 70) u108 108),Z2574,Z2574⟩,⟨Z3547,(R (R Z7121 u44 44) u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3639,Z7268,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5021 u39 39) u103 103),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1734 u33 33),(R (R Z5423 u39 39) u103 103),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2617 113),Z6124,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3886,(R (R Z7636 u44 44) u108 108),(R Z244 u70 70)⟩,⟨Z1180,(R (R Z5119 u39 39) u103 103),Z1180,Z1180⟩,⟨Z1947,Z5538,Z1947,Z1947⟩,⟨Z2841,Z6388,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),Z4811,(R (R Z7819 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1344,Z5221,Z1344,Z1344⟩,⟨Z2189,Z5704,Z2189,Z2189⟩,⟨(R u124 Z3032 124),Z6570,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4915,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1488 93),(R (R Z5323 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2398 45),Z5871,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3334,(R (R Z6841 u44 44) u108 108),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R (R Z7355 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z980,Z5053,Z980,Z980⟩,⟨(R (R Z1788 u33 33) u39 39),Z5454,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2682 49),Z6178,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z325 u39 39),Z4751,(R (R Z7667 u44 44) u108 108),(R Z325 u39 39)⟩,⟨Z1204,Z5143,Z1204,Z1204⟩,⟨Z2044,Z5568,Z2044,Z2044⟩,⟨(R u128 Z2871 128),Z6432,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z495,(R (R Z4830 u39 39) u103 103),Z495,Z495⟩,⟨Z1375,Z5246,Z1375,Z1375⟩,⟨(R u45 Z2300 45),(R (R Z5730 u39 39) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6608,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4936,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1504 29),(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z6002 u44 44) u108 108),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3451,(R Z6971 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3797,(R (R Z7505 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z5074 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1831,Z5477,Z1831,Z1831⟩,⟨Z2764,Z6238,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z355 16),Z4769,(R (R Z7714 u44 44) u108 108),(R u16 Z355 16)⟩,⟨Z1237,(R (R Z5170 u39 39) u103 103),Z1237,Z1237⟩,⟨Z2073,Z5623,Z2073,Z2073⟩,⟨(R u49 Z2895 49),Z6476,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z511,Z4854,Z511,Z511⟩,⟨Z1409,(R (R Z5269 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R (R Z5764 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),(R (R Z6646 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z724,Z4956,Z724,Z724⟩,⟨Z1552,(R (R Z5366 u20 20) u84 84),Z1552,Z1552⟩,⟨(R u49 Z2531 49),(R Z6052 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3501,(R (R (R Z7016 u44 44) u70 70) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3861,(R (R Z7549 u44 44) u108 108),(R Z167 u20 20)⟩,⟨(R Z1142 u70 70),Z5093,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R Z1868 u108 108),Z5512,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2787,Z6350,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4789 u20 20) u84 84),(R (R Z7777 u44 44) u108 108),(R u16 Z373 16)⟩,⟨(R u93 Z1299 93),(R (R Z5197 u20 20) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z5662,Z2136,Z2136⟩,⟨(R u124 Z2984 124),Z6524,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z545,(R (R Z4881 u39 39) u103 103),Z545,Z545⟩,⟨Z1445,Z5299,Z1445,Z1445⟩,⟨(R u109 Z2356 109),(R (R Z5817 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z6757 u44 44) u108 108),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u16 Z785 16),Z4987,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1591 93),(R (R Z5388 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),(R Z6084 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3581,(R (R Z7152 u44 44) u108 108),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3645,(R (R Z7276 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z927,Z5028,Z927,Z927⟩,⟨Z1751,Z5434,Z1751,Z1751⟩,⟨(R (R Z2650 u20 20) u60 60),Z6134,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z262,Z4736,Z7643,Z262⟩,⟨Z1184,Z5127,Z1184,Z1184⟩,⟨Z1962,(R (R Z5551 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2847,Z6404,Z2847,Z2847⟩⟩,⟨⟨Z460,Z4815,(R (R Z7825 u44 44) u108 108),Z460⟩,⟨Z1353,Z5228,Z1353,Z1353⟩,⟨Z2230,Z5715,Z2230,Z2230⟩,⟨Z3038,Z6578,Z3038,Z3038⟩⟩,⟨⟨Z573,Z4920,Z573,Z573⟩,⟨(R u93 Z1492 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),Z5974,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3351,(R (R Z6863 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7371,Z88⟩,⟨(R (R Z986 u81 81) u84 84),Z5059,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5458,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2719 113),Z6194,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z332,Z4755,(R (R Z7671 u44 44) u108 108),Z332⟩,⟨Z1211,Z5148,Z1211,Z1211⟩,⟨Z2048,Z5582,Z2048,Z2048⟩,⟨(R u128 Z2875 128),Z6444,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z499,Z4837,Z499,Z499⟩,⟨Z1384,Z5251,Z1384,Z1384⟩,⟨(R u45 Z2306 45),Z5737,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6618,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4940 u20 20) u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z5350 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),Z6012,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3458,(R Z6976 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,Z7518,(R u65 Z126 65)⟩,⟨Z1111,(R (R Z5078 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1847,(R (R Z5482 u39 39) u103 103),Z1847,Z1847⟩,⟨Z2773,Z6248,Z2773,Z2773⟩⟩,⟨⟨(R u16 Z361 16),Z4775,Z7735,(R u16 Z361 16)⟩,⟨(R Z1249 u84 84),Z5176,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2077 u103 103),(R (R Z5628 u39 39) u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u113 Z2934 113),Z6488,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z522,Z4859,Z522,Z522⟩,⟨Z1413,Z5281,Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R (R Z5792 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3246 128),Z6660,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4962,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5371 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),(R Z6060 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3527,Z7082,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z178,Z3874,(R (R Z7581 u44 44) u108 108),Z178⟩,⟨(R Z1146 u70 70),Z5101,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z1906 109),Z5521,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2810 u39 39),Z6360,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z398,(R (R Z4793 u20 20) u84 84),Z7783,Z398⟩,⟨Z1311,(R (R Z5202 u20 20) u84 84),Z1311,Z1311⟩,⟨(R Z2159 u44 44),Z5676,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z2988 124),Z6538,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z550,Z4888,Z550,Z550⟩,⟨(R u124 Z1452 124),Z5308,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2360 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6762,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u16 Z789 16),Z4998,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1604,(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),Z1604,Z1604⟩,⟨(R u49 Z2589 49),(R Z6092 u70 70),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3591,(R (R Z7208 u44 44) u108 108),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32959 ok32959)
