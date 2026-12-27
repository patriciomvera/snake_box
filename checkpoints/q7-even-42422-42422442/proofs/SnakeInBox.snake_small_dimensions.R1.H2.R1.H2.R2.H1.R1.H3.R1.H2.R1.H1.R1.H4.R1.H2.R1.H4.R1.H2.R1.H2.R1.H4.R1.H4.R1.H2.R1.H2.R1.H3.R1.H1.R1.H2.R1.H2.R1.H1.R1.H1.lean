import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s18549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371765740242601426990) (lf 57349) (lf 57349)) (node (lf 16308920467) (lf 8560226089090658467876) (lf 16308920467) (lf 16308920467)) (lf 134704470319301) (lf 13724904574675183108148)) (node (node (lf 13624270987) (lf 828753601303609382) (lf 13624270987) (lf 13624270987)) (node (lf 516157) (lf 7969930297422576746566) (lf 516157) (lf 516157)) (lf 2056395) (lf 3482023)) (node (node (lf 117110136283269) (lf 8707601867903835865096) (lf 117110136283269) (lf 117110136283269)) (lf 125908377247941) (lf 7315693605) (lf 3318163)) (node (node (lf 126456052433063) (lf 7305739393590442262542) (lf 126456052433063) (lf 126456052433063)) (lf 15772246155) (lf 139104127639725) (lf 95668115193886))) (node (node (node (lf 4630814725) (lf 1130493675550572552) (lf 4630814725) (lf 4630814725)) (node (lf 134702591025301) (lf 8560118003799113007142) (lf 134702591025301) (lf 134702591025301)) (lf 52232775720983) (lf 69826975260759)) (node (node (lf 112711552966797) (lf 1130517868833275972) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466523) (lf 9076870070726705397868) (lf 1466523) (lf 1466523)) (lf 14832804045) (lf 3473695)) (node (node (lf 118208171532423) (lf 7305793433487435923464) (lf 118208171532423) (lf 118208171532423)) (lf 1035945575462789254) (lf 7047274567) (lf 3309929)) (node (node (lf 11611234443) (lf 9002839851673342902292) (lf 11611234443) (lf 11611234443)) (lf 121509793800333) (lf 69826572574767) (lf 138550143057966))) (node (node (node (lf 2617368583) (lf 1130538755527983112) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407855638) (lf 9002893914660080746552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 9076770979996205891734) (lf 1040507)) (node (node (lf 95667109314694) (lf 1130533262801600592) (lf 95667109314694) (lf 95667109314694)) (lf 16980091061) (lf 15101321375) (lf 3424567)) (node (node (lf 10478164998020038606860) (lf 9003056017858387312648) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 57730333745221) (lf 16577781927) (lf 3277173)) (node (node (lf 15906218149) (lf 7969876227838769135638) (lf 15906218149) (lf 15906218149)) (lf 6510223437) (lf 62129856913489) (lf 1638472))) (node (node (node (lf 73735) (lf 1130534357884059662) (lf 73735) (lf 73735)) (node (lf 135801968320663) (lf 8707908139066776682552) (lf 135801968320663) (lf 135801968320663)) (lf 123159866671304) (lf 9408965512754617893054)) (node (node (lf 14161207443) (lf 7969624018563054534664) (lf 14161207443) (lf 14161207443)) (lf 17114325167) (lf 942183) (lf 3260743)) (node (node (lf 1835164) (lf 6051207674188580175886) (lf 1835164) (lf 1835164)) (lf 119311039013061) (lf 16040960235) (lf 3359103)) (node (node (lf 12819226767) (lf 7969822192339821985828) (lf 12819226767) (lf 12819226767)) (lf 131956429430984) (lf 1974505) (lf 138554572243056)))) (node (node (node (node (lf 1138821) (lf 9298113888429124780108) (lf 1138821) (lf 1138821)) (node (lf 64325255864357) (lf 9076734923155465437220) (lf 64325255864357) (lf 64325255864357)) (lf 134704738771093) (lf 134706483601589)) (node (node (lf 42333143932939) (lf 1130517866820010022) (lf 42333143932939) (lf 42333143932939)) (node (lf 516139) (lf 9076861042636729712710) (lf 516139) (lf 516139)) (lf 6510321741) (lf 3457297)) (node (node (lf 954862087049461892) (lf 7674593206973476683784) (lf 954862087049461892) (lf 954862087049461892)) (lf 1026932878649892996) (lf 16443580645) (lf 3490145)) (node (node (lf 3825524773) (lf 9002839848374808018958) (lf 3825524773) (lf 3825524773)) (lf 44535388872717) (lf 139104396091597) (lf 1294366))) (node (node (node (lf 13221568645) (lf 1130504670667014152) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424759972) (lf 8707745999584586399782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 65426780905495) (lf 140204310421687)) (node (node (lf 918828892453707914) (lf 1130534361507938372) (lf 918828892453707914) (lf 918828892453707914)) (lf 9224227824150015983770) (lf 14832738461) (lf 3162407)) (node (node (lf 963857191810515078) (lf 8707745983091911983112) (lf 963857191810515078) (lf 963857191810515078)) (lf 48933166964805) (lf 7449927719) (lf 3309933)) (node (node (lf 1053937981860438154) (lf 6789140491931134230550) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 8707800064226900869260) (lf 110621361578709332567834670) (lf 131953475846196))) (node (node (node (lf 4765048839) (lf 1130512367516958732) (lf 4765048839) (lf 4765048839)) (node (lf 101717107957911) (lf 8707755016679445807160) (lf 101717107957911) (lf 101717107957911)) (lf 53332287348821) (lf 2056427)) (node (node (lf 5435940877) (lf 1044953871208480856) (lf 5435940877) (lf 5435940877)) (lf 516151) (lf 1843297) (lf 3408193)) (node (node (lf 14832345229) (lf 6051171644292049518604) (lf 14832345229) (lf 14832345229)) (lf 48933703852041) (lf 7047258185) (lf 3252619)) (node (node (lf 103915460010125) (lf 8707908120375079010326) (lf 103915460010125) (lf 103915460010125)) (lf 7584096337) (lf 132507192107241) (lf 1671244))) (node (node (node (lf 109960357789828) (lf 1130531059885998102) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076626847213796245654) (lf 9076861034940148318264) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 104576584825608356753915930) (lf 16980517089)) (node (node (lf 46732801122323) (lf 6789041405042750504968) (lf 46732801122323) (lf 46732801122323)) (lf 21475344444) (lf 1925349) (lf 3359055)) (node (node (lf 125905692565637) (lf 6125057700878335901710) (lf 125905692565637) (lf 125905692565637)) (lf 128107132035209) (lf 16040943787) (lf 3506559)) (node (node (lf 131403384938639) (lf 9002839860469435924516) (lf 131403384938639) (lf 131403384938639)) (lf 16309199059) (lf 7986913395) (lf 139654889193596)))) (node (node (node (node (lf 1204363) (lf 131955623329876) (lf 1204363) (lf 1204363)) (node (lf 99517816152213) (lf 8707908128071660404772) (lf 99517816152213) (lf 99517816152213)) (lf 9003002018649834406084) (lf 134705544077493)) (node (node (lf 42334217805837) (lf 1130533259983028262) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564861) (lf 9076770976141740277840) (lf 1564861) (lf 1564861)) (lf 6241820701) (lf 3277077)) (node (node (lf 10256632915856606773254) (lf 9002758780282980319240) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12027736550504451858438) (lf 15906676933) (lf 3195235)) (node (node (lf 7046897703) (lf 8707800029585975410702) (lf 7046897703) (lf 7046897703)) (lf 114912724082885) (lf 139104127590573) (lf 100067101294636))) (node (node (node (lf 11074183301) (lf 1130517864806744072) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424645268) (lf 8560226090190170095654) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 119311441649815) (lf 140204310192311)) (node (node (lf 253967) (lf 1130533262130511942) (lf 253967) (lf 253967)) (lf 1024061) (lf 8523620447) (lf 3326247)) (node (node (lf 237595) (lf 7969930263337716285448) (lf 237595) (lf 237595)) (lf 57729796874311) (lf 16040927463) (lf 3309935)) (node (node (lf 11068532865973856059428) (lf 6789149499130388987926) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 7449747527) (lf 140203773485231) (lf 109963377180726))) (node (node (node (lf 13355786375) (lf 1130534357749841932) (lf 13355786375) (lf 13355786375)) (node (lf 135802505339063) (lf 7969930289725995352120) (lf 135802505339063) (lf 135802505339063)) (lf 1549291054346977352) (lf 16980549821)) (node (node (lf 149538950201352) (lf 1130534363923857512) (lf 149538950201352) (lf 149538950201352)) (lf 8523341879) (lf 1585320401457315920) (lf 3547567)) (node (node (lf 10671546511) (lf 7674584201973245181964) (lf 10671546511) (lf 10671546511)) (lf 119310502125765) (lf 132506789388489) (lf 3449251)) (node (node (lf 61026049777679) (lf 7674593222366639472676) (lf 61026049777679) (lf 61026049777679)) (lf 6510223437) (lf 16175194321) (lf 138552693194836))) (node (node (node (lf 1138699) (lf 891802896575283236) (lf 1138699) (lf 1138699)) (node (lf 3825655861) (lf 9076689904751377694788) (lf 3825655861) (lf 3825655861)) (lf 2056413) (lf 17047617760)) (node (node (lf 10182981059645083369476) (lf 6124994647185017716744) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 11953940565911115726917) (lf 1990891) (lf 3178841)) (node (node (lf 125356406513796) (lf 7674584203072756809742) (lf 125356406513796) (lf 125356406513796)) (lf 8560226109437932765320) (lf 68727060930605) (lf 100066027552796)) (node (node (lf 1966254) (lf 7674737337554715590692) (lf 1966254) (lf 1966254)) (lf 1089988771796639890) (lf 16577880275) (lf 116558836432926)))) (node (node (node (node (lf 4630585349) (lf 1130481580922486792) (lf 4630585349) (lf 4630585349)) (node (lf 103916265447573) (lf 9076861023945032040484) (lf 103916265447573) (lf 103916265447573)) (lf 9003002017000365523092) (lf 1103514964915290292)) (node (node (lf 112711552835723) (lf 1130512370469748792) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564851) (lf 8707908156658962727000) (lf 1564851) (lf 1564851)) (lf 15101305045) (lf 3326231)) (node (node (lf 100615985488019) (lf 8560117987306438590472) (lf 100615985488019) (lf 100615985488019)) (lf 127008023044231) (lf 15369543845) (lf 3342691)) (node (node (lf 7046733833) (lf 9076861011850404134926) (lf 7046733833) (lf 7046733833)) (lf 130305886871693) (lf 9298240007368016167084) (lf 139649520484396))) (node (node (node (lf 1543577607) (lf 1130531058946473992) (lf 1543577607) (lf 1543577607)) (node (lf 30239992635415) (lf 8707908129171172032550) (lf 30239992635415) (lf 30239992635415)) (lf 135804116066455) (lf 1144050111280234678)) (node (node (lf 96217938911371) (lf 972891879123910736) (lf 96217938911371) (lf 96217938911371)) (lf 8389107757) (lf 778271) (lf 3359023)) (node (node (lf 1269907) (lf 8560262102494514708488) (lf 1269907) (lf 1269907)) (lf 57729259986953) (lf 16577847527) (lf 3482023)) (node (node (lf 15906218155) (lf 8560117995003019984918) (lf 15906218155) (lf 15906218155)) (lf 12322920488879407054918) (lf 1144045712696983726) (lf 1490998))) (node (node (node (lf 11208417415) (lf 1130512367651176462) (lf 11208417415) (lf 11208417415)) (node (lf 100617327796375) (lf 9002947957855609290808) (lf 100617327796375) (lf 100617327796375)) (lf 123709622509769) (lf 14093884496544902398014)) (node (node (lf 10134659219) (lf 1130538762238869612) (lf 10134659219) (lf 10134659219)) (lf 12819292335) (lf 15101272273) (lf 3260741)) (node (node (lf 8191210140077751713934) (lf 8707836057283482812428) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 114912455614601) (lf 128108541542600) (lf 3416479)) (node (node (lf 16040452267) (lf 8781397866791225835556) (lf 16040452267) (lf 16040452267)) (lf 123709085556937) (lf 16175177961) (lf 1835104))) (node (node (node (lf 9597722763) (lf 936838890701586468) (lf 9597722763) (lf 9597722763)) (node (lf 12416630964) (lf 8560262135479863541828) (lf 12416630964) (lf 12416630964)) (lf 2056415) (lf 3195139)) (node (node (lf 117110136283283) (lf 6789140484234552836104) (lf 117110136283283) (lf 117110136283283)) (lf 117111747322053) (lf 7852597349) (lf 3342681)) (node (node (lf 127005875364007) (lf 8781388847497343172622) (lf 127005875364007) (lf 127005875364007)) (lf 1663051) (lf 110016382146554406048989228) (lf 1277980)) (node (node (lf 12148170899) (lf 8781541981979301953572) (lf 12148170899) (lf 12148170899)) (lf 64327403610133) (lf 2007157) (lf 112161729380396))))) (node (node (node (node (node (lf 155653) (lf 116560312827956) (lf 155653) (lf 155653)) (node (lf 1089971177462849682) (lf 8707800041680603316260) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 117112149942421) (lf 13724936101521842143284)) (node (node (lf 7453250302387237781643) (lf 1130504672680280102) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 499755) (lf 8560226107782356140102) (lf 499755) (lf 499755)) (lf 1663131) (lf 3514795)) (node (node (lf 810733704834072708) (lf 9002749773083725561864) (lf 810733704834072708) (lf 810733704834072708)) (lf 117111747289221) (lf 7852564549) (lf 3375457)) (node (node (lf 126455515504774) (lf 7674674275065304383502) (lf 126455515504774) (lf 126455515504774)) (lf 128656552321162) (lf 130307900154029) (lf 100066161770526))) (node (node (node (lf 9463472261) (lf 747682759421771784) (lf 9463472261) (lf 9463472261)) (node (lf 103915996881045) (lf 8707691956389057855526) (lf 103915996881045) (lf 103915996881045)) (lf 65426915254343) (lf 69826975031351)) (node (node (lf 774704907278172292) (lf 1130522266879852612) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 2056371) (lf 9076897092324469669996) (lf 2056371) (lf 2056371)) (lf 16980353237) (lf 3490079)) (node (node (lf 118209782210711) (lf 7674728314962298044424) (lf 118209782210711) (lf 118209782210711)) (lf 126458200121478) (lf 7047274535) (lf 3195245)) (node (node (lf 15772000427) (lf 8707908119275567382548) (lf 15772000427) (lf 15772000427)) (lf 130305886822541) (lf 7584210991) (lf 139649654702126))) (node (node (node (lf 4764852231) (lf 1130484879725854732) (lf 4764852231) (lf 4764852231)) (node (lf 93696104703966975552176150) (lf 7674737348549831868472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 9076798002144061472918) (lf 2072827)) (node (node (lf 95668115988618) (lf 1130534362313244752) (lf 95668115988618) (lf 95668115988618)) (lf 12684992669) (lf 17114587351) (lf 3522875)) (node (node (lf 10537312397) (lf 9076842994153359736840) (lf 10537312397) (lf 10537312397)) (lf 48933166948361) (lf 15503777959) (lf 3309941)) (node (node (lf 12684992653) (lf 9076680872263355498518) (lf 12684992653) (lf 12684992653)) (lf 7583965261) (lf 62129722695761) (lf 139651399532616))) (node (node (node (lf 73733) (lf 1130537656418992142) (lf 73733) (lf 73733)) (node (lf 7010591510958326464662) (lf 8781695115361749106744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 778333) (lf 17114833137)) (node (node (lf 14161436819) (lf 8559919828922833928200) (lf 14161436819) (lf 14161436819)) (lf 17114325151) (lf 942187) (lf 3293511)) (node (node (lf 10773348927599370608644) (lf 7305586271203111387150) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 119310502109321) (lf 15906726091) (lf 3383707)) (node (node (lf 16040583343) (lf 8560118002699601379364) (lf 16040583343) (lf 16040583343)) (lf 1728595) (lf 16175145169) (lf 139654083887216)))) (node (node (node (node (lf 1204357) (lf 131955086458956) (lf 1204357) (lf 1204357)) (node (lf 64325255864341) (lf 8560262117887677497380) (lf 64325255864341) (lf 64325255864341)) (lf 134705007206597) (lf 139104664461525)) (node (node (lf 3020136461) (lf 1130522264866586662) (lf 3020136461) (lf 3020136461)) (node (lf 516123) (lf 8560262142076933308496) (lf 516123) (lf 516123)) (lf 8389402717) (lf 3490065)) (node (node (lf 954862087519248516) (lf 7969741112153366380552) (lf 954862087519248516) (lf 954862087519248516)) (lf 1026937276696404100) (lf 15638241477) (lf 3514795)) (node (node (lf 2617548809) (lf 7969885230639977381902) (lf 2617548809) (lf 2617548809)) (lf 59928820162573) (lf 139104396091565) (lf 138549069316126))) (node (node (node (lf 10000375941) (lf 1130511267736879112) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759956) (lf 7674737338654227218470) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 119311441748167) (lf 135805995245751)) (node (node (lf 918828892453707908) (lf 1130517868967493702) (lf 918828892453707908) (lf 918828892453707908)) (lf 499765) (lf 16980353181) (lf 3211559)) (node (node (lf 963870386419851410) (lf 7674737322161552801800) (lf 963870386419851410) (lf 963870386419851410)) (lf 57729259987013) (lf 7986798663) (lf 3342701)) (node (node (lf 1417261) (lf 7305649325995941199894) (lf 1417261) (lf 1417261)) (lf 8707854109071898132620) (lf 132507192090799) (lf 1474612))) (node (node (node (lf 9597689991) (lf 1130517865075179532) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669491) (lf 8781541992974418231352) (lf 135802102669491) (lf 135802102669491)) (lf 53332287348809) (lf 14020088513050675216444)) (node (node (lf 5435940873) (lf 1130531064315183192) (lf 5435940873) (lf 5435940873)) (lf 516143) (lf 12986944728738600517712) (lf 3440961)) (node (node (lf 8117414155484147122316) (lf 6789041407241773760524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 57729796874249) (lf 7584161865) (lf 3277175)) (node (node (lf 130303739076749) (lf 9076861016248450646038) (lf 130303739076749) (lf 130303739076749)) (lf 794705) (lf 16175194349) (lf 138552156323916))) (node (node (node (lf 109960357789828) (lf 747687708499165220) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 7674737355146901635140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1827037) (lf 139654890127584)) (node (node (lf 46732801187861) (lf 8559928836122088685576) (lf 46732801187861) (lf 46732801187861)) (lf 21475344440) (lf 1990885) (lf 3457359)) (node (node (lf 98967590576260) (lf 6789140487533087719438) (lf 98967590576260) (lf 98967590576260)) (lf 128107668906121) (lf 9224444023324234301610) (lf 86871887822876)) (node (node (lf 8781505959233624260750) (lf 7305793448880598712356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14295916691) (lf 16577896691) (lf 94568603549726)))) (node (node (node (node (lf 80273610948740) (lf 139652204838996) (lf 80273610948740) (lf 80273610948740)) (node (lf 134702322573477) (lf 8781695104366632828964) (lf 134702322573477) (lf 134702322573477)) (lf 8117540287063797563540) (lf 1135041812513980628)) (node (node (lf 81000834017453136196747268) (lf 1130534359494672422) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1548467) (lf 9076843033735778336848) (lf 1548467) (lf 1548467)) (lf 8389369933) (lf 3162391)) (node (node (lf 10256777031044682629126) (lf 9076545756577952743432) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 127008023060679) (lf 15906676901) (lf 3228003)) (node (node (lf 7046750217) (lf 8781623034677966864398) (lf 7046750217) (lf 7046750217)) (lf 130306155323595) (lf 130307497500845) (lf 131952938975276))) (node (node (node (lf 13221666949) (lf 972862740790706184) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 8707800042780114944038) (lf 1499191) (lf 1499191)) (lf 135804116164807) (lf 135805189939383)) (node (node (lf 385039) (lf 1130534361642156102) (lf 385039) (lf 385039)) (lf 4094074909) (lf 778327) (lf 3391789)) (node (node (lf 253979) (lf 8560226073697495678984) (lf 253979) (lf 253979)) (lf 44535120453641) (lf 16577798375) (lf 3342703)) (node (node (lf 11068532865973856059404) (lf 8560036930209727168534) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 5436399631) (lf 140203773452463) (lf 112162400469046))) (node (node (node (lf 10134610055) (lf 738675560569667598) (lf 10134610055) (lf 10134610055)) (node (lf 101717107859607) (lf 8560226100085774745656) (lf 101717107859607) (lf 101717107859607)) (lf 1549291054346960968) (lf 139104664527069)) (node (node (lf 149538950184968) (lf 1130534364192292972) (lf 149538950184968) (lf 149538950184968)) (lf 4228243487) (lf 1585320401323098192) (lf 3178821)) (node (node (lf 12819095703) (lf 7674674273965792755724) (lf 12819095703) (lf 12819095703)) (lf 128106595147973) (lf 1080992019110461640) (lf 3187075)) (node (node (lf 11142328850567594852366) (lf 7969741127546529169444) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 7583965261) (lf 1974511) (lf 139652204838996))) (node (node (node (lf 1006739467) (lf 1130512369127571492) (lf 1006739467) (lf 1006739467)) (node (lf 466999) (lf 7969930296323065118788) (lf 466999) (lf 466999)) (lf 1810587) (lf 16913400032)) (node (node (lf 10182981059645553156100) (lf 8559964864919107715080) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 11953868503918762827780) (lf 133056612319460) (lf 3211609)) (node (node (lf 1368103) (lf 7969732108252646506510) (lf 1368103) (lf 1368103)) (lf 8560262138234951729288) (lf 62129722466349) (lf 109961632350236)) (node (node (lf 1966252) (lf 7969885242734605287460) (lf 1966252) (lf 1966252)) (lf 1744981) (lf 16577880243) (lf 138549069316126)))) (node (node (node (node (lf 2483134469) (lf 1130484879457419272) (lf 2483134469) (lf 2483134469)) (node (lf 134702859493557) (lf 7305739406784581795878) (lf 134702859493557) (lf 134702859493557)) (lf 9003002018649834291348) (lf 9298262528114529304756)) (node (node (lf 95118293049477) (lf 1130517868027969592) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564843) (lf 9076861052532334362712) (lf 1564843) (lf 1564843)) (lf 15101305037) (lf 3391773)) (node (node (lf 118208171532435) (lf 8707691939896383438856) (lf 118208171532435) (lf 118208171532435)) (lf 126458200129735) (lf 1892455) (lf 3178857)) (node (node (lf 7046897673) (lf 7305649324896429572116) (lf 7046897673) (lf 7046897673)) (lf 130306155323589) (lf 9298226494919463764140) (lf 112161863598126))) (node (node (node (lf 2617319431) (lf 1130533257969762312) (lf 2617319431) (lf 2617319431)) (node (lf 34638307581975) (lf 9003056034351061729318) (lf 34638307581975) (lf 34638307581975)) (lf 9076798002144061571270) (lf 1112522164304265398)) (node (node (lf 96217938911367) (lf 1130522267685158992) (lf 96217938911367) (lf 96217938911367)) (lf 8389107741) (lf 8523603999) (lf 3457327)) (node (node (lf 1269899) (lf 8707836055084459556872) (lf 1269899) (lf 1269899)) (lf 48933703852101) (lf 16040911047) (lf 3506545)) (node (node (lf 95119232770189) (lf 9002839852772854530070) (lf 95119232770189) (lf 95119232770189)) (lf 12322848423588385046542) (lf 1974385) (lf 139650191573046))) (node (node (node (lf 13355901063) (lf 1130517865209397262) (lf 13355901063) (lf 13355901063)) (node (lf 135801968418983) (lf 8560262128882793775160) (lf 135801968418983) (lf 135801968418983)) (lf 123709622493385) (lf 14093884496544365527102)) (node (node (lf 12013707411) (lf 1130537662861443182) (lf 12013707411) (lf 12013707411)) (lf 12819292319) (lf 1843417) (lf 3293509)) (node (node (lf 15100797085) (lf 8707908114877520871436) (lf 15100797085) (lf 15100797085)) (lf 128107668906183) (lf 131957033582792) (lf 3473789)) (node (node (lf 12819226791) (lf 9002758795676143108132) (lf 12819226791) (lf 12819226791)) (lf 132505178579145) (lf 1974509) (lf 138553498501216))) (node (node (node (lf 11476770955) (lf 1130517866685792292) (lf 11476770955) (lf 11476770955)) (node (lf 12416630964) (lf 8707836088069808390212) (lf 12416630964) (lf 12416630964)) (lf 1728715) (lf 3219847)) (node (node (lf 99516339626117) (lf 7674584199774221926408) (lf 99516339626117) (lf 99516339626117)) (lf 125907840344261) (lf 7047258181) (lf 3359067)) (node (node (lf 127005338427527) (lf 9076536752677232869390) (lf 127005338427527) (lf 127005338427527)) (lf 630859) (lf 132507057873101) (lf 138548935098396)) (node (node (lf 16308936883) (lf 9002902910864219226148) (lf 16308936883) (lf 16308936883)) (lf 64327135043605) (lf 68727329415253) (lf 131952938975276))))) (node (node (node (node (node (lf 1161938600137375748) (lf 8855355999663247949896) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1482805) (lf 8781587017975575740452) (lf 1482805) (lf 1482805)) (lf 134704738771141) (lf 139104664576213)) (node (node (lf 1155085) (lf 1130511269750145062) (lf 1155085) (lf 1155085)) (node (lf 499739) (lf 8560262136579375169606) (lf 499739) (lf 499739)) (lf 9224371956932425629850) (lf 3547567)) (node (node (lf 954848892909928580) (lf 9076536749378697986056) (lf 954848892909928580) (lf 954848892909928580)) (lf 1026937276964864197) (lf 6778560549) (lf 3408225)) (node (node (lf 126456052375686) (lf 8560117990604973473806) (lf 126456052375686) (lf 126456052375686)) (lf 1679437) (lf 132507057823949) (lf 112160789856286))) (node (node (node (lf 10000343173) (lf 1130494775062216712) (lf 10000343173) (lf 10000343173)) (node (lf 134702322458773) (lf 8781478932684030279718) (lf 134702322458773) (lf 134702322458773)) (lf 48934106488855) (lf 13798700558169410289718)) (node (node (lf 918820095354028164) (lf 1130531062973005892) (lf 918820095354028164) (lf 918820095354028164)) (lf 2056363) (lf 14832803997) (lf 3309861)) (node (node (lf 118209782145159) (lf 7969876220142187741192) (lf 118209782145159) (lf 118209782145159)) (lf 1646665) (lf 7986864231) (lf 3244397)) (node (node (lf 11745452171) (lf 9076861015148939018260) (lf 11745452171) (lf 11745452171)) (lf 8707854109071898132676) (lf 8523735147) (lf 109963242962996))) (node (node (node (lf 2617434119) (lf 1130494775330652172) (lf 2617434119) (lf 2617434119)) (node (lf 93696104730989123407757334) (lf 7969885253729721565240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 9076798001593970114710) (lf 2089211)) (node (node (lf 95668115988614) (lf 1130537660848177232) (lf 95668115988614) (lf 95668115988614)) (lf 16980091053) (lf 14967038111) (lf 3350935)) (node (node (lf 12684861589) (lf 8781713103371979554824) (lf 12684861589) (lf 12684861589)) (lf 57729259970569) (lf 9076870068535266164902) (lf 3162487)) (node (node (lf 15906349229) (lf 7969930271034297679894) (lf 15906349229) (lf 15906349229)) (lf 663629) (lf 1657386792662171728) (lf 116561923440716))) (node (node (node (lf 4899020805) (lf 1130517865612050452) (lf 4899020805) (lf 4899020805)) (node (lf 9076653869361651925158) (lf 9003056044246666379320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761931) (lf 17114833121)) (node (node (lf 7748434236364146507923) (lf 6051171642093026263048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 175926021685304) (lf 1594336947366314084) (lf 3342663)) (node (node (lf 99517413499013) (lf 7969669057857863204878) (lf 99517413499013) (lf 99517413499013)) (lf 128106595131529) (lf 15906726059) (lf 3441023)) (node (node (lf 16040452239) (lf 8707691955289546227748) (lf 16040452239) (lf 16040452239)) (lf 5839167571) (lf 1974481) (lf 2064508)))) (node (node (node (node (lf 1138823) (lf 138552156323916) (lf 1138823) (lf 1138823)) (node (lf 101716973740197) (lf 8707836070477622345764) (lf 101716973740197) (lf 101716973740197)) (lf 121510330671253) (lf 139104664461493)) (node (node (lf 5167620109) (lf 1044926383417786406) (lf 5167620109) (lf 5167620109)) (node (lf 1007679) (lf 8707836094666878156880) (lf 1007679) (lf 1007679)) (lf 6510321693) (lf 3522833)) (node (node (lf 1237015) (lf 8560036922513145774088) (lf 1237015) (lf 1237015)) (lf 1026937276964839556) (lf 15638241445) (lf 3539297)) (node (node (lf 7046750245) (lf 9076689875064563744782) (lf 7046750245) (lf 7046750245)) (lf 59928551661581) (lf 132507057627309) (lf 139648580960286))) (node (node (node (lf 11074117765) (lf 1130512367248523272) (lf 11074117765) (lf 11074117765)) (node (lf 9002839869819446395028) (lf 8560181054193896308774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 122610110881991) (lf 140204310323415)) (node (node (lf 1171471) (lf 1130522267014070342) (lf 1171471) (lf 1171471)) (lf 499757) (lf 6510338135) (lf 3260711)) (node (node (lf 963870385950048390) (lf 7969885227341442498568) (lf 963870385950048390) (lf 963870385950048390)) (lf 40136939708425) (lf 7986798631) (lf 3211631)) (node (node (lf 59926403915789) (lf 7674584207470803320854) (lf 59926403915789) (lf 59926403915789)) (lf 8707854107422429315212) (lf 132507192058031) (lf 138550545711156))) (node (node (node (lf 10134560903) (lf 1130531059214909452) (lf 10134560903) (lf 10134560903)) (node (lf 105015777091751) (lf 9002902921859335503928) (lf 105015777091751) (lf 105015777091751)) (lf 12691792317210438565960) (lf 14020088513050138345532)) (node (node (lf 5435924489) (lf 1130533263338471512) (lf 5435924489) (lf 5435924489)) (lf 516127) (lf 1585320401457348696) (lf 3506497)) (node (node (lf 1302559) (lf 7231862344203410636812) (lf 1302559) (lf 1302559)) (lf 57730333745161) (lf 13282160193960349040712) (lf 3309943)) (node (node (lf 8707709974640019669132) (lf 6789149506826970382372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 925777) (lf 16175194345) (lf 139651667968076))) (node (node (node (lf 13422895238) (lf 1130494776941264932) (lf 13422895238) (lf 13422895238)) (node (lf 9076653868811560468630) (lf 7969885260326791331908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810643) (lf 17047716080)) (node (node (lf 10182981046450943836164) (lf 8707502788712033533960) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 21475328056) (lf 1925351) (lf 3539279)) (node (node (lf 125356406571173) (lf 7231862345302922264590) (lf 125356406571173) (lf 125356406571173)) (lf 8560262142083443769540) (lf 1941613) (lf 94568469331996)) (node (node (lf 16174669997) (lf 7674728330355460833316) (lf 16174669997) (lf 16174669997)) (lf 16309215443) (lf 16443662547) (lf 95668115193886)))) (node (node (node (node (lf 1089541) (lf 138554572243056) (lf 1089541) (lf 1089541)) (node (lf 134702322573461) (lf 9003056033251550101540) (lf 134702322573461) (lf 134702322573461)) (lf 9003002018649834406036) (lf 1135041812513980596)) (node (node (lf 95118293049483) (lf 1130537658029604902) (lf 95118293049483) (lf 95118293049483)) (node (lf 1548459) (lf 8781713142954398154832) (lf 1548459) (lf 1548459)) (lf 6241755165) (lf 3211543)) (node (node (lf 10256777044238822162438) (lf 7305739390291907379208) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 118210990497927) (lf 16443547845) (lf 3260771)) (node (node (lf 3825508361) (lf 9076770939857856561166) (lf 3825508361) (lf 3825508361)) (lf 130305886871749) (lf 139104127393965) (lf 1409068))) (node (node (node (lf 13221798021) (lf 1130522262853320712) (lf 13221798021) (lf 13221798021)) (node (lf 31339772698647) (lf 8560262118987189125158) (lf 31339772698647) (lf 31339772698647)) (lf 118211661586583) (lf 1144050111280365782)) (node (node (lf 25840603750411) (lf 1130537660177088582) (lf 25840603750411) (lf 25840603750411)) (lf 8389107765) (lf 8523604055) (lf 3457325)) (node (node (lf 1286299) (lf 8707800026287440527368) (lf 1286299) (lf 1286299)) (lf 57730333745223) (lf 15638257863) (lf 3375473)) (node (node (lf 11611234469) (lf 7305739397988488773654) (lf 11611234469) (lf 11611234469)) (lf 7449747471) (lf 1144046262788374758) (lf 117659958689846))) (node (node (node (lf 11208351879) (lf 1130493675953225742) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669479) (lf 8707800052675719594040) (lf 135802102669479) (lf 135802102669479)) (lf 123709622509781) (lf 9335178535360133824700)) (node (node (lf 1204243) (lf 1130537662727225452) (lf 1204243) (lf 1204243)) (lf 8523341871) (lf 15101321425) (lf 3195205)) (node (node (lf 14966579351) (lf 7969876222341210996748) (lf 14966579351) (lf 14966579351)) (lf 110514274869385) (lf 131957033582820) (lf 3219847)) (node (node (lf 11745452199) (lf 8560036937906308562980) (lf 11745452199) (lf 11745452199)) (lf 6510223433) (lf 16175177961) (lf 1753174))) (node (node (node (lf 2885804043) (lf 936838887815544859) (lf 2885804043) (lf 2885804043)) (node (lf 466997) (lf 8560226106682844512324) (lf 466997) (lf 466997)) (lf 1827027) (lf 3162371)) (node (node (lf 99516339626131) (lf 8707538817509052563464) (lf 99516339626131) (lf 99516339626131)) (lf 11953940561512800755716) (lf 1876069) (lf 3277145)) (node (node (lf 10847144912193109417990) (lf 8560027918612425900046) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 8560262142083443769480) (lf 68726792233005) (lf 112160655638556)) (node (node (lf 3691421747) (lf 8560181053094384680996) (lf 3691421747) (lf 3691421747)) (lf 64327403610181) (lf 16309182643) (lf 139648580960286)))) (node (node (node (node (lf 4630618117) (lf 1130485978969063432) (lf 4630618117) (lf 4630618117)) (node (lf 101716973625493) (lf 7674674288259443916838) (lf 101716973625493) (lf 101716973625493)) (lf 1761367) (lf 1135041811574325428)) (node (node (lf 112710479093893) (lf 1044936279022436408) (lf 112710479093893) (lf 112710479093893)) (node (lf 2056383) (lf 8781713156148537688168) (lf 2056383) (lf 2056383)) (lf 16980386013) (lf 3490077)) (node (node (lf 118209782145171) (lf 8781478916191355863048) (lf 118209782145171) (lf 118209782145171)) (lf 117661167575174) (lf 7449944167) (lf 3211625)) (node (node (lf 3154485291) (lf 7674584206371291693076) (lf 3154485291) (lf 3154485291)) (lf 114912724033677) (lf 1957999) (lf 131953073193006))) (node (node (node (lf 4764803079) (lf 1130534357481406472) (lf 4764803079) (lf 4764803079)) (node (lf 65424633159703) (lf 9076843010646034153510) (lf 65424633159703) (lf 65424633159703)) (lf 8191327264458147414166) (lf 1144050110474928310)) (node (node (lf 783713206178758790) (lf 1044949473161969744) (lf 783713206178758790) (lf 783713206178758790)) (lf 12685058221) (lf 15101321431) (lf 3522863)) (node (node (lf 1286173) (lf 8707908112678497615880) (lf 1286173) (lf 1286173)) (lf 57729796874309) (lf 16040911015) (lf 3178869)) (node (node (lf 12684992677) (lf 9076626829067826954262) (lf 12684992677) (lf 12684992677)) (lf 12322920488879407054862) (lf 62129856946281) (lf 112163608428616))) (node (node (node (lf 13356032135) (lf 1130531059349127182) (lf 13356032135) (lf 13356032135)) (node (lf 135801968418967) (lf 9002983986652628320312) (lf 135801968418967) (lf 135801968418967)) (lf 123159866687700) (lf 17114783983)) (node (node (lf 14161191059) (lf 1130538762373087342) (lf 14161191059) (lf 14161191059)) (lf 17114325175) (lf 1843409) (lf 3162439)) (node (node (lf 1294492) (lf 9076861010750892507148) (lf 1294492) (lf 1294492)) (lf 119310502125705) (lf 131957033566408) (lf 3506557)) (node (node (lf 11745419407) (lf 7305739405685070168100) (lf 11745419407) (lf 11745419407)) (lf 132506252353741) (lf 16175177937) (lf 139653010145376))) (node (node (node (lf 13624254603) (lf 1044925283906158628) (lf 13624254603) (lf 13624254603)) (node (lf 1515702) (lf 9076770969544670511172) (lf 1515702) (lf 1515702)) (lf 2056403) (lf 3318163)) (node (node (lf 117108525670533) (lf 7969732104954111623176) (lf 117108525670533) (lf 117108525670533)) (lf 112713432342661) (lf 7852630117) (lf 3391835)) (node (node (lf 127005875298439) (lf 6789149494732342476814) (lf 127005875298439) (lf 127005875298439)) (lf 15772262603) (lf 132507057873069) (lf 139648446742556)) (node (node (lf 12282388627) (lf 9076689887159191650340) (lf 12282388627) (lf 12282388627)) (lf 102762974726248130400632900) (lf 68727329169461) (lf 139649520484396))))) (node (node (node (node (node (lf 1106053) (lf 8855392030659290234956) (lf 1106053) (lf 1106053)) (node (lf 31339638464533) (lf 9002947946860493013028) (lf 31339638464533) (lf 31339638464533)) (lf 119311307415701) (lf 139104664576181)) (node (node (lf 5167489035) (lf 1130512369261789222) (lf 5167489035) (lf 5167489035)) (node (lf 516147) (lf 8781623065464292442182) (lf 516147) (lf 516147)) (lf 6510321749) (lf 3244301)) (node (node (lf 954862087519248530) (lf 6789149491433807593480) (lf 954862087519248530) (lf 954862087519248530)) (lf 954875284611965060) (lf 15906709733) (lf 3473761)) (node (node (lf 1035927981531652230) (lf 8781478919489890746382) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 59928820162629) (lf 132507057823917) (lf 131951999451166))) (node (node (node (lf 11074084997) (lf 828747552714588168) (lf 11074084997) (lf 11074084997)) (node (lf 6936804533563976614036) (lf 9002839861568947552294) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 65426915254295) (lf 140204310421719)) (node (node (lf 918828891447050372) (lf 1130533261996294212) (lf 918828891447050372) (lf 918828891447050372)) (lf 2056347) (lf 16980353229) (lf 3326245)) (node (node (lf 819742003734659206) (lf 8560172030501967134728) (lf 819742003734659206) (lf 819742003734659206)) (lf 44535120453701) (lf 7449927751) (lf 3260781)) (node (node (lf 15772016811) (lf 6125057705276382412822) (lf 15772016811) (lf 15772016811)) (lf 8117504253868195217548) (lf 8523735087) (lf 116560312827956))) (node (node (node (lf 4764917767) (lf 1130504670935449612) (lf 4764917767) (lf 4764917767)) (node (lf 101717107957927) (lf 8560181064089500958776) (lf 101717107957927) (lf 101717107957927)) (lf 1777753) (lf 2056435)) (node (node (lf 1006739465) (lf 1130538760359821392) (lf 1006739465) (lf 1006739465)) (lf 16980091037) (lf 17114587295) (lf 3375425)) (node (node (lf 12684861581) (lf 9076861008551869251592) (lf 12684861581) (lf 12684861581)) (lf 57730333810761) (lf 1908841) (lf 3211639)) (node (node (lf 15906218125) (lf 8707800033984021921814) (lf 15906218125) (lf 15906218125)) (lf 663625) (lf 1657386792527921232) (lf 131955086458956))) (node (node (node (lf 9195012228) (lf 1130533258775068692) (lf 9195012228) (lf 9195012228)) (node (lf 9076653869361651925142) (lf 9003074058645175894072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 778315) (lf 17114734817)) (node (node (lf 1220629) (lf 6124958618387998687240) (lf 1220629) (lf 1220629)) (lf 175926021685304) (lf 1892581) (lf 3539277)) (node (node (lf 125906229502117) (lf 9076473702282449567758) (lf 125906229502117) (lf 125906229502117)) (lf 119311039013001) (lf 16040943819) (lf 3473791)) (node (node (lf 96218744414351) (lf 8781478931584518651940) (lf 96218744414351) (lf 96218744414351)) (lf 14430150867) (lf 1990771) (lf 2080894)))) (node (node (node (node (lf 1204359) (lf 139651667968076) (lf 1204359) (lf 1204359)) (node (lf 101716973740181) (lf 8781623046772594769956) (lf 101716973740181) (lf 101716973740181)) (lf 134704470204565) (lf 139104664330421)) (node (node (lf 5167751181) (lf 1130531060959739942) (lf 5167751181) (lf 5167751181)) (node (lf 94905178124558540946620442) (lf 8781623070961850581072) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 8389369941) (lf 3195157)) (node (node (lf 47832446984211) (lf 8707610875103090622472) (lf 47832446984211) (lf 47832446984211)) (lf 1630279) (lf 16443613413) (lf 3162467)) (node (node (lf 3825524745) (lf 7969930266636251168782) (lf 3825524745) (lf 3825524745)) (lf 100344827939109294114947084) (lf 139104127590605) (lf 98967589650476))) (node (node (node (lf 13221601413) (lf 936833943771676680) (lf 13221601413) (lf 13221601413)) (node (lf 9002857884217955877012) (lf 7969930279830390702118) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 135804250415303) (lf 140204310323383)) (node (node (lf 3154370575) (lf 1130531063107223622) (lf 3154370575) (lf 3154370575)) (lf 499741) (lf 794719) (lf 3309863)) (node (node (lf 963870386419851398) (lf 8560181037701221892104) (lf 963870386419851398) (lf 963870386419851398)) (lf 48933703852103) (lf 6912794663) (lf 3285391)) (node (node (lf 11068316684945203691532) (lf 8560027923010472411158) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 8707854109071898083468) (lf 140203907735727) (lf 139650057355316))) (node (node (node (lf 11208302727) (lf 1130533258238197772) (lf 11208302727) (lf 11208302727)) (node (lf 105015777091735) (lf 9076689898154307928120) (lf 105015777091735) (lf 105015777091735)) (lf 1549287205854937160) (lf 16980549869)) (node (node (lf 149538950201356) (lf 1130533264412213352) (lf 149538950201356) (lf 149538950201356)) (lf 1040447) (lf 1585320401457348688) (lf 3522881)) (node (node (lf 10551960982613777399822) (lf 7305649320498383061004) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 114912455614661) (lf 132506789404873) (lf 3342711)) (node (node (lf 1433647) (lf 7305658340891777351716) (lf 1433647) (lf 1433647)) (lf 62128917192781) (lf 16175194345) (lf 1736788))) (node (node (node (lf 13422895236) (lf 1130504672546062372) (lf 13422895236) (lf 13422895236)) (node (lf 1515577) (lf 8560181070686570725444) (lf 1515577) (lf 1515577)) (lf 1810635) (lf 17047716064)) (node (node (lf 10182981059645553156114) (lf 6051207670890045292552) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1613893) (lf 1990887) (lf 3391829)) (node (node (lf 125355869642884) (lf 7305649321597894688782) (lf 125355869642884) (lf 125355869642884)) (lf 7969930299079227113608) (lf 68727060930637) (lf 95667980976156)) (node (node (lf 1425580) (lf 8707745998485074772004) (lf 1425580) (lf 1425580)) (lf 14430134419) (lf 16443662515) (lf 98966650126366)))) (node (node (node (node (lf 1409359877) (lf 1130480481410842632) (lf 1409359877) (lf 1409359877)) (node (lf 103916265447589) (lf 9076843009546522525732) (lf 103916265447589) (lf 103916265447589)) (lf 9002984002601856041108) (lf 1135041812513849524)) (node (node (lf 112710479093899) (lf 1130538757541249062) (lf 112710479093899) (lf 112710479093899)) (node (lf 2056381) (lf 9076861048134287851600) (lf 2056381) (lf 2056381)) (lf 8389369885) (lf 3277079)) (node (node (lf 10256777044239291965446) (lf 7674674271766769500168) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 127007083520135) (lf 16443547813) (lf 3309923)) (node (node (lf 7046897701) (lf 8707908115977032499214) (lf 7046897701) (lf 7046897701)) (lf 112713566560397) (lf 9298240007368016167116) (lf 138550008840236))) (node (node (node (lf 1105927) (lf 1044920334828765192) (lf 1105927) (lf 1105927)) (node (lf 65424767508503) (lf 8707836071577133973542) (lf 65424767508503) (lf 65424767508503)) (lf 135804653068487) (lf 1144050111280365750)) (node (node (lf 3154370575) (lf 1130538759688732742) (lf 3154370575) (lf 3154370575)) (lf 4094009373) (lf 1040479) (lf 3522861)) (node (node (lf 1302683) (lf 9076734907762302648328) (lf 1302683) (lf 1302683)) (lf 48933166964745) (lf 15638257831) (lf 3457393)) (node (node (lf 11611234445) (lf 7969822184643240591382) (lf 11611234445) (lf 11611234445)) (lf 7449665551) (lf 1080995317913796782) (lf 131953610063926))) (node (node (node (lf 13355835527) (lf 1130511268139532302) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669463) (lf 8781587028970692018232) (lf 135802102669463) (lf 135802102669463)) (lf 119311441764553) (lf 2089087)) (node (node (lf 1543675923) (lf 1108015261108060268) (lf 1543675923) (lf 1543675923)) (lf 8523341855) (lf 1843423) (lf 3227973)) (node (node (lf 12819095695) (lf 7969930265536739541004) (lf 12819095695) (lf 12819095695)) (lf 119311039013063) (lf 1080992019110461640) (lf 3391869)) (node (node (lf 11745452175) (lf 8707610890496253411364) (lf 11745452175) (lf 11745452175)) (lf 7584096337) (lf 132507057856721) (lf 131956428636256))) (node (node (node (lf 5033287691) (lf 936838892849070116) (lf 5033287691) (lf 5033287691)) (node (lf 12416630964) (lf 8707800059272789360708) (lf 12416630964) (lf 12416630964)) (lf 1827019) (lf 3187075)) (node (node (lf 117108525670547) (lf 6125057697579801018376) (lf 117108525670547) (lf 117108525670547)) (lf 11953940565910847266820) (lf 7315726437) (lf 3293529)) (node (node (lf 100617059360903) (lf 8707601871202370748430) (lf 100617059360903) (lf 100617059360903)) (lf 8560262142083443753096) (lf 110016824881924623630630988) (lf 131951865233436)) (node (node (lf 12282405043) (lf 8707755005684329529380) (lf 12282405043) (lf 12282405043)) (lf 48933972254741) (lf 9224480056519836713138) (lf 7822338316140471222316)))) (node (node (node (node (lf 4630683653) (lf 738675560167014408) (lf 4630683653) (lf 4630683653)) (node (lf 134702591025317) (lf 7969822193439333613606) (lf 134702591025317) (lf 134702591025317)) (lf 48934106587159) (lf 2023543)) (node (node (lf 112711552835717) (lf 1130512371275055172) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466539) (lf 9076861061328427384936) (lf 1466539) (lf 1466539)) (lf 15101304989) (lf 3359007)) (node (node (lf 100615985488007) (lf 9002839845076273135624) (lf 100615985488007) (lf 100615985488007)) (lf 126457260597382) (lf 7986815079) (lf 3260777)) (node (node (lf 11745468587) (lf 8781388850795878055956) (lf 11745468587) (lf 11745468587)) (lf 130306960629957) (lf 8523751535) (lf 1425454))) (node (node (node (lf 1543626759) (lf 1130537656016338952) (lf 1543626759) (lf 1543626759)) (node (lf 93696104730989123407855654) (lf 9076861025044543668262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 9076798002144061571222) (lf 1024123)) (node (node (lf 86871016292486) (lf 1130531063778312272) (lf 86871016292486) (lf 86871016292486)) (lf 12685058205) (lf 17114603743) (lf 3359031)) (node (node (lf 10478164998020038606868) (lf 8781695088973470040072) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 44535120437257) (lf 16577781959) (lf 3195253)) (node (node (lf 11611185293) (lf 7305793441184017317910) (lf 11611185293) (lf 11611185293)) (lf 1712209) (lf 62129856946257) (lf 117661166649416))) (node (node (node (lf 1122313) (lf 1071941932995690510) (lf 1122313) (lf 1122313)) (node (lf 135802505322663) (lf 9076770962947600744504) (lf 135802505322663) (lf 135802505322663)) (lf 123159866687688) (lf 140204310388959)) (node (node (lf 12013723795) (lf 6789032397843495747592) (lf 12013723795) (lf 12013723795)) (lf 12819226783) (lf 942181) (lf 3211591)) (node (node (lf 1835166) (lf 6051198666989325418510) (lf 1835166) (lf 1835166)) (lf 128106595147913) (lf 7449976939) (lf 3539325)) (node (node (lf 16040452263) (lf 7674674287159932289060) (lf 16040452263) (lf 16040452263)) (lf 131956429430988) (lf 16175145169) (lf 1966192))) (node (node (node (lf 11476787339) (lf 1130531060825522212) (lf 11476787339) (lf 11476787339)) (node (lf 1515700) (lf 8707908145663846449220) (lf 1515700) (lf 1515700)) (lf 1728667) (lf 3350935)) (node (node (lf 117110136348821) (lf 8560027915313891016712) (lf 117110136348821) (lf 117110136348821)) (lf 117111478853765) (lf 7315693637) (lf 3539291)) (node (node (lf 100067236438150) (lf 8560036925811680657422) (lf 100067236438150) (lf 100067236438150)) (lf 13758980235) (lf 139104127639757) (lf 94568603549726)) (node (node (lf 16308953267) (lf 7969930278730879074340) (lf 16308953267) (lf 16308953267)) (lf 102762974726248130400632852) (lf 13724936101522781667380) (lf 7896026214343152943150))))))
set_option maxRecDepth 524288 in
private def p18549 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e2627585e70aaa13942e78b8897632544015814302092ebe2838554975b09540c24bab8b9214c42db4ba78a662e9a5d4c5070a6e2e9e2ea8554974b08cc0c24ba38bd6193c309463d80320bdc22183f70c7a281c110899c9743069c1544b9f8032110a31ec01905ee110c1f98a070a1218f25cec5090c312e6e5158b9983ba2e5e50283b712e12e562f08554972714dc58a4b8f971e27425c8c3f3080e0bdc4f64b8f8a6e06125c4c55f14092e0e2958423062128ae0ef8b0e814f029c01b8b8311f60144026804f13e226b44e88a2b17122e36192806e971717a43124b898322277c037836313fe109418886e30e021abc390854d0b7607c40e78b8782ea2e16119827c970721ec43b819b03262e0c4ef46cf885e117a087c9ff0502136c36787d90da21c3426840a7814e043c4ef88fb10f621dc0c98b8393a201544b880c704fa25440bb824d048e07bc5c0c1c3036e0aa222fc4db08bd2dfe12b827c821f066c47d40a793da029c00f801d133a254402789d100a227c4195804b12e228ac01b8007001e00340a180a5020a0e141f982f10db61c0435780b302ea0644119827d13bd029e4f6805113e20cac0258971009e274402689ad1456280c01b819113be043c053895096fb11dc1d2410f80e60e3417a86db0da61c043a986af0cea1b740028311021e02cc0ba40a780a2151c037836d10f621dc13f827d03ee029c16d84db02bd029e028806f06da012c0268007001a029a5bdc6e30e021abc39081750a9a073c2dd81f0814f136c0b0815f0292051c0ac82a908ee06dc1d280a696f3071c0538385074627b400c82f496ef001c00684f716ed2dd60e38b7496ef280c27d81c713da2dd61d180a688eb095c50444438a060fd417b4441888211d42214ae980ba2ba25b9c3e7087d2dc62f5851509e52dbe1fb82f696d72d9c5b5811496db14542028b3e96d72d843704b69884a1efa5b3c52b08520c42135c53f00a20c82134c269053209aa5b2c03f00e600125b1c61303f6185a093c00b000e049a5b0c72f0d2d2b5e1b5806e8463015c18f422d84620a4c116475b80ba2b5a097c02300ce0034053412b825e003c095427584ea1eaa30ec02d02d5185e30e84eb0c2d1ad61ec849b075d15d631f8493011e2cbc2ba81b30eb61ce435a46b78da21ada201c40309092d7e03c80a296bb17ac30a4b5b85b2098a5acc0d9025129565298a570b7a2952515c5210a4628aa5abc0d902112d5603c80a696a71914321866e8c7b17ac30c46398c7213bc31e4b518a82061a3a8c0c1034201e40e646c18ea21b025a7c3e90bed2d3636f873f8eaa1cfa5a5c079017d2d260d08012968f012418847418e5e1d025a2c1f705512d0e019810496830d2c198882c967f0d8c014830a8be313cc32385f109092cf6298855496771d4c33a4b398ea61b7259bc04d00d102ae32380aa8bdb13ec19e82f4815717b424240a9815200240554b299652133259ac4a105f20e9a599c13305a602dc0a74b0185962c02598c60b0c0a13ca597c2b90aea1932596c2b1091612b4595c4cf16530ba4593c7090e161b32083c1070016042a592c0271647145c590c21f02e101be037800700d92c7e01983068cf7001433d8678963b159c1c1443980b610e258dc4cf0cb62b3e555870280030004567443988722b7a58cc2e10cc12c5e2858304962b094c0c24b1189b22c42589c54303052c462f283e0881710bc19044018802102c2424b0f8a6e060a586c151161704a400880be961307fc1544b0789420eaa582c1f704c92c0e019810896030ac41744aff855a2a9a330c6450cc12bf61f384848e871d54347467d8cfa1d0a42fc86110be121257dc519006a0c2257cc5e303e12bde33d83230de610742274af58bd618ea1abc43106ae0c72579c535063d2bc606d82a88d4f00c411281088cff19fc35340838276020a577c1db03aa0aa2567c44f159e0bda37ac72f0de92ade04080be9007082c40146818d021a82375cab70dd52bb62b085b495d719140c3853d0a821982574c543063d2b9e2a0818495cb037c0934ae381fa03dc0094ae18942104a56fc53f06451d262a183228d0f1d2434346e98ec61ba2392c7490e492b762f5861295b7126c1d34ad98eaa1b5256bc54303092b5639287490dad1a0634086ea8d671d643594ad38eae1c12352c6db0e021a92568c4a707592b3e36a87550de52aa62728aa90da51cd636a87550e39157639a85c48ab7156c273855c959b139c27485b48ec31a743ae47358ec21d8c39a47378d021cda55fc2b7157d2b2e1368ac9853e07aa553c6410b3e2a9a563c37f09092b1632182c50b2a1952561c009017d2b063408689019d1a6e364868b8eb21a6a341c6830d15039e07385f908292afe24b85710c992af60fb8abb833e0af41544ab98262125c09f4aad8eae1b22387c51506151aa63a986a8818b02c455640c38186003406246858d0a1b3a35ec6850d7919de33b870f09c92ade39c87668d771ce435d46b98ec61ae255ac0d900252ace1f384148eaf1d643ab4aad8c822ab2558c133059a0ba40a78aaf8d8e1a7e3b1869e955b12e4099859f05ae196c0a786a38ed21c2c3514aab8ec61d82554c7530e1d2a9e16784b70cb60ba4552c7610ec61b1a34ec6830d390bb61e482eb895e133a140c2ed05020baa269c37d07491346269846309a1) (ReplayFast.packedGroup 6 0x1fa5cbc25504f92de632e863496a301641308b5096ef07740ef8b96814f23ec030800d16ee2de40534ba38a1e2e8a5cec42506212e561a8831e807300ec01c89d1135a2e46129875a971f015c1914b3f8bd614545d94b1b8a822eb2500c5610cba16d2396c56309091c8e02e87488e2f10dc5dd463d8d62139436287188bb30c9418f450389622c6a23ac7550e45092e28183fb0c0101860308325176a2802036c99d00da277a105c151025106de0048bc080db08b4503820b0f550186500806100da11d402b897100a223ec02d89ad00ba274429a8037178e27fc2ac89ed176a0c541258a09047a109c5ca887b10ee13d438880c7133a06dc4a8424b8496176450184ff0c7a1b6c36a87550e021aac39687171739092e43d88770aaa13ac31d80c7049609444a88b8103e511d602e805108e903c606b83f7003e03c2394c729167e27b25b5c1d9055116a61fc844e80db280403085a900d91d361198bcd02ea073c0f74417829a030a036c9f1082e013c4e8852f13be01344d68235009625c401b8ad713fe109418886e30dc21c0439786af0d2e01b40ba447593be11d447d452b820a0be4052441793e2105c47d4475831e274220bc9df031e105c4e8441b8e522e4220bc05512e2105c1db8a04882f173c0ef81f0846f10a411b8b6a85ef140c1fd82f680db02bc08b40619402018447d844300d90226012806880db018447d8a0113e2105c56b806d00ce27fc1b2800b002a009401189ed133a25441fb8089172611d44e880490a5e0c4436f87550daa106c17982f7140e0e141c684f5140617642aa84ed0c9e165a044c06111f6280420b806d06ca27b456b8088882f27c44ef874d135a01b4033836b06ca00944ff89ed133a0fdc29589d1009214bc5c7842314122e9c20b474d808e01b4033874d06d60d9401289ff13da26742128bbc971f0c44401c6dd0ea61bc4227441793fe27b44ce83f713be281c1168417100514ae29b818504660984504852b08461bda3a6c233046a2e3a221c53506be0c7a20dc0150052110c4f64417882e11b420d46f787ee007c22786f30dee1d5438086d50e9a0bdc26f8624970f2e1c5dec0d707ee2ee608a844f0d321b1437c47a5933a277c503822d04161e9223ac41d084611d4096408993fe018447d89f1135a011c2128bb90a5e0c4436f87550daa19e43478067002a0094011899d12a2035c1fb800501da02241794bb993e227fc4d684251402274429b818504aa11043ea45b789d216da5d3c5e10a122e6e2998554971311ec23b843a970f2674585c02500cd28ae01180668e67008c0344711803e0fdc06b82f7022a1b4c0dcc7530d25018650080610e2214d427a81b88e6300bc5de4729880e10245dc89ec8e232e6c4e8818f0b52277a32bc22104fd16a613e827f10f621dc39882d9157a2f220dbc1b70286057413f827d05b614b610c820f055107564b880c712a1041e36a83f70eaa1bcc229406180c2018c0838951018e2efc4b889d1031e277c0ea85350ab22f1c4f689ff04fa08cc32b8a090a5a16a40e781e502ea28143558b870eaa155436a85d905ea0e3450145a983e21764501838d05ea2b542d44657831e277c5d3863d14061b6c1c687010e521abc2d481cf03ca05d42948a048b5307c40f785bb0b9e06ac502840b8abe15e20eac10712a22efc4e8818f13be031c4b8806113e214bc13e823303aa282439881cf02ea1ac436286e516ce2c2c4d641d5831e277c5d382511406075420581e51409102e2af81cf0a6614bc43d8877046605d435586b10eaa1b1438886e50e662e24188841d0c6a195c2d4827f0b762af40f941d583de1d4415e827e820f018c03081d513a2063c4ef8a2b0816041a5c3c5090a0e281c50185e908862aa62af8aa8820f2f1c4ff89d1141214b42ac89ed04fa08cc39881cf02ea1aac3aa86d505ee0fcc22183f7140e26740a18221020d1cc62f081f0881728ac2ac89ed0a6a07544e8818f13be018443d8877174e102c50189ff0c7a1b6c38087170d5e1cc45c38971173a07cc13e8bcd849609445c04b9d8b76173c502852903a2157c5c481750b5208cc32b8636970f01e40e781e5140a14a45c34a2b83aa01844f889d1031e277c43d887704fe09f40fb8b9d179a093c5154bcd941208cc4d6826d08522d9c16d86e102ba1cbc0a18697133a2f2e06b8114973b063c4ef827d04fe07dc43d887704a228ae5c08bc88a4b081410c821b133a281c1fd80d701e10756031887b10ee14dc0c1818505b228ac0ea8a05173615644f68bc713fe2f34292825917951496504852510f621dc5ce824717972f2c1544b9d935a2824213823304ce07dc0ff8bcf0db61b5438087550e9a1bcc312844f0bd22e725e7c44305ee2e7650383f317392f3629b818303aa061443d887704be2f2e0e18bc98bc207ca5e3c35b17692e6e29b8183173627c25e2c5cf03e12f0e0a1815c9783054405f4bbf818e25c4587c1dd161d2c2e0a8852b007a0c4420e8b0a977b0e8c18443a187420e5c2424bbb88661212205c53306b6102a0dcc5591776155203fc1d7037201fc0d44bbb93da13fc2ea8a029773140c503425f84b6097c1544bb78eaa1c442724ba78a0e2e9a33ec67d0db51d163a987448ab314d41a9850b0ab12ed62f0855a9767103c110861880f301e406041b78056050c03d81b70145)) (q (ReplayFast.packedGroup 6 0x3c4076807112e201dc03a80bd02ea02d408840bd856608e411d828f0d861b4437f844f08a6108420f848d08d101c6022803d002e194c1aa89ed01ae007c03085e713fe0c9432886d30ea619d400280710d261b6c38086af00a2148c34a81750222073c0a680bc8d2b011401e80170ca60d544f685e713fe018419286510db21cbc34880f1040a08cc13b468f829a02fa33cc5bd0a99194e00b8045007a0144329823d141214fc18f4653808a179c4ff826b807a09ac00b805100c20224035899d005227b427d83410e21179e00b80450bcd186e03780168acb005c4d689d1008a018405383250aca27fc1a089ed0052186a135c26b002d186e4e88017008a00f402880688acb26b44e88045007a005c2b2826913a2277c11a87b8814f01844ef861b014d09ae20e842704d628220e2c0610b7616f450181c503e5186e00b803d00a2186c4f6802906aa01aa30dc03d0a86005c028818303ba186c4ff8971135a005c033801700c200540128023133a254406b8b6916ca2cec3694651803e2da230dc0170bcf00f41ae806e8b5314ec18f456586ba10bc13544f580ce00a41b642618a221cc2128c1f1157607ca10cc2d91579083e0278b1a80c71b14358403d80c227c403189ff066a005c01e80250a42151c43d887704c21f041b6821909ea26b421283110faa1b8c36e84410e021d4c59f87210de2281c22784f907e6153403385bb001e0424107827d03e607c41288aba843308640304525883a04b2130c9d1002e013c585803c80c7005c01e89f1171a018a10cc19113bd040e1bf83aa80c7040c00b802500c2148413089d100c6277c27a89ad00ce012c4b8827d04fe08cc0fb821916f621ec43b8b67076e02cc5048a050f3e09445b544f5802e106e0128417809a019a130c017009e2c2a081c01700c213d427d8728807b01844f88103066a111c01e899d0a42151c3e0836d04c226b421283110dc21cbc34b8b851795098600b804d002e08de01480668437012c0eac067022f002406041158a722de2087c5d303e1040e01e826f021d03a6026812d0016019a01ec9f1007a27fc4ef8061014e018419a899d0a42005c02780e91412150408189ad084a0c44370872f0d2e2e945e54103933a03a45048017009e021a074c061066a108c5c186dd0ea61bc422783f713da005c014801700db013c033403d807a277c030806d014f06444e8406d802e01844f8832b13da0c94014804f00d500f64ef803d00c6274201ec03d135a01b44f8408784c22b9a036c017009a267405389ed1456254400f806109f6148443b806f0206107422b831100da1f3c36f87550daa19e417a838d010e02340478a03000a1de43ca850f01d207143d5814b044e194c5b14103802e0134033800b025205444b88b77076e060c29e8a0481ab013458640a7802e2db41b187a4807b277c4ce89f1002e035c11b8a0900c62744027803c80c70644030403d93e215045bb818280732b0c033401780c223ec0cd89df002e00f401c89f0802f018447d819313a2066c4ef854710f621dc0318b9100ba150c3ad89ad16362efc1198a09002e27fc1a68427014e267406a803306ee0c7a06ac219028a042c08183f301aa2ee2053c8fb00c2066c4ef819313a2018c02e8b1b1412005c4ff8b91135a109c1a685430a3e1d6c119887710f62efc5e58bbd0d3227b436286f90e9e16a42278625140e0fcc2f385150436194430d401780c223ec0c989d100c601742a1819b13be21dc43d8bbf002e086413f4017933a23ec030819b13be064c4e88063172226b402e8543030607744b8887710f62efc3ad8233014e1d5400b8b9513d9029e06b86950222031c0a6815d028e254200bc06111f6005c0cd89df10ee21ec0c989d100ba150c5df8b91135a1a3c292827e80c7018c03089f10a4223ec19c8565083a0c4436f87550daa029c03088fb13e2064c4e8819b13be2c6c220825317322c52031c06111f6064c4e8819b13be075403089f10a4223ec19c8565083a0c4436f87550daa029c47d806311f601845cb899d13e2148419c8565083a0c44370872f0d2e1b7c3aa86d50326274420d811501aa045c4b880c71761045e20e81dd02fe08cc20b8116814f018447d8193014e27425cbc8fb00c2064c4e8819b13be2eb40eac9ad04a6016458a817f0a7a07745028971076e27c2053c00700aa029c0ea411580c227c429088fb0672159420e83110dc21cbc34b81150466064c5d389d08acb018447d89f1032627440cd89df0aca094c02c8ba68acb018447d89f10672151c4d6856500c226b45d6899d11f6066c4ef8bbb001e27c40c989d110f621dc5cb84071606083c10c8aef176609542a08180972f23ec03089ad13e20ce42a383710f7e2e5c2148a0897772eec4d645658aca27fa5dfc1850306091c577410b843205140854bbb91f601840cd89df13e2064c4e88b1b1767282421487d4975b27c45d68bb3172e28225d9c06111f6064c4e8805512e2001c19c8b670dbe1d5406386d5014e25425cbc06111f6064c4e8819b172e277a5d6c8fb01ae01844f88339032627440cd89df163628245b384290dc21cbc34b811504662e9e0c28b9982fe14f45cc445f8862117a5b7c7050ddf1d643774b6989f62dba172c69b05c915961ba8b68881b02ac24280e107e1071e0e381f288071034201407f8aca) (ReplayFast.packedGroup 6 0x2a5a01fc1d5133200fc54f806f06d20d7c11a435d837e05ba023c051088500fe1ae8a9b171a00fc4d28523032206345348a19164a009c55183f906ce2a2420b89cb008e1094401436780a215aa1aec1d5133201bc1ae8367046b2a241d98a96807f08d45448051007e2a6c1ae8088846b01bc01f8a9b06ce2a5c0ea83b3133100fe012803f082e272a01fc02500da28fc01f8a8900a201a41af856b153d00fe012806d147e14bc11a806f064a011c372806303aa266401f8b8502ea073c0e881f10ba62a8211ac447021a0c3c2208425147e29a413482350f690756025806703aa28fc037804b0012009c50c818d153e0d7c1b48a89152e0ec406081e51541075602581dd03a91a3602583ae8bb3008c292456b831a28641d7c02700cd0ea61d4846f075d061e0f4853d030d11460f4856a800b001402784510bb21d244b745d9800a013c00085750bb1011e0238b9c8cab056c3c44653884a26a22e4c36d005201b2228c005009e000432c84508a5707fc0764453834e13ca228c7490ca5103e213862486c71c742a642f384a604aa0e3c40f061906e639a854c820f14c428385c90aa9010621289a6802b0e1c2f6400580de0c94000804106d60d7c1b2810712d225cc4b7896d000a00544b084250fa90056297804d01e2105c4a4800b002a00941c4812d12be08cc1fb82f30da61aa40ba81cf178a1762089c5cf1679041e037804106be000432983cd0b9e1f7a020c06f064a000408381130082214c42a896912ea25cc4b7868d06c600144b684fb038e17dc4a480f10372258438d86a9167206445b3896b12f61d3413e431185ba0aa20dcc41f0a9a06e44bb41c790aa214c56c871d0a9a17642dd819112d6043c13f81f3043209f2020c113020e01bc000831107660c944fa89cf13d6148c020819109f62774064894f038e1c6c5c286a902ea073c0e881f10ba627e2188c363076627ca0e3c41f0a9a27dc0dcc5bb038d044e083806f064a0004223836d0052044c4b4896f0d1a001420b8961084a0c4437086f507961142089c1070002044c1d989ce822701bc083844706da00043468699008200a403783250002019c006800f009a0ecc32989ab01920f2c058894f0a562dd406b89f7083e1c6c38f81b90dea044c08884530caa08cc1fc853915ea27ea295c94f1336050c2954699876627d220fc4f70b861532083c00100a2041c3578968820f01bc1aa8051064a0004083897512da148c27d8a2b129217dc56c871d0a9a17044bc83c98a760c8a083c06f00a20d740008107076a0c8c29d8a0e820f01bc19280010d7e01445858051076a1a64191852309f614ec4cf841f15b21c742a683c9020d1afe037835500a2000451580c91299041e083841e8d63126c1d246af876a0c8c29d89d88d330ed4191853b14251a5e07c80b48bef00742fb4695852209b2349c0290d23142c184468d8a4614bc4fa468980fa029233ac1f90169196e250841308f60e9a32cc04f0ae91956212842713f9194e1da83b313f1194626380768c9b0dfc041464b90e221cc242461b85b22b2a2fbc3890bd9179e18484188bb30ecc1d889788aeb077c2b5c53d03050c862a1832085730ae42ba456580aa01aa292c04b00cd053e31f8b2e827f04c409f41338266053a0a0c131028113963208658891b18fc55f44698c7e192a227c63f0c991086320865a883f0d0432843578da21a32147c70b0e1109ae39c868882971d640a541598ec6056211dc7630d7d08e6397874a83cf1c6427241c58e2a13920dbc71309c9056637d846882971bf4234410b8a760c6a078c04d145503b63238b4e81cb12e459940d580b60d5a05ec059162902d609c80e4814f191c2fb4087826a052a03fc6490ad501de09b815880eb190c32a406180b2021a021c059172500f602a8b0e802f129c5624005808601244b44001800a27c401e8017000201340218971036e019a022c5bb0b69001630d801700ea005c1ae89ff000a27442a1806106aa27b41928001009a26741fb865115ee1b52002c077000210e450480610a46001400b835513da13ec1ae89ff064a013443b887b133a194437b86db0322107438089df06461abc390853b0a9a28142de8a03014e05d40208971008a01fc1278249038a0aa2053c01700020134002835d13fe0d544f68325087228240308523133a1bdc20e83230a7628140e88971002e03540004005800a267403bc01700eb106c000400584660004192801706ba27fc1aa89ed000a0182022c061002e0004002c04d07ee194436a87550de6019c227800b0a49000600b8005135a000401f8971008e27c42a1804f03ba060a000c001002e0014027803d014e150c2ec4001802e0014027800113fe01d4022803c80eb005c00089ff000a013c4d6804713e201162a1835d063d000603089ad008a00fc4b88005002e013c02389f10a86060c43d88770eb6091c12681e7055208cc1078a09084e0c7c192835500ea27b44ce84fb000200941f9810a80eb018428f8017064a0d5437b89ec808b001400b804f007a1d6c119820f141226b4213826b064a0d545c389ec800b005c4d689d10aca00144ce8025008a00f4038c05100cd0016022803d002e194c1aa89ed064a179c4ff80610a4621e443a80d707ee194400f86db0da61b5436c87010ea61d5439786af0cea1a4c3798691000a))) (q (q (ReplayFast.packedGroup 6 0x254615f813503ee2542239c1a503d502a6239848301520eaa4a8c2e10c8a18bc314895092bb00bc1bb495188a60aa21b4c02d06d104ce0fd82a8815f02bc099463b89d6139c31d494f8552068c279494d805e0c324a4c0110259251e025839e91f70ddc1b68051064505fe027817e8df7128437d48d9898e0b8c33048d781fe021a44ec5b309e5223631484f2819f023c06748818346059243ec5b102c90ae6158814f05721d7c144887b8d0a0ba243cc2db05510d76016835c90ef11ec1d246fb82c21b1615e80ff0142021a246c56f0df5022e24684970ec2022a356c211039917ee2fd8bb68cf307340cf81f08b5b017c06945ab8b5616b427945038c82140a0dcc34d0371123e28e8678856f12ec3624091856e024217bc2d10d5901e602a8078839f00840e7416d8a2e05b215ac48f0569007e00f82f690ab085442a41c78a2a071a1acc03506b11a4e1b286928643017419043cf89120f3c2674091892a024243ac0fd010d1ab625a86ac8ca31254328487384e60a02272c4cd159e1392438c42312c90c2e0198403061521ae264815e8ca302340a0439f85c61942143c0270df909161ca839f0909090e12282870485215606d8234837313ec0dc8b9e838f00cc0e3467989ee19e2429c53b0b69209e003831e869f0d3c1cd8afa8f6b00b43da4823806a1bf240fc7410c01200e401883710460644413467d90aa207c41b424b8cfa092a401c80310a5215642a888d031621f242ac193033221aa429c89d0326220240fc823031a207a401c19b031e22323dac513039605ba37ec1c10df91e9601281048ec704e409d805d002502a6241813508e604ec05480a3005e0e923accb2102e2087420a4755897604ca227c4970576113a3a9c05d16251d3e09a813702b91d362b08baa8e9714c42da47498b9614e45004739827204ec00947358846200c5c142178a86017410b416d843e05b2048c091028116162bd858509e5143e288850f08211b2e36086ca8e6319242b384848e5f0f6c17e83768e53046c09080128e43110422283e708c11c7e303860d09e5186627784e70c311c661bb836f0a6a0c8a38ac4d1019e0d5e1ab870c8e270274043447788f611dc21f408b856e022c0a0471194ea24cc1968a828307060c242419d855a0672385c9011422064c4eb470987ca05620e9c5a703a51c0655284e48dff0b5c25d84208dfb144c0b746a983a61aa41de46fb8926113a37cc5f30ad11ae635c81d2833b06740d9414f8926053a2aec2cf0b3e12dc2ae46f7897e1982379c17716b51bc62c3857d09e51b9616784e48db712dc36d42b5856a17f423446e388ee0eaa185c51106151b86556844e8dbf11ec1d546dd8a2a0c2236dc59f08411b561f3843c8da30dec1de455d8aba1082362c2d709ca1a8c09946c38a7218d235fc53f06351af62d384208d5f108437583bc8d5b188c27246a98d7a1bb234cc38309091a3e018816a8b9f14340b645b780b60c722b5c50d004e05ba029c053156915a606d8202830f01540c3420b80a6082a228c0570b5110b602a8450830313640b04111805a05ba01fc111153e00fc4a38181032628fa126c519085904460c08a3f007e251c088818b14310446088850d022508d62f78202842f146401a82348353146401a830c830701f458e4181822214f401f894711b2235c0ef818303020034003856b0b9e2a7c0cd819914d228641268247042e0aa40da8569035115ae08881df0a7a16dc08881df0a7a060c0038181007e251c46c88d70ad62a7c0cd819914d2286412682470d3115ae59e81108aaf13c42748618844b00c41128442885b00d4185442b885a10ac242407983ba01e21b3c50b0d5d092610e8170839f141417a41c98a6a17842ab416586fa01fa088caa1007e251c46c88d70392001c1b38a9f022225740168a190316065451f8a690a6e00f45df8999038615ac0658a9682230d9c54f86a9147e14a401f89470316286401889a50a1a063c534803b000e002c00488d911ae03340638a971332178c57c81f3039e07840cf8165037a0aa42aa84ef040608cc124817513961ab406b8b610d1e0442354c03f128e00f435f4367800e002401f89470326066451f8a19005a257401f8947018e26640ee80c083932a840e4895d007e251c3548a8906ce1afe0638998842f06f410b816a8d5f0d4c1844367807e251c3578a9f06ce033454b46af80ae00fc4a38193147e077458946a9807e251c46c88d707622a5c063899906ce2a7c0c9819b033228fc5348a1900aa07740bf8183048e0934273869982e205bc10b81b505510d9e01f894711b2235c01e8a3f0316063c50c8a690a1a05c40b781bd036a083415481e115f10726550803f128e236446b81c9143206640c58195153e28fc534803d0a6e266434c81c3177e01741b34699807e251c0e48a1903322f2454f456b8bc607ca0e4c03f128e1a6453481c9147e064c2b54699807e251c0cd856b953e06fc1b441c991b2235c0e481bf02de187427384e9041a2efc577800d030206a412682a88393085c0e444438a2e05c2133c1f705b2099a1fcc4e7063d01ae013806a86d314340b741c9839205aa11ac185030605c410c816e83ab14640b8403f807e28fc32c8aa103aa266411a8367876e2a221acc51902dd08d611a835900dd08d601f8a3f0cb22a840ea8999076a) (ReplayFast.packedGroup 6 0x2dde1c682f496eb190c32285e50cd92db64448885110e0d3c4484aa58c92190c5524b6b8c92190c2dd85bd10762a960e08aa496d30ce41a2889e96cf232c19c883491472d9c41a88ad065a228a5b3cb6710560cdc44f4b6786520d0c4164049911201244554b658c92191c28c84f289fb13f41fa838705e12d8e45788a5065a20e25b0c24d07b206a22b4c5150e590846108856896bf16fc2af81ad0af12d1e16c88f8886f10dc35f49e586fa0eaa380c1bf06b10da60df83688a5f14bc5a340218042058a25ac2cf096a1c04507476989621da437249d783122422480c9d71202246c0c4890e93af27940ca818f13ad27964f2818b14452ace25084108e6f127c043472d89321154559450f8a1e165c324872c8b8b171439b870682cb15fc0b2460b8b1e182c03a487d834e21f2077c2d501dd2d6e15f899b12ca08ba172c2af05c9080609c820096a3249419e893885cb0b940a04b4f80b21512051c00d000e028a59fc54309e52cee20a84130c2200bc184491987462462589c199031628c24e5ca21124a2c4c49c476993961da2599c4b10dc908a614c829104512cbe25882cf16552c9e2688b21964e0a02076c1fb01d92c762558074947f145451f4aad801607e407c8aac91af0afc46b469787d61a5a58dc34514e521e609b8878962b162c2514a21944229e41968a8496270cac4964a2186720d145364a0f8562283a4f1c5130b351ef61e883d587aa1ef24eac2c10e3e01d2272c4b109c927360fc82a303f6168234bc1f90d2d253e15e894e929b2a04545833912612466288894c84cb0b7431482649217014403548f98c5e1982188c64503ee0c4247bc90b123223e40c6819911ed2466485819b032223da47cc8f903262732485c90b123206240ca88f6923328840c589189217278c4ea818f11fd23f658988fd031a066448548fd91fa064c4e94b13941624e40c58a34961f14543094b0d8faa11243e74afd853e0a541174ab1899205824f8c2bf026a259415449cb851e133a4cfc4ef09ce184a4c2c2b113e2272a4bec48b0912121c404444b8faa112c3e049498456267a34dc00d12910246048869b14d118561588ab08be7145c30a425d84ba17ca01cc04b007125ae4be896b031a26122f9c0df096f17cc10142e7896e02cc173495f8586257a43ac4a50586026c43a4ae580b22b9257cc18d126502be16a80ae93331a044cc4af7898a2dca365cb0b004a003c08445f18a7e17c2173c5a7133108fe0fa82c905ce1b2c11f4af5858a0aa2575c5130b2d2b9e040838295c3004400780c092ef12842428397083117be2f786148ca30aec328426583fe09923b0c2af154d0806323820105510ad6157897681d703ac3b082b493330dec1e283bc92f70b744cc49078a6a13ca36dc0ad0bd70b6c48344918bd6186431b42b38a1a05c209fc3db12f503ae159849101d604fa173c2c905cd1946328876109190b4616886da83ab00d40ea46038016003c03345ff805a00ac11344df8c06137c2ff4ad592a6245c0638982959f0b3c36d41b1855a06c244ec5b111392b2e29e85b49427176c03a47558582284c03a411182860442251c2c10c1e128c03a42d785ae1d52080c30302022b82562c5e507512b0e01483a8839f0c940e7425791b2095c1cf4a01826e0b6412981dd14022bba560c31306e92afe0d280970c992af622b83e715770be45704ab9823e1bca55ac2bf11ae03fc0884aad844e08ac0b74aa58a261662551c6491741046608f8119002504ce3238132954314f40c24a9f89422bf254dca2b004600340514069928e01a24d4c4a9057e26a254bcb0b1456021a544c3ef090929a615682e8947f02ac309411184560444113422b844e145c115440d82aa103250cc05b025921e60fb8878942708a4289896c9423129c2c48074941f0b3c1744a09805e2d7a0e9c2d50166074a503c4a10749241e262812300ed23de48388f7032e2432474c0cd11d127e629889f881e70abc07940a59456008c05246af896e1aba0bdc17b03d504165858025001e0412502c5370aa9194615d865094070aec55c4a0188f201da4ffc06111b127f6195892a928f01344a349fb967a15544fcc5330cc11b1625286c493ef0aa424080828b430fc424242d385a616824f9c21105511b06026812c84871b0412146ff809a012c03b40a5801a02922d0c5a1015e1a8c37f49f190f61d7a093c127082d27b616f8aba93d70b3c17486c7155603ba46bc4a511ad061e26382e3030d277e0fc80d9044d272e1588468933318c4330419d833a0ab435989ca92ef2664328418792ee061c46c49d98536073235ec2af0ca103ce248814081df12dc35e400381e6000c07749d188da11ec1d646e388d61b8a25dc64903460aa2057c4bb015d257e050895e93971b2417446a195821a824d6c085160d26ae09c81f9157525be05d896e935303ec38949a581e201da0c1c2bd0b0e059c0e64149829202840c1499f8c2608aa4cecad50af1266e07a80fb0025266634d82e892f70be41d4497981fe05824bbcb5115d601541cf4187830e2bac02c807692e70bec47d4971853e0a54114496f8172004a053c1fb014d092e125801e92db08a4115803102dd0d861d683610755072e15e80ff094a021c0e5822c92cb07e4009496189420be443b841092bf12a4043488d8f6a08ba317c62f1119)) (q (ReplayFast.packedGroup 6 0xed440c416d80a20eba0b4c51b0a6214cc45988b70abe17a433b407196ea01c2049c74b116501c61a78071080a2302038c16d114200744558907117e13ec01b809300e2226c00e88ab120e0d8c45f4071803a22ac48388bf036e2314450803700e222243ad805d04aa231c0b48575118505a628f85e909f6157c2478bb70e3901c600e88ab036e23140b688a1049605a403840939186024c2474071920e01c445f40938e3a2b641d2809280e3064c03888308497241c45f852309f600dc32484810c8e0a9c23c84710be2060427988c710ca14ec2f4801f1552230a0dbc01d1156241c45f85170bf60eb20b6c01d1156241c45f834f006e05b4425824b036e23021b1c19b032220c432c88888497192432189e2836f2284321838d101a228427d83a515b21c7424788c3071a1fe42b885d3101505b600e88ab120e22fc450834f006e1ed4016861d118205bc1028517118a05b410e886507f6007c09e86d90e82137c2b785710ff105b600e88ab120e22fc1a7816c827b13ec00f824b15b213841b1401d96ea0d3c2d28405003a04f4425802d02de1914552885b076e230c2e98acc82db226c0cd812f106104f65ba834f0a9216941b488bf02da101400e88c109f6148401b86490c8a0e9456c871d027a1a3c10e889b0322222424785b9118504f627d83a515b21c741c688c508e2190c23e886508320fec3fb88090ae2153200ec1ab0a922dd42d28369117e13ec01b88c1003a230c2af85bd037e212c1c6899d074900762d28b75003a024e0df884a803b16945ba88c1035615241b488bf09f600dc3248479053a191400e838d074a1b5c2dc86871112064c41880270d1a216c0398093027a105c03b815c82db13ec01b86490c8a145c202835d1182212c1c683a50dae1c940b681ab036e230c2dc83ad9112064c0c883ac82db145c0b7816d004e226c0cd8830875b20c4592889a86d32dd41a7850d075a14342d2854916ea0d3c01b86490c8e23042e688c30a4e157c27985330a6e231c444852f06d2212a297c4ff0c8a0e341d286d3167219dc2978621101d17362e686490a6219142da45a58b4a177632186450cd916962e985a4820b050c08245b983be14f42dc45d7869e10122d2cb75069e0ec42d2840511a516962d283b10a9200dc27f83870bae20f400c82f515b21c742f088d10a42107a2ebc3b1090211e4238847d0d1a0ecc42f45a587621694468850d06ba21442eb80cd1079175e286835d10a2120423c847108fa1a34064885e8b4b15241d88b75069e16944698387061e00dc2a385c3100a0ecc1b8868d10c11696324864315d5166e264866e8a932dd44508549076222a22a4c549114a14342cbc6490c8e15e629884f2880b192432184048a932dd445083b1076622a442b842d110a064c346882a880b144c0e0859a87f314341d6c6490c8617542cb412f837e04ba1d2c01d16ed0cae515884e84930e1c1c488670f6a210a0f3c6490c8a2b2a0c0c031049100de1928037171a06040f38afb11460e9419583ad06660cb445043ad90620c9c41543a5971a0c940f38afb006e0604451882d113e0cfc455832b89b2190c322832a869f120423883a70f6a0e92195c5df0cd5079e0c083250ab60da4240847103ce0d641d385d70759079e24084710b1a178c1d5418183ce2e3401b832516c620e4457835903aa2bec126833706661b145b38181117d079e01b8b8d06560c9457d81e7069e0fe4416833509b220d21fcc339069a1364456432b96d220b4195882a869f00dc5c6832507f220b4195834f10550fe601b8325068a0ce444f834f86b2075437d824c83cf2d0441883391155018e1528afa806f0c9401b890b00c500de01b8907064a079c4528afb16ea0a96240847110461c041d541e7806e0c941a585490a96066c0c981e715d222120f3c30f0c921204153847908e200d41ac851903aa2d9457d824d035617ec2f882050a760e141f98b6d1106225c4498b230816225439385e9103d06de2af85bd0af101ae41188c080c7241c41c8549006e20ac28c85fb104a2d9429d883d08f211c43248481054e17c4420851b064a00d4483883900d620c41a7806310761c942af81b70bd220fc59180d5832220a2035c325049a0fcc5b2851b03aa08141a38835080a20fc2f486010e7a19dc2af88231075018e5b2853b107a2bec1c283590356241c41c834f10762dac20540378c920a942408647054e11e414e84710c8a0a8c58884fb068a018c2fd85f109e6146c29d806b006e016c02b80510632207413681eb10322094420883d047a07443ff880102ea1694310863c80d72c441a280630bf60c941a0833d00d62094323864909e614ec41e847908e2120415385f1108220c441a851b09f6035418e881d083a08f40c888290be620fc2f486250e8e2edc2af85dd1075018e588833d06820d141928063121620c2031c5170a26139c27d823107f200dc02d805d00a220744128835107620fc40c85230ba220f42af81d100c62d5442040638bd208f40f3806302e92c464838b1110720c9448549078a1a241a588c343067e0c9445f8b111195174632486450a76174200ac019002917ee3248647167d15de23a85fb0aed17462e885b496ab191c322853f085e18d22f9c6470c86087c2f949078c92191c4834aa5805a06fc5aa45dd8bba2a925bcc4db16a5) (ReplayFast.packedGroup 6 0xda21d2c48709990e2617e809d074d0d8e0178919061a145403a407d8ac601f41c1434f863e13b41c143398672264c1d98a8686730ec41da898a8657101c581423780520c1a0f3c003046e079c43742378006065c0c8886c83cf065c0c6888280f3141c2ea8598804f2dd403c802703ce08760018193033221b203cc06f03ce009c00180791049079e5da81e700de20e20f3cbb5004e0336001887f0316223a03cc18d104101160288236804f009c2e981e6804f2ed45748027117e23441d888ae804f2ba40018027000222ac461819910620cac10e402795d2011419c80cd00f2009a066c3b1107a033442843398006120423c847108fa20b40cc864a808b0cac013804511650cae027856503ba045a175c3cb05d50bd60438413082a00bc28a8397061102be5808aaf015d0bc61eb8b2a854f197c31a4295853e0a54113426584ca2272152c2a5054e255c1c38954854f0e2c1c68a72854b2a344ac838914f5095607786a301c9092e1eb8b26849312c406a423385aa169c05986ae843f0cc41a58920843b0edc42d41b98b8a13420dbc339124505ae2ce83b882d30b1c043413d859e1392097c3d1165503561e884ce812712f421e407194420cdc1a6834314dd01ae1948335124d018e1a0892e809313542424037868a27f2016c0b105ad007e011895c8033104c36e8414802b14fc5b84003802a2dd400183f3003d000e5ba801916f222ec00a8b65006e000c45f89070a6614dc016400396ea00645bc88bb002a2d9401b8003118614ec29e8539005b22ac0248735118d000e00c8b75005a0894432801503aa08141ac81ab006e1c04411884b118213dc2de848f0e3a11d43a1840b011a000a016cb7500322de445d801516ca07541028037118a13e401688c300c6123c035406380322dd400a8b6503aa081446284f900c6226c38e873f0c0217a4463854103222222031cb7916ea00540ea851908e211f410f8181082a007a016c53b0a7a14e44558049118e17a45c18b4d0c01009e1d983b110c1006600c83bf002a2d94031802706ca241c298882d076220f2013c5dd002a075438083bf054a06a446b8063004e116c0b04027802a00b41df8063006a0dd403683bf002a018c0168375054a06a4013803500e211e414e8645054611f420b8263087a18e2038c015005a2d942e98544805b00541df82a50352018c00c85190bf60d441aa8825004e035441c4019877e00545b2851900be00642ee80630e020a942a781a906ea009c2fd80cd109a21140c88846804f005428c803508e211f43ac401f854a06a200cc01500320efc3218645054a06a422d866e803b1914321866a80330efc0318015806e01c41df801f00be00744838019004e1d4c2a1875b00ba17ec11985170aea0774574832306ee1074217802d002a032c42b4015802a1b4c56c87450e3a024c46d83b510c5024e04983b511ba147c5c54093891e2182016c8d1076a2172013c027003a241c00f8071077e0d3c06580cd10ba2a944264027803e009c0c98884804f01c400c85c3003a007c1df834f006e0e1c00a8ad90e3a064c0cd88830be6107c28f851d112e224c5aa81b680330074483801f07ea233c00c8193112100661fa801d0032092c469401987ea229c038801d120e233c2e0851d003e009c44885fb0a2e23540dc88cd00ba1d6c2a1875300320e24427802d006e06fc0b58323040a10c42178267043a04f2013c3f5003a241c4678193003d006603883bf069e0d8c00e890700e20efc1a78255003e006402f801d120e01c41df802706ee13ec2f68ad90e3a007400f8071077e0d3c01b8193080a22445aa805d0aea00fc469851f0b821532013c01d120e007c03883bf069e1014467819315d2224200ec071077e0d3c00e8027080a22c2013c01d113e009c4578071003e00dc3248645002a2b640c9871d110e16e424788b2804f007c00e889f003201c401b850d004e22c427f838705ea1b5c3928093035604bc2cb88b2825f16fc2054093803a227c038802711620e1c00f8019006e13fc17a86d30a1a192432385cf09e614dc0b48887116a063c10f8898804f01c41df834f07f1007e00f801d120e20b42b581ab113e143403883bf069e00dc3248645080a0d74458884909fe0e1c1d286d70e4a009c2dd85bf0125009e3248647081615e4459401f803a007c4168027025e2124033801d009621640648070808b0ed442c401f80e20efc1a7801f054e0114202883a808b01441fa8045065504be03883bf069e04ba09ec13d0491011617883ad07ea1924469853b09f601c432285f715b21c7402280370a9a148c32c889087eb01c41df85d6875b192432388a71152144c1b4c53b09e50bc603883bf069e0bc41b1c405114d0bc601b851d00e2170427d854d0e3a2b642fb8051077e0d3c202832a854f007c03883bf069e095620288ce803f05b400f41b7912a11c423e841111160fd42e98806803f06dc03880370c92191c41c883d105613dc2e1853b070e13cc28b883f054e205c12a841f0e3a1c6c56c874509fa007c1788835103615dc2718363104a06fc30e821d01a90d8e29d875b00ba08cc191841d085e1894420425584aa20e2153c5c309ee17dc56c871d0a9a09562918825049701742ba41b780e200dc0b68839105614740db88170bee2b6438e841e836f01c41df834f154a)))) (q (q (q (ReplayFast.packedGroup 6 0xb0c09a84cb039a080c2c083ed0d3108d61a78484822f18045708116827b04f426482350cdd0f5639884d487730c0455942d58242054439482a99692193211ac95f014212a40af84c50b2a005c1008601046a19c40f682d5055211841b083db08f6140c1d442d58c32155c2488b710bd60ee456842a9898a0fec21f8b0313a108d64af815f04021654050811b16060ea42f286708403005c321895f0952131409a83e710ea1024242837f06fa1ca45718b310632148a09ec13d0912122c3e584c902be080409e848909161f2c264815f098a08d403b82df0c4908d609a85a3094a13240af84c507ce190c242813d0912020433881ed0182015c2918445088e115c30f83d509a211a4381413d8b3613240af813d0403046c09181350b4621d40908b4902a60b0c0a88729012a020c24082a9046a162a09ec4c902be131409e807705be0b543cf413d8992057c0ab85a307ce13143408201027a12941f382c3026a015c0608081090a191c00180270ea2115c18986f10a1d080643a84a507ce13141618135033e02ec05c896f15c6080405a82a303fa192c27484ed026a12941f382a3090a2b8c31b85ef088a09841a746818992057c2d184a507ce131409a8643090a020433881ed0182015c09e45a38b46121c24487c48cef026c394446f82360b0c3948109012a021c2378082827b111409e843c8ceb193c0e6464b898a02e4325896e8cd700940b44117822e04222d1c2750b4504f6223861f0279197e008864b87de1a622d1c5a3050118f60f682248ae702542b9462983fa132a312c0e50f3d1876158848b059e12c4097861c8b17137c2c586708c430ac4597461d85aa1e6a30ac5fd0fdd182e02b80128c03003c003810888eb05e423a45ff87b217ee17c845b06dd17de0bb861a897302c425c802d0b3e26622d7c1fd170115ce04d801288cf0fac2d7438f873e2afc08c41b3855a0f5c244808f0ae617dc1e78467071e1b9c34286b7036517de15687050e1a1acc34281b383660a2453441b3811e15cc0d945f38b221604279424384861d922f8c48b099e2b4c0a745ed836a06f415443c58a1a27ea16bc3c501620b5a2f1c06f11ed177e16682b105d21b1c34f802c8bbb0f6422d89608473191c584417185c219140cf895f01420b0c09a8211039a13ac099803102e1084609a82c30142257c15482110399071611c81c485af1a8416b417d8a9e05f42a245d78a0e15322e7c48b1602168e366828f05d510160fe896e85cf168c1de423385ce1bac07740e5879608ca05bc4b90b4602dc0728681080917362c8889c8b73037c2dc45c584fe09a22dec2cb165516e602c812c8b5f03dc55d440b8816283a2d2c53f0b49169e1be837f07f2158a2d2c3230872166602b839e8b2f0b743148660814f0fb4053445191b20f9c263839f08a210fa2bcc63107fd15de16582b48ae3109c538456b898a1ca403b4565812e027400945618a12141c26f4419873e148c02b808112de030220ac3150a45098625283e7082903fe1f384a50ac2183c25180ff11ae098420c456389860f9c171872911b201dc57b8451888a115c228456189560f9c30780ff082b115c20a430d87de046c07a8674838f0b1c255836302d200cc0e3830d0a22137a2a9c37d09e515364fc855289c712f427145498c1e005a017c02f0e1d14f601384848a5f0c6c18e84e7000e0c22293c1230c622bda291c4c50da90ef605982cb079612bc1de8b2b05d60a0c35c870284cf25bc03b41bb91ae03fc15f8ab50376089a115c523057e056c07f81f70fb214bc1408a0f160209bc3f3879f0456149c4a882668a5f1b3414784f68a470afc0fb80ff11ae148c3f2452791ae07dc15f8ab50bfe025408c45238946183c446423385aa1194119427184e21eaa281c35108890b5616a83cb0b4e140a124c489049114861568b2e8a3f109c21189b4856700c4159451d833e07aa238c2991591102e366828f0d8e2aac16784b10916102c23844f98ade13e228bc9b5137a108c4db440f8bd2103a282c035164513fe1558b2e89fb1c2c27e8a39031624f227ec199031a243a27dc9e7123a062c51242578cde095c13e44f989260fca27bc48b05d5139625c80b10c290c4615e831089c70f9c22a843e830314640c044e187b2281a26fc2c71639002e0058007025908fe155823e871312a41c442178006085a19ec13713d901ae19b806a806f0cf401b43fb898a0fea1ffc2e107fd0e66253860a80431414010407d873201f226ac583110113360018820829304d40a4423f84e208fa088c2bf02210676165819c85430a844e64247848e2802112c2c7002e1654050895f044a19e2231c3eb08250ef6165846308ca0ef435486ed050621ea265c64315e9125617082a8891f0ab42438b2e88f30b1c2558a12811b0b3c046447585b209b2238c48b07e511a65558b328863048c57b442f91b207941cf4421831a209220fc2bf0e6d05a62558168881710842df84ce880f0a44131440587861b421ffc5af0cc10b960358920834f07dc379408d892a02341724165834e05920e5c60f0396128a068c35701a10e9625683a487f70fbc08d843e87f318b431384f287eb1b040058b3687e70ac437082e881fb0b1c25580fd0e250efe22483e509962dbc1ff40e78d161d5c50180e708d10ee61bf80c0875b015c18e43698ac2) (ReplayFast.packedGroup 6 0x48c0f48268847f0c4c2998440842b11ac5be421396160ebc1164211898625ea100c37506de142c59e41b987da09120d1c63304d1061e02680510da9059e058878082bf00040af8917031628720afc19513ad055e0008157032e0624518415794a6063450e414982722bc2099c79d0f461e0425c879a824b0d341a0892281a30c3c068411d86da00a41ba411788da21da02ac125023a015207fc0f9157503ee30883b881eb0f9c21d805b16e50346257837b07820eea063c63104d10256261857880fb12dc025405f82722a2200bc0171561015610a80990025012e322819f0929005e264815f009603d400b8201026a191426184ab07ce121407f88750cc60b0c26483df0796017c223852704e209ec02a8095082a050c0a4807d0ac6148c20982f50c3e0d541b3891714aa294c3db87a9032608fa02ac52705c6080409a8645098612ac1f3848501fe21d4161816912a603dc02a84190ad6260c12e81a1018e10ec265891710aa01a41aa841080bf012c07a8663002e08041e584c907be0b8c43a805f040204d432284c309560f9c24280ff10ea0b0c0b480550bd609c413d895314a2260c22b80c700d2245a02ac2e309860544040811708a20e0c4bd86f90975005e264815f00960b8c07a801701a2198c25584c30c8a04d407d819f044a197c02a40fb809603d433181f080ab01541cf85eb08de1054004816900620d3a02ac0bb00aa0c2a068c5810aae137a02ac151026a0b8c0cf84cb09860794217897b0df1005e264815f009603d402a830d05c612ac26182c3026a005c223879f077a167446c86270c5a17cc4ea84df034612ec109807f039a11ec1c0809b082a15cc21e80570ad5015618684c300aa026c20a826680ab0b0c09a82e3033e04cc322833d095605a402a81830b9a236200bc04b002e0f2c04d82e300bf02542b580ad010a1c5200bc04b099203d4331801707be0c3417184ab058604d40b480fb00aa23642ce805f02422d2426581830ada0f2c0dc87de80bf04d416184ab05c605a402a88d90b3a071c216839f02ae0f5c0dc805f01a215b415287b282af10b433187b7079603461cf8135058612ac171816900aa10b40c3805f145e2a4411e89c480bf071c2648461026a0b0c25582e302d2015446c84c30c8a02b408b842b090a0fb402f83710ac21d342988183129d017e02f80d0822f159c57340558c4e18b42f989d5030612ea00bc30d05c612ac26182c30142257c2ca801713520b540ab860d073e068c02a83f906c103d6264815f0586012c26180f505c6045c09a864507ce12942428875099219cc0b382110102158c1c1863109d212ec5ae86f904c2179a108c39f04ba10220b3c04b07c203d408b81350c8a130c1f384a5090a21d4050895f06fe03dc394841906562b1208bc04b10ea132436288d702be021404a82e30ad60aa4056844708ae1ef438a40f581ea25f41d381ed05d61c34342849081eb0e9c2c681ed12be02841088447009613240af80f5022e0e7c08d8b03158903d60af82e30b1a07b44af80a10986191421689a901ea0b5413e839f00aa1104313862d02cd12a630a87f084e309c43dc44918fca2c043cf4469824a04740094211874e07b43cf82cb0fca122c15884af1651059e09a8211129e059c28a8ac4885b0b8c261897b0c6217ac091842d044d10262e988d887c315f42c383f90b9623621d3c4c90ce50d8622284410e4211ec1b04373840613bc0c2430b8ae605a2154c4a5061a25e446b841506e615ca0c1c29f0d59059e0b389710305089e0fb826c8443164c2c184f2842b0aa4009413d8c5613ca02ac95f01ea26a4161813500a9012e16184c902be131409e830d042a02844af86c513520b540258077053619bc0abc595002e1a9c0e6405580ae089c5a48132809713240af813d061a08540ab80a1009611a4337404b8992057c09e830d042a1b144af804b00aa166c00b86710d4e08842f088f6844f26a44af80a109520b0c09a805713362d241bf850f039a16342c9858309e60c4c01383e1074e0c2c1d54211853e08442c681f0842b1324281813d042a10240a181bf02be131403b82990bd60b0c1134409881213240af813d061a085404a809b00261314281813502ae015c0258055088210f423e83ed0922162c30685ef037e168a2f7c1f70c66253a2d1c63704fa17ba248c4c902be1314281813d061a085404d826709221f9a204c4c902be04f410a84c50a06050c16184090bd601dc14c81bf044f09f41134409842a02b4223808507961c52068c0d109a1085610a81690b35085620484c90c3211840af84c50a0604f418680fb04ce168c2cd815f02ae04d432181c70b1611a410a86070c1a253c30e85e507bd1876025805706e2153c0f846198992057c281813d061a10242d181570b3604d426486430b1611a410a86a70c0e18341108057009601544a784410bdf14cc47b45a38b3613240af84c50a0601dc14d813d061a1024161858b0d4e19d2287c00313e5140e264815f027a0c340908153082a166c234c13508d205a20dbc711006e06dc53544918c3a1f92234c0fb0b162d2410a84ca882b025433b4409899204f407f866e86e70f9c20a8b3a86af2c0c012837284cf0b7c133425d858604d408d812102a60544394825d169202544fb40d389a20d5c069413d827a1f9a1a7c4ab0c86)) (q (ReplayFast.packedGroup 6 0x7ac1be85b301ce22720b4c0bb017205844d4822502d2259408842d194fa10a44e042b980b60682158c205012e13243ea80950562058215ac3e702010ac616f830d135225bc55f856a855b1f7c1e787c8850b1614269427385de2b4204bc09710d5080e2fa820284d717942f08156834316941e488d881ab15444b94017802e0352077c2c101dd04be0d0864c81df183c5088670812f1e7c04b80ef025e198c17387a8833b13141638643026e03f454f83990b4d04be07287ae81df025c077870d0d0a2c043d640ef812e13dc3d64097825e025c0f8834f0cc62c5413583610e062aac07787e6825f0b2c0978097033a2ac2135c0e50fa506760ce826b05ea1b3414782eb090e0b9c07288110cc6204a135c2e701ca1fec33187fc833b0b0430784a311ae28442b68085033a0b9c3fd412f812a1f5425687950f920ab4244812e812f2ac404b834f059609aa04bc2cb012e1f54135c7e507962cb204bc5cf01ca0b2c04b87970fa20ab41e584af090e2caa04bc09513520c34262813709920f9c4bc88d7157a025c2b280270e522a7c4bb837d0c12184427983190e4218b43f44261832625a212ec56d135909261d48b070602154a109c213120628540c989da835304940d4423f85261a52119c1df13fd084e109818d03322442109ca3b031625020c7c213031e06440cd890e831f28e40c7893c824b08cc092837a84670cec1a38349124d084e530891b0326288a0d9c933129a0cd449541a996a224c2019c0330611065649d8a99032628da0b3c05b0251053e149840681db1d24076889c829b15b40d840b7898e15fc2c780b7168e2274327852a82670dfc00940e78b1e275205bc57f0b1e18ba059c23f0ab5029e1fc80a6815f02cc0b3408f8c461ee2046c4b30e1101d603a808d03da1f6403a8669011e1f2c3cd8b010d8e2aac07786670f99029615d80e6811f1f6403a808f0f3e19a405286550701029605285df0f41029605787e4812309cc3dc408f8cce1f9a046c7d900ea1f243338669011e1e643cb82cf011a177c168408f8cd2199c052808f059e024415c877a811f0b3c53486c90eae053c047815b05ae1e2a052c2b90fd1023615a876c80eb1f640f987df011a01d41248665014a06a43cd40a58cca029405b823304d502963328195029a04ca046c075049219940468665014906a63e682d3050906560ad8780814b0ac411981b280eb1f7c3e4824900ea19940ad87e7018a1e22046c7cd0ec21dd203ac19f049209740ca82c5093a190c26b84dd09b6057409b808d07160294349830b00ea281441183c302bd02961c5819f02ba04dc16f84cb058a190c2aa830b140a2cf427784ed0a660b3429a81eb0c06054405c80bb088209a41c182030426183c150408d833e057409b808d00ea15b41e182ec80eb0b1403a80a506c606a40e640a5858a190c17f84a30802110c3448678811b057416f8137033e0b14321836d06ee014418580a5075e073432782610fce1de413a808c87170b142c8850900e906560ca81f0836715dc3be41958ab60f4c0d9854b00de067c162864309ba136c0ae813706160dec4998a5315f6065400043818aee1de21bdca7515160d0c49941b38ee606cc3e1430b84fe0d9c13e42ed8aba1f9a172c19f05b218a216ac9cb00e20b92166c3770a6a0dba158c7a3059e0ad43b7425d8cca09263f28673049209743e442a5826a0b0c025425d8fbe0ac4246875d0ebe1a743428b0104ba0a9416a82cd0f021af40ad876e85ab0ac4246875d0d3a1af415c876d05a3056c3bf42cd84ba067c158848d0ebe1a143ae869d0c8a1af4140827506220af443c81350ed50a9615282b1091a1d7434e856f0926056c1f982c90d7a1dc2152c3a70f0509762b78493059a0fca124c24904ba1f743e687e30fd213e4166826b82b61e3212ec24904d609743ed80c502b61e2a12ec25d04d50a160ad878484d709243eb826b02b61e1a135c5df0fc1092612487cd0efa1f8c32887e88493092412e87cb03661dea12ec2b1154d09263e3877703670b3c15a41599336021a0a4c2bd10f1048e0048007013605a206ac1a106221a6a068ca1d0326294a067c1490211025604a87c8815b0f2c290409587a2025443580ad019e12bc06a87030e1a1ba434282d503660c2c53440cf815a0254244852103661f8a056c095002e21ac244879305da1c0c3868aab0dd21a14056879905aa21cc3c840ad8b3e0b4412e86db0f21025600b80950cc612bc1c04095812a122405682ad095e14841c587ba815b025400b87910f320924386868510e5025643582a50bd6025405680d1095e0354383826b019d0346091801705be12243cc82490c8212c43b4837b0e06187c37480d107c605641428b2e874f0b2427c43a596420bb21c5c2c9165503462628077088a02b406843818f2a17c43f2436785b22d1202fc05f002507d63dc81f50f5507162f481c5081d05f618b817c81ab122406a4341895a0d0212ec3c104b9088e111850e83070af40c1436188920e920ddc29f03750d5617c84e0854f14e4153430f87160c3a12cc25915c90d3e00b87d48683121c1df430f8a022d7a185c2c90f6d0bd61658a6885ab13144bd85eb0b3a02b412e42a989161882152c01703dd05a64cd816884f7008c33542618dfe084a11fc23f0aa9097625786d0834705e40d141e98bd6) (ReplayFast.packedGroup 6 0xde1b880370f81018e03187c081030204305411b857e0562052c4a1092e0aec3458757014a0504227847b04b9043609b84bf0c8a115454f811b02420ad409940ed86061ca205ec913084e23c2030c3090ad20c1a021c0bd01da01840218ac10a86025e04b87c081db01bc5c880430b91018639180ed04a60164550806111b20bca076c04303b20dd40e3825302e6043413787bf0f6203b43e141e985c21bda0ecc25301d1071e0218253064a0fd404b41b380ce01bc028836c83631ea440a85fd1021025e0d881b3012e071c496407b80f6004a0ebc555059a156a0ddc5930375072e0e588eb12fe062c4ba41cb8396239c0c688e48397066413041c783660cc449c41bb85f61ad20dbc00116262be448441b38362025c1a3832f125d025e1a58349012d06c60d9894d069a0cdc54141af94c6063451241a9844e17120cec22f03ee09f2068c0d1122d05f628f8a4e82f70b7447c416b944e06340b0416985222762092c49d071500de09281b7006e087a092c1b7024a0cfc193892e824b249c1998a6e82470f9c1f7810880d72bb403540d385b218cc0694015802a1132088c111024604940c689b9084a291a0b2c1970322276a0b0ca3b142a0624532414b90d2232c21288ae827f23ec18a836c824b286c21289b08247296c0c68a1e8223278432989dc81fb02e408c40ef8c6203ba072c6470c9213ca03ac01500e902de0d48125016e0dec19f8a78816f0d2c58d40ad89521fca04ac7d9002b0054558401785be04640bc861b080a09b200ac0e5002a044400b8095016e1eb424581ed015a1e3a05bc111016e122c1e584fe816f005c3f24095802e044404a801502f502561e580170222025415487e0812b0aac5538110805b03143c54017822212c407280b7012a18f4091813f0d8e1b3434f8aab051e1b9430f80170faa052c07e802d07961344223878915ee0fec4b78abf0e51052e09f86cd051e0f2c2588161099d048e07280950c7a044409f83cb024504fe1678a690f29048e1638095024628440a580e5073218142d581651662162408884b10d8e1b3434f8aab051e1b94268861f088e04fc225802d08621e2209fc13f02fa119c2b2414b81ca025431e8111002a052c08884ff02c3121c3e7412381ca048c04a414b8f1e123c3d340958222025407287c909120f4429081ed0f29048e31e81f281cb1e7c0728111816e1f9a077c469087d02de00a87ab156202dc43584c702d2081433187df07ae025407e819d095e1f54173879f04ea092c1d28281088e112c23286c708ce1ba411d826712de04341c781f50f720b24120861f084605ac46c40b7956221ac0b486630f9e1f7c1558487012a02dc3ca80ef0faa12bc1eb82f1099e16f4164870d0f3e1ee4342863104220a0413781e881df121c1eb82ab095a11241b083e505e2092c382828905160a3409186b30dde04440a581b1035e0ff41bc80ee816f1f7c1eb834f0c7a12b40b0879e812b025405b87d482d31f94102816909ed069613a8280833716141ed83aa832723f421388ef135e064c4d34129809a04a20bdc7a908161eb205bc015016e05a613a8b2082c30aac2de40ed8c4603b2092c4470249055600185ec814f13ac053413982720b920a6c0e3040504be04c812e825b0d5c08441238412081c1a041118bf208240a684de81ff14fc5c740d589ce0352077c56d010a09ca03fc45300fd03b612182f6802b005443540e785b205dc11340d382f2089a05bc4ad055901c61f580fe80d7134c2da406393960b54038806b00c5025e1998a84811f11b436f401d8bb22b0a00bc08f0fcd00562648017040a025c5a985d3002a0ac420e82df026e058415f80b703ee08ac1b38aef1546117458681a503ae00743378257098e165c55c899b1291007611585db0ba61794255847913aa0f2c1c1898f151e0074113853f022102de1028097002e13240b085e10bca07b400a82b1083a09f41e580b70cde131c1ff863b01a60e7c0ee80e711ae2a9413540e7899211745868a51145e064454540d3883a0184005816f04d502de00b827d0bb617842f280150562107426484a308ba2c340e38a8d14a22a2c539819b0f920e3406940158992005405b822b02c102de2648015002e081404b80b7098e174c0f682b1083a09f40b082df057e26a455a81bb155a25bc13385b903d502de077866e802b081404b82df0992005405c80bb03ae2d4c05b8160802b2ac4158841d161a081404b80170992176c2e985e5157e26a415f841d08ba07b416f80e7073e01dc33786e3042a28440b283590e3e03b413e82470c36005419c898f151e04461db8a8081db050c088829502f62592073c5d30bc207b416f8155023209f4073866307fe08cc31d81eb15ba0a7c4b640e784fa19bc31c8a1102ca183438f816f13be04b450c8b4e816f26a44f8401d826e103200bc4c9003a081404b82df002e02e405d81d7156227c4339812303e5005e05b84c9003a0ac420e8205012e0b7c09b80e7098e0e7c1198673058203b455884ab03e609440cf81cb002e07ac15085b1070503b609b830b16fe076446c40e7899219c205bc2b1083a081404b84c90ce60b04338801d026e02dc0eb830b02d102de25382c105be0e7c11980e70c1e128c1cc854901da02dc0f5827d053e1d52073c39f0466131c16f813704a2129c14f81fb0542))) (q (q (ReplayFast.packedGroup 6 0x108c21289c2801b15c44df4009801205ac579400983b614bc01383e701ee03641198485001a0c2401980070011076e58b8305046e0c1c2738827012d075e0578294839b17541d441bb8456082411581bb124a088c49641bb845609041258a6c834b28e44cb81d1153901fe27985ab00fd05d633d86ab02e9006607b847b08ee159c140843c8013036400c8233001208d209dc05102762b1a04ac5dd012904960928094830b0a2c04a40938126025200cc0190129056e1378094829b2b6c04a41398d620252030c061012904ae0dd8094824f107c04a41238e5a0252084cb610129040639b809481ff1ad404a40f7897a025206dc4550129036624c8094819f199c04a4089897e025203ec665012901ee1ee809480d70f6404a405989ae0252029c49f0129014624d8094809f137404a404983d2025201bc095093614c4035402b81b2093c015807a80630a7c04a803700620124161815b026a2d6413f80f9009e1d6c1388050809f0254027803700920b0c0cf813504be15d40f481ed00ea18f4336404f826a0a8c322829d00a500de04a803100920b0c0ad8135001e01740bb8059009e0a7c300807503da08ec04a827104ee01442ad832b006d01463ea80c700fa05f2018c29f012a0124018800700ba0164300812308aa024a018c09500a212f4024815b026a15cc044857503da076c58c80950112014c1b981ff04b205e42718109006209ac3364053833e014a044c19f0a82061416c825b0c62014e265805280a3012400783ef01b603641528051030a04e4029c1ed0cd9014604a84bd0a82150c2224049811207b4336809500ea07b407c805100a60b0c09a8645097e012c0b8814d0b26091402481d680fb1be40254051812a0144037845b0d960a7a028c0950112014c161815b093e04d406780f70faa07b413b8603152e0144138817d00fa09dc3ea817d005b187c3ef87e7096a00b207bc09500a6033c161849f097a0a7c0128123087a014454b40cf812a056c09340c78faa04ac31c817c817f136404a40538112014c14f409b834a0252031c111032e06244d94055899a108441c4049812a127c09a83930091014e04a819f05b20b0c0ad827f00a60024003809b006207b40e680750b2602fc0f582650cd9014e13f82d9058604d402980cf16ae0a8c1314053812a09fc03a8135058607b4050805303ca01540ad80f700c609a420d81670476156c040c2070129018e04a80a103da04d40cf82d9058608e429c82a7044218d433c824905560acc0ea84d900de04040314055812a07b424f8135097a048c39880550346031c2da4053812a09fc16c819f03d6149404080d916ae014c105837f04de09b40134081812a0b641348263054607f4067808101fe08ec2ad820789b6081c04a423b8bfe0252040c095097a1154040416b800e1a420b2c057156d05860b5816502c10826123823b04122482119c233048622f410f882e8487091c10a88368467095c419403789b200da05cc0b908e505ae0b589e8845708ac5398923048629aa115c22b04ba08cc540422b925608ac49842ad8e2e1afa052c0330806003627380a5001a0c7a0cec19d04fd095e45c82171191069626e80b683431afc08585b70c3504364d788f3031626ca080c10b0d7e198207dc0fb14f6087c53f40fb84ae097454c40a589d20c041c140898c7a01d2038c2b90b320682034c7e500d202540ad877909ba01d426d80a50d920692034c075012a04340ad849b098e0b8c322813700e212141f480f900d20f6417c835504da0f3404480b706da251c0d04089810a15b42a389f90b8e088439d80a30d0616b438c406981f201c403a8095021a16ec26382e3055a01a410385d70a9a0c0426e86b080d3251c39980690052022426e865a81f3136c04a4071812a01d42dd84db08f6040423d80fb06fe043424d84c705c60ad415c8119056203e42318071072201a42a6809685630ae426382e30d820ac215ac47b01f60dfc26382e3073e1a5c009894700ae0ac626e80970bf61532086c4c70c8a04dc22a8a9f021a0ad434b8418855b169408588d8855721f40508171037618ba03cc37d00f1033e0cf82d90432033a154c3b10766261a150c401161d0a7e4af8074852b0a5414f84270852262a14fc87112c50a564c68995084a259a147c33d02b90a36050815c85170b7c26089a48513238410a88e2810312641f386d501021212140c65d10a500561fb801484e70144515426f897a2a7a127c24f0a5905f628b817d148a10a452f417d884a05f20d9c1b3016d09b61ec8b3484d70b142f986788033126400c426185a229b200ac325002909761a187c084af0d143e0406580ca1f02128c3c70f81092e19f87c0848f0d243e04243866e1f02120c3330f8108ee19787c084670cb43e0422b86521f02111c3270f81087e1a687c0842f0d2c3e04215868e1f02043c135010d03be26180ee81ab0f6c06a40a789e2029a108c6690129082619d87c0840f137404b4203806a1d8c10b41fb91ae057209ec08f0dc60eac21f837d0279021e15f8223010d048656a812111d2252a0d7c1af13cd07d623f847b0e2e10d413641d783ae02de05b83770f8107660018afb049a0e4454f41c78bc2025a0dcc15b012905ce22c809482b306e42c24141944e062c48f413389820252090c0cb0192237a04bc375012d) (ReplayFast.packedGroup 6 0x3fc02f853b0a7e07c40f9804900ff1654336407182f609f202fc019002a03fc008822103e5011e29a8353175e03fa008c015003201ac00883530399004600a8019008e0bec02f83130a86004202fc05109e60df40cd40118032011c022800311ee09fc13e867d05f20bec00a82110c260bf4035805100221b8c08180cb0a7e0c5c5ad815d05b6046401940118032011c022800311ee09f413f81f700aa19f417c82fb002a084430982fd072a161429f831700be00441f882450266059c01984750536030c041405f91ee09fc02a867d00262d6c02f80db0489017e13e80e101ba08fc0ce404780320054015c5db01fd0056139801900be011c00a800300d607bc07c80b705f20bec1cb83a30b560364054853f0a860c5c10888f700aa184c13e827f05b200cc015819d15fa0afc50481ea80bf00540f9404b80a213cc1428554808f00641a98535002a01ac028804709e6134c2bd81f2808f15440f9403f8146050c0a3819c802b000c00c806b00a2027c04c803f00be14d41ad8221022e134c2798551024a0054391875b01de19b200ac35b00d6045c09c80470132027c03883150026142404a81250aa212042418099013e01ac33680ef04fa24040e181f100960b840fc80df04ea057c2a88015036216fc27d40718aa20284092866d00e20572032c1f105c2018202fc273007e006403580f9016d00fe04c809f003201ac028804506a20bec1a98397005e1c8c01f805580aa0874066403f808a000c00c835300a201ac04f809906a20bec1cb802f0e4619f417c803f062e0164065403f8142036c028801900d6027c04c804506a20bec1a98397005e2b7c009800307461c8c27e81b711ee19f43ea82f9090a038406e80e300fe09fc2e18003057a08bc30982110fbd00be07b8ac1062a039402f4003805e1c04017835900320bec0358035062e000a01ac05109e608844f24003805e006401a800305fa1ce40c0835912be075410682fd00d60144411808f0206004c05a815d02a60552017c019006a01ac017831701f20ebc05b402f803201ac017803509e6144c07f80f9027e0502017c051005d00d603580510a6a0d4c28684f3005f0df426987b50299000e0b680f9000600640358051016e080c17d82fd03aa0d64401835d0dfa06d404781030dc60f54279831702362594017828f03e100be028811b00d607b40ae80c1029200fa00dc1c1037e03fa00cc0f9176a0064037809a8033156400d81a1005e00d402883ab0b52016c08585d301f2006201ac5a900b6001c007810b01ee043c2e981f304ce0a32017c5a9000e042c07b804515d200bc08481d910062c8c0c08122805f0e742e8807b0b52016c0228ae90cfa23dc0ca81f30cf20af411f827880370114574801b005e02fc47e80350d7e16dc3ea807f043e02f40c68193120900d657480450cfa0e741cd839100f6014407b81f302d219e41498297090a07d447b8277057a19e2017c01b0722000c0848519006a07540b780f909aa13cc29f802f01ee056c07a8738805f0eb403d8ae903e2018416f839d03f5006e0228051034a009c00d8519006a07540b7824d06ba06d446b80f904920eac29f802f075a05740a4827d007f0244090402f80ca0fec0ae401b834a03e4000c04515d206dc01388fd042a091c49f80d7008a0bbc000855f15d206dc47e8247042a243429488ff0a0223dc33e80f7003600bc219853f074208c4052402f836e23f410a810d01ee091c486816b16e610fc11e808f005e0714109401b81ee14041238215008a10d41d088e3035a006c187872b0cfe00fc0b141a5808a2ba44118251036d035e35f85b701ae1f520d0c51106d1052e0f3814a8333039417d8026828328ac05b410586de06ea065c05101ca0c8c279800f06fa168203fc8fd021a109c4a18a3d0316285a03dc07b00e900f61f6807e801302dc0048096802b141c284850b0a1a27a45208a6714b20e1c0e786d90dea01d400a891f0196262401e8140802b142428380950a1603fc520836b06be297452680f1020a26ec4d084250029037e1bf848300d605cc00c80f103e608045c0809f062a037c009418f876a26020bac3b1076e260a07dc58d03dd036e099815c81b3161403f40d7848e036410a842711e502960db80a50395032602883aa814b0324065828880e704cc03b406586fa0dfc2798319002500860e786a5004101860f9851d03e100fe102827e80770bec07f40018002018457480a501b628e401d806509fa063c126850503021c0409189a312b60c6c2db83ad02161afc28d89c9132e069401f823d01ae01cc0ba40db8ab20296574800100c229fc51481c90a1a062c4f74061800224a42ac893c8003000449480db1276085449a883b0e9e03ec01f8437032a14fc35f80a5063e001c030419580a20e4415640fb81b624ec10a89350a8e1d3c57480fb01ee076427e40fb8faa16dc21388f481b703ec06d824d0a8e2ba427e40fb817e24d41d688ed02160ed44a24001800203ea052c0a5163d000610f85470002066419081948333087c10b8001151a1d3c07b81d903322832000c217017e068406d824d033200020d0c0bf064228cc1d6845f0d9e042c4c889c7007e2a540e8823d0f3e06843dc40fb842e151c07d80bf14ed05ae06c8a93043e24da06cc215048e250a019c27f044e09f2006c261001a)) (q (ReplayFast.packedGroup 6 0x178403d80f9016e0d640038097158204cc09b801905f6066417e8159000a0e84008827d00131d6c47b40078bc203e403d806f012e0024003802d0461001e000815d00320b7c03d806f01f2025c0038009004e2ba405b80730bd610d400d827d049a178a003c5b7075a01ca000c00100e9001623d803c8003016407c801900462afc029807b0bb6174c00083a9000e046c13f8275000a011409040078002001c2e985db00f60ea42f0805b0032017402281ed06b2008c00c81b9019e004c47b4007800e06e403d85db00020ea402983ab06fa023c2e985e10422033c04b806f009a01b417c843d001a003c093801504fe09d4063400f80460064003807b012e01b423883a900de0bec17c804d001e07b40dc80cf025a05144b6801384fa017c2fb400d809a06e400c80cf0c2e267c5b8812701ce195c0104001837201ec2e985e100a6008c108801903da04d404e8bc303660d641cb80130002025c03782f9147e01ec01f822d0019000603d85e1013a06cc00c81ed06b2174c2ed80010026017403d85e1013a06cc0228397003207b41ac8053026a0bec18b80d9015600fc47b401380f6178404e81b3072e00640298023157e004c5158097004a0bec0178323005b13bc001402580a604d429e83ef0639008e0dc805300f600e42ed80f90bc2025c0b2805716960eaa010c091018d006600c81b9019e1f9c3bc879f055e27aa00dc133027603b200cc0cf0fce1e2412a879e802b0404093827f029d00460288103075611a409e863308ed003613a8005800a290c0ba8a56800b0aa40c78a4a80070014001800c800b000c2ad8010800703e4002800300f6071a008c00500060202006c00d04fa09fc3a781f103e6067c16c81f709960c44336400d800a00340f881f30022005417e82fb0036200c00c401b83e20b640f981130aaa01842998269160a03f4018815c803323dc02a821903a90056002800300d603e4082401185b201ac0ef81dd02f205dc26a812f044213cc01d82fb013e1d3c09c8013090216ba006c06b000a000c00680f9040100360f9809100d60014001800d122a290c52587df0b8216fc5238a4903822ea44ee818b143500363ef800d012201ac1e68a56801b1f7c0f88091000a01ac1d881750b3e07740f087e701a2057c04483c4800b03e4002800d043604cc00c807705b605fc14882990c0601bc0dc8047000600441088015012209f41b682f9168625240ea896b02ae174c1da81ae80330014037841705fa03c407f80fb0021003607c800d00221f543018129000a086c067800300321b0c0eb4019800a07bc008800d00de00540018047023a01b406a8005019e135427985450c3e02bc3f382b70f11005602380410031004600281f0801b011c001800d008200440378019002a141c01d811701e2024a00ac015173603c45c4814c8033153c2a8804a80232b5c006c00d02e601ba006c06f008e0014001811d001a07c40f784170b1a023c049400d800a2f0c0ae895f03dd0016023800300a201bc002800d01ee05cc00c815d026a00e400d806d00ce105c0c38441012611ec23e801106da0bec01083ab0e022f0c05081f30422036415081a302c208b413880ad016225aa010c8230bb61d245d181f300c208a40184011808e0104008814c8037009417e8023023a0e2413d895f00f20ea200cc06f008e05cc07b80190a4a054400e811d0bb6141c00a401985be061403b841705fa008408e400d80de011c001800d02660b7c00d818500ee105c17e801900430ea40e681071752018200dc00d05be04cc03780470bb2149417e801d0036073428389fb00fe07ca00dc04700de149417e8003003303e41b6400d807203e4023800d008200440e683a903e608842ca81070a6e019433640118bc20a340f9400d800600143018129008e01bc1b6811d00da003403382fb00a21f540f980110296067c0ea828706ba06f40d3803507560574241822512be021c0b88183005a0062006c1ed06b200443ea40058c0601bc023800301f200140f980cf0bc208442e9836d023a09f413f82f905f60d640368525082e0b6430d861303d6187c57e87a503720122002c04701f201bc00181ed000a04cc16f801b004201dc0c2841700860032010c04700de14942ec8151023a04ac059401b85be011c0f6860300de006c29285d90416077408e812b173600ca00dc2df008e04cc0f6806f00ee0614074841704a60036095811d05fa00dc030400580720014037804702ba00c44af80a1083604ac01a80d304f90016301812901f2000c00281e30cb204540194005808e1f540f681ab00de0e1426a80630082006c13e827f000a0b64102802100c2083c0064063808e01bc1b6811d05f601b4279806500c2151416c863880bf187c024c7e70f1202c415b404780d601ba020c36500dd00de2d5889d006d00660f18aef0a8900565cd84408023044400881970322274c02089ce802300440318189146a10945164011941627d421289ae8007006402482fb002a00440358003006a07ca001c049008a006400a8011008e000c2a188f70a7613b417d805f011201c202fc019009200540088047008a000c2a1831705fa14fc29d805f010616540f9408380d601440818013010607cc47b805502d207c40ae8017135609da041c1f3058619e202fc0110cd9012600c80150022) (q (ReplayFast.packedGroup 3 0x57403a8001000e0024005807d0fe9002e5538acf15fe0a0c3b387eb0d7618f40e987ec8013001c03e87e7018a0002003c78909ca1f92000c0010fbd00163bc87610fcd0006000815d003207b403a800501f2006416f8009000e01cc05d800d0e462b7c0d4400781f217840038019023e0034391800a801b1784003807b09ea025a005c11f05be01ec21c83c9064602e400b85db003e2b0c3974009800e03542f0807b04fa0034074800b012e05bc004400d8032033c31c809104fa1f5416f807302fa00b45c7400580320b7c099800100f600143018a9b00ea003403982670bb60072006c007082e00a4015400580ea) (ReplayFast.packedGroup 2 0x800500fa01d4002804f0c8a00241578131000e01a43f287cf0c7e022c24b80eb0f2a1eac00187d500160ba41f986c70d9215b4046868b06f203cc04280c88017001c09b82cb05921e7c10c87b88007001c07587ab092e10b43dc82c9130a17e40538002800b001c0dc80048013001c0dc8778800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18549 : (runProg 6 (evenMask 217) (s18549,get4 s18549 0) p18549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h84 h88 h103 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u8 := (R (R (R (R (R Z4748 u12 12) u60 60) u72 72) u76 76) u124 124)
  have u20 := (R (R (R (R (R Z4949 u12 12) u60 60) u76 76) u84 84) u124 124)
  have u32 := (R (R (R (R (R Z5009 u12 12) u60 60) u76 76) u96 96) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have good : Claims4 f s18549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5531,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1299 93),Z7540,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2170,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z233 65),Z6406,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1468 29),Z7769,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2325 109),Z3335⟩,⟨⟨Z505,Z6801,Z505,Z505⟩,Z1755,(R u49 Z2529 49),Z3756⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z7119,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R u109 Z1917 109),Z2769,(R (R Z4923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5976,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1349,Z7582,Z1349,Z1349⟩,Z2196,Z3011⟩,⟨⟨Z293,Z6540,Z293,Z293⟩,⟨(R u93 Z1494 93),Z7844,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2360 109),Z3464⟩,⟨⟨Z556,Z6839,Z556,Z556⟩,(R Z1815 u97 97),(R u49 Z2578 49),Z3799⟩,⟨⟨(R u93 Z1076 93),Z7245,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1968,Z2796,(R (R Z4977 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6024,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1383,Z7694,Z1383,Z1383⟩,Z2239,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6612,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u93 Z1533 93),(R u109 Z2412 109),Z3575⟩,⟨⟨(R Z695 u16 16),Z6871,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1832,(R u113 Z2616 113),Z3847⟩,⟨⟨(R u88 Z1134 88),Z7355,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u39 Z2032 39),Z2846,(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u20 (R u8 Z147 8) 20),Z6156,(R u20 (R u8 Z147 8) 20),(R u20 (R u8 Z147 8) 20)⟩,⟨Z1406,Z7718,Z1406,Z1406⟩,(R (R Z2294 u76 76) u124 124),Z3263⟩,⟨⟨(R u65 Z447 65),Z6724,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1594 93),(R u49 Z2496 49),Z3647⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z7054,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,Z1855,(R u113 Z2708 113),Z3880⟩,⟨⟨(R u88 Z1182 88),Z7515,(R u88 Z1182 88),(R u88 Z1182 88)⟩,(R (R Z2081 u72 72) u103 103),(R u128 (R u88 Z2884 88) 128),(R (R Z5052 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1322,Z7544,Z1322,Z1322⟩,Z2178,Z2982⟩,⟨⟨Z256,Z6420,Z256,Z256⟩,⟨(R u29 Z1474 29),Z7789,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2331 45),Z3395⟩,⟨⟨(R Z509 u76 76),Z6810,(R Z509 u76 76),(R Z509 u76 76)⟩,(R Z1761 u97 97),(R u113 Z2550 113),Z3762⟩,⟨⟨(R u20 Z991 20),Z7125,(R u20 Z991 20),(R u20 Z991 20)⟩,Z1937,Z2774,(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5988,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1355,Z7592,Z1355,Z1355⟩,Z2209,Z3038⟩,⟨⟨(R Z297 u72 72),Z6556,(R Z297 u72 72),(R Z297 u72 72)⟩,(R u93 Z1499 93),(R u109 Z2364 109),Z3498⟩,⟨⟨(R Z560 u76 76),Z6843,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1820,(R u49 Z2588 49),Z3816⟩,⟨⟨(R Z1091 u81 81),Z7309,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1973,Z2809,(R (R Z4987 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6068,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1389,Z7700,Z1389,Z1389⟩,Z2243,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u8 Z357 8),Z6630,(R u8 Z357 8),(R u8 Z357 8)⟩,(R u32 (R u29 Z1554 29) 32),Z2435,Z3615⟩,⟨⟨(R u80 Z712 80),Z6887,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1836,(R u20 Z2644 20),Z3854⟩,⟨⟨Z1138,Z7383,Z1138,Z1138⟩,(R u39 Z2038 39),Z2867,(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6272,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1410,Z7725,Z1410,Z1410⟩,(R u45 Z2312 45),(R u128 Z3304 128)⟩,⟨⟨Z469,Z6737,Z469,Z469⟩,(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R u113 Z2507 113),Z3680⟩,⟨⟨Z928,Z7082,Z928,Z928⟩,Z1863,(R u113 Z2720 113),Z3885⟩,⟨⟨Z1193,Z7519,Z1193,Z1193⟩,(R u109 Z2115 109),(R u49 Z2895 49),(R (R Z5056 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5847 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,Z7552,Z1341,Z1341⟩,Z2183,Z2992⟩,⟨⟨Z267,Z6432,Z267,Z267⟩,⟨(R u93 Z1484 93),Z7801,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2336 45),Z3417⟩,⟨⟨(R Z533 u12 12),Z6815,(R Z533 u12 12),(R Z533 u12 12)⟩,(R Z1789 u33 33),(R u113 Z2554 113),Z3767⟩,⟨⟨(R u20 Z998 20),Z7147,(R u20 Z998 20),(R u20 Z998 20)⟩,Z1951,Z2778,(R (R Z4954 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6000,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1359,Z7606,Z1359,Z1359⟩,Z2224,Z3044⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z6584,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,(R u32 (R u29 Z1504 29) 32),(R u45 Z2385 45),Z3506⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6856,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1824,(R u113 Z2602 113),Z3824⟩,⟨⟨(R Z1117 u24 24),Z7321,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u39 Z1983 39),Z2828,(R (R Z4992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6088,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1393,Z7705,Z1393,Z1393⟩,(R (R Z2267 u12 12) u60 60),(R u128 Z3197 128)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z6660,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,(R u29 Z1566 29),(R (R Z2460 u16 16) u64 64),Z3620⟩,⟨⟨(R u80 Z755 80),Z6951,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1846,Z2666,Z3861⟩,⟨⟨Z1167,Z7493,Z1167,Z1167⟩,(R u8 Z2045 8),(R u128 Z2874 128),(R (R Z5040 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z6366,Z194,Z194⟩,⟨(R u32 Z1414 32),Z7739,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u109 Z2316 109),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩,⟨⟨(R Z483 u12 12),Z6766,(R Z483 u12 12),(R Z483 u12 12)⟩,(R Z1733 u33 33),(R u113 Z2515 113),Z3725⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z7087,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1867,Z2749,(R (R Z4909 u12 12) u76 76)⟩,⟨⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),Z7531,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96)⟩,(R Z2133 u97 97),(R u113 Z2933 113),(R (R Z5295 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5960,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1345,Z7559,Z1345,Z1345⟩,Z2187,(R Z2996 u124 124)⟩,⟨⟨Z283,Z6500,Z283,Z283⟩,⟨(R u93 Z1489 93),Z7818,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2356 109),Z3430⟩,⟨⟨Z550,Z6833,Z550,Z550⟩,Z1811,(R u113 Z2558 113),Z3774⟩,⟨⟨(R u20 Z1005 20),Z7165,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1960,Z2782,(R (R Z4965 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6008,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1374,Z7618,Z1374,Z1374⟩,Z2235,(R Z3048 u124 124)⟩,⟨⟨Z340,Z6602,Z340,Z340⟩,(R u29 Z1509 29),(R u45 (R u39 Z2397 39) 45),Z3536⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6863,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1828,(R u113 Z2612 113),Z3830⟩,⟨⟨(R u88 Z1125 88),Z7347,(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u39 Z1998 39),(R Z2839 u103 103),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6136,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1400,Z7709,Z1400,Z1400⟩,Z2273,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z434 65),Z6684,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1590 93),(R u80 Z2479 80),Z3637⟩,⟨⟨Z776,Z7017,Z776,Z776⟩,Z1851,(R (R Z2678 u84 84) u124 124),Z3875⟩,⟨⟨(R u88 Z1178 88),Z7497,(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z2067,(R u88 Z2879 88),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6371,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z7748,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,(R u109 Z2320 109),Z3319⟩,⟨⟨Z495,Z6795,Z495,Z495⟩,Z1749,(R u49 Z2524 49),Z3732⟩,⟨⟨Z980,Z7091,Z980,Z980⟩,Z1871,Z2757,(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u93 Z1286 93),Z7535,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2152,Z2946,(R (R Z5478 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5635 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1304 u81 81),Z7541,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2171,(R Z2972 u60 60)⟩,⟨⟨Z244,Z6408,Z244,Z244⟩,⟨(R u29 Z1470 29),Z7770,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2326 109),Z3337⟩,⟨⟨(R Z506 u76 76),Z6803,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1756,(R u49 Z2530 49),Z3758⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z7120,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R (R Z1920 u97 97) u103 103),Z2770,(R (R Z4925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5978,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1350,Z7583,Z1350,Z1350⟩,Z2197,Z3018⟩,⟨⟨(R Z294 u72 72),Z6544,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1495 93),Z7846,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2361 109),Z3465⟩,⟨⟨Z557,Z6840,Z557,Z557⟩,(R (R Z1817 u97 97) u103 103),(R u49 Z2579 49),Z3811⟩,⟨⟨(R u93 Z1077 93),Z7278,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1969,(R u39 Z2797 39),(R (R Z4978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6036,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1384,Z7697,Z1384,Z1384⟩,Z2240,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6616,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u93 Z1534 93),(R u109 Z2420 109),Z3596⟩,⟨⟨(R u80 Z708 80),Z6872,(R u80 Z708 80),(R u80 Z708 80)⟩,Z1833,(R u113 Z2617 113),Z3848⟩,⟨⟨(R u88 Z1135 88),Z7360,(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u39 Z2033 39),Z2852,(R (R Z5020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 (R u8 Z153 8) 20),Z6160,(R u20 (R u8 Z153 8) 20),(R u20 (R u8 Z153 8) 20)⟩,⟨Z1407,Z7719,Z1407,Z1407⟩,(R u45 Z2297 45),(R u128 Z3292 128)⟩,⟨⟨(R u65 Z452 65),Z6725,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u93 Z1595 93),(R u49 Z2499 49),Z3649⟩,⟨⟨(R Z908 u17 17),Z7059,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1859,(R u113 Z2713 113),Z3881⟩,⟨⟨(R u88 Z1183 88),Z7516,(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z2083,(R u88 Z2885 88),(R (R Z5053 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5811 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1323,Z7546,Z1323,Z1323⟩,Z2179,Z2989⟩,⟨⟨(R u8 Z261 8),Z6424,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u29 Z1475 29),Z7797,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u45 Z2332 45),Z3397⟩,⟨⟨(R Z511 u76 76),Z6811,(R Z511 u76 76),(R Z511 u76 76)⟩,(R Z1762 u97 97),(R u113 Z2551 113),Z3763⟩,⟨⟨(R u20 Z992 20),Z7138,(R u20 Z992 20),(R u20 Z992 20)⟩,Z1940,Z2775,(R (R Z4935 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5992,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1356,Z7597,Z1356,Z1356⟩,Z2217,Z3041⟩,⟨⟨(R Z299 u72 72),Z6572,(R Z299 u72 72),(R Z299 u72 72)⟩,(R u32 (R u29 Z1501 29) 32),(R u109 Z2365 109),Z3500⟩,⟨⟨(R Z561 u76 76),Z6848,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1821,(R u49 Z2589 49),Z3817⟩,⟨⟨Z1095,Z7311,Z1095,Z1095⟩,Z1974,Z2817,(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6072,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1390,Z7701,Z1390,Z1390⟩,Z2247,(R Z3181 u64 64)⟩,⟨⟨(R u8 Z360 8),Z6632,(R u8 Z360 8),(R u8 Z360 8)⟩,(R u32 (R u29 Z1555 29) 32),(R Z2457 u16 16),Z3616⟩,⟨⟨Z722,Z6890,Z722,Z722⟩,Z1837,(R u20 Z2647 20),Z3855⟩,⟨⟨Z1140,Z7390,Z1140,Z1140⟩,(R u39 (R u8 Z2039 8) 39),(R u128 Z2868 128),(R (R Z5027 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z6350,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1411,Z7733,Z1411,Z1411⟩,(R u109 Z2313 109),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z478,Z6742,Z478,Z478⟩,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),(R u113 Z2508 113),Z3684⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z7084,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1864,Z2731,(R (R Z4904 u12 12) u76 76)⟩,⟨⟨Z1200,Z7522,Z1200,Z1200⟩,(R u109 Z2116 109),(R u113 Z2921 113),(R (R Z5219 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5851 u60 60) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1342,Z7553,Z1342,Z1342⟩,Z2184,(R Z2993 u124 124)⟩,⟨⟨Z272,Z6436,Z272,Z272⟩,⟨(R u93 Z1485 93),Z7806,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2337 45),Z3422⟩,⟨⟨(R Z534 u12 12),Z6816,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1799,(R u113 Z2555 113),Z3769⟩,⟨⟨(R u20 Z999 20),Z7154,(R u20 Z999 20),(R u20 Z999 20)⟩,Z1953,Z2779,(R (R Z4962 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6002,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,Z7607,Z1360,Z1360⟩,Z2229,Z3045⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z6588,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,(R u29 Z1506 29),(R u45 (R u39 Z2393 39) 45),Z3528⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6857,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1825,(R u113 Z2603 113),Z3825⟩,⟨⟨(R Z1119 u24 24),Z7326,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u39 Z1984 39),Z2831,(R (R Z4993 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6114,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1394,Z7706,Z1394,Z1394⟩,(R (R Z2268 u12 12) u60 60),Z3201⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z6676,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,(R u29 Z1567 29),(R (R Z2461 u16 16) u64 64),Z3632⟩,⟨⟨(R u80 Z756 80),Z6984,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1847,(R Z2675 u124 124),Z3866⟩,⟨⟨(R Z1172 u24 24),Z7494,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u8 Z2046 8),(R u128 (R u88 Z2875 88) 128),(R (R Z5041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6368,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 (R u20 Z1418 20) 32),Z7741,(R u32 (R u20 Z1418 20) 32),(R u32 (R u20 Z1418 20) 32)⟩,(R u109 Z2317 109),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩,⟨⟨(R Z485 u12 12),Z6773,(R Z485 u12 12),(R Z485 u12 12)⟩,(R Z1734 u33 33),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3726⟩,⟨⟨Z936,Z7088,Z936,Z936⟩,Z1868,Z2750,(R (R Z4911 u12 12) u76 76)⟩,⟨⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),Z7532,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96)⟩,Z2136,(R u113 Z2934 113),(R (R Z5310 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5964,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1346,Z7579,Z1346,Z1346⟩,Z2188,Z2997⟩,⟨⟨Z290,Z6504,Z290,Z290⟩,⟨(R u93 Z1490 93),Z7825,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2357 109),Z3452⟩,⟨⟨Z551,Z6834,Z551,Z551⟩,(R (R Z1812 u97 97) u103 103),Z2575,Z3793⟩,⟨⟨(R u20 Z1009 20),Z7206,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1962,Z2785,(R (R Z4970 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6012,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1377,Z7620,Z1377,Z1377⟩,Z2236,(R Z3049 u124 124)⟩,⟨⟨Z343,Z6604,Z343,Z343⟩,(R u29 Z1510 29),(R u45 Z2398 45),Z3540⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6864,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1829,(R u113 Z2613 113),Z3831⟩,⟨⟨Z1127,Z7350,Z1127,Z1127⟩,(R u39 Z1999 39),Z2840,(R (R Z5001 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6140,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1401,Z7712,Z1401,Z1401⟩,Z2279,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z440 65),Z6692,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1591 93),(R u128 (R u80 Z2480 80) 128),Z3639⟩,⟨⟨(R u80 Z807 80),Z7022,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1852,(R (R Z2679 u84 84) u124 124),Z3877⟩,⟨⟨(R u88 Z1179 88),Z7498,(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2068,(R u128 (R u88 Z2881 88) 128),(R (R Z5049 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6372,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z7749,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,(R u109 Z2322 109),Z3320⟩,⟨⟨Z502,Z6798,Z502,Z502⟩,Z1750,(R u49 Z2525 49),Z3733⟩,⟨⟨Z981,Z7093,Z981,Z981⟩,(R u45 (R u39 Z1873 39) 45),Z2763,(R (R Z4919 u12 12) u76 76)⟩,⟨⟨(R u93 Z1287 93),Z7536,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2156,Z2952,(R (R Z5503 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5757,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1307,Z7542,Z1307,Z1307⟩,Z2176,Z2978⟩,⟨⟨Z247,Z6412,Z247,Z247⟩,⟨(R u29 Z1471 29),Z7776,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u109 Z2328 109),Z3339⟩,⟨⟨(R Z507 u76 76),Z6804,(R Z507 u76 76),(R Z507 u76 76)⟩,(R Z1759 u97 97),(R u49 Z2532 49),Z3759⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z7122,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1924,Z2772,(R (R Z4928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5980,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1353,Z7584,Z1353,Z1353⟩,Z2198,(R Z3023 u60 60)⟩,⟨⟨(R Z295 u72 72),Z6548,(R Z295 u72 72),(R Z295 u72 72)⟩,(R u93 Z1497 93),(R u109 Z2362 109),Z3495⟩,⟨⟨Z558,Z6841,Z558,Z558⟩,Z1818,(R u49 Z2586 49),Z3813⟩,⟨⟨(R u93 Z1082 93),Z7285,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1971,(R u39 Z2801 39),(R (R Z4981 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6052,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1385,Z7698,Z1385,Z1385⟩,Z2241,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z6620,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,(R u93 Z1535 93),(R u109 Z2421 109),Z3613⟩,⟨⟨(R u80 Z709 80),Z6874,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1834,Z2626,Z3850⟩,⟨⟨(R u88 Z1136 88),Z7370,(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u39 (R u8 Z2034 8) 39),(R (R Z2864 u24 24) u64 64),(R (R Z5022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z6204,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1408,Z7720,Z1408,Z1408⟩,(R u45 Z2299 45),(R u128 Z3293 128)⟩,⟨⟨Z455,Z6734,Z455,Z455⟩,(R u32 (R (R Z1627 u16 16) u24 24) 32),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3651⟩,⟨⟨Z926,Z7061,Z926,Z926⟩,Z1860,(R u113 Z2714 113),Z3883⟩,⟨⟨(R u88 Z1184 88),Z7517,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u45 Z2084 45),(R u128 (R u88 Z2886 88) 128),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5814 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1335,Z7547,Z1335,Z1335⟩,Z2180,Z2990⟩,⟨⟨(R u8 Z262 8),Z6426,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u29 Z1476 29),Z7798,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u45 Z2333 45),Z3399⟩,⟨⟨Z512,Z6812,Z512,Z512⟩,(R Z1763 u97 97),(R u113 Z2552 113),Z3764⟩,⟨⟨(R u20 Z993 20),Z7143,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1943,Z2776,(R (R Z4936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5996,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1357,Z7599,Z1357,Z1357⟩,Z2220,Z3042⟩,⟨⟨Z300,Z6576,Z300,Z300⟩,(R u32 (R u29 Z1502 29) 32),(R u45 Z2383 45),Z3503⟩,⟨⟨(R Z562 u76 76),Z6849,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1822,(R u49 Z2590 49),Z3820⟩,⟨⟨Z1114,Z7312,Z1114,Z1114⟩,Z1975,Z2820,(R (R Z4989 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6080,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1391,Z7702,Z1391,Z1391⟩,(R Z2264 u12 12),(R Z3182 u64 64)⟩,⟨⟨(R u8 Z366 8),Z6636,(R u8 Z366 8),(R u8 Z366 8)⟩,(R u32 (R u29 Z1556 29) 32),(R (R Z2458 u16 16) u64 64),Z3618⟩,⟨⟨Z724,Z6949,Z724,Z724⟩,Z1838,(R Z2649 u60 60),Z3856⟩,⟨⟨Z1146,Z7490,Z1146,Z1146⟩,(R u39 (R u8 Z2040 8) 39),(R u128 Z2871 128),(R (R Z5028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z6352,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1412,Z7734,Z1412,Z1412⟩,(R u109 Z2314 109),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩,⟨⟨(R Z481 u12 12),Z6743,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),(R u113 Z2511 113),Z3688⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z7085,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1865,Z2734,(R (R Z4906 u12 12) u76 76)⟩,⟨⟨(R u88 Z1231 88),Z7523,(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u109 Z2121 109),(R u113 Z2927 113),(R (R Z5232 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5869 u60 60) u124 124),Z35,Z35⟩,⟨Z1343,Z7554,Z1343,Z1343⟩,Z2185,(R Z2994 u124 124)⟩,⟨⟨Z281,Z6440,Z281,Z281⟩,⟨(R u93 Z1486 93),Z7808,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2338 45),Z3424⟩,⟨⟨(R Z536 u12 12),Z6830,(R Z536 u12 12),(R Z536 u12 12)⟩,Z1800,(R u113 Z2556 113),Z3771⟩,⟨⟨(R u20 Z1003 20),Z7156,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1956,Z2780,(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6004,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1368,Z7612,Z1368,Z1368⟩,Z2230,(R Z3046 u124 124)⟩,⟨⟨Z314,Z6592,Z314,Z314⟩,(R u29 Z1507 29),(R u45 Z2394 45),Z3531⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6858,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1826,(R u113 Z2604 113),Z3826⟩,⟨⟨(R u88 Z1122 88),Z7344,(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u39 Z1987 39),(R Z2834 u103 103),(R (R Z4996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6116,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1395,Z7707,Z1395,Z1395⟩,Z2269,Z3209⟩,⟨⟨Z406,Z6680,Z406,Z406⟩,(R u29 Z1568 29),(R u80 Z2470 80),Z3633⟩,⟨⟨(R u80 Z757 80),Z6994,(R u80 Z757 80),(R u80 Z757 80)⟩,Z1848,(R (R Z2676 u84 84) u124 124),Z3868⟩,⟨⟨(R u88 Z1175 88),Z7495,(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u8 Z2048 8),(R u128 Z2877 128),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6369,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 (R u20 Z1424 20) 32),Z7742,(R u32 (R u20 Z1424 20) 32),(R u32 (R u20 Z1424 20) 32)⟩,(R u109 Z2318 109),Z3317⟩,⟨⟨Z491,Z6774,Z491,Z491⟩,(R Z1735 u33 33),Z2522,Z3729⟩,⟨⟨(R Z962 u17 17),Z7089,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1869,Z2754,(R (R Z4912 u12 12) u76 76)⟩,⟨⟨(R u29 Z1255 29),Z7533,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2150,(R u113 Z2939 113),(R (R Z5311 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5968,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1347,Z7580,Z1347,Z1347⟩,Z2189,(R Z2998 u124 124)⟩,⟨⟨Z291,Z6510,Z291,Z291⟩,⟨(R u93 Z1492 93),Z7833,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2358 109),Z3456⟩,⟨⟨Z554,Z6835,Z554,Z554⟩,(R (R Z1813 u97 97) u103 103),(R u49 Z2576 49),Z3794⟩,⟨⟨(R u29 Z1044 29),Z7207,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1963,Z2787,(R (R Z4975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6016,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1380,Z7621,Z1380,Z1380⟩,Z2237,(R Z3050 u124 124)⟩,⟨⟨(R Z347 u72 72),Z6606,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u93 Z1531 93),(R u109 Z2409 109),Z3543⟩,⟨⟨Z671,Z6869,Z671,Z671⟩,Z1830,(R u113 Z2614 113),Z3842⟩,⟨⟨(R u88 Z1132 88),Z7351,(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u39 Z2001 39),Z2841,(R (R Z5012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6148,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1402,Z7715,Z1402,Z1402⟩,(R (R Z2291 u76 76) u124 124),(R u128 Z3242 128)⟩,⟨⟨(R u65 Z441 65),Z6696,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1592 93),(R u128 (R u80 Z2481 80) 128),Z3642⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z7029,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,Z1853,(R (R Z2680 u84 84) u124 124),Z3878⟩,⟨⟨(R u88 Z1180 88),Z7513,(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2070,(R u88 Z2882 88),(R (R Z5050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6378,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),Z7752,(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124)⟩,(R u109 Z2323 109),Z3326⟩,⟨⟨Z503,Z6799,Z503,Z503⟩,Z1751,(R u49 Z2527 49),Z3735⟩,⟨⟨Z982,Z7096,Z982,Z982⟩,(R u109 Z1905 109),Z2764,(R (R Z4920 u12 12) u76 76)⟩,⟨⟨(R u93 Z1292 93),Z7537,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2157,Z2965,(R (R Z5507 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5798,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1321,Z7543,Z1321,Z1321⟩,Z2177,Z2979⟩,⟨⟨(R u8 Z251 8),Z6416,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u29 Z1473 29),Z7778,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2330 45),Z3375⟩,⟨⟨(R Z508 u76 76),Z6807,(R Z508 u76 76),(R Z508 u76 76)⟩,(R Z1760 u97 97),(R u113 Z2549 113),Z3761⟩,⟨⟨(R Z988 u81 81),Z7124,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1936,Z2773,(R (R Z4933 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5986,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1354,Z7585,Z1354,Z1354⟩,Z2199,Z3037⟩,⟨⟨(R Z296 u72 72),Z6552,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u93 Z1498 93),(R u109 Z2363 109),Z3496⟩,⟨⟨(R Z559 u76 76),Z6842,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1819,(R u49 Z2587 49),Z3814⟩,⟨⟨(R u93 Z1083 93),Z7307,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1972,(R u39 Z2807 39),(R (R Z4984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6060,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1388,Z7699,Z1388,Z1388⟩,Z2242,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u8 Z354 8),Z6624,(R u8 Z354 8),(R u8 Z354 8)⟩,(R u93 Z1536 93),(R u109 Z2424 109),Z3614⟩,⟨⟨(R u80 Z711 80),Z6876,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1835,Z2628,Z3852⟩,⟨⟨(R u88 Z1137 88),Z7372,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u39 (R u8 Z2037 8) 39),(R (R Z2866 u24 24) u64 64),(R (R Z5025 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z6216,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1409,Z7724,Z1409,Z1409⟩,(R u45 Z2303 45),(R u128 Z3298 128)⟩,⟨⟨Z459,Z6735,Z459,Z459⟩,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R u113 Z2506 113),Z3679⟩,⟨⟨Z927,Z7066,Z927,Z927⟩,Z1862,(R u113 Z2719 113),Z3884⟩,⟨⟨Z1186,Z7518,Z1186,Z1186⟩,(R u109 Z2110 109),Z2893,(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5815 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1336,Z7548,Z1336,Z1336⟩,Z2182,Z2991⟩,⟨⟨(R u8 Z263 8),Z6428,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u29 Z1483 29),Z7799,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2335 45),Z3413⟩,⟨⟨Z528,Z6813,Z528,Z528⟩,Z1765,(R u113 Z2553 113),Z3765⟩,⟨⟨(R u20 Z997 20),Z7145,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1948,Z2777,(R (R Z4953 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5998,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,Z7605,Z1358,Z1358⟩,Z2223,Z3043⟩,⟨⟨(R u8 Z308 8),Z6580,(R u8 Z308 8),(R u8 Z308 8)⟩,(R u32 (R u29 Z1503 29) 32),(R u45 (R u39 Z2384 39) 45),Z3505⟩,⟨⟨(R Z563 u76 76),Z6850,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1823,(R u49 Z2591 49),Z3823⟩,⟨⟨(R Z1116 u24 24),Z7314,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1976,Z2822,(R (R Z4990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6084,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1392,Z7703,Z1392,Z1392⟩,(R (R Z2266 u12 12) u60 60),(R u128 Z3195 128)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z6656,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,(R u32 (R u29 Z1557 29) 32),(R (R Z2459 u16 16) u64 64),Z3619⟩,⟨⟨(R Z748 u16 16),Z6950,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1845,Z2660,Z3857⟩,⟨⟨Z1148,Z7492,Z1148,Z1148⟩,Z2044,(R u88 Z2873 88),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z6360,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1413,Z7735,Z1413,Z1413⟩,(R u109 Z2315 109),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩,⟨⟨(R Z482 u12 12),Z6765,(R Z482 u12 12),(R Z482 u12 12)⟩,Z1712,(R u113 Z2512 113),Z3708⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z7086,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1866,Z2748,(R (R Z4907 u12 12) u76 76)⟩,⟨⟨(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),Z7526,(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96)⟩,(R u109 Z2122 109),(R u113 Z2928 113),(R (R Z5244 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5956,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1344,Z7555,Z1344,Z1344⟩,Z2186,(R Z2995 u124 124)⟩,⟨⟨Z282,Z6444,Z282,Z282⟩,⟨(R u93 Z1488 93),Z7810,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2339 45),Z3427⟩,⟨⟨(R Z537 u12 12),Z6831,(R Z537 u12 12),(R Z537 u12 12)⟩,Z1801,(R u113 Z2557 113),Z3773⟩,⟨⟨(R u20 Z1004 20),Z7158,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1957,Z2781,(R (R Z4964 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z6006,Z88,Z88⟩,⟨Z1370,Z7613,Z1370,Z1370⟩,Z2232,(R Z3047 u124 124)⟩,⟨⟨(R u39 Z320 39),Z6596,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u29 Z1508 29),(R u45 (R u39 Z2396 39) 45),Z3534⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6861,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1827,(R u113 Z2605 113),Z3829⟩,⟨⟨(R u88 Z1124 88),Z7346,(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u39 Z1996 39),(R Z2836 u103 103),(R (R Z4998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6132,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1396,Z7708,Z1396,Z1396⟩,Z2270,Z3211⟩,⟨⟨(R u1 Z408 1),Z6682,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1569 29),(R u128 (R u80 Z2471 80) 128),Z3635⟩,⟨⟨(R u80 Z758 80),Z7009,(R u80 Z758 80),(R u80 Z758 80)⟩,Z1849,(R Z2677 u84 84),Z3874⟩,⟨⟨(R u88 Z1177 88),Z7496,(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u8 Z2050 8),Z2878,(R (R Z5047 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6370,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),Z7743,(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,(R u109 Z2319 109),Z3318⟩,⟨⟨Z492,Z6793,Z492,Z492⟩,(R Z1736 u33 33),(R u49 Z2523 49),Z3730⟩,⟨⟨Z979,Z7090,Z979,Z979⟩,Z1870,Z2755,(R (R Z4917 u12 12) u76 76)⟩,⟨⟨(R u93 Z1281 93),Z7534,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2151,Z2942,Z5474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5974,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1348,Z7581,Z1348,Z1348⟩,Z2193,Z2999⟩,⟨⟨Z292,Z6536,Z292,Z292⟩,⟨(R u93 Z1493 93),Z7835,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2359 109),Z3460⟩,⟨⟨Z555,Z6836,Z555,Z555⟩,(R (R Z1814 u97 97) u103 103),(R u49 Z2577 49),Z3797⟩,⟨⟨(R u93 Z1070 93),Z7211,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1967,(R u39 Z2795 39),(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6020,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1382,Z7625,Z1382,Z1382⟩,Z2238,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6608,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u93 Z1532 93),(R u109 Z2411 109),Z3572⟩,⟨⟨(R Z694 u16 16),Z6870,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1831,(R u113 Z2615 113),Z3843⟩,⟨⟨(R u88 Z1133 88),Z7353,(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2030,Z2843,(R (R Z5015 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z6154,Z141,Z141⟩,⟨Z1404,Z7716,Z1404,Z1404⟩,(R (R Z2293 u76 76) u124 124),Z3254⟩,⟨⟨(R u65 Z446 65),Z6720,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1593 93),(R u49 Z2492 49),Z3644⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z7039,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,Z1854,(R u49 Z2682 49),Z3879⟩,⟨⟨(R u88 Z1181 88),Z7514,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R (R Z2080 u72 72) u103 103),(R u128 Z2883 128),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6380,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),Z7754,(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124)⟩,(R u109 Z2324 109),Z3328⟩,⟨⟨Z504,Z6800,Z504,Z504⟩,Z1753,(R u49 Z2528 49),Z3741⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z7101,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u109 Z1906 109),Z2768,(R (R Z4922 u12 12) u76 76)⟩,⟨⟨(R u93 Z1293 93),Z7539,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2159,(R Z2969 u60 60),Z5526⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18549 ok18549)
