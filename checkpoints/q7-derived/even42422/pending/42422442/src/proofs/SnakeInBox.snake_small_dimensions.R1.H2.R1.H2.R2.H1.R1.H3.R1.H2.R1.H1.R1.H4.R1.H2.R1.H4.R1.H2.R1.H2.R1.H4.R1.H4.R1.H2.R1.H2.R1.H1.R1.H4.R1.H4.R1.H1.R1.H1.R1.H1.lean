import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s35103 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056427) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (node (lf 1441222253865304120) (lf 1130531058946473992) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 2056403) (lf 7305586271203111387150) (lf 2056403) (lf 2056403))) (node (node (lf 110512261111941) (lf 3440927) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068316684945203691532) (lf 117657945423896) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035271) (lf 1130537656955863062) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990891) (lf 8560027923010472411158) (lf 1990891) (lf 1990891))) (node (node (lf 117108257235091) (lf 3359063) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025317) (lf 7527082322370501181480) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 1130517868967493702) (lf 1712209) (lf 1712209)) (node (lf 15906726059) (lf 130855843250256) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122774184073) (lf 109961363914776) (lf 84122774184073) (lf 84122774184073)) (node (lf 499763) (lf 7084369478396991160372) (lf 499763) (lf 499763)) (node (lf 135804250415303) (lf 118756383326216) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 7969930296323065118788) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 17249067233) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583082487942) (lf 116561923440716) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125908377247941) (lf 1130522263121756172) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832738461) (lf 8560117990604973473806) (lf 14832738461) (lf 14832738461))) (node (node (lf 1155085) (lf 3359023) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 7896017197248293535772) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 16510050422) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 9445669796933746163734) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957885309074) (lf 3539297) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508503) (lf 7896125290236420390952) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 1130534362850115672) (lf 14430134419) (lf 14430134419)) (node (lf 15906480301) (lf 135256305746036) (lf 15906480301) (lf 15906480301))) (node (node (lf 237595) (lf 1277980) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 7896107283534492270646) (lf 1466539) (lf 1466539)) (node (lf 48934106603593) (lf 7969741112153366380552) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975260727) (lf 9445705857616602398800) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 6641584554839210524696) (lf 92919941079177) (lf 92919941079177)) (node (lf 117661167575174) (lf 1130533258372415502) (lf 117661167575174) (lf 117661167575174)) (node (lf 17114587351) (lf 135249863294996) (lf 17114587351) (lf 17114587351))) (node (node (lf 918828892453707908) (lf 3391803) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745468585) (lf 6641602572536254922782) (lf 11745468585) (lf 11745468585)) (node (lf 59929625468997) (lf 1153059504323035172) (lf 59929625468997) (lf 59929625468997)) (node (lf 6912794663) (lf 108862791794726) (lf 6912794663) (lf 6912794663))) (node (node (lf 87421443301511) (lf 3285391) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651826838) (lf 7379508371979579588652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 76974940848136) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144045712696983726) (lf 9445705833427346587684) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8117414155484147122316) (lf 100066832859176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 9371909865326282195008) (lf 12685058221) (lf 12685058221)) (node (lf 119311441764505) (lf 7969885227341442498568) (lf 119311441764505) (lf 119311441764505)) (lf 9372058511608756486326))) (node (node (node (lf 13355835527) (lf 3522835) (lf 13355835527) (lf 13355835527)) (node (lf 15637749897) (lf 9371729699350954491928) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874309) (lf 1130534358286712852) (lf 57729796874309) (lf 57729796874309)) (node (lf 1013431976714764496) (lf 9445624759837960749076) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 82814444134824463330082835) (lf 3293509) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 109961766567966) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 1130522266074546232) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282128667113555558440) (lf 118760409858116) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7896026202252887867526) (lf 3187075) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 9371909854331165917228) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106587207) (lf 8559955857719852957704) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248886993) (lf 7969876246530466807864) (lf 17248886993) (lf 17248886993))) (node (node (lf 55528894341157) (lf 1409068) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 138002668584987) (lf 12953575599) (lf 12953575599)) (node (lf 8265118743802991411352) (lf 81373255860236) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 16443449529)))) (node (node (node (node (lf 1138821) (lf 115457138711704186634747998) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109426215) (lf 116560447045686) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 46734412161093) (lf 1130538755527983112) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810525) (lf 91268994875406) (lf 1810525) (lf 1810525))) (node (node (lf 900812293645844612) (lf 3195173) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130303739125901) (lf 86871887822876) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 16845684774) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 8560036930209727168534) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321931657349) (lf 3277145) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 7527091329569755938856) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 1130534361642156102) (lf 53331750395977) (lf 53331750395977)) (node (lf 59930564993069) (lf 130856380121176) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 119307280507017) (lf 1245208) (lf 119307280507017) (lf 119307280507017)) (node (lf 1007679) (lf 7379562419573154644020) (lf 1007679) (lf 1007679)) (node (lf 118211661586583) (lf 134149546344456) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724904574675183108148) (lf 8560262135479863541828) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630814725) (lf 141304358772929) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 139652204838996) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878649892996) (lf 1130537656284774412) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 794719) (lf 9445624756539425865742) (lf 794719) (lf 794719))) (node (node (lf 9887797121270128132100) (lf 3522863) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11142328850567594852366) (lf 109961632350236) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262142083443753096) (lf 17180917883) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 8265096200508301541416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158341) (lf 1130534363923857512) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826438324271) (lf 7305658340891777351716) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1286299) (lf 95668115193886) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 117659958689846) (lf 2056363) (lf 2056363)) (node (lf 48934106505241) (lf 7231952413996934955016) (lf 48934106505241) (lf 48934106505241)) (node (lf 13798732086116386390070) (lf 9445804941206451241048) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 15637749927) (lf 7527028270378879615000) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 1130485979774369812) (lf 1646665) (lf 1646665)) (node (lf 70925010280529) (lf 7305658332095684329492) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 3154239499) (lf 3350935) (lf 3154239499) (lf 3154239499)) (node (lf 1417385) (lf 95668115193886) (lf 1417385) (lf 1417385)) (node (lf 114912724082829) (lf 1130517866820010022) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257831) (lf 130853024677926) (lf 15638257831) (lf 15638257831))) (node (node (lf 118207768879239) (lf 3178869) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813353) (lf 7822239236948668891180) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311307415701) (lf 8559919828922833928200) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248936169) (lf 8560118003799113007142) (lf 17248936169) (lf 17248936169))) (node (node (lf 10551960982613777399822) (lf 116559507521576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 116561655005256) (lf 1564735) (lf 1564735)) (node (lf 14564384969) (lf 9445624753240890982408) (lf 14564384969) (lf 14564384969)) (lf 16577896633))) (node (node (node (lf 7305658333200028598407) (lf 3162391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7181017131) (lf 7896017195049270280216) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 10067337238) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153045214430691536) (lf 101165136543766) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 12013723795) (lf 3260743) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 117658348077086) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747531) (lf 1130537659237564472) (lf 7449747531) (lf 7449747531)) (node (lf 15638257865) (lf 140750642741316) (lf 15638257865) (lf 15638257865))) (node (node (lf 13745439023113) (lf 3383707) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 7084369475098456277038) (lf 12953526455) (lf 12953526455)) (node (lf 65426915254295) (lf 7231799291609604079624) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153052362330144976) (lf 7969885253729721565240) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 99517413531813) (lf 105564793733166) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 1130481580922486792) (lf 12819292319) (lf 12819292319)) (node (lf 761883) (lf 129751768203276) (lf 761883) (lf 761883)) (lf 15638143161)))) (node (node (node (node (lf 1204363) (lf 9445881521099734106334) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 112163071557696) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953868503918762827780) (lf 1130485979237498892) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6241820749) (lf 135249460641806) (lf 6241820749) (lf 6241820749))) (node (node (lf 1138699) (lf 3326245) (lf 1138699) (lf 1138699)) (node (lf 12684992653) (lf 7822176177757792567324) (lf 12684992653) (lf 12684992653)) (node (lf 128107668906181) (lf 16845946950) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 7674728322658879438870) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108257235077) (lf 3440987) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 105564391079976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 1130522267685158992) (lf 123159329734856) (lf 123159329734856)) (node (lf 13429720636300764741676) (lf 130857453863016) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 119309428007061) (lf 94568469331996) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548467) (lf 9371846808334429126708) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061571270) (lf 6789140484234552836104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134706483601589) (lf 9445669823322025230406) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221568645) (lf 17248821441) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 6420169582758764707864) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839069255) (lf 1130493675953225742) (lf 5839069255) (lf 5839069255)) (node (lf 8523604055) (lf 82473304375316) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049477) (lf 3408183) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 117658213859356) (lf 16040452267) (lf 16040452267)) (node (lf 15772246155) (lf 1130504672546062372) (lf 15772246155) (lf 15772246155)) (node (lf 7449944167) (lf 114360215797796) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447000599) (lf 3228009) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 117659019165736) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045637) (lf 1130534364192292972) (lf 64327672045637) (lf 64327672045637)) (node (lf 13503584176538450182190) (lf 8560118002699601379364) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10478020865789331144716) (lf 109961766567966) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 7822338327135587500096) (lf 4362575925) (lf 4362575925)) (node (lf 53332287234073) (lf 9445561702846107680776) (lf 53332287234073) (lf 53332287234073)) (lf 16577880247))) (node (node (node (lf 4764917767) (lf 3227913) (lf 4764917767) (lf 4764917767)) (node (lf 12416524453) (lf 92369177608216) (lf 12416524453) (lf 12416524453)) (node (lf 40136939708425) (lf 1130494775867523092) (lf 40136939708425) (lf 40136939708425)) (node (lf 12987084341976450695248) (lf 7969822183543728963604) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 783713206178758790) (lf 3473729) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466419) (lf 7379517371482252951582) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 1130534359494672422) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781959) (lf 108863999754296) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782145171) (lf 3309941) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772715033) (lf 7896071249239915102252) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470204565) (lf 6789041405042750504968) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105583) (lf 8560181054193896308774) (lf 2105583) (lf 2105583))) (node (node (lf 855771350710796430) (lf 139649252048936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 116561923440716) (lf 8523358271) (lf 8523358271)) (node (lf 123709622493337) (lf 8560262102494514708488) (lf 123709622493337) (lf 123709622493337)) (lf 16577798361))) (node (node (node (lf 9740205143286557491204) (lf 3490073) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 7527136356769936703512) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 1130504671606538262) (lf 57730333745161) (lf 57730333745161)) (node (lf 942183) (lf 118757322850326) (lf 942183) (lf 942183))) (node (node (lf 46731190509587) (lf 3391821) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 6715389554328785485864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449698375) (lf 1130517868833275972) (lf 7449698375) (lf 7449698375)) (node (lf 15638241481) (lf 129755660517446) (lf 15638241481) (lf 15638241481))) (node (node (lf 48929945346057) (lf 3506559) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703129) (lf 7379562416274619760686) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038939215151174) (lf 8559964864919107715080) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896947) (lf 8560262128882793775160) (lf 7986896947) (lf 7986896947))) (node (node (lf 125906229502117) (lf 117659421818926) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 16845438984) (lf 17114325151) (lf 17114325151)) (node (lf 1810635) (lf 7969876222341210996748) (lf 1810635) (lf 1810635)) (lf 1108019664322756792)))) (node (node (node (node (lf 1409359877) (lf 9408965512754617893054) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 112163608428616) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 1130511268005314572) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305037) (lf 8560027918612425900046) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624254603) (lf 3309863) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 94568469331996) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 16846258284) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 7969885235038023893014) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136348821) (lf 3375457) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772796967) (lf 8265042157312772997160) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430150867) (lf 1130537660848177232) (lf 14430150867) (lf 14430150867)) (node (lf 15906726061) (lf 135255768875116) (lf 15906726061) (lf 15906726061))) (node (node (lf 972878684850667668) (lf 105563585773596) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564851) (lf 7379562420672666271798) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061472918) (lf 8781388844198808289288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 134705544077493) (lf 9003056051943247773766) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 7084261376612771282968) (lf 57727112224777) (lf 57727112224777)) (node (lf 118210990497927) (lf 1130512367651176462) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523603999) (lf 108861583835156) (lf 8523603999) (lf 8523603999))) (node (node (lf 774704907278172292) (lf 3178809) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452239) (lf 6715371534432717832222) (lf 16040452239) (lf 16040452239)) (node (lf 42336231399437) (lf 1130534359360454692) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986864231) (lf 135250937036836) (lf 7986864231) (lf 7986864231))) (node (node (lf 84022336846697872777953286) (lf 3195245) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 139649252048936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 1130538762373087342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911023) (lf 9076689887159191650340) (lf 16040911023) (lf 16040911023))) (node (node (lf 846763051944411276) (lf 139648580960286) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 7896161332227578953792) (lf 4094074909) (lf 4094074909)) (node (lf 12691792317210304249880) (lf 8560172030501967134728) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 16577781975))) (node (node (node (lf 11208302727) (lf 3178765) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160357) (lf 7084333434206809341976) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745223) (lf 1130517865612050452) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709890961617) (lf 9076680871163843870740) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95668115988614) (lf 3178821) (lf 95668115988614) (lf 95668115988614)) (node (lf 16308936883) (lf 7527136360068471586846) (lf 16308936883) (lf 16308936883)) (node (lf 130305886822541) (lf 891813885987192859) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 135252279214136) (lf 1908841) (lf 1908841))) (node (node (lf 118209782145159) (lf 3252619) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953443865) (lf 112161729380396) (lf 35737953443865) (lf 35737953443865)) (node (lf 9002984002601856041108) (lf 81372987424776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941737) (lf 9445705834526858215462) (lf 1941737) (lf 1941737))) (node (node (lf 8191210140077751713934) (lf 105564659515436) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 139652204838996) (lf 4228243487) (lf 4228243487)) (node (lf 15101272265) (lf 9076842994153359736840) (lf 15101272265) (lf 15101272265)) (lf 17248985305))) (node (node (node (lf 9740205152083657170948) (lf 3490077) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1417261) (lf 109961363914776) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 1130522263792844822) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 135249997512726) (lf 1925349) (lf 1925349))) (node (node (lf 46732801187861) (lf 3391829) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 95668786282536) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879407054918) (lf 1130534361507938372) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1908905) (lf 140750776959046) (lf 1908905) (lf 1908905))) (node (node (lf 48932092846101) (lf 92369177608216) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526425) (lf 112161863598126) (lf 12953526425) (lf 12953526425)) (node (lf 119311441748167) (lf 101164197019656) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662515) (lf 7969885260326791331908) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026919682631073957) (lf 105565196386356) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 11806492703664705601592) (lf 1130511267736879112) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827019) (lf 8560181039900245147660) (lf 1827019) (lf 1827019)) (lf 1040507))))) (node (node (node (node (node (lf 155653) (lf 2089087) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 105565330604086) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559289) (lf 1130533257969762312) (lf 17248559289) (lf 17248559289)) (node (lf 2056395) (lf 7969669057857863204878) (lf 2056395) (lf 2056395))) (node (node (lf 110512261243017) (lf 3473695) (lf 110512261243017) (lf 110512261243017)) (node (lf 11068532865973856059404) (lf 139648178307096) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455614601) (lf 1130538756467507222) (lf 114912455614601) (lf 114912455614601)) (node (lf 133056612319460) (lf 9076536757075279380502) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 99516339626131) (lf 3424599) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 7822230227550390878248) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448841) (lf 1130522267014070342) (lf 5436448841) (lf 5436448841)) (node (lf 16040943819) (lf 135253889826896) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094462613) (lf 112160387203096) (lf 101715094462613) (lf 101715094462613)) (node (lf 1007677) (lf 7379517383576880857140) (lf 1007677) (lf 1007677)) (node (lf 119311441649815) (lf 127552476479496) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675403390463279188) (lf 8560226106682844512324) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 4630618117) (lf 17249067201) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981128999046) (lf 1671244) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 117111747289221) (lf 1130531059214909452) (lf 117111747289221) (lf 117111747289221)) (node (lf 1008927826794610844) (lf 7969876223440722624526) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 42333143932939) (lf 3408175) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142112669538808283150) (lf 100066027552796) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560226109437932765320) (lf 16509788278) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 8560262110191096102934) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230218758660702340) (lf 3162467) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65425170161703) (lf 112161460944936) (lf 65425170161703) (lf 65425170161703)) (node (lf 1089988771796639890) (lf 1130537661385048152) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1067481769849749676) (lf 140753863966836) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 253979) (lf 139648446742556) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 9371846809433940754486) (lf 1466523) (lf 1466523)) (node (lf 48934106603545) (lf 8560036922513145774088) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975162423) (lf 9445831958406169002064) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402149) (lf 6715371531134182948888) (lf 128104447402149) (lf 128104447402149)) (node (lf 126457260597382) (lf 1130534357884059662) (lf 126457260597382) (lf 126457260597382)) (node (lf 14967038111) (lf 7231862348601457147924) (lf 14967038111) (lf 14967038111))) (node (node (lf 1171471) (lf 3440955) (lf 1171471) (lf 1171471)) (node (lf 1433773) (lf 7084324430306089467934) (lf 1433773) (lf 1433773)) (node (lf 59928551661581) (lf 1130504672680280102) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 114360350015526) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615985504407) (lf 3482023) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 98967589650476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510599237829) (lf 7231754255613330292744) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040960233) (lf 9445777891021384646692) (lf 16040960233) (lf 16040960233))) (node (node (lf 1302559) (lf 105564391079976) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 139650862661696) (lf 12685058205) (lf 12685058205)) (node (lf 123709622509769) (lf 8560181037701221892104) (lf 123709622509769) (lf 123709622509769)) (lf 17249001717))) (node (node (node (lf 11208417415) (lf 3195157) (lf 11208417415) (lf 11208417415)) (node (lf 8560118005452542083208) (lf 6715425574329711493144) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 1130537656821645332) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153045214564942040) (lf 8560226080294565445652) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 9371846796239801221150) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854107422429315212) (lf 1130531062167699512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1621353597059530792) (lf 127556503011396) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 7896026205551489900678) (lf 3219847) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 139649520484396) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254355) (lf 9445399573259522048008) (lf 65426915254355) (lf 65426915254355)) (node (lf 2105577) (lf 8560172056890246201400) (lf 2105577) (lf 2105577))) (node (node (lf 10773348927599370633253) (lf 139649520484396) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 12953575583) (lf 138004682096667) (lf 12953575583) (lf 12953575583)) (node (lf 778333) (lf 82472767504396) (lf 778333) (lf 778333)) (lf 17248887001)))) (node (node (node (node (lf 1204357) (lf 115457138711704186634616894) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253702) (lf 1490998) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 55531042086981) (lf 1153059502443986952) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321749) (lf 108861181181966) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793297612932) (lf 3227941) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12684992677) (lf 6641584557038233780252) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013061) (lf 12349300792) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258181) (lf 7305739397988488773654) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339658901) (lf 3293529) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 100066832859176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 1130537660177088582) (lf 14027432137) (lf 14027432137)) (node (lf 59930162339885) (lf 134154915053656) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 119309428007063) (lf 139648178307096) (lf 119309428007063) (lf 119309428007063)) (node (lf 417835) (lf 7896107282434980642868) (lf 417835) (lf 417835)) (node (lf 135804116164759) (lf 135249057988616) (lf 135804116164759) (lf 135804116164759)) (node (lf 1675403389523623988) (lf 9445705851019532632132) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 9463472261) (lf 2105569) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 1753174) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276696404100) (lf 1130484879860072462) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8523620447) (lf 8560262105793049591822) (lf 8523620447) (lf 8523620447))) (node (node (lf 95118293049483) (lf 3391797) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594819598) (lf 112160655638556) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 630859) (lf 17181925504) (lf 630859) (lf 630859)) (node (lf 15369543845) (lf 101166076067876) (lf 15369543845) (lf 15369543845))) (node (node (lf 17044108140563) (lf 3342691) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407855638) (lf 116559507521576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 1130537662458789992) (lf 64327403610181) (lf 64327403610181)) (node (lf 7449960495) (lf 7969741127546529169444) (lf 7449960495) (lf 7449960495))) (node (node (lf 1302683) (lf 98966650126366) (lf 1302683) (lf 1302683)) (node (lf 2056347) (lf 139650191573046) (lf 2056347) (lf 2056347)) (node (lf 53332287332425) (lf 7305739390291907379208) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798700558169410289718) (lf 9445831962804215513176) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335497) (lf 7822176175558769311768) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453701) (lf 10403086356) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194929471084095537232) (lf 7231952420594004721684) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 3154370575) (lf 3375425) (lf 3154370575) (lf 3154370575)) (node (lf 1581229) (lf 6715425577628246376478) (lf 1581229) (lf 1581229)) (node (lf 130305886871749) (lf 1130522264866586662) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577847527) (lf 135251071254566) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782161559) (lf 3195253) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813337) (lf 7896026213243641315372) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771093) (lf 5534662808028219293704) (lf 134704738771093) (lf 134704738771093)) (node (lf 16040927441) (lf 8781478932684030279718) (lf 16040927441) (lf 16040927441))) (node (node (lf 86441664369572064459407374) (lf 117659019165736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 117661166649416) (lf 4362592311) (lf 4362592311)) (node (lf 119311441666201) (lf 8560226073697495678984) (lf 119311441666201) (lf 119311441666201)) (lf 17249001705))) (node (node (node (lf 1122313) (lf 3277079) (lf 1122313) (lf 1122313)) (node (lf 7181033515) (lf 7084369463003828371480) (lf 7181033515) (lf 7181033515)) (node (lf 57730333810761) (lf 16845553686) (lf 57730333810761) (lf 57730333810761)) (node (lf 843877) (lf 107762206408726) (lf 843877) (lf 843877))) (node (node (lf 14161207443) (lf 3293511) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 9371909846634584522782) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449747527) (lf 1130538758749208632) (lf 7449747527) (lf 7449747527)) (node (lf 15638257865) (lf 114362497499206) (lf 15638257865) (lf 15638257865))) (node (node (lf 31337759301653) (lf 3408255) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107875993) (lf 7896026214343152943150) (lf 101717107875993) (lf 101717107875993)) (node (lf 65426781003847) (lf 7305586267904576503816) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913395) (lf 8560181064089500958776) (lf 7986913395) (lf 7986913395))) (node (node (lf 99517145063557) (lf 109962840309806) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325175) (lf 1130484879457419272) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608356753915930) (lf 135249326424076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1153056760913527000)))) (node (node (node (node (lf 80273610948740) (lf 9445881521099734106302) (lf 80273610948740) (lf 80273610948740)) (node (lf 127005338443943) (lf 116561118134336) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940561512800755716) (lf 16845471756) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6241820701) (lf 140747018862606) (lf 6241820701) (lf 6241820701))) (node (node (lf 1006739467) (lf 3162407) (lf 1006739467) (lf 1006739467)) (node (lf 15906218125) (lf 92369446043676) (lf 15906218125) (lf 15906218125)) (node (lf 119310502109321) (lf 16846028880) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 8560172038198548529174) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136316053) (lf 3490139) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 7527172394363048755240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 1130531063778312272) (lf 5839167571) (lf 5839167571)) (node (lf 1639370194860736556) (lf 134155988795496) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 119309428007049) (lf 95667980976156) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548459) (lf 7896161325630509187124) (lf 1548459) (lf 1548459)) (node (lf 8191327264458147414166) (lf 7305649318299359805448) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547861) (lf 8560262136579375169606) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10000375941) (lf 3162371) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 85772107743256) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839052807) (lf 1130494775464869902) (lf 5839052807) (lf 5839052807)) (node (lf 6376054815) (lf 7674521155976508391444) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093893) (lf 3424567) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 9371909845535072895004) (lf 12819226791) (lf 12819226791)) (node (lf 128656552321162) (lf 891802896575283236) (lf 128656552321162) (lf 128656552321162)) (node (lf 7986815079) (lf 118758262374436) (lf 7986815079) (lf 7986815079))) (node (node (lf 30238650327059) (lf 3260777) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669479) (lf 9371909852132142661672) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 1130537662727225452) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718443) (lf 9445561718239270469668) (lf 17114718443) (lf 17114718443))) (node (node (lf 10478164980977407000588) (lf 112160789856286) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 7896125303430559924288) (lf 4362575917) (lf 4362575917)) (node (lf 12691792317210438565912) (lf 7305793433487435923464) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 17114783975))) (node (node (node (lf 4765048839) (lf 3260681) (lf 4765048839) (lf 4765048839)) (node (lf 11342749833) (lf 9371702677753190219800) (lf 11342749833) (lf 11342749833)) (node (lf 48933703852103) (lf 1130504671472320532) (lf 48933703852103) (lf 48933703852103)) (node (lf 12987084341976450662480) (lf 8560117993903508357140) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 86871016292486) (lf 3506497) (lf 86871016292486) (lf 86871016292486)) (node (lf 3691421747) (lf 100066161770526) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 1130537658029604902) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781927) (lf 114361557975096) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985488007) (lf 3342709) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542185) (lf 105564659515436) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002018649834406084) (lf 7305550239107557474312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1958097) (lf 9445624769733565399078) (lf 1958097) (lf 1958097))) (node (node (lf 999886538786652302) (lf 95669054717996) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 117661435084876) (lf 4228309039) (lf 4228309039)) (node (lf 14564368585) (lf 9076770936559321677832) (lf 14564368585) (lf 14564368585)) (lf 16577798329))) (node (node (node (lf 9740205152082650513412) (lf 3375389) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745452171) (lf 105563317338136) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527523827993837576) (lf 1130511268676403222) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 942187) (lf 127553416003606) (lf 942187) (lf 942187))) (node (node (lf 29139004497941) (lf 3359055) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 9371720700947792756776) (lf 101716973740197) (lf 101716973740197)) (node (lf 5033746447) (lf 1130522266879852612) (lf 5033746447) (lf 5033746447)) (node (lf 15638241481) (lf 130855172161606) (lf 15638241481) (lf 15638241481))) (node (node (lf 48932092846103) (lf 3539327) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526453) (lf 7822284274044454305838) (lf 12953526453) (lf 12953526453)) (node (lf 103366625961301253300994070) (lf 9445408580458776805384) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 111830139851395719213236274) (lf 9445705844422462865464) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 125905692565637) (lf 1425454) (lf 125905692565637) (lf 125905692565637)) (node (lf 9371810785588483047582) (lf 1130493675550572552) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2056413) (lf 8560172032700990390284) (lf 2056413) (lf 2056413)) (lf 1153056760108089528)))) (node (node (node (node (lf 2483101701) (lf 2105473) (lf 2483101701) (lf 2483101701)) (node (lf 127005338427527) (lf 116561655005256) (lf 127005338427527) (lf 127005338427527)) (node (lf 112713432342661) (lf 1130512367516958732) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101304989) (lf 7969741115451901263886) (lf 15101304989) (lf 15101304989))) (node (node (lf 11476787339) (lf 3326247) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 7895990175650529263644) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035209) (lf 16846274670) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 8560181045397803286550) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136283269) (lf 3408225) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930791) (lf 109962437656616) (lf 34638441930791) (lf 34638441930791)) (node (lf 16309199059) (lf 1130538760359821392) (lf 16309199059) (lf 16309199059)) (node (lf 130307900154029) (lf 140753327095916) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7969822186296669536392) (lf 109961632350236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564843) (lf 7527136373262611120182) (lf 1564843) (lf 1564843)) (node (lf 9076798001593970114710) (lf 9445471630853560107016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 9076843028238220197958) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221666949) (lf 3260675) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 7895918115857467949080) (lf 57728185999369) (lf 57728185999369)) (node (lf 127007083520135) (lf 1130517865209397262) (lf 127007083520135) (lf 127007083520135)) (node (lf 15101321431) (lf 114359142055956) (lf 15101321431) (lf 15101321431))) (node (node (lf 918820095354028164) (lf 3211577) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131403384971407) (lf 7084306415907579953182) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 1130537657895387172) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 140748495257636) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517546404981246148614) (lf 3244397) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 7895990184446622285868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530437) (lf 1153059509289091182) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114718383) (lf 9445624768634053771300) (lf 17114718383) (lf 17114718383))) (node (node (lf 990878240020267148) (lf 94569274638376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 116561118134336) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509781) (lf 9076680864566774104072) (lf 123709622509781) (lf 123709622509781)) (lf 16577781943))) (node (node (node (lf 13355786375) (lf 3195149) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 7527055291976643887128) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964745) (lf 1130522263658627092) (lf 48933166964745) (lf 48933166964745)) (node (lf 141302345474257) (lf 7674737328758622568468) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 783713206178758790) (lf 3195205) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282388627) (lf 105563719991326) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 891813889544077368) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1621353597059760200) (lf 140749837434936) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 6715326495144419672198) (lf 3277175) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511025036863824265240) (lf 116559775957036) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003002017000365523092) (lf 7305577260705321746440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248919761) (lf 9445777892120896274470) (lf 17248919761) (lf 17248919761))) (node (node (lf 1351717) (lf 109962706092076) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 137997836312584) (lf 8523341871) (lf 8523341871)) (node (lf 123709622395033) (lf 9445777875628221857800) (lf 123709622395033) (lf 123709622395033)) (lf 17248985273))) (node (node (node (lf 110511187370119) (lf 3522845) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 7822338305145354944536) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 1130531059885998102) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990885) (lf 140747555733526) (lf 1990885) (lf 1990885))) (node (node (lf 83418980840614172431630340) (lf 3424597) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 6715425583125804515368) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322848423588385046542) (lf 1130537660042870852) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15638012073) (lf 118761215164496) (lf 15638012073) (lf 15638012073))) (node (node (lf 48932092846089) (lf 94568200896536) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416524441) (lf 116559910174766) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415315) (lf 107761266884616) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880275) (lf 8560181070686570725444) (lf 16577880275) (lf 16577880275))) (node (node (lf 1026915284316102788) (lf 112162266251316) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 11806492703664705601592) (lf 1130512367248523272) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 2056415) (lf 9445624755439914237964) (lf 2056415) (lf 2056415)) (lf 1007731))))) (node (node (node (node (node (lf 1161938600137375748) (lf 70927023792239) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 30239724199943) (lf 109963377180726) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151800) (lf 1130534357481406472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1663131) (lf 9076473702282449567758) (lf 1663131) (lf 1663131))) (node (node (lf 756688309476966532) (lf 3490079) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11611234469) (lf 6715326497336932417564) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906183) (lf 11007123492) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876069) (lf 6789149499130388987926) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670547) (lf 3490135) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996881045) (lf 7084369471799921393704) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223437) (lf 1130531063107223622) (lf 6510223437) (lf 6510223437)) (node (lf 16040943787) (lf 140751448047696) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307280507029) (lf 116558433779736) (lf 119307280507029) (lf 119307280507029)) (node (lf 516139) (lf 7896026217641687826484) (lf 516139) (lf 516139)) (node (lf 135804250415255) (lf 129751499767816) (lf 135804250415255) (lf 135804250415255)) (node (lf 1675403390463279156) (lf 9076734940747651481668) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 2483200005) (lf 17249067233) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652230) (lf 139651667968076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026937276964864197) (lf 1130533258238197772) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1826911) (lf 7969885230639977381902) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 3457327) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594852390) (lf 9371765730346996776988) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262138234951729288) (lf 16846340214) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 9445705825730765193238) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230220957683957892) (lf 3195235) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 9371864816135868874792) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 1130538760896692312) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 140753998184566) (lf 1957999) (lf 1957999))) (node (node (lf 221203) (lf 92369580261406) (lf 221203) (lf 221203)) (node (lf 2056371) (lf 112162400469046) (lf 2056371) (lf 2056371)) (node (lf 53332287348809) (lf 8781397851398063046664) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 9076843038133824847960) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 12416524455) (lf 7084306412609045069848) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575462789254) (lf 1130537656418992142) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 17114587295) (lf 7969732111551181389844) (lf 17114587295) (lf 17114587295))) (node (node (lf 25840603750411) (lf 3506491) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433769) (lf 94568603549726) (lf 1433769) (lf 1433769)) (node (lf 100344827939109294114947140) (lf 1130511269750145062) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 118758396592166) (lf 16577798375) (lf 16577798375))) (node (node (lf 118208171548823) (lf 3424627) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 9371756731943835041836) (lf 1515577) (lf 1515577)) (node (lf 121510599237781) (lf 7305541231908302716936) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040960209) (lf 7674674288259443916838) (lf 16040960209) (lf 16040960209))) (node (node (lf 10551960965571011592206) (lf 109962437656616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12684992669) (lf 7822338331533634011208) (lf 12684992669) (lf 12684992669)) (node (lf 15101272279) (lf 9002902895471056437256) (lf 15101272279) (lf 15101272279)) (lf 16577896681))) (node (node (node (lf 13355901063) (lf 3227925) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 7084360455804573614104) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 1130538756333289492) (lf 57730333745221) (lf 57730333745221)) (node (lf 1153045214564942032) (lf 8560262109091584475156) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 12013707411) (lf 3162439) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 112160789856286) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854109071898083468) (lf 1130533261190987832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1621353596925313064) (lf 134153572876356) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719529) (lf 7379508373079091216430) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426915254343) (lf 82472499068936) (lf 65426915254343) (lf 65426915254343)) (node (lf 1908945) (lf 9076680890955053170744) (lf 1908945) (lf 1908945))) (node (node (lf 10773348923201055662084) (lf 98967723868206) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 17114341567) (lf 138005219033115) (lf 17114341567) (lf 17114341567)) (node (lf 761939) (lf 101164465455116) (lf 761939) (lf 761939)) (lf 17248886969)))) (node (node (node (node (lf 1138823) (lf 115457138711704186097745982) (lf 1138823) (lf 1138823)) (node (lf 10847144912192706764806) (lf 139650191573046) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 46734412128261) (lf 1130481581190922252) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510321741) (lf 118756785979406) (lf 6510321741) (lf 6510321741))) (node (node (lf 900812294652502150) (lf 3260709) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11611185293) (lf 7379454319987958022172) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035269) (lf 16845832248) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 7674674279463350894614) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108525703317) (lf 3359067) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 9371765736944066543656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206733) (lf 1130538759688732742) (lf 15101206733) (lf 15101206733)) (node (lf 1639370194860933196) (lf 135254426697816) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 101715094446217) (lf 86871887822876) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558540946620442) (lf 8265042163909842763828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804653068487) (lf 140746616209416) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662549) (lf 8560226107782356140102) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000343173) (lf 2105537) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 1835104) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276964839556) (lf 1130485979371716622) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6510338079) (lf 9076770939857856561166) (lf 6510338079) (lf 6510338079))) (node (node (lf 112710479093899) (lf 3424565) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452199) (lf 7896161312436369653788) (lf 11745452199) (lf 11745452199)) (node (lf 15772262603) (lf 747687706351681572) (lf 15772262603) (lf 15772262603)) (node (lf 9003074085041038983332) (lf 107763145932836) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 30238650343447) (lf 3178857) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 9371900844932887904296) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 1130538761970434152) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735143) (lf 8560036937906308562980) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269907) (lf 100066161770526) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 109964048269376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332287332377) (lf 7674674271766769500168) (lf 53332287332377) (lf 53332287332377)) (lf 17114783987))) (node (node (node (lf 4764852231) (lf 3178761) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160359) (lf 7895963151853741735960) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 16845537300) (lf 48933166964805) (lf 48933166964805)) (node (lf 12986944728738600517712) (lf 7305739396888977145876) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96217938911371) (lf 3408193) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581225) (lf 98966650126366) (lf 1581225) (lf 1581225)) (node (lf 112713566560397) (lf 1130531060959739942) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 140748629475366) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985488019) (lf 3228021) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558569) (lf 100067101294636) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206597) (lf 6051171642093026263048) (lf 134705007206597) (lf 134705007206597)) (node (lf 1958121) (lf 9445561719338782097446) (lf 1958121) (lf 1958121))) (node (node (lf 105014031999119) (lf 123156577386536) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 9371909869724328706120) (lf 4362592303) (lf 4362592303)) (node (lf 14564384921) (lf 9076734907762302648328) (lf 14564384921) (lf 14564384921)) (lf 17249001689))) (node (node (node (lf 40134926082057) (lf 3375385) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745468587) (lf 100065759117336) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 1130493676490096662) (lf 48933703852041) (lf 48933703852041)) (node (lf 876645) (lf 108861718052886) (lf 876645) (lf 876645))) (node (node (lf 7748434236364146507923) (lf 3342663) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 139648580960286) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436399631) (lf 1153059505665212472) (lf 5436399631) (lf 5436399631)) (node (lf 15638257833) (lf 118760544075846) (lf 15638257833) (lf 15638257833))) (node (node (lf 48929945346069) (lf 3441023) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639145) (lf 100067235512366) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907527) (lf 7674521149379438624776) (lf 65427317907527) (lf 65427317907527)) (node (lf 7852679219) (lf 8560226100085774745656) (lf 7852679219) (lf 7852679219))) (node (node (lf 125906229469349) (lf 112161863598126) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 1130485978969063432) (lf 12819226783) (lf 12819226783)) (node (lf 1827037) (lf 140746884644876) (lf 1827037) (lf 1827037)) (lf 1153056760913526968)))) (node (node (node (node (lf 1089541) (lf 9445881521099733975230) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 1572928) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940565910847266820) (lf 1130494775330652172) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6241755165) (lf 6125057700878335901710) (lf 6241755165) (lf 6241755165))) (node (node (lf 9597722763) (lf 3211559) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 6641602571436743295004) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 16846094424) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 9076680872263355498518) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626117) (lf 3539291) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 7822320299542938452008) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933395) (lf 1130533262801600592) (lf 5704933395) (lf 5704933395)) (node (lf 1639370194458083372) (lf 135255500439656) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 828746454143238280) (lf 98966515908636) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 116560312827956) (lf 1548443) (lf 1548443)) (node (lf 9076798002144061571222) (lf 7969732104954111623176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 9002983994349209714758) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 6420178589958019465240) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504451858438) (lf 1130504671069667342) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1040479) (lf 101165002326036) (lf 1040479) (lf 1040479))) (node (node (lf 112711552835717) (lf 3473719) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745419407) (lf 139648446742556) (lf 11745419407) (lf 11745419407)) (node (lf 1679437) (lf 1130512369127571492) (lf 1679437) (lf 1679437)) (node (lf 7047274567) (lf 127554355527716) (lf 7047274567) (lf 7047274567))) (node (node (lf 30238650327047) (lf 3309929) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802102669463) (lf 123156577386536) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 1153059509154873452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040943791) (lf 7969885242734605287460) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478164998020038606868) (lf 116558836432926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 112163071557696) (lf 4362575901) (lf 4362575901)) (node (lf 12691760790363645214744) (lf 7674728314962298044424) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17114783959))) (node (node (node (lf 9597689991) (lf 3293449) (lf 9597689991) (lf 9597689991)) (node (lf 15637749925) (lf 94568200896536) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874311) (lf 1130511268542185492) (lf 57729796874311) (lf 57729796874311)) (node (lf 12987084341976316444752) (lf 7305793440084505690132) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 95667109314694) (lf 3522881) (lf 95667109314694) (lf 95667109314694)) (node (lf 12282405043) (lf 9371765731446508404766) (lf 12282405043) (lf 12282405043)) (node (lf 130306960629957) (lf 1130538757541249062) (lf 130306960629957) (lf 130306960629957)) (node (lf 15503777959) (lf 118759604551736) (lf 15503777959) (lf 15503777959))) (node (node (lf 118208171532423) (lf 3162487) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542169) (lf 9371810775139363586092) (lf 35737953542169) (lf 35737953542169)) (node (lf 8117540287063797563540) (lf 7674485120582419595272) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248919785) (lf 9445669805729839185958) (lf 17248919785) (lf 17248919785))) (node (node (lf 999903581552459926) (lf 98967589650476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 139651667968076) (lf 4228309023) (lf 4228309023)) (node (lf 119311307448473) (lf 9445705818034183798792) (lf 119311307448473) (lf 119311307448473)) (lf 16577667257))) (node (node (node (lf 79791760605869319544422404) (lf 3391773) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772016811) (lf 9371810764144247308312) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485861384) (lf 1130512368188047382) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1594336947366314084) (lf 129752439291926) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 46731190542357) (lf 3457359) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 7084333443002902364200) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449698319) (lf 1130531062973005892) (lf 7449698319) (lf 7449698319)) (node (lf 15638241449) (lf 134153707094086) (lf 15638241449) (lf 15638241449))) (node (node (lf 31337759285257) (lf 85772107743256) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622761) (lf 105564793733166) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151126) (lf 90169080578056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 9445777902016500924472) (lf 16577896691) (lf 16577896691))) (node (node (lf 125906229436549) (lf 139649654702126) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 1130494775062216712) (lf 1581121) (lf 1581121)) (node (lf 1810587) (lf 7674737324360576057356) (lf 1810587) (lf 1810587)) (lf 1153055660596461752)))) (node (node (node (node (lf 4630585349) (lf 70927023611969) (lf 4630585349) (lf 4630585349)) (node (lf 819750800968704134) (lf 1638472) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125908377215173) (lf 1130517865075179532) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832804045) (lf 8560036925811680657422) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624270987) (lf 3375405) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 95667980976156) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906121) (lf 16846323828) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 9445624760937472376854) (lf 15638241477) (lf 15638241477))) (node (node (lf 6641530511650192507012) (lf 3490145) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 9371846801737359360040) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 1130531064315183192) (lf 14295916691) (lf 14295916691)) (node (lf 15906676941) (lf 135255903092846) (lf 15906676941) (lf 15906676941))) (node (node (lf 972878684850667656) (lf 112160655638556) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564827) (lf 105565330604086) (lf 1564827) (lf 1564827)) (node (lf 1777753) (lf 6789149491433807593480) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 9445795924111591833670) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 11342766245) (lf 86871619387416) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044231) (lf 1130522263255973902) (lf 127008023044231) (lf 127008023044231)) (node (lf 17114603743) (lf 118757188632596) (lf 17114603743) (lf 17114603743))) (node (node (lf 918828891447050372) (lf 3277113) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 7379454321087469649950) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 1130538757407031332) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 101166210285606) (lf 7986798663) (lf 7986798663))) (node (node (lf 87421443301523) (lf 3260781) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 95669054717996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530389) (lf 1130538762775740532) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773485231) (lf 8560262117887677497380) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 990895282651873428) (lf 95668786282536) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 9371900858127027437632) (lf 12953559221) (lf 12953559221)) (node (lf 119311441764553) (lf 9445615746041636225032) (lf 119311441764553) (lf 119311441764553)) (lf 16577650871))) (node (node (node (lf 10134610055) (lf 3244301) (lf 10134610055) (lf 10134610055)) (node (lf 12416524425) (lf 7895990173451506008088) (lf 12416524425) (lf 12416524425)) (node (lf 57729259986953) (lf 1130531059751780372) (lf 57729259986953) (lf 57729259986953)) (node (lf 141302345441489) (lf 7969885233938512265236) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 9371810767442782191646) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 1130512370469748792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621353597059760168) (lf 108864805060676) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7895918115861830975622) (lf 3342711) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719541) (lf 9371900847131911159852) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002018649834291348) (lf 7674512142180183867400) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105581) (lf 7305793459875714990136) (lf 2105581) (lf 2105581))) (node (node (lf 29140078370853) (lf 112161729380396) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 137998775836694) (lf 8523341855) (lf 8523341855)) (node (lf 15101272217) (lf 9445804897225986129928) (lf 15101272217) (lf 15101272217)) (lf 16443580633))) (node (node (node (lf 92919001325701) (lf 3359007) (lf 92919001325701) (lf 92919001325701)) (node (lf 59927477723173) (lf 112160387203096) (lf 59927477723173) (lf 59927477723173)) (node (lf 110514274869385) (lf 1130533258909286422) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925351) (lf 7305649325995941199894) (lf 1925351) (lf 1925351))) (node (node (lf 86321931657363) (lf 3473749) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 7084360464600666636328) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322920488879407054862) (lf 1130538759554515012) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449976939) (lf 127557308317776) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330573028832560988180) (lf 95667712540696) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7084382990303170461848) (lf 117659421818926) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 119311441748119) (lf 108860778528776) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880243) (lf 9076689904751377694788) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026919682362613892) (lf 116560312827956) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1441222253865320508) (lf 1130517864806744072) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1826971) (lf 8560262104693537964044) (lf 1826971) (lf 1826971)) (lf 2089211))))) (node (node (node (node (node (lf 1106053) (lf 69826975227967) (lf 1106053) (lf 1106053)) (node (lf 10846928735012546469894) (lf 112162400469046) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1613893) (lf 1130537656016338952) (lf 1613893) (lf 1613893)) (node (lf 9224371956932425629850) (lf 90169483231246) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 900803497552822404) (lf 3178789) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11611234445) (lf 7379409283991684235292) (lf 11611234445) (lf 11611234445)) (node (lf 119310502125705) (lf 16845668388) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726437) (lf 7305658333195195957270) (lf 7315726437) (lf 7315726437))) (node (node (lf 117110136283283) (lf 3211609) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460757) (lf 7379517376979811090472) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223433) (lf 1130533262130511942) (lf 6510223433) (lf 6510223433)) (node (lf 9224444023324234301610) (lf 127557845188696) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101715094462601) (lf 117657945423896) (lf 101715094462601) (lf 101715094462601)) (node (lf 516123) (lf 100067638165556) (lf 516123) (lf 516123)) (node (lf 135804116164807) (lf 130851011411976) (lf 135804116164807) (lf 135804116164807)) (node (lf 1675403390463148084) (lf 9445669822222513602628) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 4630683653) (lf 17249067201) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 1736788) (lf 1384489) (lf 1384489)) (node (lf 954875284611965060) (lf 1130534357749841932) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6510338135) (lf 9076689875064563744782) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887797112474035109892) (lf 3506479) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11142328842320922066958) (lf 105563585773596) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560262142083443769480) (lf 17181139072) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 9076843001849941131286) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230220957885309060) (lf 3228003) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93694038668630720082395158) (lf 7896161319033439420456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972369429) (lf 1130533264412213352) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523735147) (lf 6789149506826970382372) (lf 8523735147) (lf 8523735147))) (node (node (lf 221195) (lf 94568603549726) (lf 221195) (lf 221195)) (node (lf 1400987) (lf 116560447045686) (lf 1400987) (lf 1400987)) (node (lf 53332287348761) (lf 9445480638052814864392) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798732086116386390102) (lf 9445777919608686968920) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 11342766217) (lf 7379454317788934766616) (lf 11342766217) (lf 11342766217)) (node (lf 126458200121478) (lf 1130538755930636302) (lf 126458200121478) (lf 126458200121478)) (node (lf 1843297) (lf 8560027921910960783380) (lf 1843297) (lf 1843297))) (node (node (lf 2080497675) (lf 3522875) (lf 2080497675) (lf 2080497675)) (node (lf 1581231) (lf 7084333437505344225310) (lf 1581231) (lf 1581231)) (node (lf 114912724082885) (lf 1130512369261789222) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 127554489745446) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615582834823) (lf 3539315) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 7084369473998944649260) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771141) (lf 7969624018563054534664) (lf 134704738771141) (lf 134704738771141)) (node (lf 1958125) (lf 7969822193439333613606) (lf 1958125) (lf 1958125))) (node (node (lf 10551960982613777399830) (lf 112161460944936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864795044384964764) (lf 112163608428616) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709622509721) (lf 9076689871766028861448) (lf 123709622509721) (lf 123709622509721)) (lf 16577896665))) (node (node (node (lf 13356032135) (lf 3277077) (lf 13356032135) (lf 13356032135)) (node (lf 3020251147) (lf 7379508360984463310872) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 10403102742) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153045214564909264) (lf 9445705824631253565460) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 14161191059) (lf 3211591) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 116558836432926) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436432455) (lf 1130534360702631992) (lf 5436432455) (lf 5436432455)) (node (lf 1908967) (lf 135253084520516) (lf 1908967) (lf 1908967))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 98967723868206) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106488855) (lf 6124994647185017716744) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105553) (lf 7674737348549831868472) (lf 2105553) (lf 2105553))) (node (node (lf 10773348927599102173188) (lf 100067235512366) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12819292335) (lf 1130480481410842632) (lf 12819292335) (lf 12819292335)) (node (lf 761931) (lf 108861046964236) (lf 761931) (lf 761931)) (lf 17248755897)))) (node (node (node (node (lf 1204359) (lf 115457101795695841518534718) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 109964048269376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953940565911115726917) (lf 1130484879725854732) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 6510321693) (lf 127552879132686) (lf 6510321693) (lf 6510321693))) (node (node (lf 900812294652502148) (lf 3309861) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15906218149) (lf 7527028272577902870556) (lf 15906218149) (lf 15906218149)) (node (lf 114912455598217) (lf 16845930564) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852630117) (lf 7305793441184017317910) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516071190661) (lf 3391835) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 7379562412976084877352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206729) (lf 1153059506604736582) (lf 15101206729) (lf 15101206729)) (node (lf 1639370194860933164) (lf 140751984918616) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 119307280490633) (lf 92369446043676) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 109963242962996) (lf 1564861) (lf 1564861)) (node (lf 135804116066455) (lf 6125057697579801018376) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662517) (lf 9076734941847163109446) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074084997) (lf 17248821441) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 2080894) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 16845488142) (lf 1630279) (lf 1630279)) (node (lf 778327) (lf 9445705821332718682126) (lf 778327) (lf 778327))) (node (node (lf 112711552835723) (lf 3359031) (lf 112711552835723) (lf 112711552835723)) (node (lf 11745452175) (lf 116558702215196) (lf 11745452175) (lf 11745452175)) (node (lf 13758980235) (lf 1130494776941264932) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 108862657576996) (lf 1892455) (lf 1892455))) (node (node (lf 47830836387863) (lf 3211625) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091751) (lf 8265105207707556298792) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610133) (lf 1153059508886437992) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523735087) (lf 9445480653445977653284) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269899) (lf 105563719991326) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 9371846814931498893376) (lf 1548349) (lf 1548349)) (node (lf 48933972287513) (lf 8560117987306438590472) (lf 48933972287513) (lf 48933972287513)) (lf 16577880279))) (node (node (node (lf 2617434119) (lf 3211529) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402121) (lf 8264898033328603856920) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 1130493676355878932) (lf 57729259987013) (lf 57729259987013)) (node (lf 12987084341976450695256) (lf 7674674278363839266836) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 96217938911367) (lf 3440961) (lf 96217938911367) (lf 96217938911367)) (node (lf 105564794618024) (lf 7084369466302363254814) (lf 105564794618024) (lf 105564794618024)) (node (lf 121510062301381) (lf 1130533259983028262) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911015) (lf 107764488110136) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171532435) (lf 3277173) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558553) (lf 9371765739143089799212) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510330671253) (lf 6124958618387998687240) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248936145) (lf 7969885243834116915238) (lf 17248936145) (lf 17248936145))) (node (node (lf 122606218043535) (lf 1376296) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 139651399532616) (lf 4362592287) (lf 4362592287)) (node (lf 15101272277) (lf 9445669789237164769288) (lf 15101272277) (lf 15101272277)) (lf 17249001657))) (node (node (node (lf 9740061028098481635332) (lf 3424537) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11611234443) (lf 9371765728147973521432) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1130494776001740822) (lf 57729796874249) (lf 57729796874249)) (node (lf 942181) (lf 114359276273686) (lf 942181) (lf 942181))) (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 6641602578033813061672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449747471) (lf 1130512371275055172) (lf 7449747471) (lf 7449747471)) (node (lf 1908965) (lf 127556637229126) (lf 1908965) (lf 1908965))) (node (node (lf 31337759301641) (lf 3473791) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 9371765740242601426990) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 7969669054559328321544) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896979) (lf 9445669815625443835960) (lf 7986896979) (lf 7986896979))) (node (node (lf 99517413499013) (lf 116559910174766) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 10402988040) (lf 17114325167) (lf 17114325167)) (node (lf 1810643) (lf 7305793435686459179020) (lf 1810643) (lf 1810643)) (lf 1153056760913395896)))) (node (node (node (node (lf 872488965) (lf 9445881521099197104318) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 139650862661696) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 1130504670935449612) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305045) (lf 6789140487533087719438) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476770955) (lf 3260711) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 7895981168451274506268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668971721) (lf 16846225512) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 7674737329858134196246) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525670533) (lf 3318163) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 7896107275837910876200) (lf 1499191) (lf 1499191)) (node (lf 7718232147) (lf 1130534362313244752) (lf 7718232147) (lf 7718232147)) (node (lf 15906726093) (lf 140753058660456) (lf 15906726093) (lf 15906726093))) (node (node (lf 972861642219094152) (lf 100066027552796) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056381) (lf 117659824472116) (lf 2056381) (lf 2056381)) (node (lf 9076770979996205891734) (lf 8560027915313891016712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443416757) (lf 9445705852119044259910) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221601413) (lf 3195139) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 6641539518842936737816) (lf 57728185999397) (lf 57728185999397)) (node (lf 127008023060679) (lf 1130511268139532302) (lf 127008023060679) (lf 127008023060679)) (node (lf 778271) (lf 107762072190996) (lf 778271) (lf 778271))) (node (node (lf 112711552966797) (lf 3506487) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 6420223629252828135454) (lf 16040452263) (lf 16040452263)) (node (lf 59928551710789) (lf 1130522264732368932) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274535) (lf 130852890460196) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832447049751) (lf 3342697) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 9371954888128416448552) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762089264516544363790356) (lf 1130537662861443182) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718439) (lf 8560181053094384680996) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478164998020038606860) (lf 1294366) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074925) (lf 9371864829330008408128) (lf 4094074925) (lf 4094074925)) (node (lf 12691792317210438467608) (lf 7969876220142187741192) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17114783927))) (node (node (node (lf 10134560903) (lf 3326217) (lf 10134560903) (lf 10134560903)) (node (lf 101716168319113) (lf 9371720692151699734552) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 1130512368053829652) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025179345) (lf 7969876226739257507860) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95668115988618) (lf 3547567) (lf 95668115988618) (lf 95668115988618)) (node (lf 12148170899) (lf 7379562407478526738462) (lf 12148170899) (lf 12148170899)) (node (lf 121509793800333) (lf 1130511270958104632) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870068535266164902) (lf 127555697705016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118209782210711) (lf 3211639) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638497305) (lf 109962706092076) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002018649834406036) (lf 8559928836122088685576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 15906709713) (lf 8560262118987189125158) (lf 15906709713) (lf 15906709713))) (node (node (lf 999903581552459918) (lf 100067101294636) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 117661971955796) (lf 8523341879) (lf 8523341879)) (node (lf 14564368537) (lf 8781695088973470040072) (lf 14564368537) (lf 14564368537)) (lf 17248985321))) (node (node (node (lf 9740205152083657170950) (lf 3440925) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1053937981860438154) (lf 7822320290746845429784) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912455614661) (lf 1130517865746268182) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892581) (lf 134150485868566) (lf 1892581) (lf 1892581))) (node (node (lf 46732801155093) (lf 3539279) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 7379481348182792060968) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449665551) (lf 1130533261996294212) (lf 7449665551) (lf 7449665551)) (node (lf 1908937) (lf 135253218738246) (lf 1908937) (lf 1908937))) (node (node (lf 48929945329673) (lf 86871619387416) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622745) (lf 7896107279136445759534) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215052822) (lf 91268592222216) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662547) (lf 7674737355146901635140) (lf 16443662547) (lf 16443662547))) (node (node (lf 810742502202318980) (lf 100067638165556) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1441187619047702584) (lf 1130504670667014152) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827027) (lf 7969885229540465754124) (lf 1827027) (lf 1827027)) (lf 2056315)))) (node (node (node (node (lf 1409392645) (lf 2105599) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531660455) (lf 139651399532616) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117111478853765) (lf 972862741059141644) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832803997) (lf 7969822180245194080270) (lf 14832803997) (lf 14832803997))) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61027123585063) (lf 6715425576528734748700) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443769540) (lf 16509747227) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 8560226081394077073430) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424767508519) (lf 7822338313941447966760) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 1130533263338471512) (lf 16309215443) (lf 16309215443)) (node (lf 15906676909) (lf 140753461313646) (lf 15906676909) (lf 15906676909))) (node (node (lf 972878684850651272) (lf 116558702215196) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056383) (lf 7527172402059630149686) (lf 2056383) (lf 2056383)) (node (lf 53332287348821) (lf 7305658325498614562824) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260759) (lf 9445831952908610863174) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1105927) (lf 3293443) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 9371657641756916432920) (lf 101716168335525) (lf 101716168335525)) (node (lf 126458200129735) (lf 1130531059349127182) (lf 126458200129735) (lf 126458200129735)) (node (lf 15101321375) (lf 127553281785876) (lf 15101321375) (lf 15101321375))) (node (node (lf 918828892453707914) (lf 3359035) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8781505959233624260750) (lf 92369580261406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 1153011673150554139) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 107763280150566) (lf 7986798631) (lf 7986798631))) (node (node (lf 118207768879251) (lf 3162479) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 6715425585324827770924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 1153059509691744372) (lf 134704470319301) (lf 134704470319301)) (node (lf 140203773452463) (lf 9076770951952484466724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 990895282651873420) (lf 98967321215016) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559197) (lf 117660629778496) (lf 12953559197) (lf 12953559197)) (node (lf 14564384981) (lf 7674737322161552801800) (lf 14564384981) (lf 14564384981)) (lf 140204310192311))) (node (node (node (lf 11208351879) (lf 3490067) (lf 11208351879) (lf 11208351879)) (node (lf 15637881001) (lf 95667712540696) (lf 15637881001) (lf 15637881001)) (node (lf 48933703852101) (lf 1130533258775068692) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746397716005191888) (lf 8560181044298291658772) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1543675923) (lf 3260741) (lf 1543675923) (lf 1543675923)) (node (lf 1089971177462849682) (lf 7896107270340352737310) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8707800064226900869260) (lf 1130517868027969592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282128667113555558440) (lf 114362363281476) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7896026205551489900690) (lf 3449251) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974313) (lf 117659287601196) (lf 101717107974313) (lf 101717107974313)) (node (lf 1761367) (lf 7969660047360073564168) (lf 1761367) (lf 1761367)) (node (lf 1941713) (lf 7674728341350577111096) (lf 1941713) (lf 1941713))) (node (node (lf 29140078338053) (lf 116559775957036) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575607) (lf 138001057775643) (lf 12953575607) (lf 12953575607)) (node (lf 14564270233) (lf 9445831918823750402056) (lf 14564270233) (lf 14564270233)) (lf 16443580601))) (node (node (node (lf 110511187370117) (lf 3408159) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403915789) (lf 116558433779736) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013063) (lf 1130534358420930582) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990887) (lf 7969732112650693017622) (lf 1990887) (lf 1990887))) (node (node (lf 99516071190675) (lf 3539285) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 7379508369780556333096) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407022094) (lf 1153059506470518852) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7449960491) (lf 129756331606096) (lf 7449960491) (lf 7449960491))) (node (node (lf 10330573028832560988168) (lf 98966247473176) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516157) (lf 139649654702126) (lf 516157) (lf 516157)) (node (lf 122610110881991) (lf 114358336749576) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056519836713138) (lf 9445624786226239815748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026919682631049348) (lf 1474612) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1441222253865320504) (lf 1130522262853320712) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1728715) (lf 82472901722126) (lf 1728715) (lf 1728715)) (lf 2056435))))))
set_option maxRecDepth 524288 in
private def p35103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0a894c52d0829449e35385472129000e021813b000601d2892c325221924de46489370db9448e35e856f086944868718047223f24d488ec07510ab245c42a511b8312015c04543418da2016c222433f867e0e641a051198056431a88bc31f0462083484f86e2a22b160c22251138016001c0ad5111800e0572887c22f0416429403a510d8d6e013c106510b81be05ac18e820d0276225c435c94110d544260308442862b1ed43db815e86230c541c88310a20f068c3fc862b07ba202c7dc81c6a20b185c881c63b0cc140060339000a20305143218594a1ff043430f8556a1fb160421f47a78cea1e9c492896312ad43ee1d883b3168543e659a881d167143de2f985ed07d6205287ac02b010a003405e416382c638d40bb8ed482c705d40bd8e3c82bf058c007815e8a9b1edc2a650f3a1e643d475a82351dad43d611c823b1d5543ce6c18d79046e35d2878c03503ed43be1e7862d20ed43b61ab834906a629aa875d0eb1c7a3b540b58e70a1d743ac71a81731c6143ae0bc816d1cd143a6071811ca1cf143c2ec90d6a1cb00440568fce913f250c44f50e38d6a1b82870c2650551437e35581fe8a83150430350dd812a02e20ebc395071e18fc0eb50db87ce0ce286cc0e302b9435e4158666a1ab232449b50d38ea21fd2868c02104fe0792867c0e30245433608c830ea197025406a50c9812a0342863c095017943161d6877d8efa0b7a861c5fb07593f860d58fe10c0d42ee08290baa1831b4c11250bf905e199a85ec0d504de025414b46698c2e186421646678cd217b433348c7871a235c46348b392be22ca85dc61f07fd06fe0d481bea173025405d50b78a361dfa85ac92f1297258c4a550b384de004a858c31f041942be0298434a15b22344a7c941129d42ae0c4905ea15300ec08f50a78d9e1a0a852c923109915f6075857d0a45428e0398889911242864b1884ea13f248c496509d91ca2584426509b801e0044069509988de11545fd509799d20b9c63148fb92be23ea84ac493212700c421550918d061ffc3bd8606a11f0e344658969117d42361e683f8a11725844725089863e2c1a843c057010d1dde3ff8776a10b1a2c23084128eef1ddc303508385ce1a3401281e6a1031a2c23286e0a0ff0d6c83ec89312c222e283dc0e3023d41e60a2864303b1030632283f1102d02fe05f800901813f261f48fc8a0ef41ac32750758c3a105c26e47bf8ffa19043df8814a0e7068c1ea812d038d41c60d183d901960722837c3e50ffa1eb44118814a0db1944835c3fd20d3247448f88d283ab06ac0ea50658c7a4192833c60b0b56192a832c7fd1052418e1f28816a0c315d4093c84511010486090800b024d023e01786a90602095c0fe408d811e001c046505f80ae023282ec03b084d20e64278837800a20e441b505b8e0612ca82cc099099202f2828c06520a1415e3fe87ad102a17dc3bf50558ca22034829c967123121be4af886ea03b000480e50518b1e1b44223504f87de2062826c69d08490936198824d0445412e34681e4a0930dbc3f9454d87d6204a29fc53f0a9a181a823c6c904920882822c6b10dc5410e30e84e0a0831e5c3f8503f85aa0cea81ec03b024540ee81688ba92132584496483d907a24242da503981c6058240cc7fd103122f64a088bca06f00f400950358a32181a26ac6a309aa1092819c47b2049254681886e090c7258c431493f92c224fa420c84112a140c6816892ea05f1aac01e8428920f241c816c963111140ae1a38a40a053160c23f8440a04f1204812c6c70885408e2c1847f088940862968a76912300e418481229087210c448409f835e027a80fc2b3055a0eb280ec5b51fe21052807c941121121f6807887ca03713ec7e2c847110523d67e288f4a0331ff411286cf0da6206280bc6d5088540563698222a027038c0ad5011878a06f2807c9691231403608b8105002504460808111002506f630f81bca01718742aa4ff983523fe2804c6d50449256628c855a90bb256442e46558bbe19527fbc1a91fed23ce4b488f2a00f03ec46f88679282219a49dc9591275401630c84dca007258c46d50018daa088a7ffc93b12b223727fec919120325a44804ffb90ea246a423c84711e9241648f8904908b21144814ff98c423fde1df81be9feb238448b888e9fe716d47f8c8db12c6241a05bc621016d204e3fe88129fdf1b847f6c8db12c624ba7f5c11b084615727f4c38106553f9e05981be9fcb08b475c4fe3919a21d64b288749fc303ac0ea4fdf919a22ae4b288aa9fbb144c2ba4fdb816a07bc14b4fd98d9a01942214fd785aa3f5613683c107593f4e1e1810b07fd3f4606589b09f9f06fc0dd83c302453f36154838b06553f2e089819e9f9306ac0a181d49f8f1a9c215492392c2224a06bc0d7001a036246ac97307f2212e42588d49153212c4544835906a248c33a4fc5928625ba452c943114922864b488a09f87038c0094fc18356075a7dfc5190aad3ef64658fbb92d221f27dcc971110b247c442496792d2259a7dbc39106753ed61fe8fb392ce25a446540b7835202dc1e281be9093212443c44018c5219420dec1a9021a06f21ffc1a903790dfe200837f07fd3ec60d0860f076a06d27d7c1a30c5a0f3c0e346558106067a329c4ad09b5178e32a85e30ca53eb61a783cb07fd0e9e38383a70c0d) (ReplayFast.packedGroup 6 0x19140ec5215895e027a659ccb3196a181a909c4bd082548467f6920aa41f232c1fd520da4161a2c013892f20061052905c68b0dbd482625e9084a40f1fd43ba87f2a3cb13b475746f58dea1f443ee91e18efe1a0a8e5c3e9238318fc7e05193862e1f028c7c61b037545fe2fb8556a2eb0adc8b7c6cf0441450e34590e2a2431a1c36e510f90ce00127f5c6d508893f9e3638444818b031441b40d980ba03627e7c245238125a6022910e92cb1174890496383523f3a4b0c6b72395257e022918e92bb014c8ba495b8462450a1d3c801074d251e02f91fa928b00ac8f2494380aa47924a0c459234524ae18f895c925301148c94927809e45ba48fc05322fd247630e8fea836b06840da41c98346072248bc6211fcd06de0d081b6836306840d841b3834206ca0e5c1a30395071e0d181c6838b068c0e2480f8ff2203a405c7f9101520263fc8808901b1fe440648d788ca4782070c8d701c121ee46b887a9077247c41d48c9923e2472438c91f10e1215e4648856907f245c41f490b922e242a475c91711d523be4a188ee9223257c48848ad92be22b2460c9651181217e4b2885e91e3259447848c392d2230a457c969115d24564a0895a90b7258c42d483392c220ca3b9c9470ee524464a287728ceb24ac33a490f925219d2486c9270ce917ae48a85ea918b24442f548c3921a17aa460c90f0bd50e36462838c90c3230c1c6485f91820e32070c86101c120ee42f80e0800b20ec00248339066001241fc83f000945ce0d49172a40b1b3421f51058b7644128a9c05322a5457e22d915ea16f1ffc85b50d18d26434283cc1ab20f141c631b9070a10708dc84150638ffa418a814c0652051408e032902281db06b4076477f8ffe1dfa408c7fd102120563fe8814902f1ff440b41b9835206e20ddc1a9037507060d481c08e0f200438341d38356074a0ecc1ab03b107460d581d0a02b018c80a519b8da2466a126c0630499411e02f90468f7f0fac3df40c18ffa0302804c0672011480e35b91f8a403134c21451ff87420e6c19d40d981b2050c10e51fd827a004a8fdc247011147e623291cea0bf061c12e905ea3ef1adc8e4820ca27f038c89f51f58d1647ce47091e0a3e324bc43180faa3df016412382b5044147b63de87f0a3d703bc0cc51e9890e110a8f3c5991fe216e28f2c25d0109477602d8446922717ac1c691dd122546f623291bca3c7157c22051e1804e46f28efc05b12131b342214341890e16041a048938d6a224c48490e29faf0f9c7eb487990f20e348eec91f1189476e1708122a3b30164125915a9137232444d51b3846246ca472c5ef0b21224e44988e5041a10d418b855f02c147360c7802d2399475e25784e0865b0cb41d650c981a20b3c864809b23ab1d7414b51338062124c88d48e1a26623828e9c161002203528e8c6890db5413e320904ea39f009c8408fed237941563159054a21b08c488651cd80b2091c04549038bd6240c2ba51cb846201e48e4d09f0dc1471e00480d4a02b0cdc80a51c58666470e369821ea383088c110832d203d439631090e4a37f1dac3d5895b128224cc36e50fd8da243f247cc96511f146f63459128a37709148d351b9808a1b848d091aca36f3f8c1fb51178d6e445a8dac7770c0e153e07585228a83153c2a051b38d6e45b28d8c299219546be0318337218146b600c817700e946ae2b38434a35317ac481c90312be24428d3c3312001469604c8606a3471a24871515b8da6456a86ac85721aa1b7a8d0d0d510ad467e46d8074a31306348c445878b1a161a8cec89b0cea2324495511580ca445229ec53d0c0d466e032858f0889442e027910aa33318742ab51978d8e465602d844292bb08bc02286bf12b9464e0ba82eb231d24e64b18938a3231a542998788a31f08bc18f907f00f1463600880daa317063c8c4c02d0115454634e915092a7226c3c488c912a5461e41291858c7a19928a8c54922a122fe4b488bf0719460e06f816d0a5a009c07d51758ace45d28c0c533160545d611786c122ea45fe18e9152a2fb063c0168086a2f71b1c244844292bb01e43b587ab12ba226a8bcc7bd067d15760c0808a8ab315642f7855ca2d3014c8b451778f7a165a8bad13d086945ce30f81baa2e317fc2fc859090d32584434516f8cd645b618e820ca2d70abc1d642f585fa0bd41d65169a29e44f403c51678dfa1c428b2c0df0275445636384852229411e15a9046a2c70a6406a513da27a23aa26bc4d7099a181a2c3c5870c0d45863d68682a2bf011c8a7495d91922572492c963124a19d2420c84111c125564b08954a2bb201439850b1808a01e635f90b080ef01dc0008078a2b70ccc1115159803a105281cc1832071455e43a887ea14309d41d648dba142236a8aac01d0b31454601d9150a2a71b04106424d8d9209328a8c4910855453e35e85650869453615b9046a297064c8a4c25d0119451e1f8864503a924de49b889aa21b0c74175907f2219451600386a70a8e10aa8a1c6b7063a443484f9134a283152408f428785220a1c1d6513f8606048a89ec917113144ee4759133a2661b6a89cc5f909b50ac61588768a26f0a4c26c80bca26b1a1c37046818d961f043408740a267245c49a5131a11624b22ccc6950a5610522cbc5970bee166280bc067202d44be2e0912d8a321652895c7750d4e)) (q (ReplayFast.packedGroup 6 0xf444055383920a15d29c0c1e905ae0c2a8f5c12923d54dfe15e833ea6fb0b54187537b8bf213829bcc6a30855131625584c4a6ef044c2ab5375916622029b9c6a708514dc6367821ea6df259c40648ff8a3a03b243dc87b11fd072e31b81caa6db07a4186536b8a32164a9b4c20306514d9e31d85c70cc54d9625584fca6c7044c1875361914a22d20e5c0cb03953f167e284fca6bf0f7c1b48404a6bb1b4421f48f58c6a12ac47a535b8e5e20329acc0f3036923d640688f509f94d5e31e934ca6ab04641ff53538c7617143314577886215da9a8c61b245d4d3e3d2880a91ef18ec47b534d8b9e4d2e30b866291ef16ec33148a9915223da482c90512e14d263689194a68f1aa40fc53458966181a9a1c03903ed4d06094879d06794cfe34f81f8a67b186c7fb533b80ca1102743c3df06ce10126b3ce872676014c0288d66a6773a1c6cf804f1ad53a1e0218045008e3a1a99cc04508b61b0403a909d08694cde0c090d8a66b25f40658976a6671a7c998c02f03f5486e244921aa65f4b3c174903aa65b05d4958932b911201da7fac029259e3fd42cc4fc380ba3f0a994c6c104154c9e07282dea64b215449a9238a6471c141d6454b8a9622428c6c05d231a0592990c68d0036213c426902d1246412c0f3923d076e0994451c6b7008a48f410682d307a6228a98fc3d304ca228e42f88a305514c760308908a33f467c2cc51bd803246b446d91bc95bf14cc56f531b803a259298cc6ab0916480215ec05f05794c5e35b86e0a62b0b840f353138d6e420244ec55f087d0a0e45f889d0505081e00c8467225104e601a81fa818b21344348923109e0c7406f8207018a04e2976c6ab25d94c4642a807284b300e412c51db8d32476a987c6431f811de63bc82dea61b00cc2a88013085a02b4092530b917a0d6a947c6ab007a4a3a984c00703f54c1e031833104454c1601c86a9061207f2981c037084d48d623c9234a6031a2400c92ff82ea259297dc01725f54bf6355803d08594bee9218072a5f31ad422e801b0d1a4b9a382c70504ed4bde00e8074a487215492152f5802e010403952f381c60bfc09151a7847e469a978c58308f23faa977c251060207f2976c03d08554bae00b86b125cd4ba67f68412a5cf4354039457f898e133c2bcc57f0af2181a433c86703cd4b9615a90caa5c70a8491e52e182f601da96fc16900e94b762a4905ca5b71a742469200a5b300f4948521f8076487a900c03724014a461219290a57b1a7495e425984b21a7c96bc2ff03f94b560339032a59f0ba496752d380ca4092968c69908254b1636392c4a59f1a5c0f352138d32484a966c4ad0e0d4b2e16a833ca07740ec1ad486790ce03ea964c6bb04154b1e19f831d160d429635d8045054201cc852820aa58b120488452c380c64a42960d2bf1f9e19dc0fe81fb05e60a1480f83ad065e087295fc28b05f607da95ec47b08514aee36a8220a5730a141d652b780b2022a843c189210d4ad67f78412a567015404a8e82a563009c17381e6a55f1274017825b223545b6027916ca55b160c90e52ab83ce40c4335529b8052113c94d81e6a4ef49dc497525da4ba0222954c2d507ce0cf2953c5ed0b294a9633b8442a54719dc0fd52a1827e03b294fc057030e022a94ec69f03f54a6e816892f21c54a662fb8660a52f00a434c912905ce4a56471884303cd4a4e34c81e51fea1052948c6c90d3e4a3e111822103fa3f5c0fd528d8d5607f2945c031091e0222944c6ab03f54a1e14681faa50b05b4941c2890ace20f641e88e8a503015c0c38084a4ff00bc0fb527d8d6e49ee841868d12a149e602c8247010949de81681e6a4eb016c2448088a4e7016c8bd40d9856a0362938d08324df40b449786dc90cf219c446526d806212540445241863a4902935c10b24d30f0c31083fea4cf00a434686df125e400c816841303ca12d413c9118a4b71a3437051db805210540f3852523b548f635b82330415139602282332359137e26f85f109c945be4918e8322a6004491e5163804e496a741c6c100a6248c8b1820a857b0af48b74e7f9cfe159c74152578026053406851aba42248222a2c3e9067914f62a2853c8273037c0b581388e031a2c92b428980a246aa04bc2890e02025a932c64f1182246a931c0e3207949863698220a4bf09d4341525d8bbe021273ec5510859025e04b82768dcb1b9473e4ff1897642122dcc5b91fe2104292dc52d08210df6170837c9d6f3adc703525990ea3ec28f2c6870db53ade8f28eb71c0d495e4709208a367013c8d94eb780b63ac427784470d9a3ada92ac92f0db5494e0158084a4a30f84202524f86da057a926d003125e19aa925c3f1249319147e05247862e47da922c61909b5490e49a866aa4831a2c8fb523fa00624bc840523d862e058291dc10701d948e634486e0a413008c9044adf8d2a1052568cad115be04b45d04ad1826204bc5685237826210d291ac549085548ce34e8428a46317e4332522f877e0ffa79fc3e303a13a0e2b78f3e9cff39fc2b28e82a45b0b5c076522b849e0164044522985b603b2913c555244b17fc26e4f39848e01648ba46e58ace15a479c46e38852109c35385568cd71b9433586e2a44718fc0e951e5a3ca3ac2910c92d0db547ee02c91faa43f15447e3521d80b6110290dc05b1fcd486628389cca42f) (q (ReplayFast.packedGroup 6 0x44f6360913ca043119c810542f8d6e50ba9f1c1a927c5502e022940aa813116ca0451bd88ca46f294dc69925354b0e12192c2a1cb002487254258f2e50929e5c6a72795524630f9490a8ff189ca3f54ab8d624792a31c6892825500634b9462a6db0064a00535987724d62989c23126254be61e0936c89cb11c427252e384724be2949c04525c5484e0109212a26f00a49495129804e44a2488c037226d03860d280e09077069441d47fb8ff624423b9c7fb0ee544360b5910ca7d70eec9f5549b8c72526a9a7c3d7269d4b9602f92e4a5a300a4968532980a64ca2a0ac06528294fb635493eca2ab119c8aa4adf804e2b7a9cec18327394cde02b9336a6ab187c9aa5235807648d295fc251257d4bc603292f0a247014489154a987c6470248bc1a9122d529e1df81bc852b1a9414a40e585f2039273ec6a71cf94a2601e9288a667096c9994feb80ce3faa86fc03d21bd528e1ee8fbb12ce528aa52c3e327a1528e31c949b038e1e740948594a7d718549f551b78c2a46dc9f554a18c7e1744331549f87fe06fc04a900ca93b045c0e0542585aa0464a12549b87ba202a86dc21121b54d3e318934ea9331ec43dd93e8a92f18f41f588148cbf1864286865ea797109431093caa92b18e47dd8967038e0c844055493903a18ac327549182321e5c2ab5063904e418aa47c12d1f5d52363db833ca917189c307864ea9131cec610c81f0181307e6108c1f0c0d418683081c6a6ff19141f8881906de050c9bf9216a21f024c00f910ea90f18cc09781c6a90b18fc4188664a907193ca40d053101551fe2cf8fdca8fb19141f888148bd712ac30885eaa6ef1e5c9bb547b82860fa419c4e038aca380aa3cc7b50fdd430602f90c0a8ef0fbc39d8812a8eb18dc40a881107921c947e281c8a2c31ecc8b0547387e2191406088150e6e458290bc3f1242d2dde3978b76a8e300bc1299444852b00d414a81fea8df007434589650d6a1a2c871801d125e24b4801908b082a168ca0d546d8dfa1cc280dc637203607123bcc01b0d1a2592072c0e50ef148f6022923ca8d71a2c4709154a3b7400c81691da9cfb00ec73e5469892a465aa33c0290d321052a32c05701c606040b0513d851244f48b6546385da079aa0ec6a328395186128830ea8bf4724105545d863a47da94ac69900524a527e8cfd113d54a5656f82ed25290796014869903c9505e1219446891b1234a0b511da56205d488e888ea04305dc810532d8d324cb2958c6992561516ea2d897f01ea2652a2dc0f901ee25d2a2cc88710d204eaa2bc68b0825515623b9416a8a711dc268902ea8a30d8c1bb815ea88f00d4a23544f80725112a26c03d288946464a78788a28300ec8a0484190824642a25c14b033151260c08084a88f1a9414a81faa88b0a3c9d152ef8d524bbaa21c5512831219e34b82ed10cd21763f4830e90a3217442854419112420aa1fc9d5014a27eaa1ec02b0111428e85181e4a8770ae406b54398ba6129aa1bc22b00e550d697781fd28670bfc2ab54318c720722a17c68704661b7a975cfbd07f54aee03392ba91a311bc346823925d5227e44f88d0a85b456c2ca5141835a06a48a0510fa21e03ea25cc4b91185257622d895ca85705c42b39338a81f1a8c018848f281d50a62279142a84f11f498e51ab835a06bc018801288231ad422a91aa81e3400c41b80f1082150961b1830ea7b300e49ec54238abe506aa10c0a513a5507e427806ea83b122c268854708494be602392f8a837011c21a541986120492a0bc6a3281d50560d681ab0b060572a09c6b30dc14c969928072a8231a8c245940f89a210a2a06c4612355502602382352811502e117940982f601d2a03c67d0e45501618f8afaa6574cac868540388fe2422a00c04302d201ba9ffc92f089219aa9fec4c308d2104a9fdc85500ed4fe631693c4a2cb157c18b804302d245929fbc6c904414fd62c0833ca7e7468490553f1879e0fea41ec565107a453a9f7c6d500ce4a3a9f6c30103f14fae05281b6a7d31c5c38e8682a7cf190c3de81570b294f9645988ce8e0720043818606a7c7187c04e80950c0e0e5c0df53e18c1e4d629efc50b083612a29eec14f02aa004a9edc62b0ff2068430788c0a7b30c249de53d787d2190c0ab81d49783189c3158bc0a7ab0fa40a181d0a7a7190c0a281d2a7a3190c0a281d4a79f0fa40a981d0a79b1ba421b849ea7971a9c90f842b279302cc0e053c78bfe17e42ca53c583923e3643e864e9f0718ac3168adc9b973e0c6e584511f194f0e22584631b5515ee2bd8606a783144c2d18538a77f1b643f853bd8d5207fa9ddc3ef27731ed43208814a2e704348b953a587864e929dbc211067d4ed641293af8e764eba9d9c10d0aa94ec60a4819ca75f0fbc40b482f8c363f4a154c0cb0e5e0aa2168c2d107590f861f083bf06f220bc202539186f24e421b8c3bd06e210129d6c05f04394eae1ee863910194ea631e8662a74f22b417753a5821606e29d1c6a503f54e863e087f291530aa445484fca73f039c3bd8522a73b0cc40319012a30b20a48c2539b910a0aa29ccc37308094e5e35281f8a72b1edc40a4885910a229a9c9c82d26bd461e2868619230d23de30b88f6a7230efc202480f8e5e203a9c7c63d1042198a9c6c81f0e7615329c5c5dd0cc54e2610b90daa70f1c7c38c8682a70b) (ReplayFast.packedGroup 6 0x4dd609b863306564dd40e34fdf87ee3f7c17755ff80aa0352afec5d70fe557ee005800f010957e63c98682ab1f0d247a65157ab1e3b5a3c5d15727d51e1e3c5866f0f0d5186a308312a98f1cf4a635553abe2554c05e55f784361a0aafac007023d57ce1878039061957c60068007017957be31c83dd038d52561ee9494abdb00ac8fd543187ba50c2ab9c3ed2ae557ae30e84e30bfe156aaf4d5c3010a579e01884deaae755cc067805703a15796ae9802f061548861fd8fbd2441578e1188da6abc309cc0569214abbf0f2c1fb55dd8d3e1a6c18855db8b7a1464805c417201557660a9938883eb04540fa8310ab331b9cacc55d791aa2032aead375064d574e18595b703f5574616a87950f1e0862850c8012141573eae184deab9b14642de861d082e154aae5c153029a004aae4c61d2b5153763ff94dca06b00cc01a83109aef187481a4d759b0635dc1168d74ab8f0fc4a8b55c5800e0352382c09b0e09570e929802b001a02e29e4c62107864f22ae0cfb32b7f0ecc1fe55bd910256ee437817cab731e0407793c0aa970fa4aa550cd8f2e4332ad7c7970c3e56ba09cd5b702720c2a9a0c63907ba3eec4b39340a72b0fac9ca55b786161aa418755b58f3a166aad9c06502c156c625588a8a97b0b54a5e55838c66168cac155af823256a2ac3d5870fd956b62858768ab5701740ad428184ca0a02ad4c5bf1f7d203e4b3880eab4f0154042437187ca209c1b855a58bbe1bdc3fa55a38e9a1fd2ad0c4bb25a1567e1f18fc0ab3b187426d556b8c86055c0ec4849909225c241cc83900e9368e2e687f29b3b55ac19e4d8f9b3a363c11b8da2aa871cccaa1559b8c0217cc2aa52e989864ba2ab1d5631af23af41198ed6ab331b4c3f655979fc60feaacac51320c318cc83055918c265642498c93b1261564e30983b52b2303d40da558f845a3af2ac6c21b057d051e0a39388ab170f8c20255338f3a04a4a9955898bf202ac04f55878f3a203aac2c51f0f5e1e3ca7a55838a264182ac0cecd063e3b6aabfc5f30e7155f62e68596aaf7113c6df557985aa0ce2abbc1d500ba3f02abac3c1022a02c40dc5573810a494c01681b8aae317dc0ea556fa1960742ab6c02b010d35466a68d51046e355a660cced1a5e08dc660556b8da6017c110556992d64d3aab3c057010954c631983dd269e04dca985565aaca08d41178ea8aacb35dc1148d74aac7558c118822f1b05558e763823b1aed558617b83acaabf1734856555d9e9a369c11a8f2eaab708dc7544f739ee63a940b78dd4aab30b543db833aaaaf015c0b05555a6e2470c409555380160582aa8c0590445553e22486e090db22bc436554d8f6e51f27eec5a31fb9552e3de81570679551e09481d4a993187ca6452218c7241ca3d1c7a10f4620d491050ada386402410e80630b2d3f5e16a95291fae1ffcaa3501987960d3c1fd4fcda15a1e2238ac64507e24062389c645018251f40ea8fc10e4a1e7409480c31f9919b638a866d0e25552618583992a2d551e16a8fd707ce200410c55458b9a05140cc55438e2e4b32aa0d289062154fe3cb8113062154f62f693aeaa771e540f68310a8e703043999472aa730e6c14b54cb8e4a1e74a65535b8c6a4d6aa9bc05500ba065aa9ac1490872165aa99d49b2a633ee40e35341a9364d040e3552f8bde17fc271552d8e760302a95c12906794dee2f6937a8c1318247e95529878207c43ca830ca3fb05048fe552780aa0222924c3f101864922a92c81f0a9923fe09e88fe854722bc4508203069a0a8aa91c19f2a43066402b8088aa3f170428c90feaa3b1bcc3ca87f0a9f3033ca7c551b83de043c1884ea19eaa3a8418e8f6ea79304549e4551984063af21c5c50b0e421da2151d36907160a8aa8bcfc1012a535aa8ac3c10e3e07c414b551380c60882a88c6451f91543e04d94d69fff3ffc388550d82060454009550b87d60b5437b881f20ae15343db94e70e66429c19d55099fc60ff2a83c61d29a1541620b84deaa074a242ac50cd87864332906c5332419540625794d6a033406402f9248a9ff3eec83851d3a8fa1edc8e954fd88324772a7dc3a107260c32a7cc0cd002553de07f8012a9eb0b643bf484190822b7aa79c01902ea08ec4b254f1861a0c3c01c81fa90e321c4469505785b21e3c82b54efa02a0afa827c7b5209d53b616b8012a9d712ec78254e99e2e08dc75d54e78f2a1fb2a72c5d30fe94e6e83883d92735538e77e8eb1045a3b0a703ce091c0e08b470754e1806a4a72a6fc1bf07fe00cc86354dd85b20eb23ccc41d0f321ab2a58d4b10625536e49d888aa9b34bac83954d783aa3f0402e80d4a5730f0417992b8a3a719141f8947d03aa3f043da805d23a553560088160a3bb12a48ee849ea9a7016410e54d1882e136aa67c4170baa1562a66c2f30759532e32283f11031532608c81c0a98f1cfc341549f8c3e527aa62c5df0fe5530e13892cca96b174ca5a53b38baa4ecaa60c73d259952fe7dd88cb07ed52f61f483aca50f00d4943535587864d52a5dc1370c66071aa5cc5ff09b552de0898558a96b105c2ac54b386b20dfa10cc683295e086419d54b187420a5aa57c7b10f761a0aa56c8a11195151616a85448e730f0c1ff47358e6a1ce434140c5809e0312986c6a726194b0611f92c0a0ab1fe482a546f889e51baa35c47128d5)))) (q (q (ReplayFast.packedGroup 6 0x18649c756f79f2e466c8008ea5063a3d62b2fd65f27095bd61df9322ade718ec9b5543dad6a50f2b50c62b2d415bc630e85529edf3ac47d182e91edd5bbe7f587bd2001479e29591e6abeb003cafa56eb8c2e5baab76cffb0c995bae2a985f70cc5457635c915cadd304b41ea8f2a9f7f185c2dd8fbeadcf0de441695a4a17f177485f536385aa0d849b156e587de204ab71c6c7087d5b869eb8996adbf1bac24f56dd8dd2174c24f56db81963f12b6cc3b90369385e02f93f69aa3354470b56d790960dfaaacc3632ab1542e1b1950aa767187c9d9477984721de2a04c01b281143960d490e4adab0efcac548ff820223faa60c27529814d6e1ed935aa84b0f0ca1254a18c2e5282a00c02528014f861dc93e0a643006c75848a38466228a92bc2332641224e0298892a2df01748b746f580ba495a376c6ed0de955fe0d482ff2afe365ab69c3c32a1a53b4189536f8c564dbc32756d187a20f341e58b6ead9f5b3c2d885ad16295b3e52585ab148d5b3618696cba43e0c2ab64c3bb036d540e08987972a0654fab63d6c71796167c5e456c78b4a16ac5eb56c58da21f02b61c5df0b9a1112a9fc3772a7d4a8607f92a095d718ac316862715d556762a4959cad83151c18756bf8c5618b44dc56bd879e521ab5dc06321b127c64f889a8ad73246c32856b780ca1112b5ac00d000e02e2b59cf2d0ca15ac636a8682ad5f2dec2cf8b7cad5b2eec2cf8bbe96a32ba42cf8ae6968f2d1ca988b50ad5700dc214568388de2712b25d6832c955aa680a8590ad4f5a9c58a859f162d5a9e2d585a5164d5a963ca96a4a96352c421356a583e21ab26dbcf891b6d5a26315906c9ba30ed48364db79b6e5a246e856a38bfe17c42ab565facbe25c2b50d4810ca14dbe9b78918ad3f11c44e2569da0d20dfab4dc0e7023d5a6625184190d055a5e1e890548137026c1d656958c1e2682b49c60f155153261e194c885af147416b569180da05faa5ec1ab2979592eb258980ad1f05ec523568daa1a0ffab45c3b5036d3e26b438f8908a23e4ab44c44f1b815a1e22e84691ef15a163528722a13f427c91e56838b6216ac4c25681a06a431a950c521254136866d089c4acff40bc212905d0d4e0c42b3ec69d085559ee3058bbaacf30ecc56256779f7a56fab3ad67514fe169c5eb56758b5a167c54054b1807a52c28dbc3bb236d59ce4bb85ad1369520e3159482ace30f0c08a8037037159be3ed8312a4770f0ca76950d061d0b5e16b923aacdb1a9499852a185ae4a82a03c677280d27c64f394bb13e153de81794f6accf0bfcb334aab8c1e1834555566b8c1a288a8abd1571d5553de2aa83090aa55336307860b155d3e3635184249eaf00b4a7b808a9e930ed479ec3b315313cc602d802f01113cb643e81c69e5718b47c681c69e4f00bca934d9785f653326c8c04f28b9363e6cb8f271b2208b411c8d8e9e4f365c11d82311b1d36466c882331e4d365e6cb8f2b045208d46c74f2b9e9208ac6d74d979e623cb41178d969b4314244e34d959e7a365411682391b4136566ca82331e553cf679e8dd104563d5aa58c3c1006e00eca5856698c1a2b92b33d02f06021562b32c60d1769598e1e181a92cc353b41d6565f91921942b2ec05d00aa066ab2dc3d907aa2da2b2cc62d079e595e328887d039159561ec93f8aca71aec8855651879a56fc562536987a64da2b27c60d0c162f429e2c62d079e4f12b26c359069e2702b25c5ad143559261d989e0a9ab0034a6a4125801e001c09255f98f1a57e27f1d3eb1fc656fa152c2650549591e169885eab5743c49a181b8a23b007488e53238c3e06fa068c0d12b55431615d90c485b7004416d9322aa770dd4a9d5645816204240dc428787e255349dc816081d351f41df958b07e219140ea83352aee492c06081a90ffa03a41d682bb050e06e49dc9038ab8b0024ae25643830e0752069c009000e034ab06d5fb2aad3886017808481a3004400780d09aa3354411d960c9c2f385c71082391aa14dd61ea834905a64dd2074c0e90ef95906169963f87aa4dd2b18c621021258c246ac8d5269d58f63cb9362ac77052402a819cac7300ac0ca549d8c3e0f14058949caa330d24a8c56378c8644b2b1ac00f024558ce46595beac6302cc0dd562f828606621d3c703074d58b63d7851f0b2158ae3d787b9270d58a6af8956ca1231b4484855018bf25402b0cc6772c31217e13283b710bd54ce24c917c85e30d2c17850db87ce08441ee863921b654cc19d436587be0d94202432985a60f2cb0293e5065152fe1a394beac4f004400780d4ac2b1ed4b0a562586960caab11c82326bd21e61698878a4430f74910562185ba0cea177c2d305dd575e1e895d6ac3f15542ab879308513f7e16983471fbd58761aa959726b1586e4988710ac3319e43a056178b9a1ef43f956158b7e44b29d3c12f02f925a622d86c112d121869d38860ac271b1c341561187220cf2ab5c3e92ad556ee4118814a8f756ec43b4705903e553215dc2bb0e094dfe3db937e9b3b4f540a18d9d28f542de34f81fc870b0b743c690b685570ab48ff42a785560e14153560f8f7a052c8bc92bb2af954162859504ac1b08d470c560ba01617fc83a56098f261fd2b03c3b90c2603e40da560587960feaa5dc3d529750b7e09e82deac071b143e0560190ea06d2946c03d2519) (ReplayFast.packedGroup 6 0x5bdc3e08fa90abe359c22e846919dd359e129971317f5000e6b39045000630045fa924117f1000e82280031ae541163ff87fd18f6320c63a8c731f521f042af8435226250a2001c31d02de000c48f91b31a09000e3ff87fd112e22644358855000601d42af801d0f8233f26b9cccd18de331c662816f0d164c6a5eec25304aa089c3578bdd199a2fd46378cc719aa11746b9884d10aa422c49a82892472332c3e38cd29ae705bc22e807697bb094c12a822717ba1b2c6968c091906343422e91b302de4fec44c4bdd84a6359c12a82270fee411418e8bed17ba31ec63a8c7f08ba5c44497892d126a400c8458855215e18bc27584f118ee35cc639971500ee5c5e0bd817518f215246245715a5da122c9708c789ae71174345801d1ae6105420985131fba18448d457138892094c1138c0117da113c8858bf917d615249765045844e1abc1068923125a225c45e889512720954b89867704a6089c6828c7517f634240b7835b05c241145fd8449213211a42388d0119de340c01e90df282210a413c8d07096a19b2b89c2270d5e0834491892d1132215444b88bd0cee0954129971105925c4cb8a8c012852116422a86dd17f25c3c5fe8687007a5044601571584a6089c0b7845d06b63e7417090deae27094c113866b180205bc1ad807505c200540ff571197da31ec63f845d20895c3e68e845d17fd5c1e6048d0d08a233f2b7ecbf5198e114466256f7adee2ffc681845119e55bdeb7b8bf908b633bab7bc44d08ce2feaa81d50319e6118468855bb99c2116466e4b8598ca443469e495392a631bc6638c5119a60c842b782eb1709254e18f95bb1902312463a868905d61dac4a99152ab7756ec2b78d0b221a315aaddc31f175155762ca921caa0711942358cf0a95f32542358c92a46b1aac91a545f8d121b72990c58326754ab6956845508c233ba956cd01089e33c293ad275089e116467952759a061194677526da81e34ca912c6d10b1e1f0289ec1790b69443e24392aca0ff0604867507d90021ffc35586829f571a3c29584bb081d3ea635a86b7198d3e8e683940f1a013e7e68f940f1a213e766828cf508a230027c8c68b0d1233ea7c5c059049602227bfc059005e09040444f6fa2760a227aac6a71f7d3d4e40e93849e7720b41b992509d7b0efc0dc4ea98aca1af43d54ea58d3e095414781f89d430bac4204e9d8dfa09fc3884e678c3a48942ad4e6185fe43c2714c6b728bd37ee6ba823904663aa26efc0f528f656426eec3cf0c5a41b26e7c3e52b7537260969073069656f26dec01d0d2210526cdc035051a08f40fd86772a2535ce00e823b0d6a447c9054927845244f22aec057005a157245dcdfb1b7a3722444c889259d22e618e835b117222ec4918926917722ec45c894b12463af26b1c3a3073a0ce20f1c6f903c516362c6935c8f8b19c43c44275a0fe454a0f1c4490dde1f1436287d10f96078c0038d73007600c46b196ef0442088c6e794af0eae1d2c13a92cd0e0e5a8c8264d638f961f44b7f81e31ae600ec01887c50fa600f400386c51b4e1d946b183110892373c217919b088a066c3de8a4114863dbcb7b846d1bbe0ba46cd4dcf9b9e37747cb84571f41377622d846d1f21373e6ea8dcf08a637226b1cddd1baa05e46b14ddd82f605d47334da7aaba08bc1148d9a9ae7078c00386c508921f443e58765088638a47c88f7f08be3e5a0f1c7cb0fa2078c6b987651b4d36f67bf84671f2d369e6d38dbd1baa117c6e74da79b4e11b42338f869b4f3e2c2318fa09ae71f2c3e887c50dde5bfc0f18e61089210ac214861d1ae637547d58f9725aa466c7ac8ea5045e05bc18e87591b4e1404b8397031e82006c9974d7388921f2c3e896ff03c639846b9846d02f6369e377842b08521874b7f87d30f8a1f2c3b287591f223e8cb83919b25aa5c0c7508f5526423ac4117932e9ae71bbc21584290c3a5bfc3e287cb1bbe372496a919b1b4e35cc0b9804f063a1d943ac874d2e0e3774b8186bb1b360ba4114835b20fa0832730ce6108a6116c3b28dce9cc3375422b97129bf737ec6ea84511f1537ee226845b1b79078e3e887cb03c637ec3b28e299c523e2c2258fa09c5310bc22996fc9bf7078c3e887cb1bf63dfc7cb845f0eca5bf26fdc6c5089246520f1c4491f52078c377842908565bfc3e287cb24ea48ac936808d2a4e3d4c7148f9f1bf600fc02b81671d3a0c7473093331e760084114932e9cc35bfc18e87cb1bf6187437787c50fa21c8473082291e7642dc3b2970e9cc3059c7cf8e6103fa3cec010932e9cc3059c29282e10226398406f910e83c73ea43e581e32e063cea0f1c4491f525c44377842909b25bfc3e287cb2a0609e493a922b24da02347a98f9f1f3a015c0b3868f05d23a740f1831d2075540e2248fa92e221bbc21596ff0f8a1f443e59275011a3e7ca8182e9137d5c46b7f87cb2e213ceea348f3aae2349d49158f5304525c0c79d4fa98fa21f2cb8887651f421d342758fa8ae271d947d057118f96114c3b28f04ae1f13842ff9376ae1b0154043570b84c20232b84c6f924d95c1e37786c509c24d7425687af8f5e1a0ab82c2552e0150de00d9436ae070a349445701851a5382b7fc7cb0fa63b6a857c6c1215d5bf67c3844d1f213af63c4867122d93aae7558ebd045635e2b7dc94f0f0d5be6a848fb0a71f)) (q (ReplayFast.packedGroup 6 0x30ae97b845d20fa00f498580192602316c14684d322d2431c6328c2b0d9613dc630530b88ba011c96f52ff885e1aac01e86d904a610b4976850b094d4bde0bd817518b548d66658ccf02f644d63438964988f24a48c6845d008e1aac6468003044e1ffc6239135246a334c2a3879b06124bdc6285235a0fa1b2c66a86af0d5600f430185f30d1248e43b5892f129648d421692ed091633242768c3305720174865874709c148d629285490f120bac6285135885e41f436c86d719a21f1c669868909d63324245931925da30542a4801725fe3142623d18d125241f40018c470d9616143e38227072e0e9491a9134a603005c00c8c0ea5f734dc9808c60a46b117483e86af01c606142a492ed091648d468b8d1909ee1a2461d805d112548d622e9235125a48e42758d36a46b248c8a984ed062e13ac0b0805d1885311e494918d08ba011c217907d0d5e1b646468003044e0e5c1d286d7246a4bec69e9239125a422c21a855f0ea6346c16484ed21be311c187818522dd4bee35587ff0a8e1e6c1848c6525ef00640ba92dfa23e19aa91ac45d008e445a8c6c92904a632340018bf500a6463491a854725da11243e39117181148d683e8253072e0e946038689246a4bb42a49134a46b014c224848b12c22ff460484eb0d9630128c6c05304a641f435786d9044e0e5c2fd839f0be62ffc22c916918121b2c60284f70cd62fa4496805d1246422c8a9820b086a0c5c14c855f09d6432c8c68bfd29ae06fc8b78011033e24ac8f1c7670fe924ae01e944292531aac12986d9191a200430183ab0bf617cc4948bf517f64244604831f1256478c5ff93bf20fa1abc129822705921d7486f93d918060b845f5912102f24c2c49951e3872e0e9491a847925da151c89ad4610592437a495c5fb0d5617cc4008603075642443f687f30a8e11e49764929a0fa089c4958929198e341c022828f280e1d7c26c8d01183611bc97d49299256323436c86ab1002180c1d585fb0be64244494910b0eba1fca885cccf1e32347c0228471222d24a62fd86ab0be6200430183ab21220e5c1d2923508f24bb42a3946121be0a3c66789291e3124ae1138c8d0006442c032892b20fa17ec35585f31002180c1d590910d0e1abc89a8f9d191144d683e86af1a4a11c40bd913527f624d2885c687044e323412986d920fa1abc6638f9d1a1a442c4978935127221548f18d0308e24b828f1d07d0d96342437e870d096a40bc97e848b2871442e83e86af22413e7649b90b09253317c4948d3292a711c4a05492b8b0611e4220489d802e01ca001c253044e1ffc1cf87fd074a0ce412a800317ee330c6718c71008a1adc44e8ceb1256254c66b920b126a31bc42a8cdd208a1b440b887c10b023382637c6b7008a24b449a8923211621548a98435026241124a9c25317ee0954671892b0d6e011411388010c060eac2fd85f30d56424466e8953125a24d4491908b10aa454c21a813100ed254e1298bf704aa338c49586b7044e2e146748953051e44d46724b858d6e48e24a9c5fb0be6200430183ab0d56424466e93d918a60064a1587c719c124ae234845d19ae3374368907c913b094c0018bf719860114638825519c6089c1cb83a5224a22644918855125a0b2444e844908e211a422e8ce119ae337491a90df2d824bb244ed46319d24f64629801925bd19be00b868727f907fe261841280070954129822700062e143378ccd18f6011435f90b102de226442a895319ea007403a84491f3a257c1708c6f05924ef40ff8d2b0cee22744954c6f800e00e462e91e32215254e12a8ccd02de0b2486f82e112bd19be001866f12a5225e2eb92ec8cdf1acc5c28227059231bc33586dd089211bc234845d0cde1a1c6b9831f2162225c48a87a9100a4bdc678876719fd4bde97690df05c2257c0b797169ae733246628cc728a6333a637c92d126624d449188bd10aa42c46378043064205bc1ad904505c2437c662495380061acc5c2879d04aa0e941cf8339044e0b244a98c6f19a2010c0b787530ea21d1c6648ccf08de1a1c36f87ed126a4f6442a8c51003201d24a9c6b3008a42c488b8923089211bc238846908ba24b46b986dd0d0a254c170895f02de31fc3a98c7692a720043ff895321be1a0c3668cf8a48301144b049538f3a17ec300859b19de4bb429285490a8e254a6b9cd0319e63484366907c970b09541298c0117ea2fb41139125124624b444b8915009e0c7c35b8253222e1b74224866f0d161a243d58bf9180e15a4976854717fd000e12a83a5073e0ce412982270ffe1ff40018b8518022fd45f68c090d6e46cc368892320fa1f044968bf90b0242045ff4b859002180c3ff83ab0bf617cc3fe8b85199a31bc66a804302de1b44848907d0f821aa4662858119a641146658d73109d2e160228d670da234b464191b302de226442a904519fa01dc224847125da34942a485471709411623492f69acf011440087ff0ffa41f434186850d52359c822931b0f821604920531ba8ba320a920c6b7008a51743708c73190231e46b9892ea08b359c3ff87fd18f634b467a8d2b02de1f0400e80750b02213c68e8d73a00645526b3c7ff0ffa359c6968cf50f82119c2c08d1c9acf1ffc3fe847108d233f46798bdd8b021f02001c255074a0e7c19c8253044e1ffc3fe8bdd20fa000cb8396fd1f3a) (q (ReplayFast.packedGroup 6 0x1e5c26c46bf841e07ac224800318022fe494692ed0d7e1a243cb8c068d7f083c5fc86ab244a2fd483e86cd180a17ec2f988010c060eac8488c090d5e000c94682e108924bb401e81eb18021e9c5fe94530d7e300c49e893b0dfa22f4486876b180e4c149778bf70a8e2fac118831f06b605e45ff47a788924bb4292907d0d5e000c94682e108d62ffc2a38c070ed61e244a488350dfa513460146bfa0fa1b34602902f096a000c944827928a6459c601420f90020ea430187ff075617ec1cf85f30ffa0e9435f868b08d21e9c91290910d061abc3668b0d007e0194030805b087a2fb41a182bf17d22fd46048c05064a0a845b58b6f041e1c9c3cf919c961b1afc23487a7244a1124232846118ee2fd43ff88010d061b3460285fb0be6180c1d5909118122ff45ff86af0d16000c1cf83a5205211045f683430abe0c94586823117ee1f84603876b0f56255c49286fd1a5f1d7c6014b0d8ffa2c344028767181531de0018f308f4f1afc230846508d2101c2248003073e0e94354867517fa540c68c802f00b6022c88d918b032631dc62c92f719be443466446758d521a9433b868b073e0e9488492a5007e0194033805b17da2fd45ff8c03180e2fa435b8753180a1bf4150867518121f5419c8bdc8ceb1dac19286751136083a35fc00303d61afc60084491e6107ae34f81ea8d7f119c23184490006344c68e92ff0fc21f546958d2d0d2a1dac8148c7b00864c048008ccd064a1afc3a98d2926320184220855f0fc234ac34a876b0ece1d7c6978d27100a1bf43d35319987e33341d4839f0ffa34a415f82a1041e2dbc44a930b8e4e2492980c7d5073e0e9480b8342a5ff11248148ce300060e7c1d28c7b25ee333419c831d045e000c5854bdd8ffe1ff43688bdca5ef40049fa8feaa5e7010c0b79044a34319ac8d09044a5bf3fb456f524799c6335c674920d18a548d600e8ff0a44b20043ff96b0a35b24e438645858b0a3ea2001c23d0005463697685492d8145a6a1491179fda145a14ac30905293ea63ff87fd0da60cdc3e04ea199e61f1c67e400384a2000a623c03925e530f692691549857113c56f472b97fa11ac5ff45178d1611a48ac44d98d0e1a246998d1928a6342a001c6f90006325a0f5c8010ffe584a001cc8d0006094c113839f074a13640f58bf517f21adc345851717f61cac000804b17d2414419d8c09063e1b741298c090d161adc11387ff125e24b4801892312aa082414c8c2b0abe160c3d58bff0ed611948fc8c07082a2fac3548c46985701943458253072e17cc6158bfd267640a486581bf01aa11249df80090022535420a819f0a4a5062615c253044e50348428be712a712d43fdc035051a431a395c2530a2e2fec35b82270ffe1ff4395892d124601e41068c09062e4892395c68b0d6e089c36e451784a6089ca14868b089e014c4b08c090d6e2f6c09487f70ffa24bc49689352006248c845820b041a10d414c83170632157c3178681180a13dc278872b17d2249402e90cb1d06145c5f38091004620fc20a84130c2217ac46280e115be1fea0f5c4d9191a000c09482270fee07ac35a804708ba323c00e868b28de50a4497892d126a400c491908b22b2104c21a86110a2612ac31781ed118a21142ba90b1191107b60d281a7107d07ae26c8c8d0006089c0f58cc519de01140f6911708de11c4678902919e507b667787ff0ffa33f4494858f0da2466c34287c10892491a0f5cc8d0006089c345846903d630f40f69003125e1b8498b8fa920a233520f6c227000632340f58c3d08d21a2c8ac852503da215449a86e1262e19c466991691d4231420f6c227000632340f58c3d08d207b4615895319a62b7c628495388d21a2c3ff87fd008a47dc822831702ea4bdc62b85852d8907b6345801d08d245642928227000632340f58c3d0072038c8b4804512a647dc822831702ce048c0f68c911002180c1d585fb0be656cc84885831a4945a607180391002180c1d585fb0be6331c6698cd522aa466c8488ccb0bbe07b40914c3d88d21a2c1cf83a50f3a1acc19d86e1125e24b480189232162331c669806522aa2b7c6658c510b06038c0c2816083d711a4345801d044e20043ff86a9187a1acc370892f125a24d4801892310aa456420990b10a4a12d43cd81eb03d20c243918c51199e05d43378075182a01048638c32987b1aa4234868b1002180c3ff83ab0bf617cc61e868321221abc370892f126a400c42a91591856311e29283090f3530f6234868b003a331c6869317126a21544a987c71a0530ae66a8c65008a05d482249299002180c1d585fb0be633f48488cee89b33234494918d188e46b40018c2b01c61174113916909b2005c61e86891a46490ca054c3d802e117498b8965126a059c0bd885511264bd402e8c3ca35b30ac2a892fe89b346b483e86870d1230a4699828d09b2501a8d6c227191a1b64494918d188e30ac8b4845d00061fd416490df01c610bc355803d0db2094c11386030be61d743b384a725da10a4089811909c25ad44495169a0fa332c8b48017182a0a3486f93d919a62504496908b22be33543658cd109ee13ac6198cc909a65a028b4cccb02f648d44b2828f0d124f646694c2b88ba011c1138c2b1996314492191ac98574bdc22e804720fa089c61592df08ba006462d8c5922d2319436584eb18c1) (ReplayFast.packedGroup 6 0x1d7c3a990031a3e348449794aa94a717ec217879d0c02164435e87fd24162c7458b892d0f4a248c8a98b070662332a3cfc0030c0617ec2f986010466332c983875f0cee15b668f9287213106963ce8765034a1d9c3f941a5834a09d2278c7a1124910ce27888c284eb1d9464b41a594a61af410780030d16069413a84330db624bc4969003211624fc8918c7126322fdc00e82330ebe1d4ca2b8cc319ca339c261946d182e0a646cd44338d7a083c11d86db125a422c89193fb17e109d634586bd041e10cc11d86db125a422c89193fb0ece1d4c13a8c0a88671d9c67688050ea6339a0d2c68b0d7a140410780030fee1ff4905892f125a400c491908b224606945ef8c7126322fdc00e941b0a2e515c2b6856b0c2212ac46189190c9a069c3cf87a522a610cc676875b0e9e339467386fd124910ce4029250834f2c742878b36834b1af4107920b125a140400187f70ffa34ec58e850b0a1e17242e98b25166e2ccc5968611081a12ac314856b0866193448c88c3034a069c4194d3b841e1af4905892d2116448c345931b125e400c69d880519561af4107920b125e400c496908b22461a2c98d8d3b27f61d6c98593bca7f7000c98c8c6aa77b083c905892f0d16300c9de87d9180d4c2e35e920b125a422c497868b28361e7c9854d3ba4a234ec3a78c9a9a771d4c69d5251841e000c58d881b00060e5c3fe850f093243e458892510ebe1d4c6988c7f19a230146cd866f184d294e3ce876519e61d9c67f8a53100a4fd63a98cf894a733d466b93f5041e000c52987ed260a31529fac23b04622fe466293bf89323dfa529c7fd163a12642ef8bf902ea294a9dec6fd0ed6249298dc05312c141fe0178cf30d161af410785f30c02023c2a98d230db624bc4969003211630ac8918c5b18f20bfc83f5319805e126488d53018326023296bc03925ad4bfe672823b1805467624c915d831e0232892c23319a542c611790b0a133130c60f4c75993613dc617485d8dd61a0a13ac8051809083e13a844910ba40bc1078c752132115c2288cf0a1332ff42258bf898eb1d9463a420f84ea112442e902f041e31d45fd8cef08c61d94680485d98ea4264001928d08924bb413a820f10ba45446488bf108b6325284ccc751a1e000c30185f30ebe5c042714d0f8006180c2f984dd288e136a42ec3970be60e94300879710ba155a63acc97041e09d4648845d17e11afe84c8bfd08ba340213ac20f0892000c017912504ea42dc94686bf1a0a49d4046805900ae31d4663839f074a064c8ce8cdc8d7f083c0018275251a00bc85b912500ae016435f844f192d1afe224839f074a33d46628c7324ea452c8ce8cd684eb449402a820f089209d435f8d731a1e1d348ae844b187613dc68b515d986e13dc67c4d739f3a40ba687d2ad1ae51afe13a820f0d7e1a7c35592ad1a091afe10794711a0e449402c8cc700aa30e413a8d01005e112400186030be607ec13c828d09c2306c81784bf01261afc9568cef1a0a008c3e8874d0fc602a46868d091a1e216415086fd127e45728dfcc3909de3422621c4eb188509d62248003011a083c13a91bf254b1d9468251bfa24a015c1078c7500b2331c001839f074a467466e8193237d46761a28231063a0ce44e04275a24a059c170805700b2467422c844f25fe0d149808275072e0e9463c92a518e54c061cb83a519963314952c18f254909d618e823104e94bfe1cb83a5237e064c0c78cd7254b449c18751bf841e11242f9860124ea56ec976808f2865467689280550eca1d4c61f84f71a51464663f84f7185944960178449000602227cfcd051ae733d42258d1292bf11ac2298d048f4f340c68e84551f3d1afe35f87a71a06112c68847a788be113468046bf99de33c42298cf2841f1124001820f1e621afa107c20f03d6112400188010c060eac2fd85f30f4e33d4355928d205e4bb49129091199a34b4a268f9d1a4e35cc3478d2b0a8e257c68e4f9d8006180c2f9944d2e0613826b9c7a703d6083c67a907d0d9a34a42fd85f31002180c1d586ab212234b49128ccd0d5e000c22492ed251a514c69386fd1f3a34744af8d731a55257e1708003260a0c0462e8ce302ee257a6b9c52505c235ca7cec7a703d6083c67a86ab089241f43668d2928a6349c37e80030bf617cc40086030756424469692ed0a4a1abc94682e10a8e34ac6b9c76b18ef1e2441a89488f4f083c224846f08e21e9c36e823b04662dbc80b8cc496df10bc00188010c060eac2fd85f3007a4a24355928d20fa40bc9768279244a424417086cd096a14946b98cc319aa3344977916719a624f43b59190961b019ca0146dd885e000c4008603075617ec2f98b0d25121aac946907d205e4bb413c922521220b8435786cd096a14945b786dd1a2e348469c85471a6e1dac3c48949124644948148c7e8dbb41f435786dd205e12d4001928904f224bc49689391246459c0018c77289a345263bc5fb0be6200430183ab0d564244a298f191a3e44948148c7c96df35cc66886fd2c364482586c00319e233cc5868cfb16de331480080671fd60c5c484855f0b0233e467e86b1237d2dbe35b80450dba24b4491820d062e40a45ee8c73064a33f2586c42f10021ffc35487e1244a1a0c4948cd7198a1abc7ce47a7841e10bc22486870f4e33c4486c75f19ed1e9e001928d25da))))) (q (q (q (ReplayFast.packedGroup 6 0x294e2958bc88cdf083c5298d37295624bc801866f09ee30a49728c4494a71ad4a35491597ee1d7c97f891528d633a248ac59d041e000c30185f30d524c14943959b18a6138c48a8c16921b1ad43b2818b0b3a10bc06c84a5041e000c30185f3047608c45fc8bf51a5e1d7c48686a9260a4a1cacd8beb09c62f9c48ac52d09862f12486cbf9068a1674603852b080a2fb4298d0150fe103663b2820f000600bc29886a9260a023c0fd8c9701b21a2c48a8c53046231443af8f39051a317c6308c0f2956008c97440d98006083c3b2818b005e14c40478c970d6a335c4868231198a3ce493c8cf9295624b4845828909ee31cc06c8c36922b083c3b2818b192e1ad48fa45318eca14c464b46bd80ae000c0c08e208a63062c2ce86010be6154c017820f00061ad47c8853119f624541448c81250214c40c5820f0d6a167430085f30aa63e4467d891505123204017800319d208c466990150ebe3ce469992790d7a34da48ac20f11ce23ac80189352252318c3868ce90462334c3af8f391a6652ac69b470d80060692298cf910d6a062c1078f6f0a62062c7c8859d0c0217cc2a9870d0f0732241188c8c8e1b1ad4017818b041e000c3868783034a47cc6244783805e000c940470da50231ca298c18b1f221ad4107800300b214c4386828911d224543c1852b0a5e33f462a876b1d520c5c190955119ae19dc96b4783805e083c0018a5325051c360c58f910a620164017820f00061c349408c8318e614ac3c18a5382ce02123c1c565203a20f2386c18b0b3a3e4429887650fe11af67c8802f041e000c1cb83a5295613dc37e892f12721af40c0830f03fa07dc33b8279051a47bc3888c0d098630da35ec39f074a0cf461682b529a514c635a818b041e000c36990150a620a2479c91ef232114c635a820f227510160b992828317062c64a41ed862e157ca32418b94a612643c182750d121ad435e820f0006062c3af92ff0db624bc49c9003129607b45fb8bf9046230ac5fa8beb00721014386866d0ce609e43c282e103ed101600184b509862f9c14692e52be22fa48ba84f7180907b63c182750d121af41078003047608cc66b8cc3003a19bc2098c17096a0a3497295f1186a45d427b8ce68317294c2ec86bd0f0609d434486b50316140410780030fee1b84497892d2006422c202941b03da18bc66b8bdf003a145c20985310a5212ac46189190c9a2cd2202ca530bb2311c24c86bd00060e5c1cf87fd18161014481d0f9162107b635a820f0dc224b4845892f200624d4647804710aa1fdc481801d03d9311e52984990f0609d434486bd0316083c3fb87cd17ca33f46758c47181250a4676c92f125a24d4801908b10aa240a529c2750d7a062c107800314a62c6c3e68c4799d608ec1188c09277e3352529ca5304ea1af41078003072e0e7c3fe8405191a33b46238caa99db08ec1188bf1277e3222623d0f9161d294e35e8275000617740468c8d041e000c5f8879f84762c6a3c1c18b0eca1e0c68e8d2b0f8e34b23c1c18b0f061a2c7508f908f071e0c49790030f3e294c64e49038d6a00748ac92f32836104c289862f095618444814a538316294a59bc047003205d403a4a538f8e32923cfc20f000633cc69186a9260a316c01384130adb000c30185fb0be618043af856c8f071ad484c46bd831632943ea818b0eca10bc68e8d250d6a1f246918cf31a3a083c35e87830f3e316c5ff820f00060bfc9a18b1b0466332c16191c48f3f33cc10780030be61804017808f0aa6348c3c18c5b23120bfc0c696348f071a2c69d46bd99e63474345820f000617cc30084a5011e154c69181a51a76316a0d2c02f05fe0634afd812283171d9421781a50f3e062c68e907f0949062e3cf81a50d7a1d9410780030fc212640c587831802301c34586db125e24b4801908b1856448c5f58bed25ae0644623852519d91e0e0d2879f03161af43b2820f00061e0c96b82ff03224d0c34286a5192e4264497892d2006422c8ac91230a4a311c63e866f051a30423c1c1a50f3e062c3f08765041e294c6958c5d0d2a1dac56f853311be253c3c14a53803a011c3f086bd041e1a2c84c892f125a24d4801908b10aa448c039820f000608cc59b8adf1902334c983833100c61b3c3af8677043a34dc5298d32966f08cc0018c4918a24c1c19880630d9e1d7c33b821d18c2317c529d287056a13dc3378c0c831712643f086bd0eca083c0018cf519f62fe47c886db0ed624bc496894b211624fc8918c730316294c2928c4718aa1f9c67f8b3704663314983833100c61b3c3af821d19f233dc14c880528d92cde00c876519ea259407b878494a7083c3f0876519ea3e4435e86db125e252c67d876b0f051e7e0d2879f191e1f843b28a5303162cdc2928c471b36327284cc20f0db5366e2998c4c966f2cdc3b28a5300064c643f086bd041e17cc3008ced25ae156c50d4d3b91c22b7a676c68b041e000c33b86a5260e33b46038d3319a645647f6942e99db1a2c3b586db125e252c3c14b378eca294c0c5800326321f846958c010d2a1dac59b88df129e1e0c2928533188e317259bc695041e2b7c8ac8c5d0a4a311a529cc97041e1af434586db125a422c8918c6a8f3f1af43b2820f1a3a33cc345879f18f244ec891479f99e61d9468e81a520fe2ffc00e868b041e000c529879f0826) (ReplayFast.packedGroup 6 0x1b160d3820f0d8920f615b87a38d9e1d02391c0d90e03343c20846c58d6a1c020ffc4eb1935069e06c8cf1034e07fc3a68cf488232004208466f805e01544a180890326127a0ffc0d919e2014400185fb073e13ac2768cf9186e0af466282310466335c5fc802f1286590ca1d418b8e8233e2028c051000607fc60c818b18aa00e406c8d0f051a2ccc5ef41ff80a2000c0c58c55007203646788d0f288a33dc25f8b22831703640288d0f1002062c2088cf68317083c0018b1b00a2062c67a86870d6a083c06c86df125a248c21780030ffe1ff424f84a303fe19dc354866f19fa1b1466291530b92464a362ccfb19ea1a1c36f8933117a03bc8ec85852aa2491c639831705d605ac1ad466f80a2062c67a86870d6a083c06c8cf10dbe24b400187fd0d0219bc66282bd09da30da0ffc18b01b210bc251805119ea1a1c35a820f0dbe24b400187fd03fe33f433786811e723312340d08b1246454c85787a5167119be0d38cf083ff014406c8cf110021ffc34186cb034f13ac67c418b8d3e07fa028cc0b0316014401380ef01b2343c10780030be618040d386a90ab619bc35a8681241a3462340cff11fda450a337cd131a5612ec2998b1e834f062c028802701b2343c1078003250e19bc0d38d128cdf1a4435a86df125e400c7f880231839062e06c8d0f1002062c68a84118d4a19ba0ffc8010ffe1b120c5c05101de0364217820f000620043ff81ff2b361a0435484110e4614b40c58b148e4720043ff8d1d0d8b1b9c34144118006180c2fd85f30c021ad48fc84111a3e511c60f468180a203bc0ff959b01b210bc10780030d021b6424f8b150a5a14cc691468180a203bc0ff959b01b2343c217820f00061b146238533162a127c3d18b2c83ff014406c8d0f041e000c0ff86810e461b146238533162a1e8c41e8d268f47000c40087ff288e1a9442e8c228d8b03bc00183970be6028425e81c1163e2a3c29980f901ea34ac5808a4906ee1b12391c05101b2343c340820f082250a496f8c468d03000c35487dd0d021044391928718491c8e400866e8d032004693866f851e1c8a0ffc0d91a1e083c0018c110006083c28285d30b9e2c62028c0d91a1e083c00185f30c021a0498281ff0aa61e8c02884bd182101463d180030d024c1430085f303fe154c06c8d0f041e309c001805125ae0bfc3529343051a3092028c003260a311c6158c2d0a4a19bc2e980508cdf19bc60191691a4d19be1078003288e2f9c3378c22988f000c6999447185130b634586951a5530ae41e820f0006309e25d8c108f47000c340930501b218042f981ff0aa6343c10787a31a2a309c60e8bdf031e2432613c4c31823174c589466fa22e468a0ffc0030d0200e406c8d0f085e083c33781ff17be307460584a31626130ca228d149817000c10788010ffe1a7c42e8b1a97bf0364217820f00064a1c34f84a3163507fe337868100720364687800303fe30741468b3383ee43d435ec10b017d07fe33780d91a1e1a043d18d1500064c1468c8695041e130c0118b1320061af4497849d2852344a011c02303fd1e8e001944e8cdf1a0433784bb097a20f43d14b2d8d3e20043ff86830d8624562758d30907b000c34f9287184a1d0c2758c268f4712f425d8003041e1e8c41e8b1508161034028891518462f9c023942916134c4449a491580062452028c003041e15740288915a88e3262028cc1718460144608483d81b2343c217849f0946063c48a405180a25174275883d182a0af46134a5389da310248ac4bd000600e40428055107a243614690f4907b13b460647a380060364217820f16360694251466f81b2343c33746c599d2000c40087ff073e0e9434f86830d921b1419d8cd31a7a0c7c58446bd80060364687820f162610bc40087ff093e1a7c42e468181b2343c62c82750cdf000c5914275800612ec25e8c5f288e303a0d3c4bb1645062eb6f868281b3083c00187ff0ffa062c2ce80d904ea1ad433786a9260a566c3cd82e10602323c345946f210247e4496893318a62fac491908b117a00bc1448c490d7a319480a8c5100a647dc10590af062e0a642af868118c21cbc0d3859f16591af635a82891892015c2ce842f10021ffc2fd87fd0c021e742b2931b0b222ccc62890a7010a31840b387270f460d6a337c2750d6a03640c5859d0eca10bc10780031f2220f467d86e1125a422c1448c730cde14bc62a86bd094a2c6a337ccfb0b3a18042f98553041e000c1cb83a5162a129401786bd18aa4a043378cd6907b09d406c818b28de1ad4107883d0a5614b46038c630d7a4204640892d21160a2241ec18b0b3a18042f9855301b2000c595466f861e0bac58140d9831616743b2842f041e000c3ff80d9094a19bc67a8c01008e243435493052b3631743cd902102ee14b4180819b107a338c696822f202a3332486c7650cde33d406c818b0b3a10bc252820f0be618042a98a531a5519be35a80d90316083c001866f17f208cc66287530ebe33e467b94ab125a422c8af828919fa4054639466f921a1ad43b2818b0b3a10bc06c84a500061ffc48a866f0d524c145e2c3012b361e6a337c75f03161ad406c866f1a6651ac601466f8316167430085f30aa61d9406c842f094a19bc5e29125180d2f161078a528cdf062c2ce86010be6154c3b2842f094a083c3a9866f180e)) (q (ReplayFast.packedGroup 6 0x343c0018411072e17cc612872309de3102192c02f01b21404687820f00060e7c1d2848706822174420911b200212f46358b9f19120c94652484180063264a238c128e1b069c06c85011a1e19ce2088d26834f069c3398c97191e00bc001839f074a1c34800884110bb016c24383410116446c0c9833c90831c3402d8785a44a1aa400190010daa111c8f680030bf618048d3942c86670ccc7d5470d9936036425d8687034a3222362ccd30be618042a986c5199506963ff88010d9a1a0c35480d90a02343c10780030d6e06941a282311626121c86941a58ffe200436686830d52036410781a511c242120d2c20f004e1e14470820f0006103c292870d0a56318c0d28a488e1b33843868c5a8f0b000c2438f308ce7069c06c820f000620043ff8c01180a2fe434386cd09761a0c3548c0710ba2f9c42091e5125e252c8d68673051a43c4170878490832104600485d8d0e4824801892f0db6210635b8bf5107b019c8ba41a781b2083c0d38c0117f21ac441e8be70666482241ec0d90a02343c3fd84ef17d11c8e04a90b9010a004c07e83fe834f069c34380d90dfa1404687820f0e4652ac49784ef186e1fec60c84bf23591c8e0d3872301b10cce80183328e4712ec34386fd041e52ac8d6892e8ceb52ac49891668adb459c49c8333925e47920d3c02f01b21bf4107800319ea1a4425d833303f64a1c13c81a718450cce02d86770d5247a469580d919ea12ec2808d0f0be618043918d1c81b30ccc06c8051254a0ccc0f58c96866703642b693f50ada036419986748e1f015ca24467580a219d4387875318091c3e24191df19350cce2b680d90666014433ac7531a110cce2b680d90e1e083c001867509861d4c69b86870666334435b823328d6348423f8b1a8667400418b83331a721acc3b586db28d624b4690895508fe1eac2af8fea8f3f08cc0228e288ceb15b406c870f0d0e19d43a9847f0db2083c001839f074a339c11d879f20464bdc19c8c7f19a22c1c1908d668ceb15b406c875319ce08ec33a479f8daa1b4466892411a7119d6690820f000620043ff86750d524c143418c610d5e473a33acd21187a34da2b6c0d9108224cc42e86b10e1e083c001867512a6400c4f5879f0e1e1a1c028820f149208ec36f892d126a248c42a856d19f61aa49128929216233122b6c687041e00740119457107a348c354856c907b083c00e9457096a08ec0bd88d728164114020883d18521fec622483d80061aa4982883c9493000c66b8ce119d2235c9828c5293d7036442089eb0f021b648f149eb81b224cc42086b110ba19d410780030f3f11fc3cf8c8c92a71ac4343820f24a919d63878687041e49545fc870f0d0e083c00190031296008c5f3828d250e43c4354867505c227ac603484192662174358870f0d0e083c0018a49125e24b48018923098621044a98bf9180e008c56f8be714a62faa4a9c4c320061c3c343820f0006254c9498cc519a6008c56f8c1518a2294e1468e6092a71c3c392900312a61a1c1078003151e08cc529923c951f3314619802300c2432c60a49538d0e083c1d4839f05320afc91e8cc50046007460a895328ad130e00187ff0d524c142614a538ffa1cbc59c4a498e1e1a1c84c493380a2324242ec70f0d0e0144107800310ba33bc49984991a0652ac49790031296008c46b8c1b18ae0a3498290f11a160b844f5c52b0f0d24ce0178725041e000c1d4839f1efe549c6638c39057e0a844f5485d80061af2420c0030bf6180436a900100ce469c1998443088e11fc2ca467597fe11fc33a483da44a31422ccd23f0b311c3e3af8c988d7b120c79844b7a5e631f206ccd0f01b2104468a40d980a234040f58d13096e09e4678820f0006036466480670d7a45d468b46bd8d161bf4a55892f12721c3a06cc0511a0212dc67881eb1a261a2c10786bd125e400c01180d88d7b1adc36d44c38fc22f1225bccf100a234040f58d130d16343c1078003072e0e9425b8c1d108234540119003125e130c68c86a9260a4fb49a392252bca3324a178bfc898733c426186bd19be2c8c5e3883d0476121c5fe484190025a1235eccf10d16130c0119003125e20f43ea86bc907b1e0467885f30c023444391c5530d8b14ac5e846bd9a36130635986da896f014468081eb1a2633c41078003006a43c40fd82e10d52346425b82ff0ce2316225bc0511a0207ac6898003006a07ec3548d19288e34546788be11a1e083c3fb87fd19be1af4362859d16362ce459184870bb2177c2e984b7098217245fe8b3514a22cac598862b02de14a48d485728d8b346467885f30c0234442a9852b165519c63458adf1082400c33892548d7b000c01a81fb21e20e5c1d28cdf2b6e08ec5fe86bd121919be470802281b30a3460e405180a2036464941ff89ee30ea0d3cfff004501460ff874d034e014425d84bd01b2343c2088c250ff6294a028c6c503fe014406c8d0f085e000c40087fd107a1c8c276885d0ff63054119823117ce19bc60b485d80060ea41cf8c33181a08c41468c3521e255fc05f4723984600d414690c709da30fa362c1ff034e014406c8d0f085e083c00188010ffa13b4391883d0d8a349c61f8ccd0d22008c15c805311b2422c857855f0e821b2c6969123229e31ec68e885d0cde128c5e3485d999a0e7c1d28ce3067608bc60081892c19) (q (ReplayFast.packedGroup 6 0x1e6c3fa49318c76164a494c3e3261d02f616480bc922b18fc486c61b0cc523861f693d091bb17b41ff485d9f12116c23884671ef5212622684591b7121062328dc2907b18b41ea96b28ff713ac78e47bb88d255ea3c4c3bd1e751e1643b88fb0a6d1c8e314864e8e1b0f441fd470188d21a2c676432fa4121184470432d865e0cb236ec0f701e62a42362cb03151603d4520468180b2462233ac04108de01ca2c0c0430b0119ce491908b246e0832338c0470036428a2c0c01b02de08d403a456d8a662b7c175900689b3061caab44538c7e198a20ac691004506960d28f071df61154776420f841e39b42b48ef6841f159c2b28e78834f13b470841a5834a3bf422c8eea834b11ac2298eee81b3185c330405180521052001c0d91926069c0018051251a06943cb820e834f06940018051251a1e5c97641a5800601440d281a70d564b5c2f986010aae0c96976820f8a164bf20f5c28918e1069e0d2876523c506960018051251a0e5c1d281a5034e122c8c641a781b2069c0f58d18834f01442a381a683d706940288003251a0e5c1d28781061e15240d341a581b2014483e86af00064a34107830103d60c9468c86890db60c9406c800300a24a341808d1903d641f40d286d31a361a243b582e1125e252c3c48525034d0c960f5805120fa069440087ff0d56429c001928d06021abc170803d041e504424592ed0a4a0c946988d370d0e1b6c260d0b50f0d0c96028848b205e12d401e941103d641f40d286d300061abc9448279041e0c9478c86870ad90c96107800300a24a34180803d2822122c3f3902f096a07ac94482790ffa0c9469f8d350d1219d2192c805179d07ae028907d034a1b2464b41a58faa000c028928d06021fa464b81a5091640bc25a81eb2602014483e86af00064a2413c820f1a5e09d634386db126219b20f5c00300a24a3418087d50fd2325c0d2848b068a167406c907d080e07ac36b842f09b21b741198b6e83d7000c028928d06021f543f48c970ea60696001805101b24a34170820f0ffa34646648d731f3a346c344876b092611e497e8bfd1a02149411987890d02252206cc0510a0207ac06c84931ae50366001805101b241f436586d1034a513448a8d0681b309d419280d90db213040284275864a07ac02886ab000617cc300808f04e9130e1b19040864b14040d3805081b307ac02880d9092a000c0d2944d1a4d07ae0018051098606940f5944d1a0d07ae0f5850100a235cc7ce8479064a4bf20f5c4c3034a140402886ab0006200430183ab0bf617cc6b9944d1a0e300c67281eb244a424423c910b1a4d130e0d2850100a241f4001842f1ae63e74a2692fd122a1b0ca1c434189da310a0d2c1a50a02014483e8d73068212540f586c317f613ac60243418682000c028928d0a023e7497e8d7320fa00f41078397074a174c19284a72c7a41043dd87b924f258346468c6b192e256c64444c180064104946434180a214047ce92fd000635cc94686ab1002180c1d585fb0be6424423c8340834b1404028907d00064a3435588010c060eac2fd85f300d606946b98f9d0dd24bf425383252122410225bc84926b5104696b919886834104192c0510d5600f400185f30c0250d213ad2d70aad069e7ce92fc834b014406c8479092201ac2808f9d28724bf20c5cd0509d634a206cc5011ae6014606c850100a201ac49981eb03161b540339017088e1724254418b834a24cc0f580d90a02343c0c58cf50976288a0c5c1a500a203642808d0f041e000c40087fd0d0e069c66286b704660114a17879f125a0a64491820d04ea12fc60c92870ff619dc61b9293031509d618b893303d6014403580d90a02343c10780030ffa2c4c59284a917ba33f43d285c91641069e06c81a500a21404687820f097648d4801892f285e069c11d8cc3098647943598cd50faa1b120d3c20f00a2069406c924d2469069649981eb00a2083c40087ff0e0233dc693801d034a34c436686830d5234cc0d38ccf0d6e08cc0229324834f1c0449981a51a62000c41e41a58e0233dc06c893303d6349c3588051034e333c91286a91a6651ac68f80670006400436a92bb034a12f46128035041e0a340fb844705c2160c2c092a905fe09d20d3c70101b2069467b84bd184a24cc0f58d2700a200742808d0f041e08cc85287fb1881069606c85011a1e1c8c49981eb01b21404687867300a20074035893303d6036428081a509524214471900310ae24bc380868b034e083c1929317199d0c9634581a71266014410792250d5234cca318f190faa161425b8ce4834f014406c85011a1e083c11d841119ca1f542608f18834b24cc0f5805101b21404687820f00062c4c2088d270466405c6674051834a01440f58bfb266609e4677869f01b21404687820f000610449438d0718361a4425d802311ba24ec8b3874d1a1106960288c9101b2140468781a70e1a06942088c02834b0d044208701064a30943ff88011a621b3434186a91a661a2c02d802f01b21404687820f000645d4486828d199e07dc05f81a505c2042c13ac67104e90c961a08841064a1c0434580d92412400c497805b041e1b6c35b8785199d1c0606c85010e01210640087ff19ee33e435286cd0d050d0606c85011a1e0d04391c41119ed0d0610786b101b21a2c36d892f2006482402d802f0a02) (ReplayFast.packedGroup 6 0x98c3c1839f08be2fcc5ff82e908b213c45fd919b06722fb418e8afa88bf000c1d283970f020c343c1847108ba32dc681801b0e524b3c22f88872336248c8d98c788cc31cc436c80010006136c13187831635136e2f9860319561d9c3ae84db0592201c00087310cc2236c49f84e112be1b8c3b8495f80621dc249fc3970be600ac1ff90dc91b733c446d48079956000439886610ea21e0c0018c871912326c617868d180119863b394ae89b732ac3b38731295e32ac00087310ece1d742fd85f30cc21e0c58c87830c0617cc64988db1b4233c440384da8ee3000c64a8c871912313464787712405236e6358c89191a256c64c48078062548404647f7868e5812160c2c101111dc611b822d19851cc66558763192d1ca667082e91a451bfe64682e919391bd668582e919b9117e1d2839f06763384665845f1a4913c6604800317e62fdc1cf83a517ea0cec22fc22928090c8e0bd896885d70d3c910429b80060a6c6588cbb05d6313a14dd09705d20bb4629424f80b2093c8c542838d92093caa8426b800632f41738c64841305ac5318a37026e29a2102d21311b622720c5c045286d000665587671956257c00087db068100060008cab0316117c4af8209040a3224022834500061fdc1359317125e24b449a902d1246215491e83d30f9e32f45f2801b03ce412c03a82d310be22c419581710fce3492135c95f0316117c000820919122c9c141895f0316322435b902d04d62492141c18b08be257c0008209040a1ff43d08bce84d732ac0c5875108be257c000820919121ff45e786b700061fdc370892d126a248c42a923d0e5209ac68b8cb917c6006c0f3904b0cea0edc4514209800608cc11c8cae840b00044af845f1956062c3a88003040a32e4668868d008a47da102c00112be117c65580030506011410482050f9e32f2141c18b191108263588003008a0834491892d28c608143ed8cba840b1a348fb4001957a257c22f8cab03161d441a280030fee2ff45fa8c0517e62f6c20186b70d1a08b492d84eb125e24b45fd9003205a248c49f8c0117d22bdc05080951872000402781e720962fb41db919b18120814104829b05060a643ae8c032b421bd401b8bf885071fdc3fe8ba31732201c39483f9124a232c3b888be840b0edc102832305a60a0c278873085071bfc37e82829873000c5f9822d0d6e496c497902d15ee018434691b11c512bde0018bf317ce43443ae8c02957b257c22f8cab03161d4400183a90bf60e7c3fe8af7057e09746448c871f8208b455e4c018542012c7144af780060e5c2fd839f00aa417c201825d18d607546448c87009e4324346822d053238a24afccfd192d117e6558cfd18721f9c6898d1d08be11b44af8cf515ee300261cccab187217ec30087cf0fce07fca818d1104ba00c422c929f2aba340261cccab08aa11ac3f381ff2a06340c57bc25d00621cae02d80888683000c3468689197507fe395846f08e234420c5ccab0ea233f480b818b19fa405c1228d0500060d047588d011a2e2bdc11c8bfd128e07fa57bc7fd163a1cbc27b8af7056a30ea1a0ccfd202e091468283411a1e30e268ac003197208e46024d0f800613ac65c92e3180930e600186030bf617cc3fe860117f632cc6848239163a1cbc2778af7056a30e21a0c947068246fa4a3c059128e0ad48e34d059a0a405c9568f9e9a0b405c68280311f15341635f8d131802115c6824cff8d6e49ba371c5f30c021b8a0c5c18b1a2533f63f28caa99f31a9c9124abd963a2bdc66a8abc99e300b402b8b298302021a593c92f262d293e1cf83a50f3a0cec84445bb86aa30a22a9c5190b76154a0d9c0f5036529361d0839306151b767348d7902d238d2362c6dd0d89292e5258a4d1652169c5934a4d8b5a168c5974a4b9496293c2cf8a4c99db002c88847758eea5882671c0ef1f61337e2f68fd299ab4d6c7dc90708c630d8495444f589ea4992219c3e902860d8496543878c621fe4289860b0c9624644b38901101620242b883870865334e4b3935a999f183ca4990690e1933361e8862b19930ed43079076998f496448d4cc587620d541fd4c838e5e4dba63fc7bd184d31f631e88108e1b0ed43864c7b89d63c0a63ac235223931862f985fb0cc931767658f1d0542384262cc3bb2b2131461ee948695232a4475d4c49905a1bdc3f94c47905a5b52409c3e51025311663a8c90988711542378db2988313bc7794c3f9056199261ec3e903a930de8d48fdc98672074b4b4c2d897a12ec6f44c2b879a0ff25e3c60f178d30a6b5e8fbd27e1309e1b693b6984b0ed46ef4c238c1e0ed46ee4c1d826e565260bc3e5182d306622e8db4982f208c9c84c158b4e21f4b5e4c13a0d20fea608c5050ca13036255926498170fc49dc4be19f7652ea5efc87d20e12f7607b8dc8978f19347fd93e090fb21f43264bc5a0e212ac06585051f892e7e1f4814325952dbe3cb85d7296d21ee1e683f68a73581c43d85389673138c3af84dc96670994065939a965b0ef44168b0286bb0ef41ae4b2587e24f42591c2d507d65232590ced11af2117476b4b1f88a2360a589c3f129ad0d7616a835d061d2c0e1f1939896030dd40f48310952336341158ecc951f1d4c0604a8baaca3aaa1bfc35306fd294e1f59558949318ac7a94a41a0a6192a4f5c25b03f9254e2fe86629267)))) (q (q (ReplayFast.packedGroup 6 0x43641f492f100960d8c81f422580724a4210ac23d27dd07fe12986bc83d71acca2f4079805e27aa025c549030a498a011c54920790006025821500021cc40f5802319561d9c64487d9191a32740ff8c9300c211bc5f8910f22fa31ac8868c4c8097000439881eb004632ac3ec83410f9a1e0c6448c8d185e329435b804b126e01e210ac1eb00461cc40008cab042a000c6448c87191a30bc346804b12c2089210ac0010e6207ac3c186d9000608541318023195632246468a4f044b1f34652421580aa00040118003072e0e948be830b190e323462682e7171d07ae0f5800100460e7c1d282150002089421a81eb19561cc401190170fb2000c1d2839706160a6c5b287fd1722117c2c280630672089c8ba872f1a29117e00183a5072e0c2c0ca8c6b14ce2fc40b48c4c8673000c19c8cdd196a342c6868c5709e2518a19cc3410006438c497902d06722fcc5fb908317d50ce6397833925f6339a112ccab0002008c0018397074a473411287d90619089665580010e62008c0f582250fb2405c36c800321e632446438c8f0dfe4a6a112d017073e0e9401d8549085619dc22f903d001e038c11287cd0679117e00181671922321c3bc8bf0886b07ac65580010e62008c80b84350ece1afa21ac39f074a085602c82472156085219cc8010ffa1e8a135c359199d07fe6488455192507ae80b82b7056a3112026c031084d008e026822703d6008c19c81ff0e621b640008cab10021ffc21a87f10da64054b77868308be1a8c35a875104d631c46738ce5051244c4a55443590021ffc3539225214e10d422fc00319ba08dc65a4435800609ac6588ce704722fdc4a384f7186909ae0018237047632e45f9894709ee30c210ad261067a0872026c1ff202e0132109c01b008601d2026c1eb00460ce40ff87310db2000400188010c061ffc2fd85f30c02085465986b504d6117c10986d30d0644ac342829b21c600ec496908b0512506c21a8c6d17e600fc02691af066e038c0c08c3129f2404a109c6010c06000c2fd85f3196609ac40087ff0ffa164458b8bcd0fe21a9c85386831972084c5bb445f83fe07ac10a86010c06000c2fd85f3196609ac000873100460ce436c8397074a117c3ce859117165b2c3f8445f83fe0854001800100460ce44008397074a32f4369912b061a2e3a135c0030abe15942b38cbd1f5231b210ac0010e6207fc0118339000620043ff83970bf61ff41d286010d1a117c353921f0d060c2c35786d30dc21644497902d04d62bfc5c88b8b03ce08540128b830f4a3192135c00103fe0ce43ff88010046117c3538683243e18042fd86d30b2207ac135875b19ba0b9c62b426b84d633aa22fc0010e621a340ff81eb00460ce422f86f505361ad4871803b125a24d484588550512323417494091902301c0318b2888bf000c1d2839700020c3439883390db22bfc3f8879d08be0b245a0445f8ffa0ce45c88cab105620b45c68b890c560f44ae093848753212cadf41eb80460ce40ff87310002000c1cb83a5196e338434682370752340c871892f205a420c62d921f061a348c39492cf15fe006c1238bfe80470ce40ff8731000232ac0118cf3202e000c65b802919c208dc34687ff1a064a6c87182e10e5224bc80180510a4a1e6c3508d1f1fe21d9c6884023867207fc398800119560ea422f868d0046335c67782370d6a438c497892d126a40b4845885521060a24a048c5518e62fe4123855c80471a340118cdd0d6a07ac113823917ee1b6c35a892f125a400c84588d70512314c2ae8c7083d71ad4346946f21c647e45fb892f125a314c26d908b03d5008e34682371fea008c3b8946f1a161984014868d0ffe400c816805103ce1494170879b0d42341c7f887671a011dc62fd860117f6301c3e1859118121d6e2b28bca8047008c6484661925e504c3e18d0c804708dc94b8ff50d1a1ad494d90e305c224bc49690032116014414485250cc257b4011466189b631aa011c7ff18c6303c3cd80230d42317a26dc0e3030200b48ed445f8006321a1d4d01703fd0ce60ff873109b632ac000873103fe0ea419c80030d12117c65b8237202e1982371c6b120624482330c6d91a061ad4b8787a724de340c36c970f000632dc30185fb0be6180486895ed183d117e1d4800308e211642359017196a2fec6808237281e341c3a78d090d624484497902d21a257b460d43a9a02e56ea19cc33919c256ec6748465244a1a9c66b433987520ce422f845908d6119437186610eb61dc49128fa324e91dc635386a119ed1d6e68c926d19f51b8e232846b08b21b8c912875b0d4e34643a98d368eb74fd4a8146e390021ffc93a8d0b1a121a9c853466188be116400186b1202e49d46858cb5243e08dc62b912109e340c4841445f9a46117c26dd01724e9117e0018cb7046e1a3440087ff0d4e487c3418c5b0d5e49c21d4c47108ba11a46918d0319f233ca19ccbff180e11642328bfb19f22fe20ffc7310db20004655800307520e5c1d2878309b6098c33081ff08be13c419c877117e62ffc603846517f21a9c90f875b24020c2c5f58c0317ce0a5c371477180060ea430183970bf617cc1d2860108e211a465b8d2319e61a9c90f875b24020c2c62d8d1f052e307c371c2e704fe2bba278cce108e22fda22fcbf508e2332a19cc003074a0e5c3c0830d0db2) (ReplayFast.packedGroup 6 0x416a0f1c7ef03c61fd265dc50d21ad32e6214842b099e131c29d8606996f181c2bc86570bc132d600e8467233d0c86005800702c104ee06f832102d604ea659c02f256d32c625f869321a2536c74e4caf903a29ca655d3e11ff624fa64ec7370a99326e40f85d72a4a0dbc3db87330e6e57e43f74c89876a232c4668fbb10ea3ebc0b681b486530ec41944c8787623222027c04f190d31e61b18c7885470f4c1514bcd8c3a2f32266c59f099913c632284f08b770ec42dd4215800608520d9c61303650896001822496070ef4581484988b6212264cc23b25e51a1e34391668f7711843dd4c958d624482649c00319812e0e00192d89647000c961494786de2e0a387c02d0e1d206632189468d470fbc40c4011801600422a9c6170aa5093e24e824e8d030d8c591424b84961a0234fc8210d4501e634f80788e371c6ca614c918906477a389c3d30e253236022925681e3009c07842db835a0b6a194c347065132261e58fde990f08c4a2e4c81a9aa554a63cc3e72ba131de7c694b098e70f0cb464c7180064ae2636c3631fad31ae11a932c98cb41f49474c6380064b0262fc5d726ed316e238968698af000c6cb4c5586ee58f2629c36f2c2d313e40f9472988b16c42f1477f85ba1dfa620c3cf2b7d30ee1f28823277130e6a8b9172986b54fc9448b6e9827304c3274c31a9fe2462617c1371cf5307e1e794bf2975306e7f28eca981f0ed407c96f898130ed4b7c4c0787a22074b444c058a464d12601c53b0af930066cf822d1b852ffe1b7960e8c2b0ed430a81b497fb167c7954bfb97221f945454bf9903e51f25fac5a529152fce2188eae92a717d44a94bed86261f8418547c78faa1f1c1884b1986be2c625f5c63d2769197e415865e97d356047924be58c5a41ca5f1c62b10192f6e3ea947c8b0b16b42c24bcd8a1653425e5c2031d092e8e23092b48a73144c29c4b9983aa0fb406a4b919bf635d4763822b1d692e3e3d2963e971b1e945944b8b8c6604bc3d34b89841e3bb4786856f1ce11b9673f86e51e692e0e0a5917896ef0ee4b0e4b658c8258525a0c2e7210605e481d4b2985a65892593c3472c81206639d88189633084481f4b13962635b474681751c652c4e5898d5d02de393a589c16b02d236b257fc50513652bde4248db28177003400380ba95df4bac0e34abd96de40bca9f4a6985aa0d841874a67879a3f8a527c3ed238128dea7f887293d704bc2d38f2a939b191458949cb8f661cfcb724969904217743bb49618b4e193a4afcfc12aee527a4adc6270b09251e290814f0b290046008800f247524fe2d3948a90131fe427384eb118225ac40448db903a33123c1c81d0f05225e1bb8198902b18f441483e51029216639790549067334c46548079f763eba3e2c64110211e9e1e787a3ab7a071a3c8d6db20e11e0e1e894828eef186c9d445398c2603e429c4771825e560a3adc46304091cc619894d284130b9c104472980fe01ec00946ff8f7a052cabe46f5812a00cc7e146c388ce4b8235fcfc1071e06fa35ec05522f9086633e836305aa19fc33b82188d674a24b3684de8d471edca4b40518d3214b402846a180c21102342c7770a7e1e6a330c6f70fd518163db90488b0b182c32744f18ffa0fc47f044cd8a26189c2b944cba69a173c8bf445f8c5a3cb432644358d9e0adc196821e8823118cad043418d6e0114346823500360d04106841100ea0d2c93b931688231a3486a43418d6e1a3411a91c885270a4c8634301888619f425940dd808a495c0c540d98c821ed4408403fa05e12bc26684b5251209e4976928d01b2152401f80d909e240bc263858501ba0c047758d7d2d063bba180d2ed0a8e40bc25684af098e17e42ff928d0d5643f499094f505ae1a0c81b843d00c2074c4bc89c5134a272c0978e6f1aca11bc73940dd912e03662ff902f25da4a3406e80d91f96044c180919881b31aac06c845f1dda03746be8341205e131c775846d13010d060bb817b1c724b5c76840d981ba40bc26386050bf200f49769289251a1aac1a092d7022603647768d7d034a1984b478ed081b317e4976902f098e0364302800327de558c4bc89c5139a16c490c8efa86834bb481785ff251a1e5c8cc40dda05e12b425784c7099613342ff92ed0a4a4a34170803d0d5610441a0808b00263d5c0b380dd05ae4a848cc933b0f22379c77881a51dde38e4341801f0d5e47c48f2434180b2015c1a0805b1d8239b477881a512b63bba208d02f0bfe4bb430e803d251a1044a3484c71dd6015421a44f1a05e12bc26684b525da4a2413c928d0a9213c401fd13305ae40dc01f805b00aa379c71c8e6d1c16007c06f8093015220cc42c44f1a5da151c81784ad095e131c26586050bf217fc2929289251a0b8401e86ab0006161433090fd27de4c84a7a82d70d0640dc35786cd00c21a146c18d851b12362c6c386870ed613c2342c68504663c4470784ef1df91a167648ec309de3822330c0031dd635f4777823b046611bc7688ec125824ae402f80630566074c7e88e0a8b0b4bb42a3902f095a132c2ff8525251a0b84355845f0fa23bc477a8ef729ea1a3c3b586830d5e1b0c77984f18dfa31da22fd02f095a4a3435586c70d06561421f44359c161d346204411a6ee022a1a0c05b1da2023c20843398d121f1491c429b81c606142c195b300ca)) (q (ReplayFast.packedGroup 6 0x11ae0bb877884eb3c3413a8eb90dc63bdc0348f150d6a11ac3468e410e56226c76c913b00d23c5435a803105124a0473c489b846e49ea395c22704ba49ec76c46e39e1a09d475c846b00d23c54720866d044e091c12e8ecb24fa3b62336c03108fa1caa25fd0171d9511ae01880691e2a3904224845908d63bdc781805b281e324478c80891e3a089c12e8ed90dc6420a13acf0d00d23c5413a845908d63bdc0ff8f0284eb09d477b81ff08fa19b213ad4711e321aac12992871bd612fc01881fb04f201a478a86b504e919b6a3880310d56094c0fe928725da40bc30e84e10f2e5a8a25fc4b5097e40bc2478f02857b0af43fd409b81aa073404d425f88ee442206dc54725d9031680b8ef680df1e1c336893b129901a606d8e110eca3c0c0348d8b28d21242034ce4101b601a43b28f031c2201bc062849119421b1c3f48ed9045e08d47658eb900ce3192062c0691c82036c70887651e0601bc03584ed1dee1fa488a8ed9032a226c528406f80320104113825f04923b64765889b00de031473c9115092313b477b406981b6384403484911b15228e7088491a8d21242034c0db00d21d947088f0309da228a034c0db1c2201a473c8065092124f612a88658e961c4627b8f1c80d3390478681770032036c708804100d604a40cb8069044e097c1248ed91d960314037406980d63c3407d8eb90e223b2c034822b08f6291c3b2846d1e051c46708806709231d9412dcef704ab13b478140fb800e3c3407d8597041e261a07dd705288a10bc23d92bd0eca4bb401f904281b7390406d805d00aa018402f8e791b163bdc765816901be006435e8eb901f63c34665845b19d6427485740fb800e095485b82e1253a09e4a228f1909224514976902f0e9a3c8429284b51e3a1a3c07d91671276219206dccb11d7200f406d8f0d09224bb481785471e4212d42928255288a1d3494e90b71e323c7413c82e10d1e1bf438896fb1279036e6528ca119623ae48198ef717063b2c01e8e4104b6362c00c817708b60954a229705253a42dc78c8deb04f20a2c1428ceb109e213442d908b215e083c3b28f0309d612fc78e80a90572024406d81cd2cc133ae022807084b700f412d84952a4d32c665890471d95330e3ef8ed89963136c597c7651e0524466758ed88d7b09f46c5822b00361a74003805d00c239e477b942b1e1a12448a8914508563904790852502d2037c43344db81ba3c5413e8d8b04561af412f8ed909b6112422b846d1dee3c347f3931d22a2160c2af8f1d1c82594c73c44db81ba3c5413e8d8b0d7a097c76c889b0456006c0228075109e213481692cf1e422444720921f08f63bdc741809509b5244606e8f150d7a097c76c827d1b16006c022822b113601d4427902d05ce079c34988d18eb23c62451d0331ded226e0bd81751e1a454472046bd81ba3c5413e8d8b0456011435e88a308f63bdc468855f215e23b444d88572652227414c90cb1bd5234606e8f1504fa362c115801b1146124478686bd008a2344426889d00ea330c6f548d181ba3c5413e8d8b0456006c451847b1dee1244786942b1cf21af4741916f012a059c26dc4eb1bd63c7499584da9147037478a827d1b1608ac4e286bd8892115c2368ef71e1a4c747f3911522a21fa478e855f1cf23904b298ed884fb0154b8440dd81ba37ac01b827d1b160154451844908d60224786825d224e421c35e8cf91db1228e02a8037045a1adc34686df125e24b4816892325663bdc23e8089010e097476c908322da33da13ec0dd1bd602544888f19045a1a340618c9f1946006c237942f0f3e24bc4968299205a248c82581e704fa09ec45184eb1dee018486540dd8186327c6518b2f1b16011423788d101b92cbe11686b70d1a01540188cb11dee115467d84931e1a2cbc4a18ed9124e49ec73c8e4101c6224a597cf0d045a3bdc2758f1d08aa14040418cf51db2061c3a88597041e3c943338649165d33ee0188089010e097476c8cf51e1a449c843917d19f33c8473c910d1c8133d611686b7124e49ec67b4cb18062015411686b70d1a509c23e8f1d0112021c658825d1e323b649bc8cf51e1a11ac93d8d9119ef39040c08e7899eb11f42e086a099e71fa476c4cef88ce33ae3f48f0c99d31f7479044db8e863c620f6d295252e3c843ee8f0c80a71b0402984db112a239c10681ed215d339e11d8d8a8e633ce478e8ed90e6224e6243849918f63bda398c2371d7251c478c84491e723c741238333091e5c0c94494ab1e0637ac13c892f097e24e434343339e1a089c2248ee706663bdc35a8ce71d963ce478e87311db208dc75c94711e3252ac497892d2006422c46b82891c821c3c73c47319e723c7435a8ce9005a390446b88d921160a2427b8e791c220ad43984ce9a4f24a040b3818d1cf24a0c2968e4099cf1ad4113822d04623ae476c802f28e2023c9408f191e4239e429582892506239c0b690031c82105417f8deb051a49fa199c44909063c0c6738ecb0d6e08b41188eb91db251c40478f1906663c82673cf390daa3c748f78ce589de3842669ccd30d6a50a48fc892d1c82422c670c70f051239e2669c68b04ba094c1238ed91d723b2c0279297262639e472084db125d33466f586f51c81332e02e8061041d330e0bb81711c821bd473c4cc18f620b7419e4cbd8dde5822264c0990992) (q (ReplayFast.packedGroup 6 0x11c4786428b8032487c01183450db24bb42a487f084bb080400c803b00b2097475c86ab25da09040fe81130115097612e8f0d0402008c01e8019243e3c841458019243e3c8496780212bda37aa145d02d125e2504062425d8402473400c42018032487c79080230d123b2c12e854925da3ae4145804f068239e46c5818104010a2e00c825d0a924bb475c8ecb004600f490f8f210516362c22e801b1dee4b3c14d88871cf2248c8d9428b9d96006412e85490046063c1008e7923662254816828a840300ec07180570402004a145c01904ba063c2a492ed1d7200ec9bc8f1920ba00f48688deb010e134c272425d80460d1436c8019243e1fc2011c0191db2008c75c80db84a201a2011ced901b6008c1228eca840300ec82e90e520f5008e76c80db04ba0a2c06d80191942329412e8d8b08e211742378f0d1dee3c0c0c885490046417407384c7099e32da06dc0db1b16080476582c108ba0312160c03d1635080606d8d8b003600f400c921f1e421a24022820102ce06447868471223e4c5a100c0db1b16011400d803d0032487c79086890db208047868471262e47dc49783170fd640b4201837d03cd080610080db1b16006401d8ca1194a152482e842b0cee0b0422e846f1dee3c0c2bf84448583036c145cd8b008a1adc00d803d0032487c9928f208403036c6c5803d0032003c1008ef700ca39e41458f0d00465a0c781428b88e205c4523402380761524011905d023e0bf426984cf037d080600780450d6e006c01e8019243e3c84344845d148e11ac78182011c22017473c81710ce63c3444393150045080627b87531e39036e00c818d011900f600c8227007a3b640348eb9047208b46c5824b1d9501a635592d6807b089c00c803b047608dc1188d8b1d723b2c65986ab25da044c0fe401980d23c5400c803d1db214bc06d8227047608dc1188d8b1d723b2c018912719661aac97681fb03fa016414582c126c6534a06dc2011dee14bc2a18e7901b600f476c80691e2a39042a38f2129e644346c58ecb006247ea2a3c52f04023bdc01e8ed9003201a478a8e41224e151c6c592ed08ba2cdca208eb88a5f080477b803d1db200640348f151c821124249852f1b15150e2a180db803201a478a868d0d123ae406d8f208a8700f476c80691e2a39041008ef7003253cc6c58031210d080601e8ed9003201a478a8e41194211e41008eb9042a4bb476585471e42443421ad3211cf10806100803d1db201a478a8e410d1a420c11b926e840300f476c801900d23c547208ca10d6a1adc3588ef71d963c7423c821525e23fac79c82b71d7239e42af8d8b2012420c021816901be0c5ca2c403d80d23c5401e803f8d6a1cac77b403d9942329401f8ecb048a080475c803d0d564afc10a8c6303f63bdc02f82851c2209d621a8710840300fc7658245003209d46c580691e2a08e410042758062124c0c992b68403006410087e11e41080601f8ecb048a00640348f151c8250044438869040209d444d8d8a84eb1124122845d1dee46ec8008feb22ca39e2100ce41280240b4497806924b63c5201fc0691e2a390401f8eb9045a080413a8d8b008a150c0048007006e37ac2bc8f212802221c447892310aa082c97a829901aa38422bcc7e10031150e01f8eb900d23c54116820104ea362c0228019193e328c2a18deb0af23c843538547085611e42458ef71e0613ac2768c8d113915e60348f15045a1a342bc8e408a8700fc75c80691e2a08b4100868d1c82150c790857992a250022a1c0691e2a00643538547085a10ac26984791e063bdc235c0dd034d09d62358018840300fc75c80190402362c12fc25d1135080622480691e2a08b41008019008a11742378ef71e06097c0048007006e500c6f58275110e248c105829901aa317213ac0191c8250048688f21283a3c6212fc01919423294a2a8f1904be09e413f8deb2402134c33b93032be241642a185790889097ea2a8f1900d23c541168e41004a080482588871116248c49d820b0ea63c7462e868704be12d433b8428807f00640348f151c823284652803d0d56094494381fb1bd609e400f827508924bb48178543096a226c6c5823308ba3bdc01f85790d42384499080931cf24db442880a89137112498044e580b63c0c22a8ef684eb094400c80691e2a09d41198d8b09264c0213ac03d0d5609440fd8ca103fa31c49438deb25de3c8400c80691e2a390413a8d8b08d7124c8a542758d12011400f86e123ee24b449a831712462154105807525ea0a640b381691c2239e40e680d0803301a478a8e4119423c3413a8d8b08e211ac77b84e51db21cac00c8eb9007a4bbc10a8f211d961a2411991b8803301a478a846b1dee139476c872b1e1a09d46c584711c821a3411c801923723b2a00cc0691e2a09d46c582390d1a11ac77b84e51db21cac7208f0d08e200648dd8e7900864b9a395c6b70d623b2c78e80670dc709148ba44e588d63bdc0348f151e1a09d46c584711c8208ec2728eb9068249ec5a08ecb0d620c5c78e82b7201113960348f151e1a09d46c5823b08d63bdc2388e4119420854765924309c911ae7208f0d04ea362c0348f1508e211ac76c852f8476490c59b446b80d23c5435a8e411e1a09d46c5817708e20064650846b1d7200f49778f210d1214bc4b29285046639e4765806318c5) (ReplayFast.packedGroup 6 0x476a034c01900d2125c2408f0d1dee083c0319047229a03163888e1080d303146c580190abe005c7738ca11fd63bdc22880691e1a1f7479080db1cf203ec75c822500be219470840fb802e3b9c00e8cf30b0208d444440db8d9203146c580171dce00642af8feb1dee1144126951301b63b62034c0c51b16005c77380190abe3fac77b84510d921d5c78c8ca1041e093403195131db20894034804f02f63ae4708932b0401031600c855f049e126c90d8f0d0aba083a00cc019018a03ec6c5849b049503ee00b8ee7049a39e407d88df201e1fa43ef8f0d1e42119c0b8852b0b6903ee00b8ee70fd21f7c78691551e4103167818019018a362c12584891dee0af40d340dd8fbe3c82062c01904b23ae478180a9802e3b9c2318029049a39e43f287e91e4a1f7c78686491e4205c48f3403d9e06005c77384631389006600b8ee71db200646c5803d208e38440548f0308c6031406dc04f1389031695d84908153411c708803d00d32194062403d8032362c76c8ca1089200f477b84850902019c95d8f0d044a013c75c80171dce3fd47908d8b02f63c0c3618853201e1f5c79286490b6d00f600c8d8b1db21b24217803d1c2e4fdca89821f1c2239e49e7816f04aa125c0ce859714ba032c51d403da08e00f4708404f9942329411a8eb900724a7485b82b305ee3f5201ec4f7056e3c72011cf03034e3bda00cc0190936122478180db1ded006e8238e10803300b4915401780323c5400b8d8b04fa228a00cc02300363bdc01e8eb9003223ac49a868d08921ad436d4019809e005c6c5802309263c34224801b1dee1ad46708018809f00f475c80171b16008c2478f0300363bdc2768e1101ba091c765403d8046005c6c58019007a3c842a88e7d27b20c2498280b70106048201ec0230892006c77b86b5002e362c2498f0d007a39e414488eb126a474201ec0171b16008c2478f0300363bdc6508057007a3b2c1208c650d9e1fea01ec0171b16008c00c80e3030200f4790868900ae112400d8ef71126089c11880691db100f62a888908037005c6c5946908fa008c78a4017807a3c540278e79002e3bdc0329032802f006401e8f1500363ae412c8ed9194200ec0278e7916463b2c117804501c64544786817b01de327c6528ca308b603ec708805d0dea3f0c6f58091013a005c03b883906464ce4427884d0abe158442d892322a60c5c18d831902ca20ec0e7854125fa12d405380a9077609941c640fb807a24f478a404f803200f478a91511e1a006c75c82591db205ec0358ca1025206740278ef712ba3b2c112824301f5013e00c803d1e2a454400d8eb904b201ac094819d1e1a3b640bd869d007611ec81992d5257a487c215800f1d963c84292822f11720b8486f80b70239006e01e8f15009e3bdc23d92d51d96006c35e90248037384401e8f15165e006401e8f15009e3bdc96a8ecb0456006c8a88f0d08da42943a68f1c809f00f478a804f0456062a027c03d1e2a013c0c5cecb208e24f470840dba08e069a027c019007a3c548a88f0d08b600ec0278f0325b612346f58f190d2609fc338404f8036006401e8f1522a23c34a158e7909da384402e84da807b00640118449009e3b2c01e8ef70d6a036c73e8f210316122c78682131d7208e43bc894102f605c44968ed91cf2422c0318331284640e2109c01901b6008c0c5848b1e1a013c765803d1dee1ad422486ab0426085497e80631db214942028e78831708f478140db809e3b2c01e8ef701b6062c781423d809e3b2c01e8ef7031713b4708805f0425036e01184490032122c26984d11e1a37ac78c80db1d7208e4995816702e208fc73c40db899e134c011848b0832105c0278ecb00d6006401d8213042a003c031819d12c6047a027c02303161064027801901b608f475c40db81b6215449a82330d6e008c224925a8317036c42a89350466008c22480191cfa2e1479040db8046112406d818b1d7108fe071803b082e134c267896320f5036e02780db003108f612892d6809f08cc011844900323b641a08eb9047e08f46f5828d21be4f647908689009e39e437a825d09a64bf49aa80be84bb38442248f0309da01dc77b817b08f23c3211fc6b70046112400c884d10aa248c49a91b3247239e479080e31cfa4f6405b892a847b0114224889c807b019c01e4215847e4b5a109c01900763284109823b04723b646318eb8842700f477b82131e3a45d411e92e31d71084e01e8ef70d6a008c22480190076328412e8f0d042a3b641228c631d720a2c73c817105124274109428b803200ec071939d06620874a7c84f71c210976011848b18f5085600c817b0ef23ae4355823d250e513c6f58f19002e44d201ec0230892328423c84771e1a3c0c01e8f1d0d62085475c82390036496c49a88550cea384415a92bb048a4b8476c42018dea37aa01ec03d044e45d201ec03d0dc63b6201ec02308f23c342248019194205ec10a82b71d724024346801b062e4cbc79087471e324cac3358deb125e24d4816885503ce16041708e7901c64c32011c0190076487c7908689007a008c100825d1b160a2c75c801b259e40b4497829b26f23c6464a8f1d0582438c77b806712110b06238845d08de3c3477b8b0d1e050a6e1458eb90046006490f8f21007a09746c5801b259e40b4497888d129e0ba429285490672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ec76c92bf00a60a1413a4053a57e07dc0fd82f30cee19e480f821f04ee0cb2028c6a5051e51140fc8009000e0bec1798fcf203e19f413b832d0439013e00c8f150d6e12fa023c04500863b2c8dd8e78807f006401f8f14807b51c475c4019807a362c02780511c8200640c6808d007a362c0288e41005a00640c689431c22126c244825a8033014472080691d72011c01e8d8b00323b2c00b8ee71db208a40398f0d00e2122477b892700a639e2038c0691d7200647658ed9045201447208047009e00f46c5855d00e101ce0348eb900323b2c76c8229007a362c0288e41005a011c027849d223601c69638e7880a3006476580691d72011c00b8ee700a23b6411481ec80a3011c0348eb9002e3b9c3f48f0d00a2237c4a7852d0fbe3c84176878680d301a478687e9007a362c0348f0d255e39e40388e4101be005c7738027008e3b640b5856d19d101c601e8d8b00d23c3424e804f22b901a601e8d8b009e49cc77b802f008e006476580171dce01a412c808f1c823c8456f88d9211642bc940820e80d301a42ce803d1b16013c9398ef7008e006476580171dce3b64038855f0b2e42bc474900f00e61c3c72040738a5a44f2038ced9007a362c24d8f0324e63bdc02380171dce01c4720802702f201cc79091e70c923c9427587491e3901ce76c81791e06005c773852d004e00f46c580472e0a51c461685b90c921f5c79240719db20064765803d1b16013c9398ef70d824ccc03c83c1008e005c7738ca5260a3c8429584051cf2519499b91ff297901a62ce80191d9600f46c592731dee1b0403c82e1008e005c773806900ae39e410785970512239c43191831c82096476c833f063a2e82034c03d1b1600bc0278088808f013c01e8d8b002e3b9c22480471e1a11348cb8ef6809f00f41308d8a808f112401e8d8b008e3ae4017804f1dee016c36396c30115013e01e8d8b008e3ae40178449002e3b9c2258f030e96549c06240478fd23b64224803d1b16006476580171dce076c11480471dee112c78187dd011a467479083110bae39041749180808f005c773802900323b2c114803d1b16016c88a918b0fba39e47208f2102d6037c2998866807b005c773803d1db233bc3a68f1d0eb23c6437e80171dce1a4400c8ecb0d76011c01e8ed9008a007464f8ca3009e096475c822b00d23c842959155196a44dc46c88e302e2248c41a8843041608343b681e7053e217c4588b2880d300f4661404f808e005c77387591e321a44720820711c6215c00c8ecb008a005c773801d008e05dc0384047922200f600c8ecb008a005c773801d193e328c11780471d72013c01e88951132400c42a88eb281601d4786816702ea05bc7208e7901c644542a58ef71e4242bc34a862f0826456425586110a5230da027c0171dce118c597403d80323b2c1178045002e3b9c00e803d11b2238c8458857281601d4786816702de01cc73c91151dee42bc2af916e807b011c75c80171dce007401e8ef7009e39e488a80651e1a409c8aa8f031e4201a43488f191d4a0c2472091632e0a12f46f54069802e3b9c2099129097612f47208f19052a37aa027c0471d720064765822f002e3b9c8b686bb1e3a1d0c78c84152e0a37aa01ec0471d720064765822f008a005c773801d1942329448f932922a639e414c8317009e23b442b940b007a01d47868e4102ce00e4071854b1e421a548ac852502460bdc182806900e70064765822f008a1d34039406980ba026c068404f80323b2c117915306324ca448f80471d7242bc468862f008a005c773801d193e328c3488dbd0826144c30884ab009e23144278845281615d2027c4ab0c5e39e400b8ee7193e328c289840b0c2223144228575225239040538039106e02440648fc31c21011e00c8ecb045e011400b8ee7003a327c6518699008e31d4720804f109e2134801902d1246422c968946703ca079c967861105c60b940348f0301524b1477b932922a642bc132831b0a2618bc2558912815309e400b8ee725a212d4a33908b124600647658699193e328c70880730e8a3c6420a827b0e1237acaf890271dee1b0499490af106a0a7428988c70ee5029e28a80e10bd501ce7658f1d18ba4b22034c0171dce4b4425a80191d96011400e8205082237ac78c80330e860a4c78e90a51c21013e00c8ecb008a005c7738047045e0074039404780323b2c11780171dce007422884671dee3c3488a8e790fba05bc18e932f1e4100661248018807b114459b40198eca006472080171dce00f46c58f0308c6013c76c8c6b1d72011c01390472e0a38446f58041012612f4038884f10b603c4053404f807a362c1268e790086005c7738463008e0064720802700e2213c8018adf01b9011e01e8d8b003239040ba81691db2093473c403da08e384402c803d22f63bda01ec4f700373ce478e40198032157c00d8d8b049e486c786870f041d006e0348f03002e3b9c00e8463007a39e4021801b1d7209649828ed91e4205bc34a8071109e400c20984bb097a3c64a0b8dea803700f473c80691e06006c0548ed88037005c77384630b02213c80184111e321d0c78e84ef003500f600c855f0d92018c01e84471ded00f66508063044a3ae41268ed90d92544c02780e3002e3b9c0348f0308c60074035842f008e1d6c6f58033007a01cc250884f030a) (ReplayFast.packedGroup 6 0x29a15dc6190a1a5212120d24b0c8a0fc43fe81ab104e0b2c83196d501d254b415d82f504810bf628282fb8e5e30ca174c0cb1c250b961e7967720e10b8e06580d71c2500e60fb934700710b0616a835f21b50af63068c108567041480542259f76259c112428b8da20a2a14fc91918210a760948b6485371a9c21242958f3a3122149c7972b990a3e3cb835c8517111c8288061242d0a263f686ef0efe1a0a13fd5f90fda1bbc1c2868284fb175c1bb8b6f2a7e1e5c35587ef2b4a1fd48b08abd0df21ccc38d928884f71ee43d74277876a04dc3198aee84bf0f8c321825f125109d632193dd03b1073e3ce8dce823b02b40598012822f142c08e402b812a065ca9b802b0025026632193550a32187c0d481172b520ffc2aa81bb0f260e3c1cb841f0d0a075404c93dc822f190c28c8105022e09d49f193dd002610e40e742758c86146430f81a903a63f0435f93dd073e4692112c225101909861d4892084bf1bd40ea425daa2e3fe212dc7b517f109660a285cd0216225a12ac521029e040c91642518e6e0362127c379049b177c624424b821a06f4b189173072202b447f91fd00260e3c2eb953703a109261f694f903a1091e1df9392848b0efc1f1895e848720741fd424187e21914a8b8ebc847f195c30d922f267a06a43fe9065099214f2053c82b014d08f69d5822589de50c2110c4ad0d05049e0938572842b00dc7e342138ad2526a107c0010c0d083621f84410cee001c21442078852154a102c825087e4d7439b8c7c8403184c07a87852b2507fe16a954a83f303bc050960a807f186401f41ed8c7e186c33241e78ca61a0a0f2c8752b2504462578110839f190c9b541b1a9f207620d3cf751bb608bc7ad418bab2e06c208ec4170baa187408693b30122489c28e851b27d202b439486e9095103ee37b850b095103c67678ed7089e3b42070c63f2b96075206ec4d11f19036e1d98c0681a3004c08e812301564c8a064c3c5037d031641188128153208463e40a78bba114a04dc2ed1f9a079a048cbcd0bfe402a047c5ed03a9022e3978b3280f3143c33340778762301a03ac3b105d501ce1d88c1e80e30e742fe881680d3369c7a68f33045636c2033c5d90ccd017e1148f5a80a73dd47a6822d1e6501465fd8a90809f18ec2e2865e808f1d4415f40418afa181a01fc63f0a1a30fa01ec3cd106656fa01cd28900721562013c81d145d008e80096a8803b4dc48e188108037170c8814019802609cc85992a30441005e00b8ee700323c5400d8449089e11842348ef71e06362c00e901703fe306a00ec0191e2a005c773801b08d2362c2308f03089e3bdc00e81ff1d71007600e8ed90036112400b8ee700323c542278ef7009e11a46c5805b08ca3c3480b8ecb22fa39048418887124645b421a401d80323c5400b8ee7003611a46c5846504be3c3200dc0191e2a008c9218019002e006c50e803d0952128c7818ee71b1600740118f150cea3844030803f008a3b2c36a8026807f006400b801b007a362c01f8ed91dce3c5464c8e79003a008c78186751c2201d444e817519a100fe00c8a1d002e006c01e84a31dce362c00e8023008e2c2400c8017007e3b9c011920b1e2900f600b8ee70046006478a868b007a3bdc35a8fef0036362c01e8ef70046005c773801d00323c54a3786b5143a1294280868b193e328c28b94570c221b8449687010956422c76c941b0a2618bc46188c512322114326857518de3b2c12285d9166900f600b8ee70036362c0118a1d00323c5423f8f0d007a1abc35b86b10e563b2c78e8ed9056e019c0bd9009088e4f5ca1d8e110082468201ec0171dce008c00c8f150d16472450e847f1e1a006478a8023002e3b9c00d8d8b003a1664790803d1c220184028807702ce05ec0b881771db239e47208047060646ec0718ecb247a083414c831701aa035c81c8009039e162409193e321d1014600b8ee7004600649f98f14807b287423f8f0d00323c5401180171dce006c6c5801d0b323c84345803d0a2e149486a801b1b16008c00c8f15002e3b9c02091bd1c824bd48228deb02ce05ec0b880331db244fc73c403d8046006478a801724223b9a014c8dd03a9009e02184470b0639e200dc023002e3b9c00c8f150d16014478c803d1e0612ec00d86df17465034497892d002a009c0148deb2006248c7208eb9051a103c9ec825324fe3c8438782ff0a5639e476c8f0d2366063c93c8eca8037006478a86b70d62006c765405180a21d1c78e4051802e3b9ca388eb90046006478a86b1007a3c0ca068deb24ce339201ec023143a006478a80171dce12642418f0d19a63bda011c0231e3200f40298d8a807b00f4765822700323c546508ca5047608e476c80511d71014e0118f19143a014c78e80191e2a005c49c8332807b006401e8f1480a7006478a80531d9600f6119822d007a362a029c22700323c546508ca500be014479c8eb90472362a011ca1d002e006478a80531d9608cc11682311b163ae476c8333005e064c24384991286008a029ca1d002e3b9c00c8f150d16017c029803f1d7208e46c5833300b2064c4a284991bd60cbc7814053943a017c11380171dce006478a868b1942014c8ba8f1d0d62318c01a866f1bd5017e00c8f151db21cc46734053844e006478a8ca1194a0034003805f00b2019c7088d8b1dee)) (q (ReplayFast.packedGroup 6 0x12f60f081b8893b02dc288449b8b9a1ed4320866b0b2a14843384077825a1e9a030c26325fa1292015ca2f00c200ac05b8a152cd6288c4ff8a1d0a1201da1fdc6ff03ff405c4a3411587a2246449094951096090a030ca2f035202dc01595af0b8601840ff811507f3191c28881d9944e288c50e84090b56076217bca210b56286208ac6470a220454636829f853e26da0ffc02b016e56bc2e18a13141e284420485090c8e144476f4061805602dcad785c30c8e1344030851103fd018603080b7005656bc03a85c30c8e144408a41ffac96289c5118a1d081207662848f80822b17344c48a271446287450584090a120d3c7c387e71ebd01d61b181fe80c302dc01595af1422283c509862b0a2e24644b3935b058627a2015ca2f00c202dcb35802b00ea28541e88115144626dc4ff83b103b20fec1a383531416273c0a58c27053f33544f941d98c5612f208ac79d0f7a29244b9884b13fe157450540758c5601842e480b72cd601d408a95350aa217bc2f68a23136e528c14f41158c5659ac3ce8a4912e2026646480959822288a03ac0610b9202dcb3581a9135e01d463684da80eb02dc0ec879d2a6a1544335812905ed00ae03080b70c864f447e4826d27a600ac04a849b0792030c3ce83f90939018651780612b5e527430f85c9016e59ac1e2809921760ffc0688439022a165c094815905ee26244db89ff00ea282a25ed06918210bde4d78a111406141441e4115ab5e1e743de8114813301842e48098822b59ac0ec83d1149225cc425811483b318ac5088a0307ae5204608406181920182072c505130503264c485ad144d018605b966b00c25afc327891912423eec42580e5018628bc0ec85c92aea0bdc3de80c902b205442a542f78cde1e7406481292bde26da064c5970cd610e425e80c881cb5afc32789191f76039450b93c513710396a1889b680c328bc030956b016e59ac315866f0c9e1e74490884b01ca076650a81cd87a204564c48cc513fd03962e481cd01ca0e6c25f957527b903962e481cd0ae6206432183c501ca07042f785f10b2204540f782f505ed073640c8643078a07642cb93c70cd60e6c21c81e10382027ca864061a7ae073451785c9016e59ac1e2866f0f3a2064030857303720b0c2b641cd816e59ac0e6879d0f7a19bc51741cd84aa190c2e483c51e1e55d429a80610ae607342dc81b880c3165c33580610ce30784064466fa9061e0c1eb8a028aa30f1408592a10aa119ae2f792a68c931c1c34146318a0a5962317c1f129f654521a1c2d5068515d62ba80128c27182c51345eb87a2236a2e5c4af2019111622281a68b870f149e58c768b730f140d485b5a3aa166600195608b130e6ca8a45839b961eec60c8f7685ef07bc1e29585086e19843ca868304e21c6414b42f5a3aa0e84b378a4c822b05549ee90b3013d0396ac2825502aa15cc0ab83c503520454a8690b3013e180c25882f5075a0bdc07282972c5645c43f88583204915ce05585728b071bac379868283630fb40d8456d892e589c2b645818cee1e6a2bfc7030e3515e628c95f904f61084b784575a16648522b9c0b127b915b68e381228ac3052c318455d87621fda27bc14909ed15460e081e1815607822a7c3c50bde148406483ff0162048a2a5d0b3097e004a2a3c087210e150e02a81d28a6b0e6cabb90b2829f190c1f68fc103aa053ca7c402b878a06f405b964f27a20f249e981450c8611dc12a8fd302164e942f780ab0056004c2ce80612b6a520a193c203064d14be101958e8a57146430e8c5e8a53004c2e695350f9e139228bc50920cd145639d904e89ef04fc00944ef8a0a2892268d57509a113962e580130e524ec226dc9e907b2032c24e44d182164a849d280ab00260524267c5cd112d0c8e1ed8322897f02ac04f85f1019112f60558c728977009c50a43f9945e18ac405896f12e6229442583f913ca27dc4df82030e5e0a9a1fcc3b107f20d4c250c347138112764f48a170646284204ac5cd08ee4f4c0a2957d1032440403085ef00260254064449b8b9a11dc9e981450c860decaa2819d2c7603f40418013012a03242f785932692165224cc5cd033258ec24c86f72b4a1fcc982962b217912660ce8199005a549a24bc00f000e048a062d1610e6e0312088c72516650246a828bcd01225ad40884491a2c25b92246c75f1e090786058801283bf077c0f0846a800b21ac00242b38a3a0aca244c77b0a9d12161b192a884db0fb413683c508ee00a412494f923fa56247e04029827a03f40144483905a4e420dbc3b9036d1206018819e88ff14349bd447b849217dc07e922888f3050c9bf87b7184d100e1e6840288ef0f14b22446d86f2311a235c83f121d114e10f867f0cee1e6cacc44458476578a21ac08d1b1d107e162808c882b0b24046441381e603d45c94411893e1b448ee440fa60641748c74407880e14d2202c4170ba603ea201c3cb16d50ea69e483c305aa0d8c9be95d9002254341c6d4f92bc10e163928c2086fb1be4820435d85a64da21a0c34f29b10ce61f2882327310cce096845e843b4eb410e80631e7d0cbe0ee83491e6508fe9a8933d0c3606a43fe863d20ca205441491850eee132411f939f0c0d0cb61f480e1012a4702191c72f0a0a23d218dc0cb1bfd0c6631583178a0a0c26255907101961cbc7e243038c36) (q (ReplayFast.packedGroup 6 0x1d3c36b42ffa70e1a0c25882f58ea21c1a138c1e701022af41bb967f07f1047e118867081ab07c43cc408180565a540f382e10102047c17a85250f2e3c8c28b82ff0f7a0b241f991c31d9a035422486f71e2e1adc26091d081ab0bfc3de82c923861e5c28b8f0f194e023421c827b0ce209c45488c5701a910e66c681f10dde2a44b4f8f1685ff1e5c28b87ef0fd60df41b186f7215a0234b338a910ce10bd608f828581923c3a08fc08100565a540f383c105ea1ed43de87c30f961f3c1f9811f0592470c3389563011a192405d843900ae18bc9b5827b0bda17f413885b52b51047e17a87cf0f961ef43da808103ce00ac14282c90cde19d432495fb000e015c08f90eb131625f466a897685eb0204015969503ce0bd428c8797103e0df428f86f70ce241041b183f3215a0bfc324843900ae165a17fcb9105fe31c42fa85568a3f0df440f87970a3256141e0808d0ce2147c85692bb05aa0d8c2c8830d0bda53da28fc57f0dde1b9c3f287490d062a2c13894f70be215e21bec37506f90bd60f3802b2d2a0a1440f86f705ea0d8c16486710a3e192421c805722ed147e33a92bb2ac50bd6015808103ce0a1437b881f078219bc2cb86752226015c83d815b0c920dd49c042858c8e592c28884d11df502060f3802b2d2a157c32193d701021ed41428f0f2c563c6c064879705923c8c856868f1d9a0bd422486f71e2e1adc8e8892d211642bc77c858f0872074c2de95c5010a363217ad3d72d2a1ed478780c9059242b43cb808d0ce20354b338a90850b02043da93d700565a540f387cb0f9e0b24856867302ab190c32481550a8502060f3851f01023c3c37b87eb0f2e0322040c51f27ae190c0f3958500565a5404085190ada1e5c2c884372012096c37b82c9270e4104324867117221d4414281f105fe1a0cb5187068103147c40c93d70c86079c1e0802b04b61bdc337859702aa19d4324837503d2020408f954905e919d63b384a68cdf1bdc0f3844900565a5421c9009059219243378673aac619c64e389d105fa26f2337d6950fb603247858ec51e0e360434485bc8c930f0404292531c4200b417a45bd8f3e08cc4e382fd13a1147e32181e70a3e3c3cb2585190ada1e5c2c890250fd5147e9eb86430a3e1464896859120120b2404689cf25a615fe82096671721147e9eb843dac960b2404690ad1b023b144e7822f04663b543f28f0683e73c1c770929b1dd907be9ad899281ab1fd40f196ff069a2812057d1010a3e05142cb866b0e420ddc05787ef0fe61e5437b86e7204a1a0c003871b08561d2c32940af828a165c9e3866b22021c8495080b5015e142ca9a84e10afe0342057c51f0e424a840f78677087a10ac06880d5015e54ba0f7c377221207cc83c83992a5102d61e081ef016a043c17a41f38e421a0c221871b000e1d3c0f945b984e2550a2bfc0af01a914265028509140d15e63aa86e70c9115b628c859100ca44b228bc5bf0f6a207c3f586f70a2d12f632181ab0b7e1e5c28c95cd23321874b78891d000215042bf84bc831756141da83c10f6a207c9dc87c504a20e641cd83c90e661a0c0f887952a2a54a418980a1068a03bc0c541ff85aa1ef41f383632a55079e50a802b2d2a07fc2bc89ff0b7216f40f3891b124221d44258fb127c2157407789890ada282a0f3c6291822194428085bd14461c84ae684170c3a1e4c3c693cd03cd170e31484ab0a0a13ea2dcc02b134115e64ff802b0b7226dc1e78579134116e601589ff1342096c51783d10af3303c5134575819659622b9c3cb16ed07fe50a854b03fd154628c85bf27cd152e2838a1c83ff00ac0ff96950c5a194448c8fbb1f5e2484425891b10ea152c1d88ddc8a9704a44ca83b51f624fc40778551068a05ac0cc897e83ff00ac4ff854b2d2a18a4328891b124221d44258fb127c21574077855103fe25dc4d6856d86de512a2a8c5bf0b9a027a0ffc55d10ea581c0ff85190a9f4f9c50541ff813e28240a281ff22ed152eb4a8995131a18a4328892110961574b7045218c1e2a9a28bc5bf0a3219043da8b65103e1f147ec8590897b12bc9ee84a18b7e58dc2df87b90af112763b38a8e893718acb2f43298ece3c3a14bcbff0df2314a0f9c42b0ca507863cd87ea83b3080c1944183830607642278b1e83b33bbc2348d7c83073b74771845d1af503c6590803101e103462ba80af0025027ea2d899f130a03cc4fe402b878a00ac068809f0c3e527408681c1015613dc5b2413fa0e227a204fc02b01a2191c09f849d013d04fe40f85cd0f6a0f14a9a86f709361fcc09f81830979027e015881f27720e6c06c873304a2034459282c301ae17343da8641013e126c00380b7084e076204fc5cd078a052409f81e1121245c4b16809f270e1a0c27b81f3052d0a8615084a1137d0a861a9834d13ed034601580d10541136e06593c489a3141451142a1854200ac32083c50f6a207c3518c0b04a2036439980b709a217bc28f854f07fe4e1c34186ef0f2a5a943f585c920b9134606b8e130c8e16542e485111fa2141c78242a18056184c09486410f6a207c3518c0b2772035c1e48e13016e4cd415096730b5a032c4f742a18c8e3c3c79585c9136226cc28885091e0904161508ec481a32d942df87b50c8214642c880650c3e56bca4e83c509a2041406844d1878a0ffa25fc62d2cad) (ReplayFast.packedGroup 6 0x4c45c6440b846e2d0217dc617099509c60b386c4834b08dc997412b8c66305200fc3cd07a227d2002c271003e00145bc812b20e23eec46584d704f62772002c00508fa2bfa0c5c34f098104eeb748b9c8147207c05180d882570014024c505176900ae1dd8878803f1414002c47d000a206c00f802b103a02d452f8ac916fe0f3c06c87bf04a21ccc5b681a5025a01245bd402b96ea007e002847d005612ec1e6881b0c821efc00f89b70f6a03641288733034a593c095812d08be16b40c58bd08257062c5d240c788720dd43f6401f8c8228f400f8a7c805711f40158adb176a0c645e1402bacca11f4002802b103619043da80d915b618b4838818b1f76246432685ad04a21ccc0d28bb08147094439981a4809316b422f402b947229c4015831914e900ae3208a391036007e3da818a800b11f42af850905f6150c05a800514be2b2431683cf0ca224844258cc516fe2d9c5bc95af016a126c61983cf0c5a194448c8fbb038e04acb2c804920e6246c2af8b7b00562cf435c87f911e2068c25580c70e4e23043b787ab0816255c262870b1249001605a8005159218b41e786511232246c4908fbb10ea212c0e3846b153900165308a35079e18b452d8a310c1a126c32896591232246c4908fbb10ea212c0e38fb12d161c3406f80490276007c05180048a872dd417dc50908fa0bec3069669081b33545ea42fb881a0bec206850908fa15d4576446b876a3ec40b593f0881b142423e840d0c1a2b6466a8bb6881b14242a1847d1f0630c4328440b881a102c235454388fa14247c186511232259c9ad8adc85fb183417e45098a12150c31683cf0aae02d4328891912423eec42581c70252297ca478cc516da1a045b345578a86142432087b50aea179cb27851916ca16fc0948591085e032c80d454388fa2b9423e8ac90c1a142423e84011242212c01596508a1311f4b32850914b22b1c316865112323eec839851f16d114a631696650ca224647dd8a7320e62e72284c5090a3f207c3df4509acca11f4314865112323eec284851f20e62b6a28fd071159d14265388a390c1a047e1ec811e897f18343058a7a88fb11f425d84bf08f913961329249115111f650a847d04b62de40158b59007a2f5223eca150056096c23e8a5f0c1a18a4608892110962dfc27283d111b601d45b344e5967a2db41d9901888fb0f34306862905fa3044490884b1316331426b8b4500ea11f226bc3cd2b7d13061da9604897f206c60544bd87b62162258c2652b611266520935a88fb295c7d68b4e888b4fac4e9443dac920ff221cd5850f2a1a0a21bc7cf0fce165a216c9f3019626da20ac9890b6228721cdc39b13e90b7616e868287f32ffcaaf43338b5a0cca1f9c5810fd90e6e83889b88627106c251430f8c524d9217fc5ed22710bde018802d0aa90bd602b805b26d50bc6178859480bf455c02f82312ab5017e75a82291d8d014e029805f046208dc79741a7834e11146d882331e99017e02f8f4285e34b4c2c842e982de35620b1c1631ab235e40bc8d80853f02ecab642858c1a29f213dc2cb005507c62d685b117910796903893282b31fbc3f9869b0f3619fc3ba95131981055610b815922f102d63068b78805700ac40d827b0782561425d82710ffa190412887b5277216e40aa8721016e0e641cd839d034a1bbc0f8879529ce162405a81e484f700ac40d827b097619049d78251181616e40d280b713fe27cc51389b7134228dcb03427b805609c640d84bb0c824ebc60587b5144613444f9818b136d09be1dc8aa684d70b4c07982f083cf0f2c1a383f683cb5a9418983772d36135a0d2d5f90a2d062e25580cb28e900ae0158a1482ab09442dc8682823f032c25f40fb81964fe205ac3c11fb500ae161802a815f0b543de83e706c61584965830f2be641ea040c5ef297100ae01581e7023e02042e485cd0b7e02d42ce82c9015e02344e7898b143e01b46c640b5810216740f3802b0b7e17342e4811f0fce1f8c05a82c9139e43ccab192ed202e060c4c0899b04d6287a05ac5cd0b921052057d6952926246c4c48a2703ca2682040c08103ce03ec1bb852b015e02d47878edb01ae384c0aa87bd059242b4766818b0dee3c5c11889ce83173f444e785ab069a28220aac0d71c263c3c3f986f70df20fec7e890ad0b562fa450440d18f2a1bbc3fa40b58056079c040818b01f602bc1bb92a1016a035c068800d029214a4267819d07f603bc02d96d12afa1f2c3b38c09034a266a057c52b06ee56141e0814527a24f4c16480af073212643dc952904dd03ee0c580fb053e28ba07dc1e7010212f414293d72b0a10f437b850b0592055407d84a7083210dc137c6830ea21c6a0c5c1e70056047e12d881f0316035c4c982e913190206040802b2d2a079c1bb826f1db609c437b82c918a63c5c3f990ad0f6a047c76642719e1e0ddc3238abd2cfe0bdc77482712c563c6c28894ea84e30ddc32387f30df22ffc856851117d21424782426f83ce02041bb92a100565a5440f82710dee0b245ff90ad05fe1f0cb15951b09ca09bc338876707e6044c06a96a305ea09ea1f9d5630c8e188c1f9849f25fa1344a7143f3835e11f4b52827b100212c42c342ff8102079c13882c917fe42b437b881f06ee5614950802b2d2a54d4a8e90410ce2558c03f8729085a42cc17f8437279a)))) (q (q (ReplayFast.packedGroup 6 0x207caa68b3f2a762bc20c5c159127e246c43a93eb02e62b120acc30f0c8a166448d892110ea212c9f58159031506ce0028019057a28ac0f4860d0c4e169c32789191f765af4490884b123623e443a8a89296606cc7d89359157e2b9c0778acd0f2e2c02187cae902e62ac2186c64507e2543c92542a781860a9a0f4c81f2912474a0a9c1e905aa054c185811915cd0af615e8a14860b04c409789ac857b0c3400c8005060a104c15e8bbf0c1a189c2d3864f123223cc92580c3061d0af621e83050826183400c850515b614a4a92873b057910f61828413000a2efa209c01904820014515860d136e07d416389f2860b0c1430680051456189c2d3864f123621d4311867287a71f54787438588262a8407b8aac861f0e14187432787a60c9a1c1c7e70fca3652186c3390031047e282811e860b0b2c50a42bd96ea07d456d42438c5a30c415e41cd819659520d9c1a10a2656440d980f50705056640f939480330064517415385aa0d7c0f4830b2b724be20a6c2c9157d00660e681590c1a1a8412185a7292610f4349860d0b4e524c490884b07a256fc16a83c3035218342d387830f3a19c44d3836307d2151481f814d02a60bf44e984cb214231e4186937d2be60064182443d8c1a169ca49891b10ea1e0c3d2843d13ae4fac4cb443d8c1a169ca49892110960f44adf860d0b4e524c490884b123621d448c89670f061e744c8870d06b226ec26586330889090e3508159000a10f4315869916be0ecc121834f1751062e5a5818b152d10f60e68159000a10f4306849b11a62324a4994252ce9126e1e895bf16bd10f6315843d0d321a6a21ec2fd16fa183432383590d1616c421e879d0a0a126a21ec4cb08791a2e306878329261e7448d88750d16132c59846a182b20bf416189f28d371c34558443d8b3a292c21e8b168d33234c46482bc839b056430680050d32169ca4989211096073234cc5050c5618343288921109617ac5cb415982b2285234ac9d927d626620acc159145d1a3e098812f15a90c9e1a88326897320b46f643838a6e0e0c25c41598d1e0562349c91912ce4d3c50546918f4a4e0a347c0051456169c315860d0c9e24644b3934f048e282a0acc2cb0d1e169c315860d0c9e246c0ac89a08d1f0014515468b96764fac54d46858b4e4e9a2b5c4f90ad6230a338c3dd13d519be3f9833d06761be4373951283eb0f644f54155903a2f52002c005144505463de83e703520f0c1b1821905aa5614242815521421a0c0a88c792b6e07d4009830d0bfb09cc1824587879e0d020b9c3b50c1e18b41e781730c9e304c2c38f2a887b1bdc2614157879e0ecc1a04005887a055c40d8005277612ea200c67116c5055e0ab80e50802096c33781570c1a17f434583b30c52036c3428a6e8d1709ec0ab8a548bfb055c21e8a7282af055c0028401209e1c9492580c30c5217f415e4685879641b20abc5050d0a1004002827b02ae28bcb24860d0c561944490884b04860d3c505415784f659243068157145e18ac24d86510f3a248442585eb04860d141ac8545276e26fa343c15718fd1a160028675858e2852339c99126b22752337d3d70803100440d8005277619ba338c81d16a519be20084bb087b0b1c00244018802145400242118422098a200c60d087a19bc57f84008cdf10f413d80051242212c1638aed158a2b6c1e895be887b18b415e827b000a248442582c7145e0f7421e8a148b032b4c1a796792c0905e656d881d15d905ce1da81790b024fc44398173100d05e67d883b50b0205e49f840c98c5a0322324d35927d62d0a25ed35927d62b0220ac62d05790a9646488a680570f4c10182a4800b27ccb358005187600aa18cc2cd139d00ae0158a2e862f172432442958a0a5bb2122c505178d07c63168bc4819316b45ee402b94460014166800504f600ac122842d01ae0a540f885c90dee1924856831706e656bc0648e1b1c5608c470f4317877e56ac70341f1852a0c5c06b84d10c56191c28881f1011a01b42168d54852b0c6455f41f186122b82015c66f097a001420a84d11312206c4d082cd07c600ac1b9827b0192268431581f10c9a172414a83db101e24620f8c62b03e2193448d815990ea4fac4f0402b84f600ac3de836902b216742828670882b19bc25e881b000a14642df93e704f6268401583730f2e1fd437b8505082900ae1ed87f90342278450589ff04ca00ac9f546718c562f1c4ff44158b7e191c28884151df519be18c89b6862f18ac18b8a3c8cab0f6c3fc9646897b12f451146498f7a0da462444bd8a0a12f44f94245877e0f8c3218244897b001461d84bc848b0914acf95c5218e2cb40ea90cf037112f625e8a2e8c674d6c5174623a7d62682194c3291df517f648c88f3061d17d651f85b115c516f63679512820b38340828f08897b183425e4445888a264a2dcd421132516d64d180a513c5166631482bc8b134924187458782d6331a24dc81d0935090e1e8824284ef0f5413b45818c1e3222187c505061d09ae1dc826a860b0c142cc457f8c364e2a062c67d018915e61bd86548aeb167c4ad427d903e09f2070c3e901c111ae1eb846a8aaf2074667426f876209ba2a1c27b1455094640f825086730ef419c450980aa494a265c3e7163108661f38218898b0fc438944c18c6a202223ec3cf15dd0e1e2cf838688d7) (ReplayFast.packedGroup 6 0x206c25d89e1189e308413e879501a21c9430986292b4a16749258a1d0186141c87082a5854a193212cc63d0c6649ac08593a504b20f0c39c8a2b037a17b47e495c72cd659241e6862707fa41dc465859f12ce28a49a78a088c6718f41bb83cd0c66313c12d881f04fa28ac06886270b3a1982319c3cd2c920ff446589670c6519c61bd82ce8cc33d24a6690768c931e5cae4463d931218f41fa870509761c1400f89f313fe28bc03a8a2b0b4e1924a12861319051926b4a8c828c7b0fd44f98a0b0c7a07a425d463d8c7a07a4517463d80ee150c01e89e083970f640e54615a9321fb22a6d0f10a9916f61198e148b730b4c10194bb026e5752153c8b5114a0a9c925422189be410c21082208b6b0e4407641658016001c0b2449b9046126a2c4ce3d1c6205c46ac4581807610a2071c0e3215115ee1b78d9c861318e418442a987b60aa22b5c1fb21e5153686f939709c50cee19d90708a530f4446a44f9828a17340ce44e5906e507a265c0ff021e004a262d08d1196228445784c489934fac51944bd897a0d3481544bd94860d4c53142a38546232c209c3cd082511ae528834d14d9104e1a683f688070f44a8443d785a62e3a1c0c3cb236d0af615e8dec84ef0d1c13b430f9b6e217457b42bd92ea02944bd423f9052205431e90650ffa06a430d933d047e24348c284c90af502a63da80a884ff2a04541953114d906ce1ea959482b34d8401540f3869603cc9ac409b8d2e026a06ac81f036501de2d3862b07ae1e9403b85e5290501de9a781310d21006600c8a22804f0d3c03b4019803205640028027057a141440d947d0f3a0304392952d0c1a553406a827f0c4e169c187864c86570d3c18a427f96be2df420186290956139206acc4f0dde1c7c51589f30c1a189c2d3864d1242212c48c8901115e23cc1e684ab09f2282c218834f02620cac5948a1d1fba0e0413f80d5144d0af60ac80050a0a0af219dcfbd062b0ecc43d42bd9456183409589b6804f0564013801884ff2e1c1a795de848b21cc480947e83e3153452985bd0d0103ce079947a82b305640f48005048a28ac2d386270c8e056400c881b0c1a07c439d947700921e7432689191202549418a84451ce239bca3f85110ba6284a0f8c005048a056400c8a2b03e211142358ada848b05640028a2b0032091416383e51036191c25e827f03660dcc166815f2aaa26b44d482bd134909fe25e881b0c1a191c0d98412848b0b1c0ac84cb048a191c0028a2b0b4e189c00c881b0c1a14a413f833b059a246445789ad135626a44d2832785a60c9a294c4cb048a191c0028a2b0032206c306827f082714142d386270c9a117c48c83d905b73eec4f8427f877e0f9416687fd0f6e54941b482cb082643dc399873705b609fc676815d024657c40e044cb800a28ac00c82c7097b04bc09881291036191c16689ad08270f943db9525272a0da439987370e9a1d4c2fb833f19821fcc13f828925763ce485385e10d4e128a19dcaff0c99091619c82cb017e001451580191036091419d815f1bc60b1c25e898d15fe104a25ec0d7063616e219dc3e50f6e54949af8369093651dc39b839106760b34a8942458b4e189c0948131025e126c54282451595126e1f287b726be0da4b08446b8b4e1834282965b08bd07c640d87b72a4a1c94399873715b6169c313860d025e12ac28281f108d6193448c88f3120213e47ee843116e62dc4afc85d30cc111ae0d186270c1a12ac282864d08be24641c488f30ad51116098812f159d104e2d3860d0c4e193448d8875059612f214ac50517bd06ce16a83eb0f6e5494a85836328ee1ccc39b827f0bc219ba0acc0190366056414a84bb0032206c00283bf16064d7c5158445145e183426885a70c4e193448c88af120211ac2098a0a88d72e542358ba6888b0efc1f1861f2dea537c64081d0887b0f745e14295800a28ac5758a2f09a20a5215ec35117950a562d3860d0c9a24647dd8c51136d05660d98019000a0af40ac829488271e94098947e852b2f0414a4159800a28ac2d38627165a2684306864910ea246c0ac42bd8366006400282bd15d60a563068401154e2efc9f585a705290af600c881b000a0af42da8a2b017e104c1de935f02be1a3c6f144139456104c6f1812f136d104e0af8ced06d243a46f282cd1bc205d4ab38d40857b28ac4db89a113c21e2c62841b380320b2c25d415989a219320a9c79729c900660028019057a054c0c581b318421c94a44860d02b20d7c187c91911e616220d9c18b0c1a06cc1af89191f765af4187873b2a4a1602187cac509ae2b220d9c1590e762d7ca9283b320322ea20accb5f09ae2df20a9c00500320af40a9860d2912207ca3e954d0f3a28ac31385a70c9e246449088af109605641878b6c82b30f34505834f0365054e0ac82bd0032183400282c31456189c2d3864f123224847dd884b2d7a054ca5982c9156d054e31385a70c9e24647dd96bd1242212c40f83cd2966054c0af8e7b02622b4a1afc62712c1054e31385a70c9e246c47c8cc5157e2b341e2835f02a50c3e1a783cb036704c47f49018831718a434c415983660af400c860d000a3d240ac8ab10c4e169c327891912423eec42596bd151240643828aa282b306cc15e8019000a05640c5860d127e246c43a86151e922484425935927d603bc80c94b3189e)) (q (ReplayFast.packedGroup 6 0xcac29293550f2e04ac13c83c10e420b244db812f290e21fc43a806f28a2057c0f8937d19c62ad2037ce7700de39d2095c0ab13e615b407d8a1506564d5440e881b071628bc2b689f3079a521c7dd88cb10fe21d409780191e921e5c29285a70abe02ac32380d502be18cc7388e770c1e3ec4b458787025603bc0508949129614047338955125e108429d82210e2e458400b94f50ed64fa435786e70f5239cc20981ea87170cac32385a70abe05e456280d502be2b4c098834f1ce20c5473485d3119e0dd4570886f2d222afa195c81d079a006440d85a70abe191c2ff812f290e21fc7dd88751196188c195838b156a564c5ec438b81aa057c73885e10dee0e2ca1d831a8657022c06a86332b262e9c1958b5a8c672a641958aa28c470f342ff881d0032206c2d3926901de2e2c1a786470c4618c630585908c472f6406a8ba68b23521c440886f10fe23e42c844eb89d62cca2ffc0190b4e191c0bc8ae701aa2b4c098834f0bfe309454445ffa4d202dc0778ac502fa21c418a4221a08612b42ff937b0f2e458440894f50e6e08822c8c771029b1e742af86470d0a4f041a287810fda1fbc37b85e081f718c41e6814d290e3eec46584d72966273c2c89355059203ea2c8c2c90c450536318859126aa1b141af8921109652cc0a686328b2318c400c859106be246c4908875109618cc05b8ae72b262a22319d6510c632b6c0fa86990a4111160af84451cf5188e1ec94871f76246446581f50aea59ec26b8b5a8bcb03bc1ec86270abe07d409785e50f4641841a2879d25965aec81f456d805628aa295c8730c4500ae01583328a2f18b4838850710f9022e5ec8691156900ae01589f3187609ec4f0808b145d1036373874d0eb24b343414333815626da172c6f90fe90a9637393e882ab4fa4329402b945600ac4f980ab000a173436884bb054a0554306863104f600142e686d10daa5942152c0050b9a1b4425d815504862b6a0aac0050b9a1b445da8155136600142e686d10819031e1ec862d080d00ae515802b13e6031c40d84bb0da2150c2df83d90a3e1b4435a80d90b921c945998a5516ae2d6c5a685070c160cca07dca5502e62a62063c0c7005627cc07d85430b3a1b4466a82e516c503ee07d80c7005627cc28b852b0549145e07d80c7005627cc05585170ada150c26d860f0c79145e07d80c7005627cc152d4cd09b503ee2a193c90c4256bc1e180c7005627cc07d82a509b6167428b92a106ee042c0e080ad09ee066c39486330beb16ac50e451784a20a9426d85ad19aa2a0a152c60b04a333545ec40fbab5e18b440f86d101b216742e4872509b6179c30587910a0e2f22063c9f30056145c06385cd0da233545e140c7854a17d407d8293018e16c436740fb8a420f6407d8250854b1484152451793e6145cad7967b279218841e182510d864a841bb85cd021607340e085ab015a13dc0cd87290d9f33545d746c38a2e56bc128967b0bea16b40e645f599aa29d228bd5af2cf60a96368859d0399094666a8bbc818f14840e6402b93e602ac28b8ae9103605e43df95850d6a1ed412880d90da215b439287330b3a17242c884390d061bbc3f680c7068a150c1528ac5157e2b4c01594ad06290a963148acf15ae2aec5618507054a00aa28bc0ab15d202ac4f986cf0a861e5c28b82932b5e14ac56d86c32ca220cc2fa46cf815627cc56d86cf0db51b5636a88ca8db709ec36196510b3a232c36886d592ce4d6c4dc46d1ab0a207c3da825101b21ccc21c86830dde1faa367d3c90c420f0c56d859104f6594446588d312ce232436792a106ee173408581c1015a047427b819b00b655f43ce87b5149226e2367d6730e451b2640f86b48d8b183c54446c3879a2a243148cc88c63032c31846498c16136a07dc5ad01f516463058ae68adb19043da8b65052614642df86490ada1644809902509851b066118225844a56fa35fd53f16de0b349444139877a0ddc08584831d7a0e64166813889eb167c27a46bd903e0b5434087b707d604a4337859d1e551ae62cf90ee8d6b0ddc12886b501b21ccc21c44f58a264f1427a936e844b089446546b58b9a51e2112c62d0449035640f87bf01a914d609b883c88ef4d3c3d2896d108a0e1a058c1ab08ee0f140148fc92b8e14d40dc83ad01624c9a055c0ab13fd1ac686784972add07ce0f98eb28d4b5714b8646a380d24cfc0d346a1923615d22b8d4ed2ba513ce37894fc898313cc26643878c1e0684289859f070e13042b840ab965a02ac50a469b8c9624644b3934f17391a6630593551775097e310922f04be06fa34bc7970526174c20b84110fd51a4e2d685a70b622eec5d68293177d1a4662c8b628d1f2f34a8285f92a2d0b5e00c898881d70b5c08380eb23311a2e2748be28ce729f45338a5485030ecc140466180322a0a31eca99007a2ad2319c9df007a28a2203d69519923cf483b43f58f02101a12cc8c90c99092e3d2934f120a51fa04ed147027a492c59286450ffa06ac310824b139a02743038523016319ec62740ab93e627fc31e825906ee02ac05883f50976150c1e68a2f13420ed43198fb5149118ce3ce87a5173e282a317c3770bae1e5c62a93630fde1fd416c9602816319141bb8c4f0f2a571c31740ab82164e9439c80b1015617b48fe81d32bfe065212cc9ff0c7a0ddc1e683f504b2) (q (ReplayFast.packedGroup 6 0x86e3ae87590c29082e16287670eca1d4ca7787ec834f1e5c162810707da07c403b94f90415041e30e851d020e03ac0d3855a84170fb40e883ed0f2e07c416294d504164a240d394fb01d6004c03182bf0ea2568a105d4d507da07c430e935503eb02e47e085f9167107c630e8423023625642ad83212ae106c62fc82ff2b3a5502034c61d0846046c034855b0a364fa20d3d2890a920c420a9d6011235053e6db830f10ba212442040858fce2f6a03bc79707da06ac32185bf052603ac00094f9044235da034c423023640d4af5401180220064170806f01ca52243c482c30cc20a1452a80db14e5011600c82bc80230b8403782c505c201bc1618011008a0d8c034808d2bf61bdc285814f02a64f2426c95a724f2021403b89cf2cea06c475b805b034e3e9c1168f58834f17dc28586f70fc21f5424994f505fe1d1c36b93e8829f023428582c307da07c432195850b92053c7e0803108064f349f44069808a0044170806f058606ac32381a7000201a41e18153279217844e796751baa082c7d386ef0dce1f7c3b2843f062a07d2105c23304723d647a082f3203d01a60d380110c8e01a432185e12cea3c3a034c01105c201bc3c48d8d034e01141f681ab1f82075415a82af00d2315c54841a7808a0044170806f0dee01d603a89ce80ef0fb40d58c5727460ac203ac3ed0356363478b823304723b3475d82ad18ad01a612896cf1e0a178c787902912361fa477c887504ea3c5a022c01105c201bc1618045078655cc170806f0586004402293c9067257841d4815314560f0ca4483ed0356191c03a80010bc203440fd842b00ee01a415694dd2cc2103410d93a080ef191c2f080772d9e22ec99d8f7314a101d6170806f0586004402293c9067257841d48153078652241f681ab0dee142c03a87950f1e1cd43b489cf27d2069c64982ad0436598203ac3c30fda48ec09581fb29e253ec16c87352b1a1f02022cedb008a0234ae184490dee142c6f686b31e2e3aec11b868d00424aaa022cedb299a191c6c680451456189c03a85e106363c3a03ac6470dee3c5c11d8a4b0c9e246c43a841a808b363476d83ed0532190c0a78fc103aa0ad415c8ecd1e3e08bc02286bb0416248c496807504a23c1424687651e36325478b40758dee0caa008c2e100de0b0c03a83c302a61d9c3b1875d0022273cb3a95730fce0b8403783a92792054c1f6827900020e0c19480cd019e0abcb314383887e400433b81fb1b290ca6170806f2bc21f3c3ed87e702a628ac9e483ed06524a241c196d300c61b9418982391f4a3e4c2b78ea28627374c6b7856f1b8109e63f384a9094e4a24800838280230b840378075078655cc170806f00ea4f24161875d0ea21d8c3b383a902a652243238011139e09e43f8812b0ad509e69e487950ad500469e483392bc20ea40a983c30fb21784008923b04f2128c17f95b3036109e61f681ab25121064a7d82bf29ba4b34afb4077960e2c7403b8a4680eb1d8c170806f078201d416a83632bb2086422382c307da1d9c3ae95e9062609e4ab190f3056a4a24194c2ff1f810c4e194831320f611aa13cc6471496178413c431b8b4e0c6a20dc9bb1392263c62c897887831d8c170806f05860f040f883ed095e1d9c3ae841b08d6535405c84df26f64a247e082b5172112be170806f0c8e0f045158627299a5224525864f04ab24644b3825488d707440ea90dd26f5106e19081d526f600dc17f41f187da0234afd95c32c1a142c0ea82490bda17e40f843c185c201bc1f681ab0532190c0a78fc10ece1d8c3a8875d056a0abc20183c12ac6315c5c844038a12579a1e0c3c104a235fc77e8f011dfe3b0c84f8c94878317249ef43a985aa0fb40d583c307520e2e8508c7886e71f74188433987860334067950d0ae10cae20d85c9094a163c3f942e982d60ba2194c4a709461f9c3ec95408637167c2d28a76862b0334067923b2da60dd40fd42bd817e0af44c1427984a20ca213ac45d04e906d61dd860f036909d65238b0f162a564c546425593824d3c4e842518c8e48644e24221895e09d20face2f1f2e13b47d041f1806213720a9c3ed04aa4f24a7c95e104e901be0378988825719ec33b87c080df01bc1de812b10364d7c05589f30ada26dc097855f02be035c18d412b8ada169c03789f30156191c09581f50c16054c1ef85e501aa0a3c128415383ea182c307855f067207ac1658153154601dc55a41eb97b254c45d3412b80de0ef49c9806f015615b419c812a82a71e5c416837329920464866831105b20b3494394e10cee1f043f6412b95a601dc57640fb95122b9c62c8ac480df15b42af89f30156191c03780fb079a04ac40d881d147a2a0c06a815f14da52ec09b887f11023eec43a8845119607ac3cb815314aa4d5451983b51f62104c0778b0114a1054e3cb864701aa29b4a5d8fbb1196220442281370c4e0c541a2846b0df2054c3fa87ed14f216743ce857683d7068c313855f2cea29fc3058513099a117c2738c69118104ae07d806f0ada27cc0f5812b03e21e5c541953114da0d8ca128a330c1e0ed487784030b4a3ec453c80ef296a4df41e0867283e302ac2b6806f03d6191c06a881f0abe057c6178a6c8257157cb3a812a83d701bc0558a3c8257192453f40fb94e601be2b6855f13e602ac00c84b501f6206c50a83cd103a) (ReplayFast.packedGroup 6 0x441f693d114560ddc0288045186a1f5c3ca933100e21f0c00b878f0e6a53343148199149a04f4a7c8767057e3adc80080770b3e15944e48eef046e3b4203bced50c9e3c1c11b825480e300c403f921d2d8e3b547838eb3046e07ca022c05100220fb49e88a2b0c5216742ef85d7031e062490e94cd03a2075432780cd019e17dc038807d008a0922038c011031e177c1bb925d1e4e09541888a1d0fb21f74a7480f080a30b1400883ed27a228ac1bb8629186a533403b808b033e067407f810f028253e4009805104e601c476d8d8d1e1e3aecad282352d4d022e2ce85df0c9e095450e808b0fc63b6c6c6822f046a1b9c3778ecd1d764c24111408ba1e6558c9449001030501de00883ed27a228ac61a94cd06ee18a40d58077033e067407f810f060e0be40a094f900263f0413990c280ef16743ec87dd0c9e3b6c6c68f1704760952038c7510ec614c415f4069862200bc028c1fb253a04ac3f84045a9da03b2013c6951421004600882e1058601ba008c01105c201bc3238027000a0064022881b00a24ebc2fb878901aa0a1451e8107150201a453e8a6d0a0a52ec09b845f10fe167443a949100ed01a6013800500320114170806f0f120144540864701aa004451e8107103651dc3ce967514fe30745364051808a009c00c82e100a201ba022c02705c201bc03480710116167440f93af0bee5244022408b804e006403482850c52193c48d887526aa01da038c0270cc2009c0348071284a004400c8a3d06c60b54170806f07ce4d04439807794fa132452a4071804e0064002801104fe28f2034c027003200140088647097e01a406a96750c52193c48c8fbb147a29b4a5d8005150101a601380191506009c0028019097e59d4170806f004e00140088aeb0032193c48c8967147a0f74795949b02521e74242827e804f009c4c44047a7d2497c966402785c201bc075881b004e169c2d685b10f12011c9aa807101ca1bdc2858696808f1e2440d80470e760364515404780d22eea013c0eb10360044170806f0c8e1e24023935524d203bc03b8179004e022c40e83cf17b218c4515408b85c201bc32380110f124d5493480ef103601dc0bc802717762efcb3d843d0b21009e3168151011620740138baa811718b43c48647173a0f5409687a306a20b144814077a6aa18841e183ef0e76035406c93af28ee415c0af87b327d2530416291610dde1da4285858d011a17840df8e711b023c1c2698c5b15a1011e170806f01d6206c023807700e31e5c30e83ef0e764ebca3b807120ae17dc2fc87b327d253048b086ef0842156c27186ad023617f405c407785c201bc3c484bb01d5011e07d80eb05c201bc323804700ee20747a483cf14565af443f8fbb10ea232c04580d5058a59341fb407785c201bc07580fb008e191c0088789103602bc097807707de1cec06a947720ae057c3d993e91ce21f44ad685e080ef04bca66862d103601dc2008bbb01ea31644398877120221bc47d814d1fb902be170806f0f122efa023c7890abe14542008047103a022c4398fbb17ca3ebc0ff8160808f206c3c4851500ee56145dd8c5910e63eec5f28b9d06c6011c3de80af0fda0e4c081c6ef081903ee00882e100de1e24075881b02f21b141f7873b275e51dc82b86290bee17b43d993e929820b1424886ef0f2a1da4280850b0b1a0234326891b10ea03ec210855b030603bc56b8fb1150d03ae170806f01d6169c2d6810302764d5408c862d079e2d6c5eb83b302a20d045d3413b820603ac2d885ad0b4e04640b98aaf15520a4c55841198b6216b42d3801115ce2b841498ae8820701d434980eb82ae040c0b9862d00ea0b84037864701d604ec9aa9269034e182c5ec80d50231069e316817302760f3cb7493c513d63cac06181292bc254340b082d506c64e220b0cbab0a2a2ea209dc3cf1e920d04551938d156903ae081815700ea0b84037813b26aa03ac305811916b60b040a883b3139e2f5c1ac8c2881d70b840378157020604ec93483cf0c5a193c3c193c51e5624843ce80c30252212caf0950d02c256fc075413b879e05cc7a482eb15460f9c16a82c106c62a4c9a08359241d040e0ab80750c8e040c5e180d502762e749aa967b2dd104ee290813a8207055c03a81a726aa59ecb748102834f01d4290815707ba01d4170806f2dd2520c795879d025212145ce4103a4d2040c9e483dd05c201bc79593f9290604a4061879d2bc2004c501816187ce085c1a14157802226da08cc62d0c1659ec5ad8157174d041e1e783d514d503ae5a696e914a903965d6881d179d01463c4805080ef2ad440e8aa680eb0b843c4806e80d320745ec4051995e2a0a008c01105c201bca4487890975011e10c87950f1e31e492f93e90e6a4b32008c2e100de0b0c008801905c201bc3c4948914aa00641428a7301ca036c330401180220b84037879707da06ac162804706c607c40348943056a0abc62b805080d30b8403783ed03a20b84037801107da1e5c023836303e201dc162928129aa01a4075816100c601d4944805180a2273a03ac61d0ab204640fa406980220b8403783ed0f2e011c1b181f1058a4a043f387e900e9011e162879707da041c0d382d504325764034801329f207447e082730416086c17f81b10842011c3b1840d0f621fba023c2c50f2e130c3fa9015008d))))) (q (q (q (ReplayFast.packedGroup 6 0x15403b808f14564f4c06189f30646288a047c59f09a2023a03bc055145e007c4708a2b0b3e0fb43058077015e120c31580490d3501de7e4814306de01dc2f681092c7206ea05cc36f2c5d015600f8621005202e49e993d12c4e0e3c0df811d00aa529433884f88173007c5178a2b08da2854057c59f0c56182c01a83d121f641da047c62b0c1612644f94029ac6200a409e838d23f900a61f6824903aa03f401485f70b6901de7e4814308f5007e00f8077015e02ac04789df133e284c1db81a12a22208c5048ca905a602e2047c01f04b602bc03b801f1456277c3139695133e27bc1e68a67080e3744510859d0b4a140450d8c4f0cee13ca03bc07704b6007a03bc01f07e21914068808f145615d448c891b120221d4b03807701d5023e00f83f10c8a03b40ea8a2b0252023c2ba40ed954e034600f8a2b0aea246c43a80d12c0e0396a4480aa81a328ac2ba89211096034405583b118562a72068ca2b0aea248442580d10aba007c23c8aa281a328ac2ba89211096007c01a8a952b7e0f2c23c8a9e80ef07540948076815f522400fca271342007c057960710ea246c2ba8a2b294a2852057c0e5015603b407580af02864f54068879d145618ac2ba8ffd070d03b601a94a513f102be01a80af145503ae01a89f881cb0394a528a1681cb00d40728875123615d4515401f934203ac05580f9003e3022075c9a101da03ac1e8862b0c16333407a8dd081d700d407280eb10ea233448d857514560dfc34389d081db03b41e88c0f0c56182c01a89d5199a03c432880f587a218ac3fc83b50342182c60483fd0a4e232c46189670d1503c61e8826081db00d40728875119a03ac2ae8a0c81d700d450040e5ac0e280206ac36b276d03461b382b5067d033e9a78fb30ab903362cf85050956192c48c88f3120213f4a65947e818f0d1c29440b9aa22282492580c310460304a968725263e27ba057c627140211dc4fb408f9232240403bc1cf28fd01c632a956880d3497c3834051826e092a01ac2e1006a0ccc00880510c12033c03489e100e2004401a827d05c215b42cf89f307b200441bb807709ae232c7dd86bd2976282203bc55f2d5901a64f0807105c2004402880350ada27cc06780af2a7e5094a6481db014201a45e19531173901c6008813900a30b8401a89f307b200441bb856d0c4e01c430794cd1556044c3cb85d7299e5a4c2d281e300a2101c290405190460a3c0288ab480e30b8401a856d019e167c038801104fa289a038c07700e20b8401a89f307b200441bb856d0c4e023c2ce85a5015e044c61a819906fa15e4094879d038e441c7dd9633175d02be2cf8a26811f031c50a407785c200d42b68077011e167c1de801105aa3154513408f87be0b54170801106ee15b4313864f12324d04517407785c200d42b6801100ee167c35f81ea80ef0b8401a89f307b215b47958137141501c601a89f307b200441bb80710d7a0b8401a80110ada01dc2d2859f16b6044c0578c3480ef01c403b803513e6136c5a9407785aa0b840088377006a15b41de8c5500ee15d45ad407787be0b5448c934116c501c6170803513e600442b6807704fa01c40e6407785c200d42b6855f002203340478f490172044c2eb8c3506fa1e7403b85a5015f15e44ed407785c200d42b686270abe193c0578076817302e487740cd85c200d44f983d90ada157c00886bf01c902e62af80cd0171033e01a81cd13e5022e30494cc80d3135c44f8280806b004401a82c518690146a988aa2806b00d44db806900221824008806901d60344008806901aa022c51580cf00a103460348011027203540458a2b01a203ae40f8cdf275d033e067859f03d503465ce83d52a6204dc5fe8bbc811701a4028808b0022042c62088cb1f763ebc09484ce819f0ecc877408b802201a409c8a1480a301a400880cf011628ac06a80d1079e03ac0288f2b026e275a075c3cf019e03965a69531026e02e479540d180d2004409c89d88117004403480d513ae0044034810b25420ddc09c808b13b21734ac283c3058a03949e486212ba607041cc83a1015a047427b965d0336016415f875101a21cd2072c0e5082a2d62072c91912425b5c1a6949515e5035608583c303520b541f3838b14d1033e3058b5a819b167ca988b4881732d742cf8b60815f0f3c00883770c5a246448d8fbb10ea071c8f58fb0811f2d1c5aa40778c5a193c3c1891915662f8455240518b3a277c2cf85ab06ee28ac02889da80d3278403b89a1299a01a41dd878921de2852045c3772b0a17343da904f0e7e1cf4a6384392bba1fc2034c06900ef00d44db40699342289c03b94cd0b3e1e2400883bb0c5a28545178a2b079e01a45058115044a194203bc515144e167c51540718b3e2d6a034c7bd0ac10146ac287b5209e5474a634045826e11f201ad48907da0b84008804524d64e940858fd327a217b40478fc1218e446401a967106ee5a040cf87d90fba177c7748ebb1e2e43cc99d929b1df10116008804505aa050c2198361028e3f249ea85f7019a132c0cc819501da092401787c6808b0b14008805100ee01141f693d114560ddc61a80690f2a01c49988edb1e1e3aec2cf89c9046e08a478b82831d9901de07f810f011501c6170801107da4f4461a804500a20ddc3ca87d7266201c403b80ff01170604124407785c2) (ReplayFast.packedGroup 6 0x538a082cefb0ea61d9400e81048217080c4e7405583521ff4170805480d3272c0348490820f3d140838f46803b0f14808821f003a470c33f86770bda1e6c1ff81910fd50426a968055989e0fc48a3867b061a01541d683c5059d041e2ef851082030b4c13281dd04060d24656886081f3183c2d380f881ff0914b0340fd869203ee1ec85b881f304c407940f5851651f2078c55f0b3e5abc5d3841316550356313864d12323eeca5d8b9b01aa2da2076d4bb0392032c5b640db95b603d45448ae5158a0e0456940d58c1a0a52067c1dd17e500f601e9172819b0b0c00f409381261392062c6370f2100ae2af802a81370efc12f408f8cee031203bc167002101be170806e80e30b842b6401982ce0062028c48b19710096012809a803f007c4f040398c5a036c517401f803e00e404796e70f1a1e4c06780510c1e529c03b8c9b1876031451580711416134429a4077811e0de401c824d0f3a033c028860f003e1754a538a2f07ba526cb50896b12ce140443a852b036a5b240fc8a2280a70b344c74039943a023c1668035003e023c4ff85d7105a0de44e7803903ba0cbc7a08a0b0b4a0fec5154051811e007ca5389a0803f27845138051011e00d41bc824d2dce177c41686f703ca1a9c354801f077e305c1638e8700ee04ac1fc8053139d007e028808f006a0de4126879d003e26dc4d089ff07760334b03859f10e628ac4b38c3b293628ba066c60b01f20332028c5f5011e007c06a8483105a0f7c60b80ed136e28bc0288a0a81ab023c41680d501db28ac2e68f0e81ab00d42ba891b10ea2684b0389fe819b18b40a9864e8133080c797408f942a02640478b590b3200d487d80cd079e41aa066c01f158a026607680cd0c5a183404780d50132234a06acc41019b03b4066801f01e2062c26b837f0aba2afc569814b0f7a035456440f586a60d1c55c40f1803e00d44d540ed811e288a075c3cd1591033651580cf0c5a033407583b3006a011664d804513fd03ae06780cd01da28ac30680f101d6183408f8b7a81e300d407880f5103e4e34a3b879d164e2e9a07ac60d0c5a068c289859f103e32a460640f18c1a0f3c31683b320ee167c5ca40ed819e023c5e9808f2c9e2f44075c3b30d71033651580cf011e00d4b358a2f01d60ecc4ff89f321de033446582c506fe273a075c3b309ae43bc06688ca81a32b34063c1dd157d023e50a89e1019e00d404789ff018e28ac3da881f0a2a1f1408889f2818f18b41d980c7193601160228a0a818f0ecc30986b9144d023e06780d1006a031c5158a2f011e0434aed951f07f61e043fc83cf0c5a068c1d989ff1416157416983471196233445f847d2bae259c455826704d204cc09a872d14920bbc3d081de811f184c1e783b32b7e377404788ca818f033c0688a2f01d6045c1e795bf1196234c7dd89671192031c2a585e281d7289c3fc83cf0c5a068c30584f481a3007c075803501ae426c06883c707de1ff440f938d28ee329c3be916a81d7285406889a1019e03ac0768c9b103e384c0658a0b13e609dc28a8a2a81db207c70980cb144e200cb03887513e6233448d938d0aba15d40b040eb806a27fa068c0d11429036e4398875011e5ae2068c9e11342033c1e786c1145d033e00f89b6819b3eec4b380c7842657ba022c3470089023e7dd89670479007e013801f011e02e62eb8379015d023e01383f10c8a007c0478c39004e00d41e3808f003e031cb1380b917f1031e925802681730fc43fe81ab1936431461040af989e207c65e408fa912009a02ac14305bd009e02a84d100aa007c0138a2b0c860514897879d0b8214642c9842f145e18ac9e980c327a223841e4880b12de211c27f872f0b8627b202ac01f004e28ac0a2805480e34fa404740558356187428c864309421c5c25683a6804f28bc013801f294e00d44ff8a15021a175c05c81bd075e031c505403d8bae043430f90ff0aaa1e4cb55402780aa009c01e850513b900f606680af0342015405f8035007a01c405284b880e327ec1f18379105a0b1c166958b00e20e442bd403d819a02bc01380550a0a00d44fd8a110776189c01e89ed058a271c1a9837f0aae575c46588cd09d2259c9ed856314910336013805509dd02be02a80270a0a2672013c9e1019a068401383e306f220b416382cd2b1602ac1c880af0af60342038ca0700e227b2013c627019a183c02a8651123621d401393eb01b62892066c0cd00aa2aac55380db156903361f18379105a0b1c166958b01560e442bd821d15462a742978a9280ab01544f04091942a033c5054055806a015406683e3003e187401a8379105a0b1c166958b01560e446ce821d01220684068ca0b00e227ca048c0911326263c4cb896b03ba1a8c32a927f197d033650080af87c60de441682c7059a562c4fa89d107223674506821d0a5d015650a8a2f003e187401a89ff019e015204ec507140901562eb8a0b02863f241b7803d0bee01544f940918bae4d3c4cb81431f920dbc2fb805503dd023e2ea809080ab067417b805480ef020c37d82632012129202ac2490202066200fc0af003e015404e951100ee2dec5ad83b70482023a057c09d006a2e52047cbbb011e2e9a04ec01f00aa2c945159147005204a492580c30c4e182c0668a22811f0d1c40f84c480ef522402a40298052027202aca27145e)) (q (ReplayFast.packedGroup 6 0x2b4059809b0c42091cb6a8a2b245e0b34505834501de273c098832710da05f2059c01d00d202844c480ad09760f8c31489f313425a545e3854b016628ac32183171416551c07940b3803a18a40568bc70a961bdc28093e110e6259c00c84bb1036157c07c8a0b06d202cc5138539145e1e041ed958681671bdc2e9841708223122056c0190b5a02e430e8a268143007425d83e313e6206c1bc958b07220b342bd821d139e54645054069803a27cc4db809d11023eec437891900d202844c4801907b2007425d8621017202d4280854b015a28ac18b8a0b069604b4064817f144e01ac20240ad803a1bdc31080b909760efc314855f025e030407780f70382289c05980ad0ba60acc20b801323ba10ecb6e40c1803a12ec40d8dc90f46282c1ab8365139d02d631480b50c9902e62ce85b10b5a169c50e8a271456142cae68417279a1e340aa95f8816b179c517872f0189028600e89f309760b8440d939106f2529c1ef82cd1416273c229951880d3007404e8fbb097601a41658a230a562782034c01d013a21fc43a89a127c22624b038a270bae5a540db80a12db203bc7dd89190c5202e432680b500d2150a05cc5012c16152a05ac01d013a21fc43a89a127c22624b4a81b701425b6407783b91f76246444088b313e626dc1ec81a30c5219342ce801d13e612ec170881b06f201a45158297141602d43f787f30f021be499f83f9139e04041a480f10406278c4028f4b0e963d1205ac01d141627cc25d879d01e20c62034c01d09760de42ce82e11036157c2d28a1d0dee5b9c2858069240e582c3cd409d936e0e6ca188055819627ca029c05702b9007600e82cb003a30ec5158055103654b438280c10e4a51f43ce82410172059c00c80b5013a014c4c8409d80aa313c38e85a702ce189c377881b003a30ec07a864520de1c14060873328fa1b2c1208bc701f2140404e969908320b34ae740b980aa1c1440d80c10e4a51f43ce952d003a090405c89911326014e4cb80c700a502e600e8c3b1456262402a881b2a5a1c1438a8c4f0dde51f43ce8645003a0f9417083790172535c8a382cd001204a40fb80ff00be2722063c15901e102be06389a680ab02bc00e82cd00a902be00e82c7015d02d64f3897d01f2264a057c01d187628ac16689b713e601864e780fd1415015600e808f10364e34014c7b706d20f9424d935f2a263eda00ec01d03d2285400e881b131226dc00c802913e64eeca3b938d00aa28aa014c355067641c44f0887f016e21d49f089a0803b00741628028809310fc9ae867f07e500a650a89f30762007440d837b0df2012401480f50e0a1c5403082c914560f345058a1d13c20b4c1a3843104ca0fdc66d8cd9211d018662786f906f6177c0418069015e0182024c7b51b4500a650a881b0052326c0244029803a1be41bd8029145600741bd881b0df2167405a40299456033c06885d700510346515881b0169033e40d85df016b1fcc02ac79d14162c9c4db401d803a09ec28a82ce803b206c00e8c9b271a5534024c0d10b3a177c014c9f3136e28743098516803b007401480491386015450540698cee142c2ef84f280ab206c060872528fa1e74a9689e904060a9c078404994560b8440d80b5058651dc39d93af13961e743d685ed00d100a64e780490052282c40d947d0f3a54b413789f324920a8a024ca2b10360154a9e80488053007451582e110361884014805501aa0b0ca3b873b275e272c3ce87ad00d317e49f4854d00d21bbc3b4850b26ba273c06793751415033e56b80cf1585035600e86210052015405aca2b173a270c5ba80fd15b5015600e8a2b05c2206c02482c328ee1cec9d789cb0f3a1eb42fc93e90a9a01a437787690a164d7402a8abf164e2c2a02ac0d5158a033c570404981da26da00ec055003a28ac313881b016a54b4a3e80f50f3a01242ce85a50b3e036c62786ef07e219145078a13015e1074b2184a481b7206ca3e879d04de282c4e789f308264f9407840499556036c024864d123222bc4f48a0b138603c61a4835c81b72aac13784d10c9a248442581e7141502d640d80b5058651dc3ce80db01aa2e749ba89c2816b26dc07680b5138603f450140b595ea2da41a480b481db0b844f989cf14160a8407d40d5964e282a02aca2b1036326c068859d00a90346a928733193a0dbc3db83eb271a181433786ef05b9015640d964f2a9a4e34313805509a2193448c89211f76212c06883b1079e072406583f706a62be2068c6270c9a24647dd813e80ab2afc56484d10c9a248442589af07620d4c43d401d835228ac3fe82e110360074084859f0b3a206c02a82c328ee4ebc3ce85f714160b4c068963f164e0352068cadb05c22b140688ae7190e1e0487f405594160b3c4db8055016a03561a48b10816b2dd407d8b1080ab52ec7dd88cb07624044078401d9456206c00e948928ee1e7402a804914162c9c57f40559416273c1a482d30c4e58fcb34864d123224847dd884b29762b6c1d895de803b28ac02a801d09a2189c05a8a0b0216273c170881b0c8e0d2408281070f3a087c22986e72bf90076268801c816b02d4564864d01aa0f3c48c8fbb01d9041631380fb06ba59a412c88b6803b01545158627003a02d432682db123100764e780d7059e0b8440d8647078a04142ef81910fd214440dc801d051a) (q (ReplayFast.packedGroup 6 0x8ac70c409d813a353c1168d4c813b08e42de409b81363d441158f36813708e41198f28813308b46cc4097890e487204ac5ef253102462a480e28037441400d842a811f12f48768a64811715942b38ea680f30e3ca9c406f80de160c3dd8c4280ef505402340759ce605a471f407382f639c2038c58900e205a40bb8e7080e336040b68d6480df160c03784630896370a037cdb908ae3dea034c5f124610186410935680ab168c1aa80f71715012636e8d6502ea38c2023cc4b17de05a46334045892a424a01ec4651fe6235a01ccf070ace3bba002c0050b6500d600285b680571ffc4008682804f59341a88a02803b134c9814019803220bc008401993fe004400c83e1002225a42ee861b014e20ac013857f0cce17dc286803d081e285400e855f0056282c01a8a1d144e288c4db87a5026e163499d84091d290076008882b004e15fc2fb85dd0cce143401e840f0abe0dbc00e8035943a289c51184090b4210c47bc402b975601cc57640298f621dfa013c5db00f1007e1bd82e4803b10fc3638048803300641818010803300444db882b0bba439c2bf8667143a17dc06b80550a1a00f45118a27081e10242d08e22802328b4002c01d000a00a401a400593fe0064013802b0022183c2ce8005003a26242d385ad0b624f845158a27143a21dc28c95cd115a1e0401c826b0a9e26da008c02b004e00642ce8011003e28cc2d385ad0b6228ac5578aa9082e57343c9878d0a161cd49e680472bf100ae01382d68033007401380190c5601a4307864f123621d49f089888033018401580270032183c002801d17862a0c2b98baa8057018400e802b0c56009c03480450c1e18ac00e864f123621d49f08a7280d300444d0404587a23322015c019004e001400e898b142e00ac65580688057001400e898b02e626e200cc02b00230114008807713fd00460378045002217ac46988c9003201c400e80ad0a96311450e4071808a01bc00e80710c5617ac46988c90b0a289a038c3550c52001400e8bd92d3a1612037c675003d0186163801e808b009c4c440298586007a013c01f003a033200fc9f3003e004401480ab004e007402289a0804f007c013802907c600640b3801107b61fe405582e103560074310809b016e0efc7fb8a2b00de0974a8085a70bf64d6c4b5897111920d7c2f185e90a02152c4f0950710be025c1684027803e004401480ab003a4d6c4b9884b0bd6285200fc989003a007c1658027142a262401480ab002201d400e801f0a861c8403089a100e22fd40488a1d07d21a3a030c0610a8501d600e96950c560254038c3b107b641aa030c9a1144e00740304027805201c4002801d0596009c4c4407180e201d44c440718022285417e8a2280df0f8c31083bf1ff248bc48b86b080c301bcb034045896e4f82015c005156900a64db801113e6007466a4011945e001600280e5003a00a401a82c3008a01c44f980290056007401a8011016e0f342a1862704f62a24664827d16a1011600e89f3103e0b8a015c9f3003a26dc1218a22805327fc002c81f003a01140458355000a1454a3b8a2b1db6169c1e94005808a059c0f4808b000a00a400e804504de00ac66288cd11a621d446493e1011e2a24558862d0a3e028c030408b903e007402281670052022c28a9489271a1114515408b903e00740228167005207a4045408f803a16ec5444045808a07a4022801d003e207c382948928fa0b24038879d003a27cc50581d9139d01164c489b7003a207c00f82c301ae01547094005811e00140388045136e007400f862d01322622022c00500e202dc2a189b70c4e007400c83b105c201144c4409987620d542dd847d053a28aa002c2e1003a026432087b504f6001400f8621103e03649dc838f122e0ffc24b90cf0246039c2ca859b0b92242204cca2b00e2007404c801f003a26242dd89b6813301c451580b70c4e593c16183b1003a1344015906c811f07a41f8864505c21ff400e801f04da02c2045c0d71c2627a40658ada80eb007405b801e80e300a450a406f90ea1a82002c01d000a09ec00f4061803a16145738587174d00ae1e780ea80530b2c1638029187628ac1df83e5059a209c03780e90056006431080a12c4655544ff89f3003a018405789a5013226b2015c02b131100a6014802b03d100a60158c3b011e01bc413801d14560b34163802901ae057c7098e7b266a04bc0988acb19562a12037c01d059600d2015c01d0596007a00ec01d097602cc4db802b003a12ea015c81b016a01d413d82c3145627cc037802b07b209f41bb8a270b3e01c4aca879d0a961bdca624075816a206c008827d0d9228ac0158a270b3e01d44f99477271a1e740d98a0a80eb01c405a80110d9228ac13e8a27005618b41ec81c71102211426684eb13c101c605a80110d9228ac13e8a270a26167c01586130c5a068c326845f12320e247dd8901118613040e2402b825204dc3408a0a803b02d403a878900e20ef400e802b103601bc3178a270a26167c04586270156027443f8fbb11f2246432685010a96093c37b96e70bbe0fd42084075816a0dc403a40b5803a27fa059c01d103654b40554069a7ae28aa00ec01d09760b1c03440ad8dee142c20284170ba60acc24f805b023a41d42e5960a814343c49a181c080d300744f984bb103601a405089890032) (ReplayFast.packedGroup 6 0x420e4d2230021071e8c78010838b441400841c383ae00420e0c63b002106fe32b8010837b171c00841bb8b8a00420dcc617002106de31f8010836b143400841b38cce00420d8c6650021069e33180108347197400841a18cb200420cdc61b0021065e30c801081f7177400840c18b9e0042052c0a5133100ce00885fb0be6000c3318603075618040a6818280331adcaa740038022000c00c85dd0b9e048404f8c4c8057176400840038032000c1d28bed002217742e795f5002254cc2ec85c50a1a00ac96e80c0803300442f981bf003220bc9aa85c50bb20074286802b00660b24af89629018311040494033802220bc0468c8f17e2045464b40198022173c00885d9002217cc1ff865d0032125c2e28441002217cc0df801d07fe00cc32e8019219e125ca998099012620041cf83a50c021f443f486ed067a023c06040018022000440d8c60818333745fb80fb19ad023e060808e819f12940674195905600420c9c7b12c41027607a8d6a80e701ac04e816f00e5064628985a3040104960928442831f57d48be418d938e03344e4406180c25baa065ca23134202944f0406580ca2fac00840658022143451189f3029a140431b80cb095641c4441884709f603540328a2a831739b4075ce7301f239aa013d64d004d030607580c083131d9404941878c32475a0bfc17f1dbd061618f80168307206c32d820e82ff35fc07d8eea82af16042a0867702ae0034221417d9af604346c1417b9ac203f46ad41799c7638fc0718d5882ef05e40bb810f021a36ba0bccf5f1b5a04547b641779b52038c7b14173821e3b8a0b8ce9f021e3a4a033c067087d05b63f4837282c303ec74b41599d0235c41158e8880c301843f582fb025616020abc679084212ca09ec13d1afd05566c081011af9054e0b3809e828b360c0a28d80829f053c0a98ee301ea3bba0a9c10d01fa3b72064c5ed0bde03220a8ced11d9e03e476b414f9dd63b7c07c8efc829b143c008414b829605342b4856f1c4905367018e008297389c71685671c09051e7688ed301fe35e2060c08f01822c141a58afc818343b40604145822635ea0a1c1431bfa37e407b8df28287050c6f880f91bed050e08081131bdd05066dd80f51b8d04fe7c28f8f01f6373209ecefd022a3b7a049c0931af6360c07c8d7c82733b9477a80f91e25049e094803b090104266b280df8ade35f2049c0931dc603ec7774093820e045476e404381be010c04940f18cee465206bc0070855030e2e785d926f102766bc8ed502e239a204cc13b00220b2c16382cd013208fc8328815139e1d343a980f105764e3c06180d7085a43f404e40f193c2268400880bf14460444052806501e228ac06a8df48133026451740c38022143430c883105960b34046943d0cca199c034847f0ba2401438e9094813b01bc9448d51238a027204cc2c713e6030c31c83dd0386026409d82cb058e288c4f0842d0211030e04c813b05960b1c4f989b707b60044a5480c31446278431a81098e5e044425840998276004441882cb058e0b3430c82bb0a1a199400890bf002218ec51585f9027202340848127027a25dc4d489a5021601b406a872f027e4aecb7192050132375a09fc0110b9e370209ec08d002218ec51580d713e604f44bd89bb025e0354065806d1a964cec6a9413d931204f4515412793be26d44f7813d13090426008863b1456042428989b7024e27cc4c4813d825e04f2093c0110c7628ac312897b13a604bc06a8127039504f613281cb110a0aa209dd0e7002104e69449245288e401200cc61b00324d9c51541358d9a5ada099c0cd02223b7a01cc011030e064c0c68cbb21ce00e2096c66b26cd04a60948eef1e0e03dc77140399056048c90e8a2b17121f243e982fb00720134094c1290202044c76e41299dda03e47704123a6ce17bc33593491261047e31d8593086e17bc331411d8c2e587a05cc5f1017100e601c8e72806b112401a411b88e6287208cc4751439045e2338a1c822b11a450e411388ca2872088c5031439043e2318a1c821b118450e410b8b522872084c5a11439041e22e8a1c820b116c50e410188b2287207fc457143903f622a8a1c81f7114450e40f9889e287207bc44d143903d62258a1c81e711c450e40e388de2872045c08b01c5034616a80d0816b1adc05a40f180ca0812048c185012103b62c58488808b1a7402240eb86b20d541a78afa811f12f40478a4481d3186c8c7802d12c502a634e858080cb004405485c510421ed49a980a70cd60194873890881cb16bc50e408b81163a8c2b78fa481c73a6c7c985691f35029e31d80a6803719a400d40dba87e265206cc0572aae472c0ae4071832e01c2051c0a3143903562188a1c8147028c9e18da908ae3d72068c3632d9901b60368a1c80df128c0378a1c819f053c50e40cd88122872064c2f10fe5031e2e281e0818b10fc33f867d088200340078c0480e301c44c440498dba0ba40244027804e270a02ac9a5139226fc02a89c281830d445c040b98bf2198a05bc4291eaa109a05ad1b3046224da059c5c7032d01768a3805d249502b60568988816339b40b48e38815f048429e934a815b04840b140ab840e154c01d8fbe814f239433140a39ebe3d9c2288dac8143089c21a402b8dce1bbc015403d8a5a00f204cc0991b49027604e8d571c3a)))) (q (q (ReplayFast.packedGroup 6 0x30497681bb01f6098c022805503920c848d780d080ab068c01580c121821fb4ae28fc6808b0ad40ee401181f606ec0228011036e015403dc32103a607541f695c480ab030401581410089004602281b700aa00ac060801080ab00ac06087e300f64132008c011006206dc1f481d503ae4bb404882112b8900469bc842701c2079c0084037806e00ec0e3404581fa00ac06092ed013203ec0ca806900aa1f743e880452cfa41348a8816d0df2051c01b8197011e06c427085f70efe0a9202ac19501e203ec07e802b00aa00c401d8089131101560ca80f101f602640dd8a2b01fa00ac060842b1f8e4de421386770cf21fb43b481d102561d041f382c5056e55e40468055022d03c60dd80fb19da00ac060967d25da06ec07d809101e2421c13140478056030497681bb01f6450402381ab02be0e541d1830b18ce312c64282091915014e1388988808f06b40d5802b01824bb40dd80fb008e33b4029815d2cfa109c0318263036a0242023c1df01f645041ce83a3005603046b1833d0fa21f3436981052356011c4c44105800e085c2159379084e19e43a081b50ed103f60dd80c10056035a04ec09d1d2205846b6409d813a03fc0878e8e804b14cc01240f99abe35840808d5a814335bc6b481131ae10226050808881e333b40af833701a33f1c3f640a181422c4c0b4817501fe3a2a02ac98900da0152061cd7101fa35b2050c089020a2c4c0b58d7101fa35aa048c1bb0121022607880891cbe03fc731409181f62624060813f028a012c06881c701420d8c04881352266030c036815301e1030e060813f028a012c06881c701f602841b48a2b0186049a068c13f2266051405080c101f60da4515833106c64bb401b81e701a22e4402a40d197222942050c0c101f604fc0a2804b25da034401b821503ce10ac51581550cf619dc33c857d032a026414483370142015452840d1818203ec09f8145009644cc0e380c3131259fc0a98178818706540348197007e138467680c2812303ec0ca80c1027e1da406184d501f1012e976809100960f0c068415586c60c42076c607236a03b43f6408981e202240718e5a828b06ec09f80c101f60c840af8141807e109a09fd0ab264201ba093c9c9138606340c8898e806b00d40b8811501c63a4204ec09d1ad1048e09e80e302e5047607f81071d3d045e6bf810d9b0603f46be41059b5a36ac07e8dae81f333b4073c1b7036102de2b78dbe80f7065c0d84051800606840df92dd0076152426984c700a201ec33d80b701ce06f429140f78d3a03040da842481eb06840df8427084a002433d8679180612cc03d40b78076039c4b1969a815708340e080f5016e00240038443060219dc212853f015503d60ab905c81af110421f867701ad03c60bd8d5c816b02d46e381011bb102d608280f31f35025609f8141021e03fc7be4089820e03f46ae40838afa01ea03fce3f1c7203e471b407d86da0c8200dc145003604540798ee080f7060c30381a700070e5c001405f9cde017c73640778fba1bbc8f0405f81ea39aa02cc077131100d66b68d69021a35c200dc0350289006600c801a807b33b403840359e0e045c771402f82aa03cc0838eec804704445114021a43e067a00cc0191ee203dc7b14019885e03e40d24005838206f40f08019000a020c03e81bd0852109c078811c8037006c7b54019800a00641bd8083037a065409187f30b1e04a200cc6f9000b006400281f0803300640de81c100ae016c03d81ef0bde069c0fa812880373d740898f68800b006401c81bd02ce006c03f802d000a00847268e4b1ca249cc0898e528043157c0108ecf007a3b52010ced724e63b42002c1bd0072006c016819900fe0fec01780190abe059c01090010b1e49cc011803500b2022402f92b1111a403c783852d00090226173803d046e420c44688bd1d8a07cc00b4059806a3b8c770840b030a3afa01ace3f1c7a044c71b40238046390c72381131c89008e7568eb5007a3aca010c765007201fc0de8126803705340444019838206f400c81c505ea4a2a00cc03100321aac192801a803319b475780190cda00e47684019808a19b47778021008a07040de866d006200e42af81670d1a08dc02c9523289606642478035012a242c0118935003207da02cc68d037a19b40c081ef012a4a2c02c8e6d016a3b02010c045037a19b401881671f2607e472e818103de3a6404a848f251600747e380591bee3e540108f4e83f306f433680451f2608dc018803901de420ca91902d27fd07de7a88e491e52420c483803483eb1f2c2cb41a59ec204047ae402180420c740d241f3863e0d6a0f8c1bd030f06540d9411d83e214640c0811c8023061c008418383060042030c061002102ce059801080cf019c00840c381860042091c1230021047e08f801083e35bcc008412d825a00420f7c9310021047608e801081d303a400840d981b20042063c0c70021013e027801083db401400840b9817200420f5c9530021029e0538010816f02dc00840ab81560042057c0af0021006e00d801080d301a40084095812a00420f4c57f0021079e196801083cb07b400841e3840a0042070c0e1002100fe01f801083c3197c00841df8d3e00420eeca4f0021076e48a801083b3528400841d7a38200420e8d1870021073e9a98010839b23dc00841cba69a) (ReplayFast.packedGroup 6 0x109a006c7eb205e0dec1bb80070076456c06a800d002e00540798f951e6a39747a7868919fe500200acd9301f200546e240179cbe3cdc7cc801585da26fa006c09b0019004e106902f02ce1f2490f86a70536480421481d9002a034c0b2814b01161b94009810702020c4a009c08b0026370472e8df71d3208e40214013816a03cc2b48d6a802300e40ca8003036a1fd4008803126e50046002921d0251003e51180a513b100160e0819503960654027813b07f606f4002804d209a40bc14d8427084a007c003867704462e444e74005800a065409d81bd039e0044007819c802306f40098005019e065409d8149002d001600981bd02760044002401d832a1be43f99051019e40bc13182c5235d005e221919b0cfe19dc0648377018d004e0de81950eca06ca008c42f0251003e1bb81c103d206f40e5811f025a02cc3dc8124801300040d94003830e00060158009000600043f4914b001d002600087e90056452c00480fd021a03fc0718eee801b30046c9400981f62624060802b00021f9c001914b037603ec006803b085619dc0098067000600043f4802b00220022009c04b008d0046001800100561f5400b81bb145615bc0988dbf00da282c1b689ce801b000c00087e9005605e400180010fce1f543f4802b0376030400887691456004c048800d00460b1404296190855004e06b80128023030401593790046001c00180010faa1fa40dd8011003a0e1422080128047000c00087e9005606ec07d807d01210076060802b006e4de2009c017001205a405b4011818200ac976800300021f843f4837502aa0244060802b1f1a000c0dd8e6f007e0152007c13d024605f2006c00300021fa401581bb01f6493c048400980220102001c02b037603ec06081bf0342000c0048097036a110400380c5035e06a40d680592bea004a004c0010fd200ac07d8009001a024c8a08050801b000401580fb018202341ba8026801300043ea80170fc21fa401581bb01f60304004800d011a089c12b8a2b036a013409c807f0ed6003c2b780ea801f3abc0128edc801b002400087d5002e1fa401581bb01f628ac08489890162041c03a400980021fa401581bb01f603040248093001206840df832102be10ac21381ab0cf6131c0414009837628ac060802b00021fa40248093003a071c97680fb06c60db41988b9101aa014c71c4001800206d40078001032e00343f181bb004603ec00480e702bd002600686f9004600b40318009001a1f443ee800127ee1d6415580810052040a016c009001a1f8c01187d10fba0004060802d032615f40cb86e7054a194c144402d801200343e887dd000203041cc802d0afa00343e88001032e002437382a50ca601da016c77f0eb20202013c49722f9008e0068045005600240dd800d2dc6028c04e816f0fa2025406f8a2a801b0024015800d00de4c8401a805d001f03ec4c4400d801a016c007400d81f600acab68001001207b40ca80688003002401581bb01f62624006802d004600040d08027012e01760bb816f02fa35fa000c00d0376025c02e81bf000200b4011800d01f6262401581bb01820314645816f17dd01760ca80e7005a008c01581bb001a03ec4c4935d1fd60cfc02ac305145500060158003000100b601593210019009e01581bb001a3fac3e8833f1fce486c07d8989013203040cd95f5004e1b72011c1bb004600acb71800c80470034004802b037603040118035037e06840018c670189008e00681bb012d0036015800d0046002402f80fb131206ec02a805d00f600b451580c1025e2b9c0c88a88805b01ec02e802d0fa2008c07d898900120304047807901121514090408f837628aa03dc1bb145601ec044c02d0056026400480fb13120034044802701450226022802c80f703ec4c4812f004601ec0db8c3c80f700ac060807b15cd017601687e3001a03ec4c4802b037603040f28a2b025e2b9c02e807b819a2b9202ec02d0fc600340f280fb131206ec515812f15ca00243e881bb145601e407787e303ca03040978ae70a261b64015859d0c2214dc47e88ef00ba01ac088811880f301e42b78f5d02d6395203ccf6502d6396202ec0a3012a05bc2b7811a80ab00340048099005606ec0608055176604cc5dc405581f6008c02a8099131204c40db8c3d1739015607d8989013201540978ada80ab02640dd8bbe805b0034007c0090056053a006c02301f62624004802b0eca024c0a8800d00fe05ac0c5400d805603ec04680c12a66063c016800d001e02f40744023801200ac0118189009300ac0dd80fb210e023400580d9058a1a92022c0fb00565c2a011c0fb001200ac011808d0df2053a011c02b00460112023c32102be079483d4045805600240bf40278df2009a020c0c31ad5004608e8e9b01c63a5a004c047005606ec07d80c1002201440048041036a262402680488083000c0d081bf19da10ac213867b098e0102004c011000606840df81a3008e00ac0dd80c100120fa40ea804501ea131c0764045805603da004c011037e00ac0dd80fb0182002403d967c801303ec0158011037e0154060801d01ba4bb404c81bb008a01e402e8009000e0c845cc405d802206840d1802b037603ec060842b1f8e109c3f684c7025613c48a3805d050d01e67e081dd00f20b3a02ac0310a8d011600881a30056)) (q (ReplayFast.packedGroup 4 0x6540ed4007829a000c3b280990ece001c046914904a60b1416486a50002000c0a681b5053e00140db8989034e074c0eb81c30372015c678839907d20134043830b064203249a481430032003c1aa80da800f00040a68005093a1d4c00181b51312360408580e51456001c06582c30592273c51389f3145e154439790ad0022282a003c14d036a00140d58765093a1d7c00189891b02042c5158753000e02ec05f828d05220b0c16490bd2ad642b44e78a0b13e60034517401184063692006c2030e5e3692005c3970065001e6a48d4717ce04040898d450156350a002c001000e00140a687650035001e001814d036a00144c4800d000e109c060800b0ece0732005ca2b041a042c0178f06800f0014000803b000e002c00181b513120534038816319da056c19a8767038207ac05381a70be602aa006c1b5029a000c3b0904d015248cc06081cd007900160028003029a107a002c9b700ca28bc0da8a230a020c244f94003827600040018765000a0654008800d0fe61fd49ae8021019d00360088005145606541a2837706f60dbc00680cf1fd611049ae81e3087e4cec00387eb0cfe19dc0fe879b03b2004c00a8a0b026e26da00acd95014203cc0ac4013934a27044df83d713a100361b78011000a000c5158195036a0834009800d00c2) (q (ReplayFast.packedGroup 2 0x5340da8007000a000c4c4806d00d6002c039801d139d002e0368375139d001600281b7001600340a68003036a2624003806d00d606ac0ca81cb017202bc056809f00e2004400787df0536399408a8e56802301b407280f313921be471f400f832a273c37c8e650fd6041c8cd8e5c800f001c006c001000a) (ReplayFast.packedGroup 0 0xca80090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35103 : (runProg 6 (evenMask 217) (s35103,get4 s35103 0) p35103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h62 h72 h80 h88 h103 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4041 u8 8) u62 62) u72 72) u126 126)
  have u81 := (R (R (R (R Z4042 u8 8) u62 62) u72 72) u126 126)
  have u33 := (R (R (R (R Z4043 u8 8) u62 62) u72 72) u126 126)
  have u97 := (R (R (R (R Z4044 u8 8) u62 62) u72 72) u126 126)
  have good : Claims4 f s35103 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3151 93) 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R (R Z4837 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1632 u16 16) u24 24),Z6008,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u109 Z2323 109),Z7059,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z183,Z3463,Z183,Z183⟩,⟨(R Z1116 u24 24),(R (R Z5045 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1850,Z6284,Z1850,Z1850⟩,⟨(R u113 Z2515 113),Z7314,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z489,Z3716,Z489,Z489⟩,⟨Z1348,Z5343,Z1348,Z1348⟩,⟨Z2030,Z6572,Z2030,Z2030⟩,⟨(R u113 Z2714 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z593,(R (R Z4741 u8 8) u72 72),Z593,Z593⟩,⟨(R u29 Z1469 29),Z5587,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2223,(R (R Z6786 u16 16) u80 80),Z2223,Z2223⟩,⟨Z2946,Z7741,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3296 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z985 u81 81),(R (R Z4869 u8 8) u72 72),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1755,Z6076,Z1755,Z1755⟩,⟨(R u109 Z2364 109),Z7122,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z247,Z3536,Z247,Z247⟩,⟨Z1167,Z5121,Z1167,Z1167⟩,⟨Z1866,(R (R Z6342 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z7376,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z508,Z3764,Z508,Z508⟩,⟨Z1370,Z5384,Z1370,Z1370⟩,⟨(R u109 Z2122 109),Z6640,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2776 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z4766 u8 8) u62 62) u72 72) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),Z5666,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2244,Z6811,Z2244,Z2244⟩,⟨Z3012,Z7802,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3326,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,Z4939,Z1018,Z1018⟩,⟨(R (R Z1813 u97 97) u103 103),Z6152,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u109 Z2420 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3591,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u88 Z1228 88),Z5209,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1941,Z6400,Z1941,Z1941⟩,⟨(R u49 Z2591 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z543,Z3823,Z543,Z543⟩,⟨Z1411,Z5433,Z1411,Z1411⟩,⟨Z2171,(R (R Z6716 u16 16) u80 80),Z2171,Z2171⟩,⟨(R Z2839 u103 103),Z7551,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z722,(R (R Z4787 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1531 93),Z5742,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2272,Z6849,Z2272,Z2272⟩,Z3051⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3410,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1034 88),Z4978,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1830,Z6220,Z1830,Z1830⟩,⟨(R Z2483 u80 80),Z7264,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z429,Z3639,Z429,Z429⟩,⟨Z1307,(R (R Z5275 u62 62) u126 126),Z1307,Z1307⟩,⟨Z1974,Z6508,Z1974,Z1974⟩,⟨(R Z2652 u60 60),(R (R Z7446 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z562,Z3866,Z562,Z562⟩,⟨Z1442,Z5498,Z1442,Z1442⟩,⟨Z2191,Z6758,Z2191,Z2191⟩,⟨(R u120 Z2883 120),Z7690,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z901,(R (R (R (R Z4811 u8 8) u62 62) u72 72) u126 126),Z901,Z901⟩,⟨(R u93 Z1581 93),Z5922,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2290,(R (R Z6902 u16 16) u80 80),Z2290,Z2290⟩,(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3232,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z958 u17 17),(R (R Z4842 u8 8) u72 72),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1723,Z6024,Z1723,Z1723⟩,⟨Z2329,(R (R Z7069 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R Z190 u72 72),Z3489,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1131,(R (R Z5071 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1854,(R (R Z6300 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u49 Z2524 49),Z7326,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z496,Z3729,Z496,Z496⟩,⟨Z1353,Z5354,Z1353,Z1353⟩,⟨Z2041,Z6588,Z2041,Z2041⟩,⟨Z2744,(R (R Z7470 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z600,(R (R (R (R Z4749 u8 8) u62 62) u72 72) u126 126),Z600,Z600⟩,⟨(R u29 Z1476 29),Z5598,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2230,(R (R Z6790 u16 16) u80 80),Z2230,Z2230⟩,⟨(R Z2970 u60 60),Z7748,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3300,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,(R (R Z4888 u8 8) u72 72),Z991,Z991⟩,⟨(R Z1761 u97 97),Z6092,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7144,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3543,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1172 u24 24),(R (R Z5155 u62 62) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1870,(R (R Z6347 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2557 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z512,Z3773,Z512,Z512⟩,⟨Z1382,Z5398,Z1382,Z1382⟩,⟨Z2144,Z6660,Z2144,Z2144⟩,⟨Z2802,Z7492,Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4770 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2251,Z6829,Z2251,Z2251⟩,⟨(R Z3021 u60 60),Z7829,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3337,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1022 88),Z4943,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1818,Z6172,Z1818,Z1818⟩,⟨Z2452,Z7218,Z2452,Z2452⟩⟩,⟨⟨(R u39 Z316 39),Z3613,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z5233 u62 62) u126 126),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1954,Z6420,Z1954,Z1954⟩,⟨(R u113 Z2605 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z547,Z3842,Z547,Z547⟩,⟨Z1415,Z5447,Z1415,Z1415⟩,⟨Z2177,Z6725,Z2177,Z2177⟩,⟨(R u120 Z2871 120),Z7582,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4792 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,(R (R Z5772 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u124 Z2276 124),Z6855,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3082 124)⟩⟩,⟨⟨⟨Z139,Z3422,Z139,Z139⟩,⟨(R u29 Z1051 29),Z4985,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,(R (R Z6235 u16 16) u80 80),Z1834,Z1834⟩,⟨(R Z2487 u80 80),(R (R Z7296 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u65 Z446 65),Z3647,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,(R (R Z5301 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u39 Z1980 39),Z6524,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2660 120),(R (R Z7452 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z567,Z3881,Z567,Z567⟩,⟨(R u124 Z1446 124),Z5521,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2199,Z6769,Z2199,Z2199⟩,⟨(R u120 Z2887 120),Z7698,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z920,(R (R Z4815 u8 8) u72 72),Z920,Z920⟩,⟨(R u93 Z1591 93),Z5960,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2301 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3258,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R (R Z4850 u8 8) u72 72),Z967,Z967⟩,⟨(R Z1734 u33 33),Z6040,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u45 Z2334 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z194,Z3496,Z194,Z194⟩,⟨(R u88 Z1135 88),Z5081,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1858,(R (R Z6316 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z7354,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z500,Z3737,Z500,Z500⟩,⟨Z1357,(R (R Z5371 u62 62) u126 126),Z1357,Z1357⟩,⟨(R (R Z2078 u72 72) u103 103),Z6604,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2757 u56 56),(R (R Z7475 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z607,(R (R Z4753 u8 8) u72 72),Z607,Z607⟩,⟨(R u93 Z1485 93),Z5616,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2236,Z6795,Z2236,Z2236⟩,⟨Z2982,Z7775,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z3310 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,Z4907,Z998,Z998⟩,⟨(R u39 Z1770 39),Z6116,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u45 Z2394 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z290,Z3574,Z290,Z290⟩,⟨(R u88 Z1178 88),(R (R Z5181 u62 62) u126 126),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u109 Z1917 109),Z6360,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2576 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z522,Z3795,Z522,Z522⟩,⟨Z1394,(R (R Z5406 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2153,Z6676,Z2153,Z2153⟩,⟨(R Z2809 u56 56),Z7516,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4774 u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),Z5718,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2260,Z6838,Z2260,Z2260⟩,(R u124 Z3029 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3353,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1026 88),(R (R Z4950 u62 62) u126 126),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1822,Z6184,Z1822,Z1822⟩,⟨(R Z2459 u16 16),Z7241,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R Z347 u72 72),Z3617,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1254,Z5248,Z1254,Z1254⟩,⟨Z1962,Z6436,Z1962,Z1962⟩,⟨(R u113 Z2615 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z554,Z3848,Z554,Z554⟩,⟨Z1421,Z5458,Z1421,Z1421⟩,⟨Z2182,Z6737,Z2182,Z2182⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7599,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4798 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5800 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2281,Z6863,Z2281,Z2281⟩,(R u124 Z3086 124)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3437,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1077 93),Z5003,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z6252,Z1838,Z1838⟩,⟨(R u49 Z2496 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z466,Z3672,Z466,Z466⟩,⟨Z1330,Z5315,Z1330,Z1330⟩,⟨(R u39 Z1989 39),Z6540,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2666 120),(R (R Z7456 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z574,Z3885,Z574,Z574⟩,⟨Z1451,Z5532,Z1451,Z1451⟩,⟨Z2210,Z6773,Z2210,Z2210⟩,⟨(R u49 Z2908 49),Z7712,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z927,(R (R Z4820 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1595 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2315 109),Z6994,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3263,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R (R Z4859 u8 8) u72 72),Z980,Z980⟩,⟨Z1750,Z6064,Z1750,Z1750⟩,⟨(R u109 Z2357 109),Z7089,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R (R Z5100 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1862,(R (R Z6332 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z7363,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z504,Z3758,Z504,Z504⟩,⟨Z1362,Z5377,Z1362,Z1362⟩,⟨(R u109 Z2110 109),Z6620,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2764 120),(R (R Z7481 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4757 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1489 93),Z5653,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2240,Z6802,Z2240,Z2240⟩,⟨Z2992,Z7784,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3320,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,Z4926,Z1005,Z1005⟩,⟨Z1800,Z6136,Z1800,Z1800⟩,⟨(R u45 Z2398 45),(R (R Z7193 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3581,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 Z1184 88),Z5196,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1931,Z6388,Z1931,Z1931⟩,⟨(R u49 Z2586 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z533,Z3811,Z533,Z533⟩,⟨Z1407,(R (R Z5417 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2159,Z6696,Z2159,Z2159⟩,⟨(R u120 Z2820 120),Z7537,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4783 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),Z5732,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2268 u60 60),Z6842,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z3033 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3372,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1030,Z4968,Z1030,Z1030⟩,⟨Z1826,Z6204,Z1826,Z1826⟩,⟨Z2472,Z7255,Z2472,Z2472⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3632,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),Z5259,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1969,Z6497,Z1969,Z1969⟩,⟨Z2628,(R (R Z7442 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z558,Z3854,Z558,Z558⟩,⟨Z1430,(R (R Z5479 u62 62) u126 126),Z1430,Z1430⟩,⟨Z2186,(R (R Z6749 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7617,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z776,(R (R Z4802 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1567 29),(R (R Z5852 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u124 Z2285 124),Z6872,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3090 124)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3456,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1095,(R (R Z5019 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1846,Z6268,Z1846,Z1846⟩,⟨(R u113 Z2507 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z478,Z3708,Z478,Z478⟩,⟨Z1343,(R (R Z5338 u62 62) u126 126),Z1343,Z1343⟩,⟨(R u39 Z1998 39),Z6556,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z7460 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z581,(R (R Z4735 u8 8) u72 72),Z581,Z581⟩,⟨(R u124 Z1458 124),(R (R Z5557 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2217,(R (R Z6782 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u113 Z2928 113),Z7734,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z4827 u8 8) u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1628 u24 24),Z5992,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2319 109),Z7003,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R (R Z4838 u8 8) u72 72),Z941,Z941⟩,⟨(R u88 Z1650 88),Z6012,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2325 109),Z7061,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z187,Z3464,Z187,Z187⟩,⟨(R Z1119 u24 24),(R (R Z5056 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1851,Z6288,Z1851,Z1851⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7318,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z491,Z3719,Z491,Z491⟩,⟨Z1349,Z5345,Z1349,Z1349⟩,⟨(R u39 Z2031 39),Z6576,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2719 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z594,(R (R Z4742 u8 8) u72 72),Z594,Z594⟩,⟨(R u29 Z1472 29),Z5588,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2224,(R (R Z6787 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R Z2967 u60 60) u62 62),Z7742,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3297 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z986 u81 81),(R (R (R (R Z4874 u8 8) u62 62) u72 72) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1756,Z6080,Z1756,Z1756⟩,⟨(R Z2381 u126 126),Z7130,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z256,Z3538,Z256,Z256⟩,⟨(R Z1169 u24 24),(R (R Z5136 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1867,(R (R Z6343 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2554 113),Z7377,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z509,Z3765,Z509,Z509⟩,⟨Z1378,(R (R Z5388 u62 62) u126 126),Z1378,Z1378⟩,⟨(R Z2133 u97 97),Z6644,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2785 u126 126),(R (R Z7487 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4767 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),Z5671,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2246,Z6812,Z2246,Z2246⟩,⟨Z3017,Z7816,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3328,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1019,Z4940,Z1019,Z1019⟩,⟨(R (R Z1814 u97 97) u103 103),Z6156,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u109 Z2421 109),Z7205,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z300,Z3593,Z300,Z300⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5211,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1943,Z6408,Z1943,Z1943⟩,⟨(R u113 Z2602 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z544,Z3830,Z544,Z544⟩,⟨Z1412,(R (R Z5441 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2173,Z6721,Z2173,Z2173⟩,⟨(R u120 Z2867 120),Z7556,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z724,(R (R Z4788 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1532 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2273,Z6850,Z2273,Z2273⟩,(R u124 Z3079 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3413,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1039,Z4979,Z1039,Z1039⟩,⟨Z1831,Z6224,Z1831,Z1831⟩,⟨(R Z2484 u80 80),Z7266,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z434 65),Z3641,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1309,Z5276,Z1309,Z1309⟩,⟨Z1975,Z6512,Z1975,Z1975⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7447 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z563,Z3868,Z563,Z563⟩,⟨(R u124 Z1443 124),(R (R Z5508 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2192,Z6763,Z2192,Z2192⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7691,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R Z905 u17 17),(R (R Z4812 u8 8) u72 72),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1582 93),Z5938,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2297 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3234,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z959 u17 17),(R (R (R (R Z4847 u8 8) u62 62) u72 72) u126 126),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1729,Z6028,Z1729,Z1729⟩,⟨(R u45 Z2330 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z191,Z3491,Z191,Z191⟩,⟨(R u88 Z1132 88),Z5075,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1855,(R (R Z6306 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u49 Z2525 49),Z7344,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z497,Z3730,Z497,Z497⟩,⟨Z1354,(R (R Z5361 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u120 Z2068 120),Z6592,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2753,(R (R Z7471 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z601,(R (R Z4750 u8 8) u72 72),Z601,Z601⟩,⟨(R u29 Z1477 29),Z5611,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2231,(R (R Z6791 u16 16) u80 80),Z2231,Z2231⟩,⟨(R (R Z2972 u60 60) u62 62),Z7753,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 (R u120 Z3307 120) 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,(R (R (R (R Z4892 u8 8) u62 62) u72 72) u126 126),Z992,Z992⟩,⟨(R Z1762 u97 97),Z6104,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u45 Z2385 45),Z7152,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z281,Z3564,Z281,Z281⟩,⟨(R Z1173 u24 24),(R (R Z5163 u62 62) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6348 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2558 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z513,Z3774,Z513,Z513⟩,⟨Z1383,(R (R Z5401 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2150,Z6664,Z2150,Z2150⟩,⟨(R u39 Z2803 39),Z7494,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4771 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z5707 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2253,Z6830,Z2253,Z2253⟩,⟨(R Z3023 u60 60),Z7831,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3339,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,Z4945,Z1023,Z1023⟩,⟨Z1819,(R (R Z6174 u16 16) u80 80),Z1819,Z1819⟩,⟨Z2456,Z7238,Z2456,Z2456⟩⟩,⟨⟨(R u39 Z320 39),Z3614,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5235,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1956,Z6424,Z1956,Z1956⟩,⟨(R u113 Z2612 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z548,Z3843,Z548,Z548⟩,⟨Z1416,Z5448,Z1416,Z1416⟩,⟨Z2178,Z6732,Z2178,Z2178⟩,⟨(R u120 Z2872 120),Z7584,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z750,(R (R Z4793 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1554 29),(R (R Z5777 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2277,Z6857,Z2277,Z2277⟩,(R u124 Z3083 124)⟩⟩,⟨⟨⟨Z141,Z3427,Z141,Z141⟩,⟨(R u29 Z1057 29),Z4991,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1835,(R (R Z6236 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u49 Z2490 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3649,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,Z5302,Z1323,Z1323⟩,⟨(R u39 Z1983 39),Z6528,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z2662 124),(R (R Z7453 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z568,Z3882,Z568,Z568⟩,⟨Z1447,Z5526,Z1447,Z1447⟩,⟨Z2203,Z6770,Z2203,Z2203⟩,⟨(R u49 Z2895 49),Z7699,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z923,(R (R Z4816 u8 8) u72 72),Z923,Z923⟩,⟨(R u93 Z1592 93),Z5964,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2312 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3259,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z969,(R (R Z4852 u8 8) u72 72),Z969,Z969⟩,⟨(R Z1735 u33 33),(R (R Z6044 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u45 Z2336 45),(R (R Z7081 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3498,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1137 88),(R (R Z5086 u62 62) u126 126),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1859,(R (R Z6320 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z7356,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z501,Z3739,Z501,Z501⟩,⟨Z1358,Z5373,Z1358,Z1358⟩,⟨(R u45 Z2084 45),Z6608,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z7476 u16 16) u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z611,(R (R Z4754 u8 8) u72 72),Z611,Z611⟩,⟨(R u93 Z1486 93),Z5632,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2237,Z6797,Z2237,Z2237⟩,⟨(R u124 Z2986 124),Z7776,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3317,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R (R Z4919 u62 62) u126 126),Z999,Z999⟩,⟨(R u39 Z1783 39),Z6120,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u45 Z2395 45),Z7180,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z291,Z3575,Z291,Z291⟩,⟨(R u88 Z1179 88),Z5182,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6366,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2577 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z524,Z3797,Z524,Z524⟩,⟨Z1395,Z5407,Z1395,Z1395⟩,⟨Z2156,Z6680,Z2156,Z2156⟩,⟨(R u120 Z2815 120),Z7521,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4775 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),Z5719,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2265 u60 60),Z6839,(R Z2265 u60 60),(R Z2265 u60 60)⟩,(R u124 Z3030 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3355,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1027 88),Z4951,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1823,Z6192,Z1823,Z1823⟩,⟨(R Z2460 u16 16),Z7242,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3618,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z5256 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,Z6440,Z1963,Z1963⟩,⟨(R u113 Z2616 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z555,Z3849,Z555,Z555⟩,⟨Z1424,(R (R Z5462 u62 62) u126 126),Z1424,Z1424⟩,⟨Z2183,Z6739,Z2183,Z2183⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7604,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4799 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5805 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2282 124),Z6867,(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u124 Z3087 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3451,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1082 93),(R (R Z5010 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1842,Z6256,Z1842,Z1842⟩,⟨(R u49 Z2499 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z471,Z3680,Z471,Z471⟩,⟨Z1335,Z5326,Z1335,Z1335⟩,⟨(R u39 Z1990 39),Z6544,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z2668 124),(R (R Z7457 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z575,Z3886,Z575,Z575⟩,⟨(R u124 Z1452 124),Z5535,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2211,Z6778,Z2211,Z2211⟩,⟨Z2916,Z7717,Z2916,Z2916⟩⟩,⟨⟨Z928,(R (R (R (R Z4824 u8 8) u62 62) u72 72) u126 126),Z928,Z928⟩,⟨Z1604,Z5976,Z1604,Z1604⟩,⟨(R u109 Z2316 109),Z6995,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3264,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z981,(R (R Z4861 u8 8) u72 72),Z981,Z981⟩,⟨Z1751,Z6068,Z1751,Z1751⟩,⟨(R u109 Z2359 109),Z7100,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3506,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1161,Z5109,Z1161,Z1161⟩,⟨Z1863,(R (R Z6336 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2550 113),Z7364,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z505,Z3759,Z505,Z505⟩,⟨Z1365,(R (R Z5380 u62 62) u126 126),Z1365,Z1365⟩,⟨(R u109 Z2115 109),Z6624,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2770,(R (R Z7482 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z615,(R (R Z4758 u8 8) u72 72),Z615,Z615⟩,⟨(R u93 Z1490 93),Z5654,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2241,Z6805,Z2241,Z2241⟩,⟨(R Z2997 u126 126),Z7785,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3323,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,Z4931,Z1009,Z1009⟩,⟨Z1801,Z6140,Z1801,Z1801⟩,⟨(R u109 Z2409 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3582,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1190,Z5197,Z1190,Z1190⟩,⟨Z1936,Z6392,Z1936,Z1936⟩,⟨(R u49 Z2588 49),(R (R Z7410 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z536,Z3813,Z536,Z536⟩,⟨Z1408,Z5425,Z1408,Z1408⟩,⟨Z2164,Z6700,Z2164,Z2164⟩,⟨(R u120 Z2822 120),Z7538,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4784 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2269,Z6846,Z2269,Z2269⟩,(R u124 Z3034 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3373,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,Z4970,Z1031,Z1031⟩,⟨Z1827,Z6208,Z1827,Z1827⟩,⟨Z2475,Z7257,Z2475,Z2475⟩⟩,⟨⟨(R Z352 u103 103),Z3633,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z5266 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1971,Z6499,Z1971,Z1971⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7443 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z559,Z3855,Z559,Z559⟩,⟨(R Z1437 u60 60),(R (R Z5492 u62 62) u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2187,Z6755,Z2187,Z2187⟩,⟨(R u120 Z2880 120),Z7622,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z883,(R (R Z4803 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1568 29),Z5874,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2286,Z6873,Z2286,Z2286⟩,(R u124 Z3091 124)⟩⟩,⟨⟨⟨Z176,Z3458,Z176,Z176⟩,⟨Z1102,Z5022,Z1102,Z1102⟩,⟨Z1847,Z6272,Z1847,Z1847⟩,⟨(R u113 Z2508 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z483,Z3710,Z483,Z483⟩,⟨Z1344,Z5340,Z1344,Z1344⟩,⟨(R u39 Z1999 39),Z6560,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2674 124),(R (R Z7461 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z585,(R (R Z4736 u8 8) u72 72),Z585,Z585⟩,⟨(R u124 Z1459 124),(R (R Z5570 u62 62) u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2218,(R (R Z6783 u16 16) u80 80),Z2218,Z2218⟩,⟨(R u113 Z2933 113),Z7735,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4829 u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1629 u16 16),Z5996,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2320 109),Z7008,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3216,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z953,(R (R Z4839 u8 8) u72 72),Z953,Z953⟩,⟨(R Z1655 u80 80),Z6016,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2326 109),Z7066,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3465,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1122 88),Z5061,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1852,(R (R Z6294 u16 16) u80 80),Z1852,Z1852⟩,⟨Z2522,Z7321,Z2522,Z2522⟩⟩,⟨⟨Z492,Z3722,Z492,Z492⟩,⟨Z1350,Z5352,Z1350,Z1350⟩,⟨(R u39 Z2032 39),Z6580,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2720 113),(R (R Z7467 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z595,(R (R Z4744 u8 8) u72 72),Z595,Z595⟩,⟨(R u29 Z1474 29),Z5592,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2225,(R (R Z6788 u16 16) u80 80),Z2225,Z2225⟩,⟨(R (R Z2968 u60 60) u62 62),Z7746,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z3298 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z988 u81 81),(R (R Z4875 u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1759 u97 97),Z6084,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2382,Z7138,Z2382,Z2382⟩⟩,⟨⟨Z267,Z3540,Z267,Z267⟩,⟨(R Z1170 u24 24),Z5137,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1868,(R (R Z6344 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u113 Z2555 113),Z7382,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z510,Z3767,Z510,Z510⟩,⟨Z1380,Z5389,Z1380,Z1380⟩,⟨Z2136,Z6648,Z2136,Z2136⟩,⟨Z2787,(R (R Z7488 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4768 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1495 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2247,Z6814,Z2247,Z2247⟩,⟨Z3018,Z7821,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3333,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1020 88),Z4941,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1815 u97 97),Z6160,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u109 Z2424 109),Z7208,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z314,Z3595,Z314,Z314⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R Z5220 u62 62) u126 126),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1945,Z6412,Z1945,Z1945⟩,⟨(R u113 Z2603 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z545,Z3837,Z545,Z545⟩,⟨Z1413,Z5442,Z1413,Z1413⟩,⟨Z2175,Z6722,Z2175,Z2175⟩,⟨(R u120 Z2869 120),Z7580,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4789 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1534 93),Z5754,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u124 Z2274 124),Z6853,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3415,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z4980,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z6228,Z1832,Z1832⟩,⟨(R Z2485 u80 80),Z7272,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z440 65),Z3642,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1318,(R (R Z5283 u62 62) u126 126),Z1318,Z1318⟩,⟨Z1976,Z6516,Z1976,Z1976⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7450 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z564,Z3875,Z564,Z564⟩,⟨Z1444,Z5511,Z1444,Z1444⟩,⟨Z2197,(R (R Z6764 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7695,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z4813 u8 8) u72 72),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1583 93),Z5946,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2298 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3235,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z960 u17 17),(R (R Z4848 u8 8) u72 72),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1730,Z6032,Z1730,Z1730⟩,⟨(R u45 Z2331 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3493,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1133 88),Z5078,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1856,(R (R Z6308 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z7345,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z498,Z3733,Z498,Z498⟩,⟨Z1355,Z5362,Z1355,Z1355⟩,⟨(R u120 Z2070 120),Z6596,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7472 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z605,(R (R Z4751 u8 8) u72 72),Z605,Z605⟩,⟨(R u29 Z1483 29),Z5612,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2232,(R (R Z6792 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u124 Z2975 124),Z7770,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 (R u120 Z3308 120) 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,(R (R (R (R Z4896 u8 8) u62 62) u72 72) u126 126),Z993,Z993⟩,⟨(R Z1763 u97 97),Z6108,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u45 Z2386 45),Z7156,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z282,Z3566,Z282,Z282⟩,⟨(R u88 Z1175 88),Z5172,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1905 109),Z6351,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2574,(R (R Z7401 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z518,Z3793,Z518,Z518⟩,⟨Z1388,Z5402,Z1388,Z1388⟩,⟨Z2151,Z6668,Z2151,Z2151⟩,⟨(R u39 Z2804 39),Z7495,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4772 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5715 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2255,Z6831,Z2255,Z2255⟩,(R u124 Z3026 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3351,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1024,Z4946,Z1024,Z1024⟩,⟨Z1820,(R (R Z6176 u16 16) u80 80),Z1820,Z1820⟩,⟨(R Z2457 u16 16),Z7239,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z340,Z3615,Z340,Z340⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z5245 u62 62) u126 126),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1957,Z6428,Z1957,Z1957⟩,⟨(R u113 Z2613 113),(R (R Z7422 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z550,Z3845,Z550,Z550⟩,⟨Z1418,(R (R Z5452 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2179,Z6734,Z2179,Z2179⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7587,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z767,(R (R Z4794 u8 8) u72 72),Z767,Z767⟩,⟨(R u29 Z1555 29),Z5778,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 Z2278 124),Z6861,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3084 124)⟩⟩,⟨⟨⟨Z161,Z3432,Z161,Z161⟩,⟨(R u93 Z1070 93),(R (R Z5000 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,Z6240,Z1836,Z1836⟩,⟨(R u49 Z2491 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z455,Z3651,Z455,Z455⟩,⟨Z1327,(R (R Z5312 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u39 Z1984 39),Z6532,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2663 124),(R (R Z7454 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z569,Z3883,Z569,Z569⟩,⟨(R u124 Z1448 124),(R (R Z5530 u62 62) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2206,Z6771,Z2206,Z2206⟩,⟨(R u49 Z2902 49),Z7706,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z924,(R (R Z4817 u8 8) u72 72),Z924,Z924⟩,⟨(R u93 Z1593 93),Z5968,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2313 109),(R (R Z6945 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3260,Z35,Z35⟩,⟨Z971,(R (R (R (R Z4857 u8 8) u62 62) u72 72) u126 126),Z971,Z971⟩,⟨(R Z1736 u33 33),Z6052,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u45 Z2338 45),Z7082,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3500,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,Z5089,Z1140,Z1140⟩,⟨Z1860,(R (R Z6324 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u49 Z2530 49),Z7360,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z502,Z3741,Z502,Z502⟩,⟨Z1359,Z5375,Z1359,Z1359⟩,⟨(R u45 Z2090 45),Z6612,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z7477 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4755 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2238,Z6799,Z2238,Z2238⟩,⟨(R u124 Z2987 124),Z7779,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3318,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,Z4923,Z1003,Z1003⟩,⟨(R Z1789 u33 33),Z6128,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7191 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z292,Z3577,Z292,Z292⟩,⟨(R u88 Z1180 88),(R (R Z5192 u62 62) u126 126),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1924,Z6368,Z1924,Z1924⟩,⟨(R u49 Z2578 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z529,Z3799,Z529,Z529⟩,⟨Z1396,(R (R Z5410 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2157,Z6688,Z2157,Z2157⟩,⟨(R u120 Z2817 120),Z7532,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4777 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2266 u60 60),Z6840,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 Z3031 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1028 88),(R (R Z4964 u62 62) u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1824,Z6196,Z1824,Z1824⟩,⟨(R Z2461 u16 16),Z7248,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3619,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),Z5257,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1967,Z6444,Z1967,Z1967⟩,⟨(R u113 Z2617 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z556,Z3850,Z556,Z556⟩,⟨Z1425,Z5463,Z1425,Z1425⟩,⟨Z2184,Z6740,Z2184,Z2184⟩,⟨(R u120 Z2877 120),Z7611,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4800 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5816 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2283,Z6868,Z2283,Z2283⟩,(R u124 Z3088 124)⟩⟩,⟨⟨⟨Z165,Z3452,Z165,Z165⟩,⟨(R u93 Z1083 93),Z5011,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1844,Z6260,Z1844,Z1844⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7302 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z472,Z3684,Z472,Z472⟩,⟨Z1336,Z5329,Z1336,Z1336⟩,⟨(R u39 Z1993 39),Z6548,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z2669 124),(R (R Z7458 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z579,(R (R Z4733 u8 8) u72 72),Z579,Z579⟩,⟨(R u124 Z1454 124),(R (R Z5540 u62 62) u126 126),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2212,(R (R Z6779 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u113 Z2921 113),Z7722,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z929,(R (R Z4825 u8 8) u72 72),Z929,Z929⟩,⟨Z1606,Z5980,Z1606,Z1606⟩,⟨(R u109 Z2317 109),Z7001,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3274,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z983 u81 81),(R (R (R (R Z4866 u8 8) u62 62) u72 72) u126 126),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1752,Z6072,Z1752,Z1752⟩,⟨(R u109 Z2360 109),Z7101,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3527,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1165,(R (R Z5113 u62 62) u126 126),Z1165,Z1165⟩,⟨Z1864,(R (R Z6340 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2551 113),Z7369,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z506,Z3762,Z506,Z506⟩,⟨Z1368,Z5381,Z1368,Z1368⟩,⟨(R u109 Z2116 109),Z6632,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2772 120),(R (R Z7484 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4759 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2242,Z6807,Z2242,Z2242⟩,⟨Z2999,Z7790,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3324,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1016 88),(R (R Z4935 u62 62) u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1811,Z6144,Z1811,Z1811⟩,⟨(R u109 Z2411 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3585,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1193,Z5198,Z1193,Z1193⟩,⟨Z1937,Z6396,Z1937,Z1937⟩,⟨(R u49 Z2589 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z539,Z3814,Z539,Z539⟩,⟨Z1409,(R (R Z5429 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2166,Z6704,Z2166,Z2166⟩,⟨Z2828,Z7546,Z2828,Z2828⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4785 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),Z5737,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2270,Z6847,Z2270,Z2270⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3375,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1032 88),Z4973,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1828,Z6212,Z1828,Z1828⟩,⟨Z2478,Z7258,Z2478,Z2478⟩⟩,⟨⟨Z406,Z3635,Z406,Z406⟩,⟨(R u93 Z1293 93),Z5267,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,Z6500,Z1972,Z1972⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7444 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z560,Z3857,Z560,Z560⟩,⟨Z1440,Z5493,Z1440,Z1440⟩,⟨Z2188,Z6756,Z2188,Z2188⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7688,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z894,(R (R Z4804 u8 8) u72 72),Z894,Z894⟩,⟨(R u29 Z1569 29),Z5890,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u124 Z2287 124),Z6880,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u124 Z3092 124)⟩⟩,⟨⟨⟨Z181,Z3460,Z181,Z181⟩,⟨Z1113,(R (R Z5027 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1848,Z6276,Z1848,Z1848⟩,⟨(R u113 Z2511 113),Z7311,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z486,Z3712,Z486,Z486⟩,⟨Z1345,Z5341,Z1345,Z1345⟩,⟨(R u39 Z2001 39),Z6564,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2682 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4737 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1460,(R (R Z5575 u62 62) u126 126),Z1460,Z1460⟩,⟨Z2219,(R (R Z6784 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u113 Z2934 113),Z7739,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z4831 u8 8) u72 72),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1630 u16 16) u24 24),Z6000,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u109 Z2321 109),Z7016,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3229,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z957 u17 17),(R (R Z4840 u8 8) u72 72),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1712,Z6020,Z1712,Z1712⟩,⟨(R u109 Z2328 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3488,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1124 88),Z5063,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1853,(R (R Z6296 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u49 Z2523 49),Z7323,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z495,Z3726,Z495,Z495⟩,⟨Z1352,Z5353,Z1352,Z1352⟩,⟨(R u39 Z2035 39),Z6584,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2731,(R (R Z7468 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z599,(R (R Z4745 u8 8) u72 72),Z599,Z599⟩,⟨(R u29 Z1475 29),(R (R Z5596 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2229,(R (R Z6789 u16 16) u80 80),Z2229,Z2229⟩,⟨(R (R Z2969 u60 60) u62 62),Z7747,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z3299 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R (R (R (R Z4887 u8 8) u62 62) u72 72) u126 126),Z989,Z989⟩,⟨(R Z1760 u97 97),Z6088,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u45 Z2383 45),Z7143,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3542,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1171 u24 24),(R (R Z5146 u62 62) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1869,(R (R Z6346 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2556 113),Z7386,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z511,Z3769,Z511,Z511⟩,⟨Z1381,Z5397,Z1381,Z1381⟩,⟨Z2140,Z6656,Z2140,Z2140⟩,⟨(R u39 Z2801 39),Z7490,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4769 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1496 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2249,Z6817,Z2249,Z2249⟩,⟨(R Z3020 u60 60),Z7822,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3335,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1021 88),Z4942,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6164,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2435,Z7209,Z2435,Z2435⟩⟩,⟨⟨(R u39 Z315 39),Z3596,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5224,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1951,Z6416,Z1951,Z1951⟩,⟨(R u113 Z2604 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z546,Z3841,Z546,Z546⟩,⟨Z1414,Z5443,Z1414,Z1414⟩,⟨Z2176,Z6724,Z2176,Z2176⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7581,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4790 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1552 u126 126),(R (R Z5759 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2275,Z6854,Z2275,Z2275⟩,(R u124 Z3081 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1050 29),Z4981,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,(R (R Z6234 u16 16) u80 80),Z1833,Z1833⟩,⟨(R Z2486 u80 80),Z7277,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z441 65),Z3644,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,(R (R Z5296 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u39 Z1978 39),Z6520,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7451 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z565,Z3880,Z565,Z565⟩,⟨Z1445,(R (R Z5519 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2198,Z6766,Z2198,Z2198⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7697,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z4814 u8 8) u72 72),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1590 93),Z5956,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2299 45),(R (R Z6937 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3237,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z962 u17 17),(R (R Z4849 u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1733 u33 33),Z6036,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u45 Z2333 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3495,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1134 88),Z5079,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1857,(R (R Z6312 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u49 Z2527 49),Z7353,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z499,Z3735,Z499,Z499⟩,⟨Z1356,Z5363,Z1356,Z1356⟩,⟨(R u120 Z2073 120),Z6600,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7473 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z606,(R (R Z4752 u8 8) u72 72),Z606,Z606⟩,⟨(R u93 Z1484 93),(R (R Z5615 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2235,Z6793,Z2235,Z2235⟩,⟨(R u124 Z2976 124),Z7774,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3309 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R (R (R (R Z4903 u8 8) u62 62) u72 72) u126 126),Z997,Z997⟩,⟨Z1765,(R (R Z6112 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7157,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z283,Z3572,Z283,Z283⟩,⟨(R u88 Z1177 88),(R (R Z5176 u62 62) u126 126),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z1906 109),Z6352,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2575,(R (R Z7402 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z519,Z3794,Z519,Z519⟩,⟨Z1391,Z5403,Z1391,Z1391⟩,⟨Z2152,Z6672,Z2152,Z2152⟩,⟨(R u39 Z2807 39),Z7500,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4773 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,Z5716,Z1500,Z1500⟩,⟨Z2257,Z6833,Z2257,Z2257⟩,(R u124 Z3028 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3352,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1025,Z4947,Z1025,Z1025⟩,⟨Z1821,Z6180,Z1821,Z1821⟩,⟨(R Z2458 u16 16),Z7240,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z343,Z3616,Z343,Z343⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5247,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1961,Z6432,Z1961,Z1961⟩,⟨(R u113 Z2614 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z551,Z3847,Z551,Z551⟩,⟨Z1419,Z5453,Z1419,Z1419⟩,⟨Z2180,Z6735,Z2180,Z2180⟩,⟨(R u120 Z2874 120),Z7598,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z768,(R (R (R (R Z4797 u8 8) u62 62) u72 72) u126 126),Z768,Z768⟩,⟨(R u29 Z1556 29),(R (R Z5788 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u124 Z2280 124),Z6862,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u124 Z3085 124)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3434,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 Z1076 93),Z5001,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z6244,Z1837,Z1837⟩,⟨(R u49 Z2492 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z459,Z3656,Z459,Z459⟩,⟨Z1329,Z5314,Z1329,Z1329⟩,⟨(R u39 Z1987 39),Z6536,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7455 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z573,Z3884,Z573,Z573⟩,⟨(R u124 Z1449 124),Z5531,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2209,Z6772,Z2209,Z2209⟩,⟨(R u49 Z2907 49),Z7711,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z926,(R (R Z4819 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1594 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2314 109),Z6992,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3261,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,(R (R Z4858 u8 8) u72 72),Z979,Z979⟩,⟨Z1749,Z6060,Z1749,Z1749⟩,⟨(R u109 Z2356 109),Z7084,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3503,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,Z5096,Z1146,Z1146⟩,⟨Z1861,(R (R Z6328 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u49 Z2531 49),Z7362,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z503,Z3756,Z503,Z503⟩,⟨Z1360,Z5376,Z1360,Z1360⟩,⟨(R u45 Z2095 45),Z6616,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2763 120),(R (R Z7478 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4756 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2239,Z6800,Z2239,Z2239⟩,⟨(R u124 Z2988 124),Z7781,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3319,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,Z4924,Z1004,Z1004⟩,⟨Z1799,Z6132,Z1799,Z1799⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7192 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z293,Z3578,Z293,Z293⟩,⟨(R u88 Z1181 88),Z5194,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1930,Z6376,Z1930,Z1930⟩,⟨(R u49 Z2579 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z531,Z3800,Z531,Z531⟩,⟨Z1406,Z5411,Z1406,Z1406⟩,⟨Z2158,Z6692,Z2158,Z2158⟩,⟨(R u120 Z2818 120),Z7533,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R (R Z4782 u8 8) u62 62) u72 72) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1505 29),Z5724,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2267 u60 60),Z6841,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3032 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1029,Z4965,Z1029,Z1029⟩,⟨Z1825,Z6200,Z1825,Z1825⟩,⟨Z2466,Z7250,Z2466,Z2466⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3620,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z5258,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1968,Z6496,Z1968,Z1968⟩,⟨Z2626,(R (R Z7438 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z557,Z3852,Z557,Z557⟩,⟨Z1427,(R (R Z5471 u62 62) u126 126),Z1427,Z1427⟩,⟨Z2185,Z6742,Z2185,Z2185⟩,⟨(R u120 Z2878 120),Z7612,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4801 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5841 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 Z2284 124),Z6870,(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u124 Z3089 124)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3454,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1091 u81 81),Z5014,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1845,Z6264,Z1845,Z1845⟩,⟨(R u113 Z2506 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z475,Z3688,Z475,Z475⟩,⟨Z1341,Z5330,Z1341,Z1341⟩,⟨(R u39 Z1996 39),Z6552,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z580,(R (R Z4734 u8 8) u72 72),Z580,Z580⟩,⟨(R u124 Z1455 124),Z5545,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2214,(R (R Z6780 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u113 Z2927 113),Z7733,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z4826 u8 8) u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5988,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2318 109),Z7002,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u124 (R u120 Z3295 120) 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z984 u81 81),(R (R Z4867 u8 8) u72 72),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1753,Z6074,Z1753,Z1753⟩,⟨(R u109 Z2362 109),Z7121,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z244,Z3531,Z244,Z244⟩,⟨Z1166,Z5115,Z1166,Z1166⟩,⟨Z1865,(R (R Z6341 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2552 113),Z7371,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z507,Z3763,Z507,Z507⟩,⟨Z1369,Z5383,Z1369,Z1369⟩,⟨(R u109 Z2121 109),Z6636,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2773 120),(R (R Z7485 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4761 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1492 93),Z5663,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2243,Z6809,Z2243,Z2243⟩,⟨Z3011,Z7795,Z3011,Z3011⟩⟩⟩,⟨⟨⟨Z88,Z3325,Z88,Z88⟩,⟨Z1017,Z4936,Z1017,Z1017⟩,⟨(R (R Z1812 u97 97) u103 103),Z6148,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u109 Z2412 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3589,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1200,(R (R Z5206 u62 62) u126 126),Z1200,Z1200⟩,⟨Z1940,Z6397,Z1940,Z1940⟩,⟨(R u49 Z2590 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z542,Z3818,Z542,Z542⟩,⟨Z1410,Z5431,Z1410,Z1410⟩,⟨Z2170,Z6708,Z2170,Z2170⟩,⟨Z2831,Z7550,Z2831,Z2831⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4786 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u124 Z2271 124),Z6848,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3044⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3408,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1033 88),(R (R Z4977 u62 62) u126 126),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1829,Z6216,Z1829,Z1829⟩,⟨Z2482,Z7259,Z2482,Z2482⟩⟩,⟨⟨(R u1 Z408 1),Z3637,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1304 u81 81),Z5271,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1973,Z6504,Z1973,Z1973⟩,⟨(R Z2651 u56 56),(R (R Z7445 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z561,Z3861,Z561,Z561⟩,⟨Z1441,(R (R Z5497 u62 62) u126 126),Z1441,Z1441⟩,⟨Z2189,Z6757,Z2189,Z2189⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7689,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z900,(R (R Z4806 u8 8) u72 72),Z900,Z900⟩,⟨(R u93 Z1580 93),Z5910,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u124 Z2288 124),Z6882,(R u124 Z2288 124),(R u124 Z2288 124)⟩,(R u124 Z3093 124)⟩⟩,⟨⟨⟨Z182,Z3462,Z182,Z182⟩,⟨Z1114,(R (R Z5040 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1849,Z6280,Z1849,Z1849⟩,⟨(R u113 Z2512 113),Z7313,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z488,Z3715,Z488,Z488⟩,⟨Z1347,Z5342,Z1347,Z1347⟩,⟨(R u39 Z2002 39),Z6568,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2694 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4738 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5586 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2220,(R (R Z6785 u16 16) u80 80),Z2220,Z2220⟩,⟨Z2942,Z7740,Z2942,Z2942⟩⟩,⟨⟨(R Z934 u81 81),(R (R (R (R Z4836 u8 8) u62 62) u72 72) u126 126),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6004,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u109 Z2322 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35103 ok35103)
