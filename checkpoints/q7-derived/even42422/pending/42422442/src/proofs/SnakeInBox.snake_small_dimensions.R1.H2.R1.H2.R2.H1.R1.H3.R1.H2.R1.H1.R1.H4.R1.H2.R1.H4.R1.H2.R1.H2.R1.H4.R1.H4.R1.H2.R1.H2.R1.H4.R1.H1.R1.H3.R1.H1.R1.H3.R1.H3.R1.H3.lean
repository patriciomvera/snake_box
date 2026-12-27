import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s35428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1974497) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 918829992434565166) (lf 1368103) (lf 1368103)) (node (lf 1466523) (lf 7896026205547059920926) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 101166881374235) (lf 16980353181) (lf 16980353181))) (node (node (lf 4899086345) (lf 3359023) (lf 4899086345) (lf 4899086345)) (node (lf 11611234443) (lf 1008918477656555596) (lf 11611234443) (lf 11611234443)) (node (lf 12027664485213765386246) (lf 8264952087519248678956) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 792711609138135052) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225023080250851340) (lf 3342697) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8781505959783715618958) (lf 963865983540641808) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827885064449117683724) (lf 8855401021365870575662) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091621) (lf 1098997066401480726) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 237595) (lf 123156241842192) (lf 237595) (lf 237595)) (node (lf 93696104730989123407757334) (lf 8855220867485170778140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509879316) (lf 1135017065582231616) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662547) (lf 129756869034092) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 963869287243235380) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16980091061) (lf 8265060166213724373022) (lf 16980091061) (lf 16980091061)) (node (lf 1843409) (lf 792711608869699592) (lf 1843409) (lf 1843409))) (node (node (lf 13624500363) (lf 3408193) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292645) (lf 1080981565829988419) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 9298059827641410191404) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161865) (lf 972878683977482252) (lf 7584161865) (lf 7584161865))) (node (node (lf 5704425491) (lf 3506545) (lf 5704425491) (lf 5704425491)) (node (lf 7717969971) (lf 1080963973643681808) (lf 7717969971) (lf 7717969971)) (node (lf 8707854107422429315212) (lf 900818887158333492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 972891879727824932) (lf 1957999) (lf 1957999))) (node (node (lf 12684861581) (lf 85767544659996) (lf 12684861581) (lf 12684861581)) (node (lf 7010591510958326464662) (lf 963856087936139292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 918844280784126024) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434676543674628493180980) (lf 972891881070002232) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 11074117765) (lf 3277079) (lf 11074117765) (lf 11074117765)) (node (lf 10920940896786378440712) (lf 1135007172595253302) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1564847) (lf 810740297540993064) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 828759097586679816) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093899) (lf 3342663) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707655931444491223180) (lf 1080949679992307728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502125705) (lf 7379508373079091216430) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992018976014504) (lf 118759068123150) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 1008918473160097808) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130855441318030) (lf 9298167918430513791028) (lf 130855441318030) (lf 130855441318030)) (node (lf 1958119) (lf 7674674288259443916838) (lf 1958119) (lf 1958119))) (node (node (lf 15033680028) (lf 89620801552414) (lf 15033680028) (lf 15033680028)) (node (lf 35737953542185) (lf 1134992876326518812) (lf 35737953542185) (lf 35737953542185)) (node (lf 778333) (lf 1135019264605585484) (lf 778333) (lf 778333)) (node (lf 16577880279) (lf 972886384317087812) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4765048839) (lf 3473695) (lf 4765048839) (lf 4765048839)) (node (lf 101716705222793) (lf 131948912050211) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 8265060171711282511912) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 9002839845076273135624) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750411) (lf 3318163) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524510351) (lf 1008898681950502928) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 1080959575597252654) (lf 1663051) (lf 1663051)) (node (lf 62129722662989) (lf 9002839851673342902292) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 118209782210711) (lf 95662008287248) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759972) (lf 9297870667660967264284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 8855355989767643299894) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107185) (lf 1071957878195994680) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88255274378863047984037892) (lf 1134999476013858856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499755) (lf 7895981169550786134046) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 738675560167014408) (lf 1810525) (lf 1810525)) (node (lf 1007731) (lf 1108004269548552272) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1008901984982138926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575925) (lf 918821190502973470) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 14496956571) (lf 1843297) (lf 1843297))) (node (node (lf 110512261111941) (lf 3424565) (lf 110512261111941) (lf 110512261111941)) (node (lf 15771984011) (lf 1135019264605519939) (lf 15771984011) (lf 15771984011)) (node (lf 14430052551) (lf 7379517379178834346028) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 7674512144379207122956) (lf 15638257863) (lf 15638257863))) (node (node (lf 3422724115) (lf 3244397) (lf 3422724115) (lf 3422724115)) (node (lf 132503030849705) (lf 98960341893136) (lf 132503030849705) (lf 132503030849705)) (node (lf 112713566560397) (lf 819754092523339828) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091565) (lf 8560036937906308562980) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1302683) (lf 138549404860432) (lf 1302683) (lf 1302683)) (node (lf 105015777091751) (lf 810733700471226396) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1080976068271767616) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 1062977067220303976) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 1008913530995081268) (lf 1384489) (lf 1384489)) (node (lf 1135011022027194524) (lf 1008893184392724510) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 106994141370981130044981282) (lf 792716006916276232) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740152582155) (lf 3522881) (lf 24740152582155) (lf 24740152582155)) (node (lf 130303739125925) (lf 1135030259721961507) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120437257) (lf 9298077842039919706156) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 8707800028486463782924) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5704425477) (lf 3252619) (lf 5704425477) (lf 5704425477)) (node (lf 12282388627) (lf 5637668880) (lf 12282388627) (lf 12282388627)) (node (lf 14027415695) (lf 7896125296833490157620) (lf 14027415695) (lf 14027415695)) (node (lf 13503521126143666995246) (lf 9002947946860493013028) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1302559) (lf 1080953531236483100) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651826838) (lf 900805693018800156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1008916274136907848) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 1044953873154637880) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13221798021) (lf 3473689) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 112161125400640) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441187619047702584) (lf 7527091329569755938856) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 118759068073992) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3391821) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 86865713807376) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 8855247898978539700270) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 972878684111699982) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563207) (lf 3473789) (lf 2080563207) (lf 2080563207)) (node (lf 99517816152213) (lf 123151745450000) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535388905489) (lf 100061195796534) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974385) (lf 8781478932684030279718) (lf 1974385) (lf 1974385))) (node (node (lf 1835164) (lf 1134993975837745182) (lf 1835164) (lf 1835164)) (node (lf 466997) (lf 9298239962830412316700) (lf 466997) (lf 466997)) (node (lf 761883) (lf 8855446073854818779212) (lf 761883) (lf 761883)) (node (lf 16577650871) (lf 1044953873959944260) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 138546787147840) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681115941660810297348) (lf 1134999473396285480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 8560172030501967134728) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222795) (lf 3473761) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221927) (lf 918828887084204048) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 8265042160611307880494) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429645) (lf 7674584207470803320854) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 963870386419851410) (lf 100060054863888) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9002857885867424645268) (lf 8855193845887406506012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1080987069898653896) (lf 1135007169977679926) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175177961) (lf 936856486444400708) (lf 16175177961) (lf 16175177961))) (node (node (lf 95119098552453) (lf 94568939257900) (lf 95119098552453) (lf 95119098552453)) (node (lf 516139) (lf 7895990176750040891422) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 118757658787848) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347516) (lf 1108013066178445416) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 96218610196615) (lf 819754099167117364) (lf 96218610196615) (lf 96218610196615)) (node (lf 4094074925) (lf 1080950779504230430) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 118760410144836) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 109962438189190) (lf 3473719) (lf 109962438189190) (lf 109962438189190)) (node (lf 59926403964965) (lf 123151745450051) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503909063) (lf 918828887084367916) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 6789149493632830849036) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 131953275027628) (lf 1008905279020367888) (lf 131953275027628) (lf 131953275027628)) (node (lf 130306155323533) (lf 900818886352961588) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 1044931881579905060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478020865789331144716) (lf 783715955829489692) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 135802102669479) (lf 819740898383806492) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672278) (lf 131948912214080) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852679253) (lf 7305793459875714990136) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2483200005) (lf 3408145) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 1135006070465912884) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592287) (lf 9298122870339612098590) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 6789140484234552836104) (lf 1876163) (lf 1876163))) (node (node (lf 42332338626565) (lf 3260741) (lf 42332338626565) (lf 42332338626565)) (node (lf 103915728511117) (lf 1135039058432458864) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101532530700077023240) (lf 1135001672419541036) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 132506789388489) (lf 1098997065730392076) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516339626131) (lf 3408249) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 138546787123216) (lf 1482805) (lf 1482805)) (node (lf 16040681671) (lf 963869282075836468) (lf 16040681671) (lf 16040681671)) (node (lf 16175194343) (lf 1071975469576732708) (lf 16175194343) (lf 16175194343))) (node (node (lf 10551960982613777399822) (lf 756694358199435294) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 3825655861) (lf 918820091528314908) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270018969750) (lf 8855401035659521736776) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2023543) (lf 1108004267937939512) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543577607) (lf 3391773) (lf 1543577607) (lf 1543577607)) (node (lf 128104984289447) (lf 10939433024) (lf 128104984289447) (lf 128104984289447)) (node (lf 565315) (lf 92364614402088) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1098975075229401096) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891447050372) (lf 3424597) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61027123585063) (lf 963857187447488528) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035209) (lf 8264961095818015064110) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 792723704303091732) (lf 16040943787) (lf 16040943787))) (node (node (lf 5838921751) (lf 89620666875920) (lf 5838921751) (lf 5838921751)) (node (lf 103916265447573) (lf 1080981565829988368) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192777) (lf 1135007169977516086) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 1062968270456193062) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1368227) (lf 774711505823563816) (lf 1368227) (lf 1368227)) (node (lf 466985) (lf 756691604454309918) (lf 466985) (lf 466985)) (node (lf 680011) (lf 1080981565829988436) (lf 680011) (lf 680011)) (node (lf 7986815033) (lf 972891882009526342) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 11208417415) (lf 11208417415)) (node (lf 8560118009301034123400) (lf 963880284506996808) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125907571875973) (lf 9298239969427482083368) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 972891877848776712) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745353871) (lf 3162467) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971431) (lf 1080958476085461008) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 8265060175009817395246) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 1107982275423682582) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3825393685) (lf 109955995164688) (lf 3825393685) (lf 3825393685)) (node (lf 65424767508503) (lf 774704903452196892) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151123) (lf 8855446061760190873654) (lf 5839151123) (lf 5839151123)) (node (lf 16175145169) (lf 936857585956028486) (lf 16175145169) (lf 16175145169))) (node (node (lf 125905424130181) (lf 94563637682220) (lf 125905424130181) (lf 125905424130181)) (node (lf 94905178124558540946620442) (lf 7379508364282998194206) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 96766955577364) (lf 8389369933) (lf 8389369933)) (lf 16980549869)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 900827139937992756) (lf 100617059360903) (lf 100617059360903)) (node (lf 8389107757) (lf 8855337962174994251806) (lf 8389107757) (lf 8389107757)) (node (lf 1843421) (lf 127557845606504) (lf 1843421) (lf 1843421))) (node (node (lf 9597722763) (lf 3391803) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059428) (lf 138546787287075) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1646665) (lf 1080958476085624876) (lf 1646665) (lf 1646665)) (node (lf 7584161895) (lf 1044931879969292300) (lf 7584161895) (lf 7584161895))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 918834384642424848) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1008905279020466228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 8560118002699601379364) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 85837127663780156267462668) (lf 85766403784732) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 135801968418967) (lf 9297978754052024352796) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415315) (lf 1135024762163740736) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852564565) (lf 9002893914660080746552) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999397) (lf 100061195821110) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819292335) (lf 8264916056523206393896) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 792724803009429512) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3211591) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 85766202163216) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 8855446056262632734764) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 7674584203072756809742) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 98966516703378) (lf 3506553) (lf 98966516703378) (lf 98966516703378)) (node (lf 64325524299797) (lf 1080973869248479248) (lf 64325524299797) (lf 64325524299797)) (node (lf 130855844004038) (lf 8265105214304626065460) (lf 130855844004038) (lf 130855844004038)) (node (lf 16175194287) (lf 118759068319782) (lf 16175194287) (lf 16175194287))) (node (node (lf 105014031999119) (lf 878300893987373086) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362543159) (lf 9298077833243826683932) (lf 4362543159) (lf 4362543159)) (node (lf 15034163414) (lf 9298239987019668127816) (lf 15034163414) (lf 15034163414)) (node (lf 7986798647) (lf 8781713129760258621496) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2617368583) (lf 3522845) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222821) (lf 123151745286179) (lf 101716705222821) (lf 101716705222821)) (node (lf 1614019) (lf 1134999473396121640) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 7674674271766769500168) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 11142328842320922066958) (lf 819747494782369808) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560226109437932765320) (lf 918829986595995694) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722712141) (lf 118759068172308) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 118208171532435) (lf 86865915133968) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025301) (lf 1135039055815114768) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 8855337975369133785142) (lf 14027432137) (lf 14027432137)) (node (lf 1657386792527921232) (lf 936849889374634040) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 29140078370853) (lf 92369916166184) (lf 29140078370853) (lf 29140078370853)) (node (lf 12416630952) (lf 6715389548831227346974) (lf 12416630952) (lf 12416630952)) (node (lf 1810587) (lf 1135039055815114836) (lf 1810587) (lf 1810587)) (node (lf 206716105818168) (lf 1044953874765250640) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 1122313) (lf 3457321) (lf 1122313) (lf 1122313)) (node (lf 3020251147) (lf 1135017065582231619) (lf 3020251147) (lf 3020251147)) (node (lf 1026930679425286276) (lf 7895990184446622285868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 1071975467697684488) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898505) (lf 3342691) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010555477762724118670) (lf 95661806960656) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 1008901980485746734) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 972891878788300822) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 153933104447496) (lf 5637693456) (lf 153933104447496) (lf 153933104447496)) (node (lf 93694038668630720082395158) (lf 6641611578635998052380) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1089988771729391762) (lf 109956800512064) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1990771) (lf 1062963873080770640) (lf 1990771) (lf 1990771))) (node (node (lf 6641602578041397330052) (lf 1135001675037114412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548443) (lf 9297969747952281223198) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 936838892849070116) (lf 16980386013) (lf 16980386013)) (lf 1958079))))) (node (node (node (node (node (lf 286727) (lf 16980517089) (lf 286727) (lf 286727)) (node (lf 30239724216359) (lf 95668451049518) (lf 30239724216359) (lf 30239724216359)) (node (lf 1400987) (lf 8855256897381701435422) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 101166881923128) (lf 6510338135) (lf 6510338135))) (node (node (lf 40134926016521) (lf 3457327) (lf 40134926016521) (lf 40134926016521)) (node (lf 15772000427) (lf 1008918479804039244) (lf 15772000427) (lf 15772000427)) (node (lf 12027736542807803314182) (lf 8855247897879028072492) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 6789041407241773760524) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023080250851336) (lf 3359083) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8781505959233624260750) (lf 1008901980485435408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 9298122879135705120814) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 792724804888477732) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 253979) (lf 123151745310736) (lf 253979) (lf 253979)) (node (lf 101717107957927) (lf 9297942725255005323292) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308434414017740820) (lf 112155823800384) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443662515) (lf 130856380661870) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1089541) (lf 3211529) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1008905279020367907) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12684992669) (lf 8855355976573503766558) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 6789041405042750504968) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 1135024762163740707) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 918828887621337132) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161833) (lf 8707691942095406694412) (lf 7584161833) (lf 7584161833))) (node (node (lf 1946329093) (lf 3539313) (lf 1946329093) (lf 1946329093)) (node (lf 12282405043) (lf 1135007169977434128) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 8265042163909842763828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929839) (lf 8560226089090658467876) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14832345229) (lf 963859940924637212) (lf 14832345229) (lf 14832345229)) (node (lf 9076653869361651925158) (lf 1008892084880932892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 8265060189303468556360) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 8560226100085774745656) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 13221601413) (lf 13221601413)) (node (lf 10920940896786378424328) (lf 1135007169977540662) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1564831) (lf 8264952085320225423400) (lf 1564831) (lf 1564831)) (node (lf 1990851) (lf 882802293115224072) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835723) (lf 3424585) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 1134992876326060048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 7527082325669036064814) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 1044931880103510030) (lf 1925227) (lf 1925227))) (node (node (lf 2080563219) (lf 3391869) (lf 2080563219) (lf 2080563219)) (node (lf 101716973740197) (lf 1080976068271767568) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 9298239976024551850036) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 972878685722312742) (lf 16040911023) (lf 16040911023))) (node (node (lf 15033680028) (lf 86867056287774) (lf 15033680028) (lf 15033680028)) (node (lf 4362543157) (lf 8265105201110486532124) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 8265105227498765598796) (lf 761939) (lf 761939)) (node (lf 16577880247) (lf 8560181070686570725444) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 9597689991) (lf 9597689991)) (node (lf 128105521225897) (lf 131952334995520) (lf 128105521225897) (lf 128105521225897)) (node (lf 46734412161093) (lf 9298077839840896450600) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 7305793433487435923464) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879765196806) (lf 3375457) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 131403519221931) (lf 810742494416699408) (lf 131403519221931) (lf 131403519221931)) (node (lf 7181279307) (lf 1135002771931004974) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930637) (lf 972891878654083092) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782145159) (lf 98966985670672) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002857885867424759956) (lf 756690503600504860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 9298077847537477845046) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194345) (lf 1098979475960266808) (lf 16175194345) (lf 16175194345))) (node (node (lf 88255274414891845003001860) (lf 783720904101576748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 499739) (lf 8855211861385427648542) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 747682759421771784) (lf 6510321749) (lf 6510321749)) (node (lf 1007723) (lf 9003074071839315427408) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1008913530592428078) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575917) (lf 86867056263198) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 14496956539) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92368171745412) (lf 3359031) (lf 92368171745412) (lf 92368171745412)) (node (lf 8633859947400709554314) (lf 1135019269370642508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503794375) (lf 8264961094718503436332) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 972859992279531532) (lf 15638257831) (lf 15638257831))) (node (node (lf 82814444134824463330082835) (lf 3162479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132503030833321) (lf 918833285130780688) (lf 132503030833321) (lf 132503030833321)) (node (lf 130305886871693) (lf 7379517383576880857140) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057627309) (lf 828759099465728036) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269907) (lf 138546787147792) (lf 1269907) (lf 1269907)) (node (lf 105015777091735) (lf 8264952078723155656732) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 1135019264605519936) (lf 65426780905495) (lf 65426780905495)) (node (lf 1108019665060905138) (lf 1099005864239333480) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 1080962877555081268) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564735) (lf 1080950779504394270) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 972859992011096072) (lf 1892581) (lf 1892581))) (node (node (lf 42332338626571) (lf 3547567) (lf 42332338626571) (lf 42332338626571)) (node (lf 130303739125901) (lf 1135030262339436640) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 963864884029325356) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1044953870201847820) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5704687637) (lf 3277175) (lf 5704687637) (lf 5704687637)) (node (lf 16308953267) (lf 117653516058640) (lf 16308953267) (lf 16308953267)) (node (lf 16040730823) (lf 8265060178308352278580) (lf 16040730823) (lf 16040730823)) (node (lf 1648378493627318318) (lf 9076734923155465437220) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10551816850382935736334) (lf 1080971123422527516) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9076653868811560468630) (lf 8265042150715703230492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004270019068102) (lf 1080973869248577608) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 138554908754100) (lf 1062968271664152632) (lf 138554908754100) (lf 138554908754100)))) (node (node (node (lf 7231862348606289805445) (lf 3490073) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 112155286855744) (lf 128104447402149) (lf 128104447402149)) (node (lf 175926223028284) (lf 8264961092519480180776) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852597349) (lf 1044931879700856840) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552966797) (lf 3457357) (lf 112711552966797) (lf 112711552966797)) (node (lf 25841409253391) (lf 900806791724777488) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 9297969756748374245422) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 972891878251429902) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691241495) (lf 3506557) (lf 3691241495) (lf 3691241495)) (node (lf 134702322573477) (lf 131948912214032) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 963870381587300406) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 9002839861568947552294) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 303139) (lf 1134996726899245086) (lf 303139) (lf 303139)) (node (lf 4362543145) (lf 6346436652957855711262) (lf 4362543145) (lf 4362543145)) (node (lf 778323) (lf 9298167931624653324364) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 1062968272469459012) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10134610055) (lf 3260709) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 138551552344128) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115943859833552900) (lf 9298122875837170237480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 7674737322161552801800) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 3490145) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458762415) (lf 94563637493776) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925323) (lf 8855337970971087274030) (lf 1925323) (lf 1925323)) (node (lf 59930162339885) (lf 792724803948953622) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 963870385950048390) (lf 10939269136) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1499191) (lf 9297915703657241051164) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 8265105215404137693238) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 118760410579012) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 125905692598437) (lf 94562496806956) (lf 125905692598437) (lf 125905692598437)) (node (lf 516123) (lf 8264925058224903012382) (lf 516123) (lf 516123)) (node (lf 6241820749) (lf 1044920334828765192) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675216444) (lf 1071986468182671468) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 98966985769012) (lf 127005338443943) (lf 127005338443943)) (node (lf 4094074909) (lf 1134993975837982750) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818512) (lf 118761215098907) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 109962438189188) (lf 3506487) (lf 109962438189188) (lf 109962438189188)) (node (lf 59927477723173) (lf 123158389325908) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430036103) (lf 94563637657644) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 828759097855115276) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3309935) (lf 12013723795) (lf 12013723795)) (node (lf 131953275027624) (lf 1135006070465789968) (lf 131953275027624) (lf 131953275027624)) (node (lf 130306960629957) (lf 918833285130879028) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 1098975077108449316) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10478164980977407000588) (lf 810737553593761820) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 135802102669463) (lf 7379517370382741323804) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419007622332438) (lf 138546787287104) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852679221) (lf 7674728341350577111096) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4630683653) (lf 3440913) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 100066497396790) (lf 57728185999399) (lf 57728185999399)) (node (lf 4228309039) (lf 8855446048566051340318) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 7674584199774221926408) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 3293509) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812916909) (lf 1135039055815114819) (lf 130304812916909) (lf 130304812916909)) (node (lf 12101532530700077006856) (lf 8265105209906579554348) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 132506789388457) (lf 9003074034455920082956) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 99516339626117) (lf 3424633) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140480991253) (lf 918844280247222288) (lf 29140480991253) (lf 29140480991253)) (node (lf 13624729743) (lf 1008905279020630068) (lf 13624729743) (lf 13624729743)) (node (lf 132507192058031) (lf 1098997067341004836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671546511) (lf 774708756708950046) (lf 10671546511) (lf 10671546511)) (node (lf 3825655861) (lf 7896125283639350624284) (lf 3825655861) (lf 3825655861)) (node (lf 1108003719927611542) (lf 9298122893429356281928) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986896983) (lf 8707908139066776682552) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 2617319431) (lf 3440925) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 5637693504) (lf 101716168335497) (lf 101716168335497)) (node (lf 581699) (lf 963862685005905960) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1107982274484158472) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828892453707914) (lf 3490133) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 61026049777679) (lf 1008893184392282128) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 8855256906177794457646) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 7674584206371291693076) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832447049751) (lf 85766403489808) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859493557) (lf 1135024762163740688) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750363153) (lf 7527172402059630149686) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792662171752) (lf 1071975469710950438) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1400995) (lf 810740302842593320) (lf 1400995) (lf 1400995)) (node (lf 101717107974313) (lf 7895963155152276619294) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825608356753915930) (lf 1135024762163740756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7852597305) (lf 8560226107782356140102) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 13355901063) (lf 13355901063)) (node (lf 8560118009301034107016) (lf 1008916274136809507) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1026932878649893058) (lf 6641611587432091074604) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986815079) (lf 8560226073697495678984) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206178758790) (lf 3195235) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384971407) (lf 1135001672419213328) (lf 131403384971407) (lf 131403384971407)) (node (lf 42336231399437) (lf 8855355985369596788782) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824868412175078228012) (lf 7674674279463350894614) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3825393673) (lf 112161125400592) (lf 3825393673) (lf 3825393673)) (node (lf 30239992635415) (lf 8264916049926136627228) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309215443) (lf 9298167919530025418806) (lf 16309215443) (lf 16309215443)) (node (lf 16175145137) (lf 118760544796742) (lf 16175145137) (lf 16175145137))) (node (node (lf 99517413499013) (lf 963864889196724268) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564861) (lf 810734799982854174) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 96766956363796) (lf 6241755165) (lf 6241755165)) (lf 1139544861982818492)))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 918833290969448500) (lf 127005875364007) (lf 127005875364007)) (node (lf 8389107741) (lf 9298059819944828796958) (lf 8389107741) (lf 8389107741)) (node (lf 15101272273) (lf 792710509358055432) (lf 15101272273) (lf 15101272273))) (node (node (lf 11476770955) (lf 3473723) (lf 11476770955) (lf 11476770955)) (node (lf 11068532857727317475340) (lf 138549404860500) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535120453701) (lf 1135001672419377196) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274537) (lf 1098975075497836556) (lf 7047274537) (lf 7047274537))) (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 100061195714576) (lf 3557187603) (lf 3557187603)) (node (lf 8117504253868195217548) (lf 1080962874132135988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368015970476) (lf 9002839860469435924516) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10537312397) (lf 107212853215260) (lf 10537312397) (lf 10537312397)) (node (lf 105015642742935) (lf 900805692213428252) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 1080987063388209216) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 7674737348549831868472) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11074084997) (lf 3391763) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 1008906378532012067) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292319) (lf 783718698434543656) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 6789149491433807593480) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 918820090991050768) (lf 130304812884109) (lf 130304812884109)) (node (lf 110514274869385) (lf 9298167914032467279916) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461608) (lf 7674593210272011567118) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 98966046916740) (lf 3539321) (lf 98966046916740) (lf 98966046916740)) (node (lf 64324987297813) (lf 1135017065582231568) (lf 64324987297813) (lf 64324987297813)) (node (lf 114362766901390) (lf 8855401024664405458996) (lf 114362766901390) (lf 114362766901390)) (node (lf 1958123) (lf 1044931881714122790) (lf 1958123) (lf 1958123))) (node (node (lf 855771350710796430) (lf 819744752982736926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 3825655849) (lf 963856087936303132) (lf 3825655849) (lf 3825655849)) (node (lf 14564376776) (lf 963882476215369804) (lf 14564376776) (lf 14564376776)) (node (lf 7986667575) (lf 9003074058645175894072) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 4764852231) (lf 4764852231)) (node (lf 97318121808009) (lf 123156241842240) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630403) (lf 8265042157312772997160) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 972878683709046792) (lf 15906709733) (lf 15906709733))) (node (node (lf 25839664226315) (lf 3359067) (lf 25839664226315) (lf 25839664226315)) (node (lf 11142328850567594852366) (lf 92363272028176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262138234951729288) (lf 95663149285422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722712109) (lf 1098975076034707476) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 118209782145171) (lf 92369915805712) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996881045) (lf 711654507326717980) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 9298059833138968330294) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107241) (lf 118759605272632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29140078338053) (lf 92364614426664) (lf 29140078338053) (lf 29140078338053)) (node (lf 12416614568) (lf 774706001621647390) (lf 12416614568) (lf 12416614568)) (node (lf 1728715) (lf 8855446079352376918102) (lf 1728715) (lf 1728715)) (node (lf 206716105719864) (lf 1062968273274765392) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 1140924423) (lf 3391789) (lf 1140924423) (lf 1140924423)) (node (lf 3154468875) (lf 1135017070347386952) (lf 3154468875) (lf 3154468875)) (node (lf 1026932878448541828) (lf 8264925065921484406828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 1098997065461956616) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361882121) (lf 3178857) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959783715651750) (lf 900815587817930768) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 1080959575597416494) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1044953870872936470) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 153935386165268) (lf 117653515821072) (lf 153935386165268) (lf 153935386165268)) (node (lf 93696104730989123407855654) (lf 783712101364776988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 963880277192015936) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 1071971072335528016) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412490009117514285188) (lf 95668450885678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564851) (lf 819741997895434270) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1044925283906158628) (lf 15101304989) (lf 15101304989)) (lf 16510730430))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16913400032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 95663149309998) (lf 30239724199943) (lf 30239724199943)) (node (lf 855787295240175770) (lf 9297978755151535980574) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338079) (lf 114361021718608) (lf 6510338079) (lf 6510338079))) (node (node (lf 79791760605864921497911300) (lf 3506479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452171) (lf 1080976068271767619) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 9297969755648862617644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 972855594232954892) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080250834952) (lf 3178861) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 97318524526761) (lf 1080959575597105168) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827939109294114897932) (lf 8855446057362144362542) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 6789149506826970382372) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 221203) (lf 123158389325840) (lf 221203) (lf 221203)) (node (lf 101717107957911) (lf 810733699129049116) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 963882476215304256) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 134154915545204) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 872488965) (lf 3293449) (lf 872488965) (lf 872488965)) (node (lf 8486322021408760414342) (lf 1008905283517022260) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16980091053) (lf 9298077834343338311710) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 972855593964519432) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3473729) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 1135024764781297750) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259986953) (lf 7896125292435443646508) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 972885281047347212) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3557007381) (lf 3277173) (lf 3557007381) (lf 3557007381)) (node (lf 12148170899) (lf 109955995140112) (lf 12148170899) (lf 12148170899)) (node (lf 14027415751) (lf 9298059832039456702516) (lf 14027415751) (lf 14027415751)) (node (lf 62129856897071) (lf 8707800041680603316260) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14832607389) (lf 1008895937198424092) (lf 14832607389) (lf 14832607389)) (node (lf 9076653869361651925142) (lf 1080949679992602652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 8855355999663247949896) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 8707800052675719594040) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824421) (lf 109962102112320) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047702584) (lf 9297969753449839362088) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 891809492369981448) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 3457353) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 774706000279355408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013061) (lf 810743596075876398) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449976939) (lf 1098975075632054286) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691175955) (lf 3416479) (lf 3691175955) (lf 3691175955)) (node (lf 101716973740181) (lf 1135019264605519888) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 900819985864589366) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 8560118003799113007142) (lf 16040911023) (lf 16040911023))) (node (node (lf 15033680028) (lf 1080953531370700830) (lf 15033680028) (lf 15033680028)) (node (lf 4362543157) (lf 8855401011470265925660) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 8855401037858544992332) (lf 761931) (lf 761931)) (node (lf 16577781975) (lf 972891881875308612) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289417) (lf 131948912074816) (lf 128104984289417) (lf 128104984289417)) (node (lf 55531042086981) (lf 1008898681950863400) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 7674728314962298044424) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911371) (lf 3408225) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155303) (lf 819749693805658128) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679563) (lf 7527172397661583638574) (lf 1679563) (lf 1679563)) (node (lf 68727060930605) (lf 1062968269248233492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 819742003734659206) (lf 98960543219728) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9002839869819446395028) (lf 7527028272577902870556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178579145) (lf 1008906378532257846) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 1107986675215024184) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88255274414894044026257412) (lf 810742501865848876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1007677) (lf 7379481342685233922078) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 96766150270984) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 1071984269159415912) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1080959575597277230) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575901) (lf 963857187447767070) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 134152230699035) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 109960357789828) (lf 3408183) (lf 109960357789828) (lf 109960357789828)) (node (lf 1417261) (lf 117658683621460) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 8855256905078282829868) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 7674584201973245181964) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409704) (lf 98961684070416) (lf 97318457409704) (lf 97318457409704)) (node (lf 130306155323589) (lf 8264961099116549947444) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 936845490522816548) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269899) (lf 734173611149213724) (lf 1269899) (lf 1269899)) (node (lf 135802505339063) (lf 8855247889082935050268) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104422856248672326) (lf 117653516222528) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007157) (lf 1099008063262589036) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 1080962874132160564) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592311) (lf 1134993975838146590) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 6125057697579801018376) (lf 1925349) (lf 1925349))) (node (node (lf 42333143932939) (lf 3178821) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390243469) (lf 1135030259721961539) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 1008900880974118956) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 1062968268711362572) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46732801187861) (lf 3309943) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308920467) (lf 123151745286160) (lf 16308920467) (lf 16308920467)) (node (lf 14027382927) (lf 8855355988668131672116) (lf 14027382927) (lf 14027382927)) (node (lf 16175194347) (lf 1044953871812460580) (lf 16175194347) (lf 16175194347))) (node (node (lf 10551960965571011592206) (lf 1134996726765027356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1515577) (lf 8855337961075482624028) (lf 1515577) (lf 1515577)) (node (lf 972895731106496662) (lf 1135017065582329928) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 134706416615604) (lf 1071975470918910008) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1105927) (lf 3522841) (lf 1105927) (lf 1105927)) (node (lf 101716705222823) (lf 112163272884288) (lf 101716705222823) (lf 101716705222823)) (node (lf 175926223028280) (lf 900812289283194920) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258181) (lf 1062946278210371592) (lf 7047258181) (lf 7047258181))) (node (node (lf 774704907278172292) (lf 3490125) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026049810471) (lf 918821190502694928) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668971721) (lf 819750793988456494) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 1098997065864609806) (lf 15906726059) (lf 15906726059))) (node (node (lf 5838725143) (lf 3539325) (lf 5838725143) (lf 5838725143)) (node (lf 134702322573461) (lf 138546787287056) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395921) (lf 1008906378532094006) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946257) (lf 7674737338654227218470) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 319523) (lf 1134993975838007326) (lf 319523) (lf 319523)) (node (lf 4362543145) (lf 756691603112132638) (lf 4362543145) (lf 4362543145)) (node (lf 1007711) (lf 9298239989218691383372) (lf 1007711) (lf 1007711)) (node (lf 7986913385) (lf 1098997069488488516) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 11208351879) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 109956800512067) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125907840344261) (lf 8855446054063609479208) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 972886380290555912) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480967) (lf 3514795) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221903) (lf 963864884028997648) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663115) (lf 9298059828740921819182) (lf 1663115) (lf 1663115)) (node (lf 68726792233005) (lf 828759098526203926) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851398) (lf 4496818192) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 31339772698647) (lf 774704902110019612) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 8855401025763917086774) (lf 5839167571) (lf 5839167571)) (node (lf 16175177937) (lf 1044942877501489220) (lf 16175177937) (lf 16175177937))) (node (node (lf 99517145063557) (lf 107213926957100) (lf 99517145063557) (lf 99517145063557)) (node (lf 1007679) (lf 8855220868584682405918) (lf 1007679) (lf 1007679)) (node (lf 8389369941) (lf 828739301008433164) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050138345532) (lf 1099008065946943596) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 100616656707719) (lf 98960543318068) (lf 100616656707719) (lf 100616656707719)) (node (lf 8389107765) (lf 7527172388865490616350) (lf 8389107765) (lf 8389107765)) (node (lf 193520556802128) (lf 118761215713360) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 1138699) (lf 3522871) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 131952334995540) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503777927) (lf 963864884029161516) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 936845488912203788) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3342703) (lf 14161207443) (lf 14161207443)) (node (lf 131953275011240) (lf 100059853537296) (lf 131953275011240) (lf 131953275011240)) (node (lf 121509793800333) (lf 98961684168756) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 7674674287159932289060) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10478164998020038606868) (lf 819744752848519196) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 100617327796375) (lf 819740899725983772) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248573974) (lf 1008923970718318656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566549) (lf 972885284000137272) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630814725) (lf 3457297) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 100060054945846) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228309023) (lf 9298167906335885885470) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 972867688592605192) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3342661) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577741) (lf 756690501989793808) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614661) (lf 8855401020266358947884) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 792716007318929422) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 810733704834072708) (lf 3449251) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 64324987412517) (lf 109956800512016) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040681615) (lf 1080962874132299828) (lf 16040681615) (lf 16040681615)) (node (lf 1974511) (lf 828759099599945766) (lf 1974511) (lf 1974511))) (node (node (lf 12819095703) (lf 783715955963707422) (lf 12819095703) (lf 12819095703)) (node (lf 35737953558569) (lf 8265060165114212745244) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622509769) (lf 8855446071655795523656) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986896951) (lf 8781695115361749106744) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 117653516058659) (lf 128105521160359) (lf 128105521160359)) (node (lf 614467) (lf 1008898681950699560) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 7231952413996934955016) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980775231620) (lf 3539285) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142112669538808283150) (lf 1080950779503951888) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769540) (lf 9297978763947629002798) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1071986469458493610) (lf 828759098391986196) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84023517546408279781031942) (lf 107212852920336) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 1080987063388209168) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843385361) (lf 900819986669961270) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662171728) (lf 882806693846089784) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1466531) (lf 92369916002344) (lf 1466531) (lf 1466531)) (node (lf 101717040857256) (lf 8855193846986918133790) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810643) (lf 1080987063388209236) (lf 1810643) (lf 1810643)) (node (lf 206716105818216) (lf 1044953874094161990) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 1080973869248479299) (lf 1400875) (lf 1400875)) (node (lf 918844288368394372) (lf 783720897457799212) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274567) (lf 1044953869933412360) (lf 7047274567) (lf 7047274567))) (node (node (lf 9346855575561) (lf 3228003) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015105872015) (lf 810743593928343568) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162629) (lf 9298077843139431333934) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 972878684648570902) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3825377289) (lf 112155286855696) (lf 3825377289) (lf 3825377289)) (node (lf 65424633258023) (lf 8855211860285916020764) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134419) (lf 9298239977124063477814) (lf 14430134419) (lf 14430134419)) (node (lf 16174948529) (lf 1044943977013116998) (lf 16174948529) (lf 16174948529))) (node (node (lf 125906229502117) (lf 1008900885470511148) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548467) (lf 8264952079822667284510) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 747687708499165220) (lf 8389369885) (lf 8389369885)) (lf 2023663)))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 127005338427527) (lf 98966985932852) (lf 127005338427527) (lf 127005338427527)) (node (lf 12685058221) (lf 918821191039942686) (lf 12685058221) (lf 12685058221)) (node (lf 15101272273) (lf 6789032397843495747592) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624254603) (lf 3350935) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 138546787287107) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259987013) (lf 900814489111822380) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161893) (lf 7231952416195958210572) (lf 7584161893) (lf 7584161893))) (node (node (lf 1946329107) (lf 3457393) (lf 1946329107) (lf 1946329107)) (node (lf 7717953587) (lf 963870381587218448) (lf 7717953587) (lf 7717953587)) (node (lf 8707800064226900869260) (lf 1135006070465888308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 7674728330355460833316) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12684861589) (lf 918823944650850332) (lf 12684861589) (lf 12684861589)) (node (lf 135802505322663) (lf 918820090991345692) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 1135030259721961536) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 972886383511781432) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 1008906383028650038) (lf 57728185999369) (lf 57728185999369)) (node (lf 1564855) (lf 8264925063722461151272) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 972868788104249352) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136196747268) (lf 3260743) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 6936768500368374268044) (lf 963856087935844368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 9298239971626505338924) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 828759097989333006) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 810733704834072708) (lf 3187075) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93089501971846011145191444) (lf 112155823800336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130855844003982) (lf 9298122882434240004148) (lf 130855844003982) (lf 130855844003982)) (node (lf 16040943791) (lf 1098975077242667046) (lf 16040943791) (lf 16040943791))) (node (node (lf 15100797085) (lf 89620801388574) (lf 15100797085) (lf 15100797085)) (node (lf 3825655849) (lf 1008892084881096732) (lf 3825655849) (lf 3825655849)) (node (lf 123159866687688) (lf 1008918473160163404) (lf 123159866687688) (lf 123159866687688)) (node (lf 65428660084791) (lf 9003083065844430651448) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2617434119) (lf 3408159) (lf 2617434119) (lf 2617434119)) (node (lf 101716168319113) (lf 123151745310784) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663171) (lf 918826688598081576) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 8560117987306438590472) (lf 16443580645) (lf 16443580645))) (node (node (lf 25839664226311) (lf 3391835) (lf 25839664226311) (lf 25839664226311)) (node (lf 11142328850567594819598) (lf 92364614205456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262142083443769480) (lf 963865983540789294) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792478797) (lf 7674674278363839266836) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615985488007) (lf 94568939094032) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702322458773) (lf 711654508668895260) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948557) (lf 918834385179476022) (lf 16174948557) (lf 16174948557)) (node (lf 16175194349) (lf 1044936280431722552) (lf 16175194349) (lf 16175194349))) (node (node (lf 88253503491431971867082756) (lf 1008898686447255592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516157) (lf 7379472335485979164702) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 9298167937122211463254) (lf 1663131) (lf 1663131)) (node (lf 206715971502136) (lf 1071975472529522768) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 1140924421) (lf 3457325) (lf 1140924421) (lf 1140924421)) (node (lf 7181033515) (lf 112155823800387) (lf 7181033515) (lf 7181033515)) (node (lf 1630279) (lf 810742495222071340) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1108004264716713992) (lf 7449927719) (lf 7449927719))) (node (node (lf 1224988445433233416) (lf 3211625) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8781442908838841073806) (lf 918829986595848208) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 1135002771931168814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 1062968269382451222) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 153935386165256) (lf 117658683621392) (lf 153935386165256) (lf 153935386165256)) (node (lf 93696104730989123407855638) (lf 783712102706954268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879364) (lf 1008916274136809536) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852679219) (lf 1098992670099800144) (lf 7852679219) (lf 7852679219))) (node (node (lf 8412526037914533249156) (lf 95662008434734) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564843) (lf 7379517371482252951582) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 96768164585510) (lf 16980353229) (lf 16980353229)) (lf 2072817))))) (node (node (node (node (node (lf 1106053) (lf 3162371) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 963865983540813870) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548349) (lf 900806791725056030) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 14496956443) (lf 6376054815) (lf 6376054815))) (node (node (lf 110512261111943) (lf 3391797) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772016811) (lf 1135019267223158860) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504384708614) (lf 819749694476828716) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 792714907673067532) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 1135002771930857488) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871749) (lf 9298167915131978907694) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 7674593222366639472676) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1286299) (lf 131948912074768) (lf 1286299) (lf 1286299)) (node (lf 135802102669491) (lf 7527082315773431414812) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262509764628) (lf 1008918473160097856) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880243) (lf 135254427172982) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1008905279020490804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16980091037) (lf 963857187447930910) (lf 16980091037) (lf 16980091037)) (node (lf 827459) (lf 972858892499451912) (lf 827459) (lf 827459))) (node (node (lf 15944059559947) (lf 3506497) (lf 15944059559947) (lf 15944059559947)) (node (lf 95119232770189) (lf 1135024762163740739) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874309) (lf 8265060173910305767468) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 972891878117212172) (lf 7047028777) (lf 7047028777))) (node (node (lf 5704491029) (lf 3309941) (lf 5704491029) (lf 5704491029)) (node (lf 16308936883) (lf 112155286831120) (lf 16308936883) (lf 16308936883)) (node (lf 16040730827) (lf 918833285667848244) (lf 16040730827) (lf 16040730827)) (node (lf 1648379043718709350) (lf 8781587017975575740452) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 8117414155484147122316) (lf 1008913529384468508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9076626847213796245654) (lf 1134992876326354972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 9298077857433082495048) (lf 135804116164759) (lf 135804116164759)) (node (lf 138554908754148) (lf 8781587028970692018232) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335525) (lf 109955995164736) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047702584) (lf 819747495453573160) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 936845488643768328) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093893) (lf 3539273) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 819741997224149008) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668906181) (lf 8264952088618760306734) (lf 128107668906181) (lf 128107668906181)) (node (lf 109412288176133265261412394) (lf 7674674275065304383502) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5838659603) (lf 3441021) (lf 5838659603) (lf 5838659603)) (node (lf 134702591025331) (lf 117653516222480) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843418185) (lf 918834384642506806) (lf 62127843418185) (lf 62127843418185)) (node (lf 1958063) (lf 8707691956389057855526) (lf 1958063) (lf 1958063))) (node (node (lf 1835166) (lf 1080950779504255006) (lf 1835166) (lf 1835166)) (node (lf 3825639465) (lf 9298122869240100470812) (lf 3825639465) (lf 3825639465)) (node (lf 1007709) (lf 9298122895628379537484) (lf 1007709) (lf 1007709)) (node (lf 16577781943) (lf 8560226106682844512324) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 138549404860480) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681079912863791333380) (lf 1080956277062533160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 972885280778911752) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480971) (lf 3440993) (lf 10671480971) (lf 10671480971)) (node (lf 97318524477583) (lf 94562295316496) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 900815588623450158) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 1098997066267262996) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963857191810515078) (lf 100066497314832) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857884217955877012) (lf 756690504942682140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353741) (lf 1080963973643927606) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194289) (lf 891820490170613828) (lf 16175194289) (lf 16175194289))) (node (node (lf 99517413531813) (lf 819749701120606252) (lf 99517413531813) (lf 99517413531813)) (node (lf 516147) (lf 783713202218582046) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 96767426232328) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 1099005866923688040) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 1135002774548742190) (lf 100617059377319) (lf 100617059377319)) (node (lf 8389140541) (lf 1008893184392560670) (lf 8389140541) (lf 8389140541)) (node (lf 193520556818524) (lf 118760409694235) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 900812293645844612) (lf 3424567) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 24741897609229) (lf 123156241842260) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 900814488306450476) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 792724803277864972) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3244399) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328744) (lf 963869282075574288) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 114912724033677) (lf 8855256909476329340980) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 118759068303396) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1286173) (lf 756694358065217564) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 9297969746852769595420) (lf 101717107859607) (lf 101717107859607)) (node (lf 12617996332616565440534) (lf 123151745450048) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389566579) (lf 1099009162774216814) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4630618117) (lf 3375377) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 1135006073083625524) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592303) (lf 8855401012569777553438) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 792723703497785352) (lf 1990885) (lf 1990885))) (node (node (lf 24740152582149) (lf 3195205) (lf 24740152582149) (lf 24740152582149)) (node (lf 130304007577765) (lf 1135030264486920288) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532530700077023300) (lf 1080958476085788716) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108608430249) (lf 1071975467966119948) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 83418980840616371454885892) (lf 3375481) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8929043885775664726162) (lf 131948912050192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730767) (lf 9298077846437966217268) (lf 16040730767) (lf 16040730767)) (node (lf 132507192090799) (lf 1062968270321975332) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10551960982613777399830) (lf 1134992876326379548) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953558581) (lf 9298059818845317169180) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108004270019068054) (lf 8265105225299742343240) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 138554908639412) (lf 1098997068683182136) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1006706695) (lf 3375389) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824393) (lf 5637668899) (lf 97318121824393) (lf 97318121824393)) (node (lf 175926223011896) (lf 918826688061112360) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258149) (lf 1071953477465128968) (lf 7047258149) (lf 7047258149))) (node (node (lf 918820095354028164) (lf 3391829) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 34637770711055) (lf 86867055984656) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311039013001) (lf 7379517380278345973806) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 972859992816402452) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838659591) (lf 3383707) (lf 5838659591) (lf 5838659591)) (node (lf 103916265447589) (lf 1008923970718318608) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418129) (lf 1080963973643763766) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 1044953871946678310) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1351843) (lf 1135014319085289502) (lf 1351843) (lf 1351843)) (node (lf 532537) (lf 7379454321087469649950) (lf 532537) (lf 532537)) (node (lf 778267) (lf 1008923970718318676) (lf 778267) (lf 778267)) (node (lf 7986913337) (lf 1108004268743245892) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 13355835527) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 109964249694280) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 112713432342661) (lf 9298167911833444024360) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 8560181037701221892104) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745222791) (lf 3539297) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 1008900880973791248) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 7896125293534955274286) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630956) (lf 118759068188694) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1543675913) (lf 13086752784) (lf 1543675913) (lf 1543675913)) (node (lf 65424767508519) (lf 7527046286976412385308) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718232147) (lf 9298122883533751631926) (lf 7718232147) (lf 7718232147)) (node (lf 16175177905) (lf 1062957276011003972) (lf 16175177905) (lf 16175177905))) (node (node (lf 125906229469349) (lf 94568939421740) (lf 125906229469349) (lf 125906229469349)) (node (lf 417835) (lf 810734798640676894) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 828739305504964620) (lf 6241820701) (lf 6241820701)) (node (lf 114852565098911132447113276) (lf 1108019663248212084) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 107214463828020) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094009373) (lf 900806792530427934) (lf 4094009373) (lf 4094009373)) (node (lf 15101305049) (lf 118761215451216) (lf 15101305049) (lf 15101305049))) (node (node (lf 1006739467) (lf 3359035) (lf 1006739467) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 131948912214083) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8486466154191170060422) (lf 1008900880973955116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 118759068106764) (lf 1908841) (lf 1908841))) (node (node (lf 14161436819) (lf 3375473) (lf 14161436819) (lf 14161436819)) (node (lf 1466419) (lf 900819985864507408) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 963869282075672628) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 972878685588095012) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10478164998020038606860) (lf 89620667170844) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 135801968418983) (lf 8855256896282189807644) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 1080981565829988416) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566517) (lf 8707746009480191049784) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 9463472261) (lf 3490065) (lf 9463472261) (lf 9463472261)) (node (lf 31338833158153) (lf 100066497560630) (lf 31338833158153) (lf 31338833158153)) (node (lf 4228243487) (lf 9298239963929923944478) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 8560027915313891016712) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3162439) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884133) (lf 810733698323546128) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125765) (lf 9298122878036193493036) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789159081) (lf 7674521152677973508110) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 85771907383428) (lf 3473785) (lf 85771907383428) (lf 85771907383428)) (node (lf 64325255864357) (lf 1008916274136809488) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040648847) (lf 1135006070466052148) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 936845490657034278) (lf 16175194287) (lf 16175194287))) (node (node (lf 12819095695) (lf 810737553727979550) (lf 12819095695) (lf 12819095695)) (node (lf 4362543159) (lf 8855355975473992138780) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687688) (lf 9298167929425630068808) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986798679) (lf 9003056044246666379320) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 117653516083264) (lf 128104447402121) (lf 128104447402121)) (node (lf 680003) (lf 1080956277062369320) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 7305739390291907379208) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828892453707908) (lf 3359063) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11142328850567594852390) (lf 1134993975837704208) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7969930299079227113608) (lf 900815587818078254) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 936845489449074708) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488019) (lf 89620801110032) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702591025317) (lf 1135030259721961488) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192721) (lf 8265042165009354391606) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662138960) (lf 891813893100847160) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1351717) (lf 918826693899681832) (lf 1351717) (lf 1351717)) (node (lf 12416630964) (lf 9297915704756752678942) (lf 12416630964) (lf 12416630964)) (node (lf 1810635) (lf 1135030259721961556) (lf 1810635) (lf 1810635)) (node (lf 1693418338862825528) (lf 1098997069622706246) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 1135017068199903304) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 7379481350381815316524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 1062968268442927112) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898509) (lf 3309923) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403384938639) (lf 819750793317302288) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 963865983540953134) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 972885281718435862) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1261038683465875464) (lf 10939432976) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 65424633159703) (lf 9297933718055750565916) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309182611) (lf 918844280247222336) (lf 16309182611) (lf 16309182611)) (node (lf 8892402629997261095088) (lf 118761215885392) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 125906229436549) (lf 1008913530458210348) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548459) (lf 8855247890182446678046) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 96768030367780) (lf 15101305037) (lf 15101305037)) (lf 2023615)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 98961684193332) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12685058205) (lf 7896125284738862252062) (lf 12685058205) (lf 12685058205)) (node (lf 1843417) (lf 972854494452875272) (lf 1843417) (lf 1843417))) (node (node (lf 11476787339) (lf 3375425) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 1080981569252753494) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 40136939708425) (lf 8265042159511796252716) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258153) (lf 7674674273965792755724) (lf 7047258153) (lf 7047258153))) (node (node (lf 3556941843) (lf 3482023) (lf 3556941843) (lf 3556941843)) (node (lf 3691405331) (lf 1008906378532012048) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132620) (lf 7527172400960118521908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007367613317292) (lf 7674737337554715590692) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14832345237) (lf 89620667334684) (lf 14832345237) (lf 14832345237)) (node (lf 135801968320663) (lf 85767544635420) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1135039055815114816) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329169461) (lf 9002902921859335503928) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10000375941) (lf 3293461) (lf 10000375941) (lf 10000375941)) (node (lf 10920724715757726105608) (lf 1080963977066709046) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12819226783) (lf 810740296198815784) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 8560036922513145774088) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049483) (lf 3293511) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488486564) (lf 1008892084880637968) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906183) (lf 810743594733699118) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110232232) (lf 936845489046421518) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 98966516703364) (lf 3219847) (lf 98966516703364) (lf 98966516703364)) (node (lf 93091568025198314593337364) (lf 963882476215304208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130855843971214) (lf 8855446060660679245876) (lf 130855843971214) (lf 130855843971214)) (node (lf 16040943791) (lf 1107982276497424422) (lf 16040943791) (lf 16040943791))) (node (node (lf 1294492) (lf 86865915412510) (lf 1294492) (lf 1294492)) (node (lf 466999) (lf 1080949679992766492) (lf 466999) (lf 466999)) (node (lf 15034163400) (lf 1080976068271833164) (lf 15034163400) (lf 15034163400)) (node (lf 13798700558169410289718) (lf 7674737355146901635140) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764917767) (lf 3440927) (lf 4764917767) (lf 4764917767)) (node (lf 128104447385737) (lf 123158389325888) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728707) (lf 7896125290236420390952) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 8707691939896383438856) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603766799) (lf 3440987) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510375) (lf 963862685005709328) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443753096) (lf 1008901980485582894) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 59930564993069) (lf 972878684514353172) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 118208171532423) (lf 95668450738192) (lf 118208171532423) (lf 118208171532423)) (node (lf 6936804533563976614036) (lf 8855148809891132719132) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 8265060179407863906358) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107217) (lf 1062950678941237304) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88255274414894044227608610) (lf 1080956280485314600) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 499763) (lf 774706002963824670) (lf 499763) (lf 499763)) (node (lf 120960373571738) (lf 9298239994716249522262) (lf 120960373571738) (lf 120960373571738)) (node (lf 1024123) (lf 1098997070293794896) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2751602697) (lf 3506477) (lf 2751602697) (lf 2751602697)) (node (lf 11745468587) (lf 963882476215304259) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504451858498) (lf 7527082324569524437036) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 9003074032256896827400) (lf 7986798663) (lf 7986798663))) (node (node (lf 10035389073414974177288) (lf 3309929) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8781505959783715651726) (lf 95663149137936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 8265105211006091182126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 1071975468637208598) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 153935386148872) (lf 117653516083216) (lf 153935386148872) (lf 153935386148872)) (node (lf 93696104703966975552176150) (lf 7895990175650529263644) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544200348022960848916) (lf 1080973869248479296) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577896691) (lf 127557845778536) (lf 16577896691) (lf 16577896691))) (node (node (lf 8412526040113556504708) (lf 107214061174830) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1466539) (lf 819741999237611550) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 1044926383417786406) (lf 14832738461) (lf 14832738461)) (lf 2072801))))))
set_option maxRecDepth 524288 in
private def p35428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45f630f81c6a2f301a404884d500c6019430f81bb038d451e24e9147093a1144354874b1e4e45ec43b889d1182458c8bc517b86d245e63fa8f2aa2ef166c2ef5175922a1ca28b9d0e511f545c638b916f8c7a1e9a8b6c89d11824442240c453090143ee22d84bb21f545ae3bf86690c8d45a62df84890b71459e33490fca0271164809436986ee0da28b2c027004a3a328b1c67f0b1612128b0c065011d0ea63488069092d0e9e1d383fb0751457e01b9122a2bb015c04b800486d307341b4515b8bee16fa8acc59f092d455e005800702c94556003816686d319dc02e820a86cb0da41fa8364a2a712242d5506f80ea41ba8a8cc851a3a106463e4c85881e10242058c8482db00dc045801101a105a60b6801302d11ebe21886050b891eae272853a8e3f1ebc31787aa8e371c7c316871aa29f158c2fb8522a29b1f7c2f880b721aa1bb414e914b929221f648f887ca2931e5c3ce8d92a28f23ec8a2c93d116e444a8a1c27705b5450633681fea27f0264066513d82ae044c89dc36707ad44e61c68387080944de21c83a0a26b19140105129a2523f62899c10d02cd44c67d18fa70e963e92897cfdd1fb21d2c7ed512d8cca4182895c93d116e44427a6c6750cee3d32894cfdf0fa63e82893c10d0275449604c80f2a2470264068512183a2089e3498226a23f11642fb847a911f24d4447511d88b219b423d511b8132033a88cc345026943268648f7ea22f074c1408020a20701548815115802a191a889c6832223114c2414fef9fde1f4c7d8510f88a6018424249258cae07943d0886b12222492886c3230809442e3e78fa8a213011c09b510783a21a3c3235105a20a2c4c3ca8b0ca20b1e5c3ce8b4c90cf0214433893f1045440e2298483010a22dc49e8820a20315f487fc94711a324d446850fd88b2132487dc03d08f143e632387850bbd43de26386b8a1eb1a1435d50f3877e0f3c6a250f1839641a40f250ef885e111a876c94712671f6440bc817126543ae20787e8a1d3114423350e788a611fa872c93d116d07860e581e08fd31f7c3f450e380ca02323f3c7df0fcd43863ef84150fd1437e228864d094e119a86ec2a50809436e3c085dea1b309fc04f80f281af043409b40d381a6002406b45c58b8a183a86bc183086a052c0d750ad885e42b286ac4190dda1fb2869c6110b8b112c282c8eb11da229a280c5010b8a1412806c5f10dc64032868c607030605340d681398b2241ac42f40938272002c09f40918126001c04850cf808e11d2406c005101a202a04ec019013a05ac866c5a70bbd432e49a8846a1933d6c3e88f86a18f11043fd50c58cbe11ca861c1d1071e095411250c18c9e078285fc1d1049a0e3c112483f8eea0c4a408c811107d42f62ce8496a17707443458251044542e604f82ef01e542de32e86baa16b071c2fd81bea1670cac20250b186460e8a857c5ff038942a60d990a901e542b6207844aa157011c09d50a98032059a853c1870bbd4296086816aa14711640e780490041242e49e890aa14316942ef509fa13623f2459c8e1116542760d98165003203ca84dc93f10cd42663bf87ca90df043c2024815808a0d7409d42e5902a21ba051c18d01450b7e17282df0809421e2fb84e50ab6146a42dd08710b5207e42d881f11c6184284bc2270d1e1a4c3fd50958d260892849c1d1044d42460898164a11f04340b2508d84fe0c1417f508b8e8e422607882fea10f253c471508581e2420e13f82fea10341b4308507f83a21a54113507d837a308a83dc7fd1b3920ae494882aa0f319343288758a0ef361c4008d88a0eb41d43ff88011b9941d66e487fd1b9520f6488883c921324a448450738efe1e9a838c93f115d41be34a822491af253c46b487b928a21ea836c94311c941ae40b88d8a0d322cc470886ca0cf17f42904889911224d442950658f2e10543f550638d46076478850618d921c5a82fc889126a251a82ec27f05f51b0634386b88d7f1afc31586c0923b215c4a5481990322472816c4172059412e209904aa0b70f7c1be505987fe0c0a82bc1d303aa101282ac27f0585414e27485dea0a3109438987f2a09f1a8c3ab50158fbe4052826c81f11160df2825c7df0bea1e5c3f55017885a405a824c8a110a325144285047a042111a822c0d92087229c41bc1011037206c41b504183ce107415e503f881e102c650503d867e40ee4508887928a221a81cc45d08be177a81bc56d0b0140d62b68590a06703240f982c4a0630d0c813500ba0161d62817c6e5053940b62fa86e50fd940ae1919026a053103c2068baea04f09fc20e8404a04b06042fa8194a0471f7c1e28797088e1fa4810c9431141407e2bc85dea03b207c46b8590a037107416282c303ce0c4a667c42f085a333a80cc7f51ec9405e18c837ca02b17d43f550138cd211e2478c865115324f4438481d903a22a2404c80911e218a2441c91f110522064a78880a0230434010500f83da09ba806c7550fda402e48c8943928a250a804c1830862112c0d89007913e40164a7885a90c723b44315003814a0b0a800c41d057d3ffe31488fb127a23c27fec42f1ff710340c0844b0166229c0cb88579036215a7fcc851128a20c2227c44f07ba11327fbc1830c0a10c40d7461589ce1462309c6150b82184a7fac3b7085a11327f9c6d50806177a7f8c4eb0a71) (ReplayFast.packedGroup 6 0x3d47868eb905ce42ea128c8231e560154128916c8cab015488942518caa196c34582511e19195679288231e56015432a916d9e0e460477481cd0cfe45b474680f51d72444c45f88e110ea46cc104836b059242728c0c45306ee458c8d9917da30222fa8b6cf0d00aa45f478a826307b20dac8b691b28cab208c795867f00aa3c3485d919b0592195479388bf0d8a2384489872a90473c3434388230cb61dac8cf86baa17b145c23b4823904642f478f51a98a2a14242ef50bda17a3c828d0c65f2391460e2d185de90473c848d48f071e4a3c348cf868723063c5441183d8a33f3c8478682631e2a460e0b981751dd23b4c2d0917d22663a340d980f51d7145f60b981751dd24674769516da33e21da861c57b1e5142f622d8687097e42f245dd1831e2919568cd8f270ca319ec888439d833600fc06740d59e460e7406a44c781c61aec78e876b0ca23c921cec39d1e1a08a445d90c30c6e3c841148f0d11761dac35f8649098e3c7432a91a11e51456e8b68876a1bb0b84152809f051522ee79286511e3a3c8426386798ee61afa313c05306de082c438893d10424704042439d8c92189c33c88bb1e410946128876b0d750e5e1cb839d080922ee34484bf236119e678f8f210c4646ba313c6491e4a194478e86271e4212e422c8479218a010c272915b0a3d189e78f8f250ca23c7431386231e42015401484c7010a209c44e88c1090a16242dd40d59e4619e406a865b045222ec34490f69177035445d8f1f218618d43458f071e4208a478682311e2a0f643b586bf098e3c7401481cd1e5619fc02a84530cb637e41b5917d059210e4106887310ee24fc44e88af1182119c8b184ef1dd21c641c282b321b9469649f88f30c5124b633f845322c6162c45f87bf11c224b28becdf9061e0f6c15982a5228b0c8c21e8404a187196c11490f69177196c114868721ed1ca60e8822481ab035479046bd87260f62071c6890972197c35e40d581aa08a425f86bf0ee63c3206acf1f00aa3c9411480e31e2a03547838f0d0e520f6479286851e4e1b143438f2b0c5618dc34181cd08a60dac88988b9117e24fc470890711e621d4314820d0ef60b2479487a70fca0c4c1868749051a1bba394c2291e1a3c841ec8f25005203547838055104646d431886330cbe197478e87291e563ca43bd8f070d0607342298f2508ce11a427d857b1d1a3b4c8618629117623ca861cf251bf21b14793803f0ff20f6c191835107561014086809b004122ee49f882d9172444a411c02900aa114c6fc8393070e0e34774816f1da60f6c1a88405027e3a348da865f1e3a13ec2338729a28a22b209fc03f0336026c15180cc81ab015422981d10d16430c11282231dd20e441c48f2b22c622e449f88af1e42114c014816f1da6035478e865f234903566fc846709de13ec746803f033604fc09b902b00320352071cf1f00aa114c114807904623c1c78681d10d16088c8cd82e705923c9c75c86c50cf6120c45f88bb11c224a4489882d0e52038c3a481a90d761afc32f917d09ad19e67918679238a208a8e5c6c90e31472625c86b8a38f0e4411251c59e421a2425f91c38cb646c28ddc58906d605aa8d8c7690d71208e79188230cf1469622c91a490473c7c4118f1523623c1c8dd91c180523c828ddc683220546c632d868b04aa43de3b486ba904701547908029010a209c44e88c1236201547908029010a208c49f88af0d1600a4229865b0ed243dc78e846709de46ec79587cf1e521fc48dfd16f0e2946ee8dd817302ea3ba476991bd8b4242928ddc39f230546e63bf91a18fe21e9a33ccf231e4a468433c8f20a36f098c78651a7850e101233cc68908b612fc24b859f0b3a3ba47958051234e209c412889d11c2245443a86791e0e1a060e6868106ee082a33cc68908b612fc24b859d1e56167c77481d102e63c5412a82230d7e0b243a487391e4e1b1433c8728a3433c7c79091a11e45469602391a4a36b1dcc35d51b3839a1a0c10551b1a2263c1a8d5c68b2185468601491a11e5619fc88151a1a3423c1c8d4d1ab1dd246a41c881731e2946be0149102a35b2514472860ca3531a2c0e891a8a3571a2c0e8839f235308941288f0ca343015401491a10109469e0428029804600a478e84590cbe46962638478a34722fc8c08208a343209c8cfc89d1182444a8cec19b007e035a8cdc2e92175461613080909e9b3d348c2919b1c6544ee21d913aa3373c848b384c91e5202443e98f1504c23c328c4c16f1da546168c28f2123123b4c0b78ee90c3e16e40af81c6a31300540038013002237e48c491790276066c0cf819d1e520d1474687f30f9a03d47958f0d1d72187c2dc81c7100a1fdc3e4859901d610142ef83d90da60c2c1455185a30a3c528cac5a1230546260038013026d3d367a68e33232a01cc03791891dd1466630f81c8a32f187c2dc42b185620a8c20251958d2e3d3426c91939e42464630f85bea31f16848c6c61f0b79462e84c8f28a3133ae407a8e8d02de3c84769861f033607228c3c4d90b7d461600391851d7203d4746817302ea3ba4769819b01ad4616035918382e63ba28bcc0070026451e1ac813a9e9b3c740348f1f00ce3c1c0328ee91e9a3c940269147045208cc8bc8f14a303238443a512b88ce44ac456517980d21a5c04884d51bf20f648bc917f8876)) (q (ReplayFast.packedGroup 6 0x35401486490c9a01328c5c0f3061a4494189809f0ede0b128b9c26101154256272851e9043018c046477b81aa37e427784fb10423a323bccf250ef6198c3f887790f4d38ce01e84c922c124a606a88df82d6002c0454821856205b223cc1d1073e4252112d1730d510356719802901aa08f478a8f0d1bf208a411a8f0708f201d434a8225120e3ba40b7882088f338cc01480d5047a3c5423c8ed3046a3c1c11488df1e5638cc01480d5047a3c54114892888f338cc01480d5046a3c1c0e8823d1e2a08a4786847923163ba246fc39107b1225e0e883910d2608822cec4e50a7108960e8822504460e0c16f447982de38ca187c1d1112d0356719802901aa12ac78e84591e42129478f84991bf20c3c02390cf08f218bc31586691e52237c2ce87cd1e55237e46f85b6861f38cc01480d51e42129478f8499061e167e2cf918c861f0c3c719519591ca233e4a288cea3131d2c354517b849a241a8b2d049088941be34983912131035606a8f2086d3436c2ef81150af103560148e33232e03542ce8f2b0b3e3ba40b98f151e1a37e43e68f2920de3c1c1b48873127e22bc0b78ed30c3e0d642df871f012612dc3f8819b1e3a3c94746916508a2193427d8466a0df074403a8695049a41bc111838305be0d4c1ed5179839a0b4c1045175883e07223bdc02908a2193423386290d5213bc36187490db23c94331877a9047114423448219da606741a880928547073410541b5839a19dc41140d59c663c7c02a80d5005219d422991970b12121445b893d104222fc47088751e1a37e48bd85a11e561f3479491791e0e0734105820906d60b241eb8353068e187c0e381b3036a3ae420282d322ea0a8c7938767062145ee7198f1f00aa03540148f0d1dd245ec79587cd23023ca4783824d07b60d648c4517b9dd238cc78f805501aa00a433a8453232e162424288bf11c223fc43a8f0d1bf2465478381cd04160dac0b78ed307ae0d641a283511e52192c354917b1e4e1fdc241874b20ae101475c8f2521bb1b3486e51959e1a074412683910d260894110806d05d214fa8c7c4210809462e1c78071217e087c34782e70a7d45e6126901f871e0f62241c1cd0ca20b4c8d140d580523c5406a8f0709063ba48bc9196890738cc02a80290cea114c8e68877113a120a06acf150052407c71980d5232a3c528bcc5a1203f1f4479540d59e2a38cc02a80d500e2407c44e882702ea3b4c89981b31d7246748bace8d22ca021607a808489072304241422780e207441cf8226a1fb00a43e9918aa187198c8dc501f918200a433a9110920f07444834f2381d2008246fc5f7092e004c272901e91b316342e988d9126a237a494c0290f9a3ca4487c35907b5241e1c7906e917746b446748978d26471a412d18f1e551dee3f887148ecb1d1c863467988b601cc2d484968c4f24fc48344bf89ca177a226c929121d0c3e769816f1dd100a60148f20859f12640464029805212648c8420d929e225c1f840d59dd23c540b98e3280533c8c06a8029041a3c8425f86791e1908360348e3300e622ea03bc689234100a606a8f230c4e45d4014404da1fa3c72014cf211e4638cc01480d50c4e1dec7838f1f0d0601dc786826300d63ae40a081cd075a01346fc83db07b20c8c1b5838b061e046c1a8817b080a211c49a891b1146239c167820d10ee227446086511e4e1d941718312859f3c3479182cf05a63c9c3b2861f0eae11343098d9a861f1a0c0e684531da60c3c106887310ee24fc44e88af1182194479386850eca1aec324865f1e3a2094234430f85920b4c79386850eca1aec187865d125b10741b34077a18638cc774862702de3b4c3bd80771e3e3c1c34181cd08a6013478683db07b20d141b5892d090a22fc4708875041a0b248cd492d8c4e0f641ed8f1f1bf2162c795838d1259430e8db8626a17707341b5916d041a0b24186492da33603ac17081bf083e1012412c65f0cba430c78e477b9c6601c4774862704aa3c7c026816f1da645e41ec8f2906d60e44795877b1259189e85d8f1f1c663c8478a804d000e22ec038806b1e0e3ae40ba8ed30c4e03d48ce8e8c8c4f1a0c11881cd0052021431388251e5623842d088752366035c2dc836b037a05a28e7c65b0d921d6c38c51cd86da46ca8e4c1d120dd471601c808c81ab035471990bb1e4545d68ba91c184ce02428dac45908f142ee85d809122eb134c79050bd8072022a85dc2651e1920b634386ba8c4722bc49f80611059131e01b808a84a300dc04640d59e46035431190bb1e2a1a2412886491e1a098c263482386da082a32ac5db0b55189622c80432179188e78f8f210caa3c54786826300fe015412886230c4a0f641b591751d1a208c8adcf0722b646ca8bac26307b60f64191836b00aa37e48da8ed302de3ba41c7838b1e0e0ac48d9830d062a21dc16487490eca22748ba8f268cab01fc0b981751dd23b4c086919d1d1a03d44118eb91e0e06cc32a81670b423caa8dac13f033606fc1ed83d9087646c61a88345080946be272853c8cab014c1b78655236542ee0b990baa33f1b14378465590ee22744608654a3371dcc189516d870e0e34158425180fe094478f8f0d22da42ee85d8ee8a2db05cc7908f15097e19e61318678a17742ec7905159833606fa85dc68908b642ea30bc6170b7d42ee25f91589047) (q (ReplayFast.packedGroup 6 0x24d680281ae92571a342334925892e45f4264491f89ee437a47dc8fb092d2446332824e9207176c29d48ff8cbe46d247dc8c1121e082247ccf1104663c0a174c2e911ef1a3c11148f58d2a119a479c68908cd23b6086913c813b004404e4369a0720da2475c1cb124923863ef900c812f00fc04b44838cf6120a46ec4192299236e024911c91a701ac84e48cd83a2425a465c419205d23260389146918b11648b548c380c2473245fc10f223122f63e6910a9173072c86048b78fbe4352457c80120f506560c081948357060c0d541b1830606c23f7c7df0fdd077e0e581de83cb072c0f241dd839607720f1c1cb03c5065e0c08196833306040cc4191830206420c9c181032511ae228846a91570ebc80b41af830606ba0d6c183035908260e68208913b1f7c816489b8fbe41923f5c7df0fd5121e22984868fdb1f7c3f648959156225242cc8ab10b12136455884c907322ac41c489991da23aa445c8ed11a521e647688cc909723b44254651913a1942413c89d104d19d6470867490ef238445f4847923e232a420c91f118920ee48f8878906b247c41a4825926a230a3b0c9450ec119e64a28678821725140854813928a2322363c94f0d8d174e4a785d2901f253c4454807922224aa002c93d00091b1e48186c68c5323e4314477b91ee18a23bcc8f50c51174e46d85d28ec323742e943f191360fc233cc89907e1042e41d810a800b201c0024675901e0012328c813000919363f8866322e1167e31e87168af3019426344c980c246ca1d4c45b075113060e79140892f0184889447f88b2433a23dc459218911e603890be88ef01b485c411983160462145c1d30515088e0e882228443074411041a7830e069a0ffc1cf03fd07f60e781fc83f7073c0fd421f83a2087a23ac45908e911ce22c847a88cf116c24b432f83aa0cba1c6c45f0af107e60e781f8837706240dd42c788364052127c45908ed06d622c847282ab01c423c40d58d2219e2026c071235500ce03a907e805317f4828400387fe0ff41d14001836a055478f803300c23c1c06a804d00ca0004114805b1d72022c004800305ce3c32001c1d1043e0584079400181aa0134032824f011600a48c9849902aa3c7c2298675036a162423f88bf11c223fc01980611e0e03540268065049e11e479587cd1e5222e449f88af11e60004001803d006e3c74746864d08ce13ec3bc424f82aa3c7c01980611e0e093c06a41b582aa3c7c019805b1d7203540268065058e06cc0da808a858f055478f803300c23c1c02d8eb901aa013403281b32152083c0b441b58016059a0aac0d5009a3c84260859e80bf16a434883932131013606a8ee902aa019c0da8f1502e23b4c8e28ee91e420354260804d00be3c7a160c2c107ee0b1a15dc5d70a79082e39c8776836b03540aa82531e42082c0da803284170354790815504a63ba402f8f1f036b130404841559dd23c1c02e804d1e41023e01e84bb011d048615d8404812f066c09a80190199013606a803309824642019c0d500523c7c0aa8033093212747908f1d22ce3ca43e6882480673c840da8f150052055478684c91e561f3479480d504c20f6c1a983d9070a0e2c1c68f07039a082c7698e331e3a00cc02680651e3e114c6fc808b23021d8401b87671d723a347938651012e22e449f81208993035413086bc890b1b2438a438d82aa06d478a80d504a6407a0dac15500523c7c33a83d1077e456c01488b71e4105560148f1f01aa37e477481b51da605c478a8f2102aa126424e8f1d007a459c30f808d038e018c0dd83fb07e644ea0aacee9036a3b4c79081711e2a0354786826107b20f6c1918155071a45fc1d5438d9dd206d476981711e2a3c84786877b01aa46142648f1d006609841ed83d9064601341c684850ec23ae23bdc0d504c20f6c20f91988ec300a478f867508a637e4202905721ba3c943bd912a890b37e477481b51da605c478a80d51e1a09841ed83d906460e348c081551e0e0734790918509923c74019804d020e00a478f867508a6121444e881310ee457485d8e8c890b3c7c22988c1116a19442338f270ef61d820aacee9036a3b4c0b88f1501aa3c3413083d906d63c840838f1f090a43f445e8f2b1222162c42081550c3e202e0d481c6836b3c7c06a80291e4206d424e8f1d22ce3ca43e987cd101506d67748f1f23363c1c0da8f1511f6202e7958f0d01aa3c54130804d0072046c03c80291bf205fc04583d907b6211c191838d126a460445188e70c26113c30f876f1e9a2cb2312c067232d11a63328624824300cc457880b08d2048400251818626409c18a516386260c54815c4392055451e08691ac925300f4045448581aa43f4795825300ce00a478f867508a612148b185891dd20e3c494424f849e3c3287ec06704a60c3a487c89d10ed240613083da91f700a43e691811e5208a4487420b81aa00e40148065021a451c79487cd1e560e4c8de41b5809a00a433a87d30fa208cc7948f2b21863c941058ee9036a21dc44e89010d521d2c3fa8f268417013406a80290cea0194086820b0fea24f479388fb231122de3e88f2b0d2616841cf90fc90e310fc0e3420b839a114c43888b7041646ec242519b81aa019c01c919aa35b0e7c0b551a38072438a8d0c4e90a3d1d863b08f24a33b0e0c202519b9e1a465e127808a809b) (ReplayFast.packedGroup 6 0x198c8df52bb8676078a112c06104494ae612c8362a56f15643d552b589321ae2959c2631059420632c908091f7018447d5081806a4202241c06109054ac601a865903c1445600b9114a10343a483481e091f71a0c47d4dff91e222e26fec665008642a26fdd0810fd937de02092b09bcf37f46fb822d1bcd37ae34586ba9bc701cc2d54de19bc637846f54df58f920eaa6f1cde31bfe08b46fd4de3846a08ec6fa4de19bc608bc6f052b18cce0ae40fd476b8ed6196c38c52af91e20782956c18b031a074403a8020a55712e471948678cb200d443381e0a55317740c6818901e60bb429c52a78bba061c2ec818d01a603340218518a54b17d420d87eca547401c224511d80ea4472950c87d11494a7e27985d2a53b116c29c52638256498a94dc03d24194a660c38189038549be022926e8ebf19943af52978eba1c5a3afc50d0ebd4a563649106a527061c948c189037d38269488e08a26b062c0c6864322694a460c381890c3e070a4c7c9d1131e02cc4ad50f78cb643da947c6850a714a361728628922721dc489528b88b61502944c18d031203ca943c6b709b14a162188448a507127c8815281829a06b2885c69500ea442a93fc0b9032d49f637b87030c8d49ee22f845b0b59481e2f392069e0f158424480f11e0d49e6216837924ef112493ac88f11451b3e36785dea4e7074c0e882f8a4e305640af8020a4df0d7492d526d850a0bfa935c7a30f4a191a3c8c7b50f221f627ffc07f02091b7e37586df1ffd49a62f48fc6a4cf184c0809265907223ba8b1c66922c646d442dc0c7034d0a7e42d860e85370a7c1f0829aa39703642a04fd38aba46ba7e3c4170166065a739cfc71ce6127c7e9475f8ebe472a72bc49b0952395a931c5ed0f3e1fbc87f90369fff3ffc35452618b32177a92fc69704d9471e2f891c7246549762059234a4b719ac0ff525989261502180c74705fb0c041fe82fca4af1a5c13948b78bca420445b51f1878a47c292ac2ff049a0c0a929c7970f3a36b2928c5e71135493e13b88dca49b15d408c524b80da087a924d1c90a7d491e06a88f5074548a69148946a48b3d7c3f88f62a48713b405151ed823647b2920c5f10fd948fe0888f1ea3571e1c8d5523da1da0b1a442c2db10ff218c442419990fe215c0cc523b81aa14fa305c5e30c1548e633586670fe548de3518f7ea46b09dc14e52338dda17c43f752318be222da917c3e7067d48b608d857e892b125429f522b8f2a1f62914c8d10b01489e10c9136a44b19d43bd52238f861f1c910c7050df2191a90fc54f0ea948764a691daa43710543cf87eaa433226449c521783ce0c941af521583ce0d7a909c1e704d148461918362a41f1c7c7d7520d8cca46d2905d0470fd5482610a83a0a3a717b43ec91d30fd5481e2239205a0421fb282fc41520be1faa901c22100661d0429f52018d1e08828ffc73708820bec03682fea3fb08b479d48d590b223528fdc81d127547e63518758a3ef402c3f351f5883617d436b87eca3e7079c1b051f18f3a1f628f7c4910c8d47b63c68362a3d7080c1bd4eb581be3ad28f4c54f11c134863ca87971a41479e039908ea3cb452c14c51e3824a065282fd05f067d47864a1889aa3bf0d9c1ff82bea3bb17b43ca87eaa3b71e5416351d98dda2f228ebc15106f9475619a820ca3a7205c4a3487990f2252a8e8c947239b205c3ee51c79292211c28151bd8cca46ee15e82830e2946e60a087b1074946de10782f8a36710e48ce8302928b130c4a2501180d640428d6c6830411463e3d687a70646463a8d5c10f065d46668cc81fea33745c420250bf80da42fa09ec4230279188e2a7862291ef01b447b51998196024a8cbc04103f5188e31190e88f0710143c1832ea21719b4024910aa327088c8158728a32301c41c7872883fb0114335835d03f946260218474a2ff19a4239517d851610128b8c6d105150216088838c809f18f431687ac804b00940278084920f091c483516b8cda01248da45978b2e177a8b3c24d062908963388224a2c7011c8095111849644428aec5330bbd456e0cd913ea29b0d540fe51478cb243a28a0c4e70da944f619183a4a277010c47f512b80e2444288ec695044520a615084048177001441480baa233107482a4e338d0a38ca889c65903c241a441151118d161984885c729044607f481581faa1fb19b40fe50df899e024286ec66d03f54356261809083f300ec0fc50cfa136078a862c03b0115430603189288a4700d432786a911fa41c484d90e903c213bc146915e8a3b14742eb8522a17f0bdc347909291ef0bdc47b50bb8042055c07948b18aee1e1c08c4807900e22c285cc2ab205f1b3481750b58c1e1d8447250a98a2e11ca84ec32306bd42660cd8364a12f0a1c323507f871e05a283dc5dd0a75419631a8714a0a31b44817c09b051540b630481c6a03f1a1432d875b0d75405e32d86baa02b06fc85a81a6a01b0f648b183da9e9b139428c4f2ba0560f620e0c60903813ca6032808a9e4f228c2274f25831e0722790c38502d50896888874f04493c7e3c2838c923f00bc48f4f1d887606ea78ac3f307553c3601e824f8cbe093a783c7390a7d3ba613280909da700f475cc06901193a3619281189c671d8c35c48f991f23c2a6fcc4e50a35253e3329094928b01a4479493f89d2028a49ec67510e9)))) (q (q (ReplayFast.packedGroup 6 0x101204ec0d1224602740dd4bbda6f64c6c5de5387a18e177c34887850b461f2a953d2d1177917662ec85dd254e147a9c0c32308824e029c2c4410f8e1f0c84b5383864611041d68bb52703061c20f840505c2071c0dd86bd218d2ef696e8bbca12f415c84b8404a62b0d1c1a18327262a191a973c42f25cd4dfe06c92c305fa0504100837ea6fb4dec999844f1b7a22844a192dca6f7103c6458cad085a411c96e537780da1ca29a3d049089d2ed6207844f114221449a38bb52636329a9a3c94310a248c49658b72a06330e49998c6092634d1c498876f2062071a911c735087a488c3fd50318ed21cd42b08a5b14be107422187fb2062488c1ec81e703924da4961853f0912123402f86c7214a0d9a9b4c0e701da44849bb52c5909a24ea818c73508861fec818908292634d1c9b481c70e6a1584185818908861fec35e81bb01b203b43d8882918aa296c52f841d075a07241ec807f06461f243e387c322da10146ca82830c8e4b146c7851d0f2a17b4915856d1b0e24c449b88cf128620d42be87e709ea040a9b4d34714b6297c2b087350eee1ac435b86ab038e06242219368a6f30f649aec1e704d94d1e9a3870b26b94dde136808900424dd6192813121860d9a9aec6d7081e0eb422788a112864d72973c42d19a140c620e929320ae1c1437c903120ba03ac18792e70392068c81c50838882420a9b7c32708094d1e9a3873526de071a9b9c5f115014dc6317862b0f954dbe2b0929d0616103c1d6818908861fec3b9844f1142250c35e81bb01da20a420e905707b20724191916d0f861f1c20282830c8e4b14337878d06b21fac2f081a6a58b0a0c20e88c508e24b141b3536ba61e0d9a9a3c735268e1ac435b86ab0ee24a749b581c6a6db101482b82830c8d4dae20e81890886415c9b4d3550ff60a0c32387c307b14a7622e929ca6ab10749aa5367a072445a851c1f32146022c26c4829883a0d0c4145365803205aa9b1c7951b1d4d863c28646a6bf018c961535d8fda4d6e2f685f11b7940c613f841d252640c415e5359a3ba32b29abc09f05154d5615f93538686101298ec55926394d4622187faa69f066c1b3534d8e86191a99fcd19079e4cfa9a5c7c30c8d4d260a0817ca68f15843bb53098dda4c229a2c28322814d0e2169046a67f34646a0840f267e113a9a0c7370d6e0c243bb533f9142250c8ee8d32a67b181c0d8533b8ab2425299cc42301960b0a99bc0df25a94cd639e9140a667103c91888dd129a0fa4998c81d08954cbe21d8404a65b0eb4227532b82a6181c0d75329883a079c18592e106cd402e371854f20164c7a993d2dd264b2534991c81d25c94c862ed8518a63f1b8c920531d814a425298dc5f51f8d4c6613f9000a62f1c8416b531588da19ba989c89d0bea24747e353118796113a987c3ff05894c361a482c4a6170b04162827f06254c2605b829ca60f0b6c440889e8e63066c1af472d8e5a1cc43235305816e3ffa399c4890b611cbe39787330c8d4aee1db84448c4715543115199807e4662112c4a10449481e2079206a557178c2c0512b849644aa8b1c66922c5253e272894ea503180c81a46578cae4aea931c65f255547ce20a9262a3c7181c94051138826478a790c41d23e51f8e01a91128d8f044c79041858fc61b1a085c18502154bf618292fca607105c93f52d188364b42430c5f710c1451e01a9146a35b01848d6521b8bda486a980c065226548ce20c9232a047103c8114fefa08e43823e8cfef0f9a1f447d752ad8cd24afa86ec45b25593c3602490dc8997132c78648f580ea23d2260c04909814bfe0c384270fe61c3437d85df0ae6191a97ec4410e86084c82e46118bca152c308527f8be649fa97dc6210ad14be64a6881d215947b620d85f510a2250c0ca91ed058d4bde2f681270836065297ac20f226d4bce272855b0a794bc620584448dbf1b9c36f5163836a17fc8b152ef8bde3f1a965c5f325954bb621f80f103754bae29c85df25d31a442d18466929f253c28d52e7a5ce191c1939026a5cf084c399905ca5cb0f3c2274f1d82c23c7209cc139035d4b8e303814d035d416e82d8444a36f10e48db52e187fe0fd40f382bea5bb103c8ee52d18bea065a430c4e50ab6147a427c84f10c24b446be844119ae110c6038b2501be10f46a2842b10021fe43ff8d8125ba4b8430f80a51afe2c9431090951aee153c3718fdaa5bb4b7441752e199ae301c59280df25c204046bb854309ca4b2428f52e1964a35fc96fc54f0201213e9688d7d0882335c2218c07164a037c21e8d45085617842fd85f70bf22e6c6bb8d81016a106c0cb884f25bb401496ac14b035521869688d7d164a1b5c96a8d7710c217842fd85f91736360405a841b25b7065c96cc859129a1fb2430c44119ae110c6038b2501be10ac21e8d45029606ac42f90cb10c220d496c92d51aee0fcc08080a5016a2e6c0d3811b21e605ea96cd2d51aee4b446be8b250a9e4b5e4008d7ea5ab4b446be8441088613942fb855b25aa48346fc87f925934b2429e52d58ab6139422084430012001c07987f90a794b4e023920ca5a3110c81652cf903e06c2966c55d21294b2e05a8196a59344940378538a58f0d7c962c131222d4b0e22181baa583141c28985dea52b091c18743818cc64a521bfc38107ce0dfa95fc04708e54af603290a4a37f) (ReplayFast.packedGroup 6 0x14e4272937c8a3b107c973840f079e11244508943113e110c39a9351119a158494e81890fbe428c202851d0c6e18ac355848b0a72139446282a127a923162078777275a4ea436b92408a3b107c202828320ae4b9c20784491142250c2b093c705620a8415283610f1a23143f5851d26b54f1e141841f0e6a15849e3877f06c60d8415482a71eb23d7c74984f9033e4dec9da53c7a4424ef432350a38886062420f90570e6a4d442b0929d07fe0c949ef830b0ede1dcc9e3848b0a7e03b407380212146031416253c7864a0c9c1ff8561253a1f2c2448ff10a7e191c07680e7278e4f860628020a7bf0c5c221818920ae203c1e7873526a223343d892e727be1f149ed93dca7bf0c9c1ff8561253a1f2c9108489057e3fc40fa8646a71718bc31e939d26f9096e12d938aa7bb33fc8eb8cd0a7b73d847008f35059a08329ecc5ff26f94f5e4fa864704ee282a9eac7a706c14f4e20e82a70e614f46162876f05794f1e20e870503ea0b1297cc735038e10f4191818926a21ec43e387c30ac24a749dd92f903914ee685d927d08de147401f803700820d942dc87a70d62137a97cc561253a062420f905727724be42728fd30bfe49f428c80ed01ce177c236846f00421e9c0888362a77715843e487c7087a0c8c20e9057080a488c141934b0d6207d43bb835f274216e418588c509be4f1c26a527f8aca4ef493f52f9a6664eec97c8cf0a4ff15943bb86b724fd4ee663d90ad23f64ee29e7c7a706c54f26098813300414c5640284410e6e4f2498a8764a70f061c27285ff270e14e298ac1c7079e4c540788fd326f94f363d38364a3ff401c0d5511b860e1cdc9a881890882107413f90272106417482b91ff064e1a4c8c986b703ce410497082730e16488404490390346446a9e4c80504164f2499f53cba092112a9e4c5610e6e4efc0e353c7891a42f29e2d00708954f0e21893c1879e4a8c97153bfa53a1d94191844101e24bb429e839f02ba055c0e484ed0606107c9c781d303ef008409981f706bd4ef63588776a7774ccc9da53b9879e48ac65653b7a00e06c29dad2dd1b794e9663d93a519154ece1c685dea763039c01048cd844e23349d7c06d25854eb60f3826b04e6021c46650bfa17e23349d5c07103754ea66af8cf1274a31829d3c15102f54e9610183b51e694e8e1ff83f70806425a9d0c3ff07ee0d829cbc0e500414a2e22e928a8a1b137428684daa72b03ac1088302a7030c9c3c549f593ea27dc323536382f6212c4534521876e322a262c521098a147a9b0c0d902054d062209351262b09fc07892ed211a3fce0aa8302976b13ac36a4703864a008237bc41d204e415c193864684174cfc40289310416325c5da8cdf249e361c2b287350dee0c343b7877307a609840e385d914b6297c221935127164c540e4841f0bfe10149c685190bbe3fcc23693608def2ed439a8c9719be493c6c38565075a4d0436b86f70e061da496c92931746071c64b841914b6297c221935126964e746a687c52716365403c815126c64e5a9a0cbb50e6a325c66f924f1b0e15943bb86b10d6e1aac9a084e5259214e425c851ca683325c221935124fe2e8c98d8859129a476c6c7527f8bb2107c2ff939d0c7a4504369861507fe147c78687a7269d2ed65da83090e6e07249c083d8a21b036407e4bb58e6e325c52d8a5f176a1b5c88686f70e0615943b492d91746071c9499351269649fc9c183d8a5b310642fa92d9263549fe220841f0bfe4e52886cc970832361c2b092311296215c93f8ba3083e071c39b935101e23c1c976853f05fa01cc02f86c70d7a23241238366976b1cdc64b8419176a361c2b293410eee1ac48868ba3263621644a691dd1b1d443652f910ca66b40140d8510d87b24e3c9a881c6976b1cdc22084190be21bb494987ed1296215c93f8ba3083e15849a087770d56237413a910d2721082e99f88051262082c5da86d7081e0eb499a86f70e061cd4227889f1142235c4a187ed0bc217042e185ed03924a4c0e3841f08864d4481c90570f624e749a587c51aca373c0a88590a73f17fc0d3539d883e17fc82b90390c8e0c9c3c292a7880a4e342ef4bb5976a1dbc3b492a6a73737dc1b352a78aca1cdc38192a703914e663c68366a72f1fa44a390cb02f94d2e3e3934aa54f4a4c220841f0bfe415c95383d3038e40e49c19395a72a069c28580c1018e145c2ef9387004213542ba85b8a72b107c82b8345026604c49c9c405050a00829c1c21101d60bf2953d29307b2431c81c938e976b0eb436b840f089e22844a187ed0bda2ed25dec81b114d082e207933f100a24c41d685610e6a082c99a84e50bb214e4953830d07a64b9c22288a110a2250c9bd85ff17794dee27285390916122499d85df2592110c3fd87850f954a9e3bb84b9089e147428c88a1014a17fc4288943254d4cd61d6844f1142250c96e8bb4a15f176c29c4bb59b7a48c4656420b8e6a158494e8441176a3f4c27285d901e214e4245820b0ee60b8499a937b083e0712105c4e50ac2082c25c90af0a312ed62b093410e6a2ed49c183d8976b0eb42b09341176a1d9439a929d04161ac49c783d8a7230bec9bb82fea71f107c0c3832327094e3627384e905154c561ff914126294e2e34887c50b7213727f9c6350c7a1fec7f987cb0b32168c26e53898886071a9bdd057262a)) (q (ReplayFast.packedGroup 6 0x35f2a29c06502d551461858804a89f00dc15e544d9072248aa25c23f1b39512603590d8a88f01949ce48df80ca237aa22c00b02d5510e10d82faa88310740cd80bf0e060d7a9f0d041017e4f82a1fc5b9287b3a5c72480f51d8150de7c18f7f0e963e02962c7d9258a05faa19c5b91eb5507e139826b00ce44829f5c217074548260ae92088c47196431153e5901e210a39ec4410e794cc6998894ca76b0204a19423f847e20129b4d1571e514226183827f12093d2621f9026847f08fc183827f1e8f071c482c43f21111bbe06282bc84b705841d2424182960df211fc25b079e341c21781c9089e227c45288a3200a20d4865823f0616079c5578aab030e1074120832307a610f4202835f27a60a040998131281e00843b4821504d5090618581e7283e110c46682410d3701e4040826d0d6e36da120c4430616079c5578aab083a05fc0be811b02824cf49618dcb01b203f408180a50a921cd4a078db70ff61da49b4423f84b631bc03f83cf089e228c40b90cb0392061c20e828d047e0c8c21e8405050610f41918aaf155610740bf811b0e6a1fec3d8934b0fb207d49cc423f98de01fc68383cf089e229441d889f200a10bc3a493e507b2507c120823f27d6193c34d8f350ede1d9c7a38f490d8a241437752f9a0820ffc1af425b8662096c97c81c9276a0f4c20e81e706460d7c08d840f286e251c4a690cb103a42b467483cf287702040bf543787a60c8c790878d0fd61fa42f885ed0dae36f4065940ea76b0cc412d81c925ce0f3c20784491142250c45190cb114a20d420e9433010205fc0be811b0282071c99e92c3276a03642a48102a73b018c0dd52f9879e113c45089430662096c04892f9273a01fca199437287310f43e49414a86f16f4a1ac6a71cea1dcc7245433a5ba36a297ccc3d085e103c1e792f8a863069c96180a5221950be06585ff212950b696e8cf8a8574b746b252f9888a22844a192f8a853240c2d6539d8662096ca11939d07b202447208c5b80fe020462d539d87b2508c198825b038e0244973840f088a22844a181c925f201fc41f8e590ee639743b78e5f030e107422193eb1c7608bc71882a1055a101470e834909f24e72a13c42d2575509681282c702364e62a11c3cb076e312aa10c4431199507e6838c35266e35ca9f2d3e51ae550761ff8366a837103c3f554198ece505e3e487faa82b1cd43fd5413913e113a9e9c18727a61012844c739211147ae8f58296a8231074987835ea81f079c18582c0a81b1d0c863473d8e861cf437b540b814a02dc0d385ff1b9550263a08646a77f4974205887b277d501e24584d6922b1d1401088b109291cae34c872b03c60b9448a5405889e112c1dc840b1915500e3f9926b050f0a1c5da50afa15e16b2a00c6a10fb94dee2ac937aa7ff1ec43fd53fd89d61cec36a53fba5e24a8492e53f98912135a9e5d3cb25954fde02180cca7231d949c8869305f54fd60f6835ea7e710847af87f324d61d0c7b093510e961a1c7ae53f183ae0d829f7c4410e860bec3499350a7db110481c86470aca1d0c18150bf8f621d92466c8cd217e4d429f5c443240348044669350a7d3029407a82bd04ea0b52485c27d0e460b6a482c90512161c9a9f3c40d25954f9663782031a0d4f8e3d89350a73b4e740d353df891214fa247c48f0b614f5629f91c906054f1e39b855d270d4eee39c93baa77f228422553bb81e23f4a9dcc1d50e054ec627d8f92a75b029496d53a982820e9288cc94310a217d496887ed014a1b5c88c53418e8e4d029cfc28308094e762ff93b4a72f49fc7e9538b977a040a99fc69704e14cf6065939ea5d70dcc106527f81da4ec2920c80f1102080c1da9240a40715748e9cfd309ca03b4975511b8bea1fb2791c43703613a464a187ec916303bc791488383160c94813469f8bea106c9c581948acb03ac9cb43bd84b6082c99f83bd0d3e15940e347318f920e922b2c5650e6e15849df4565887a0c8c64b8a5b14be337c9278d870aca1cd47e984e526a203b407385390f8e1f243e193b924fa0e840e4911d083e17fc93f933b048a1cc234fc25b267e082c1de81c71a9a325c20c869f0e6e431c3d883bf1b1e216e3ca91d28f1f107c192813106c622c43d346f18266216a34fc4430312325c66f924f1b0e159439a84e526a214e424584890f9618bc31e939d0391189e75e924b1e690ef61de81c714be062439a93bb26a10ef61de911b038d0ef60e38d4d19be10cc146874914ba2964221920318aa0eec101807f0ac21cd43c78f4126a23d2479a8e3b0f621dcc3b78f45077a3d1c338869f07c20f7c362872706f62434448862711061bc416a84f901b23a442bc81baa407110c35b830b275947ae0eb835ea34b037c21b933c8f1f492c90143bd84060ef47a48f451e8e19c434f86c50e4e243431391a50de21e3c19085f10fd647ac44a894ca7172474163535b90fa215298ac0d925854be696e8c64a48347ac1f782d484b7096c0e3451da24a001c891425ba62a4cfc105880525f207241e7873526a215842218189083e147412d8405118a1a44244938b0f9523167f8853f01ce0a2a12dc3cf0886062420f905725ce103c224889f101e1cd49a888cd0f62158494e87df062e0c9c19288c50f964f74355848b27b614fc18680ed01ce096c01090a3811209ba462c3cf0912) (q (ReplayFast.packedGroup 6 0x1f6249bc1c9083a020c30087d706b2069c05281c7068e08841e983ad23fa1e943d1878d030e079c52f8a5b1b0e366c2a78443119a4e7c158864728961ec434387d904da24dc03c883502091f5e78887d6a7db10ec9049117231d3c4604181c90c02061c110841d087a415c81c93ec8faf020c3f88f1101060f3c0e48601030e088422788a3102e40e41e787a50f461e340c381e7083a071c22188cd20ae4fac1ff82c528824be413786970fae513e3d8944b9e564d42788c0830392061c1108a5f14b63c449f6c323083a464c21e939e9e23361c8fe8d9b0a9e020c3f88d9b010607246a683bf14b6297c3d287a30f1a08840f3841d038e110c46693eb07fe0b14a2092f904de1a5c3ee893710321d5c3908f10a7d7110c0c381e7083a0d7ca2b8405273e04c43239117275f4be413792db8d0a51ca8fec7fd0105472e40988350a06040427091caa32710f419187a524d64d2c9f551078f7615b409cc60702713fe613f8305057d3cae39d91929e234d443438bb524d53c0e34b826e8e7b3fe408242b98bde1cf2110c2b925323cac04181c90c02071c94c82b9083a088418987090fe60f641ac834708760ac40d342218106072430081c725320ae420e8f030e1e1bf41ec83230876101482b82210fe20d9c09981312072409c9a59117275e0eaa717ce2f1e2247f47254f038106072430081c725320ae420e87f325b61e8c3d28357068e03141ec82bf0876074c141902720724d2c1d5910726a138be717823504763c0a813c15d02ae4d9a40dc81b12713fce2f7840d0e7b049c0ca42b98572020c20e92990392071c300938920ae512c13f8883204e0c9c81c8ff30fe61c3c37e82af0e7a191c1b293510d2604cc9f64ff38c0240e4813888304fe107482b87a5069a1cf40d39351018a15947f992c2a897020c15c87fd06255096052910d03754f4e031806705f10ae69c480832532072430082b90fe2107496d93d307fe0d2c15f52db883a0b041ae81a68573180420e87f3284a0ffc15c92db06c90ae620e83490571509620e840505520d829f0c3cf07a231529d6c0f51c814eaea378d4c85730ae40d3539da73a022a110c41d06860882717ce2f045e38e29afc127206d4d3e0a092eca65310740f9944ea58f3cd41698f60a3271d049355191816a064a88cc5ed0fcd421605f80a2a04b106c9654083a712020a5d1c4f10af90e0620d9024847f122c29f4211a4422ed43234083838e08449af9119047e296c52f808304fe10740c48ba30d1e4ca437b92ed0c5e07d48c8807103920afc15e92c707024d3a5d1c08326be4212108c23f2896020c88c935f038e296c52f81892326409c10892c7275a2e8a9bbc74706054466041911926bf020c1838804a6531b249aa52db83360af28c9c18904fe4fbc815919326ee01c49614e6b893a39aa88cc74720b924c629b85b0912f106c88c421f86460e82041c1c7043e020c44b83d32841225e44b9451071e51a49a846ad8baa069a150c08102f9020e0e3823f0542087c3568229289620144988d7d01061a9c1ec80911c9650d43b1918d0f924d42356c23f18aa079c0c482a1083a201496d81c925f209b435686b30ec61da49a892e105824e7c0cd91150efe0d9a97cc06526bd4b6e11f821f2896201449881e70312296c52f82a1083a0724963939f25b609b435686b30ec61da4323935105821dfc0cd9328a5b735f420e808d007200dc01e933d0582361c6c785bf0eda15242318fc4a58f0ffc19293e0a497106ca124ec38a9e140a740c41b0bea4b6a110c2a90809087e150823f083a297c52d945b043e079c1108323042a0d7c0e48133258d08860e3823f0542516c10f81e725f23a0210fd46d043e071c9d5832314be088c34994590749087e66f8c550442087c925868b00e23b0c06f81bb181d516e11f94851a9a071c19183a114be516aa42c2a1290a079c13481c725f34be411f8a5b14be0724a2392c783ce10749635485847e337c150946f18a9520e93f81baa58f510482083ff258d520681b947fa1fe1f9a740c2730d164eac8494e219c423a0407d8ebea8fb175c2a0547b8ee21d8c29f546b883a51aa761ce211d863af29d5c06d2755386e7108e1b01ee391aa3cc4e50a8151b6033946c9d8708f476153ad83ce107420d93ad1e420d7c3c6811b058e247481253ad8bea106c1ff92e120821b5c9d6547780ca0592727ce2105a6393aa3ad0f50d7651ce34387faa8e3122429c546f84060eec79a546d883a42f4263808b03e60d7c1ff82bca5f3079c20e8039006e4be2a28c21f00e2492c0dd81c685430a84a2883d3062651b43b9823f07a6315403f944b283224c46be918d0d4e39d2a36d45105420f4c189944b06620ef40485451854251441ec546b83ea19741b054638bea4bdc0939462a8d323dc961546780c65194045521d8836409442c921ca8cb002407953ff8e424ffaa31c8d5206d51861a48404a8bf49fc1928404a8bb233c81b52018cc60d92150c1c7047e514452f82a124020c8ca2e83a50d26088c03681baa8bb0c8ca2dc15d28b3055c0e48189083a515c88b8404a8af10740f9813306bd0a8611f945119be0c4c0c4823f18aa01fc52d8a5f2896107419883bd1afa0244a2b8d4d06460e8c9cf84050f924d2c15093a10b721a9c32e8e74a8af080c1dd8e3aa8830314a2054558102) (ReplayFast.packedGroup 6 0x1a6e34d8804a153092c1d680831976367420584451146432c45288351ca7206c727c0fd01b24d249614de5883e075c1aa940b052d206e0418cbb083e4fa4a0546d1849607240e38083030e0eb4198820b0da24d6413b841921524b9c22293d9113e228443d8943261237941888e4f0102206c6d14e4fa6b2092c1d68419088a228c86588a5106a107c0bf817d02360504a184de5a25609dc20c93b525ce1f7ca108e391bca0834a15837506e6394c71487f50366393a895c41f115e04cc01b81a6a15307240e3808304960cc410583ad0da24d6413b818711ba361c2ff90a910360c42854c1c70392092c198820b01060eb4368935904ee515446e8d870de222bc2df8e48915f4be404646f18bfe107c378481b8eea1d9c398d1d326a11b4663d8cdf08324b9c22288a1128650b2290c11929050a4685e84c7034d092e04188af0ffa0c440e381c905220c8c1a485b91eb60c8c1a485b90886107c0c3840520ae180481c93e127ea092c3f983610d9a07bc9a583a5074644ac864424b86464f849fa9209069216e4221841f030e101482b860120721ff43f891930da21b4c14483690042087c098835f04960f3c262d4371b350d2622181610e610a460e481c7030e107c457844320ae020c3fe83110c02508429082910fe61b5c1a4840b25ce4e5c1e7889f114222947008e03248a203c43d8835103251cc18b83270cf209dc682925719e21c3437d93d725b63d743e68f650f8a4f721a4d42119be35349d583bf18aa107c30087f3030e110c82b90391b1e42a47ad81a71d2616e42df80b71b0e1c3437d834b064e0d2432386af04d50d2e2218405254e0a2c2cd809f25850a4604181c9115e1ff418881c728421484221841f030e1e34262840b25ce4e5c1e788a1248a47ac13a8291080a0d2c78544c5915e1fc43c6808303921ff418881c7284214840c3841f0886415c30090391b3635341df8f35248a3d6c37385b90b7e361c40d81a7098a0d349c6481b877e02940cd80c1018e3b5493892c31dda03641bb816f0fb2206c07e45218c02107c63d8c970a42322c9d2842f280a3cd461c88a32196205ca49933f0fe5475e3dd91d6a67f3cd420f8cad2152069c08d817b02fe0ddc03c933f0fb542a67b1819b06ca3b5402081ef0af642a47aa54938f1a37bc1bb817d0fba01e499f5491a90e14faa47c5750bbd4fd620f813327e94fa608d817ea3d7380c3c6887b0c02107c70092450cf20c5c8f581a71d2649bc14a8f0a8a43148464b53978816112a92bc0b70dce153c14d8fff020a1d640eb8c3d00f2495a457c8af10094c5e1009316a407217c6f6d0cb02f522be9f49203115e10bc0418cbb0816112c0e388a3102e228413b81c9115e0f3c2058aaf15561d2420f873526a252346f6940b016e04cc098939720e952363d88def8f1a1f626f6c87b052e075c6f68365033637ba901d3e903920cc41de81c726b209dc46e8749030e1cd49a887b1291a17fc901548d883241dc1e7885b1b794d660418c97081e42b4450894326b1443688692c2a7d3020c6838c7b19be10641e7844f1142250c9f451ef8a7a14fc27591ee9507061c81c85ff1505522ea44919706bd52261af866b06c54fb62b085bea13313b42a04ded90f6107c9f682971bda075c84c548780e605aa8f5c41f014a066c8f547ef88320a748a587eea41310ec904532f86464cba9f6c87b27da19e2a42c7cd06f951ce1b0840503ae09d414c546f88324772a36d0cb02ed51a603f8c6ea8b709ac139806721254e369c68404a8b3044409b54518bfa1c1c3f9544f8dae1b9c3f985fd19e14d6e9ad829ca5774b9c95d8cd0a44b081c1029224a89701ac0b253f187a201fc0bf53ed862e4fc414b53eb80c6022a89fc043227d4fa68ee8cf8a46701fc0bb521da0421fa28fed021058d096e191825aa037432c0bc4f118d421d6271fc127243938ee1e8817c9c5b03dc3aa4e23883248cc8a59308926f05840dd491b85b61d3414e491784723cea3ebce3b1c5a08e471f422181f6388a041c41d010608840e481870c021f5c3f9870f0dfa245c22092fd20721bda48bc083083a072430087d70fe61bf438781870442079c49b83ad07a6245c22788a32196071ca1084432072415c48d8367023604cc09894831d1f05040bd4917810607243eb841d0c021fcc3848221126e0f4c1d686fd0e1e00a452f8a5b19be361c6cd8d4d0a9e4e240e39421122e246e0f3841d064e0c941a28647034e4b6c06280bf056a09b497c8020922f10cc36b818703ce10741b38405023604cc09882a50556445c97c826d0d2e1d6448b891b1102432c40b817f02f61f6c1bb93e91d1d24de041841d039218043eb87f30dfa1c3c0c3822103ce3c841b281d507f60c9c1918325023604cc49b83cf089e228c86581c7284240e432392db04de01e40bb8141290524de04181c90fae107430087f30e1208840f393a11e4207541fd832706460c941b2811b02661bf4387802914be361c6cd8d4d0c8e153c1df81c70336508496d826f00f24be40bf8021109220d408180d924851f5e11081e7010610743eb87f11ff11f5e04187a50f4607243008187044210743eb871301964cf40e3940f20360d641a681330262110c0e9903927da23349f547d78fae0eb40e38937089e228c40b80830392061c3009039083a110c82b878d289e))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c41c8439083e061c1b181330262067c81c9392909310e40e892730366087a41cc15d244d20b6402882d07fe3d1c0504837912a24ea418c6930f9520b641881c9083e061c050873720ae101414281c7105a0d8c0998131033e40e42b28021258601c417e482d81421cdc9a8841f030e101414290570efe41cc318862b29121f2c099813124e215940dd421d905a04cc098856524da0bf410e8020906321c4050482f850a490a1abc82d0646107c3b2938f291204cc1ab482d83a6074417d43578646107c1ab8131291207ec3d3820f0efe0e8a1abc8b106ad1d7e20c86e51196452c3f446d39ebe3c2c14a8e9283f70d7ca4481fa8da3107c0c3936f05f6084c323465784260bf2325c73f2699166e31a8716898b05740ab802085270ffc07892ed052601c417c435785fa49b410c8020869703c4976926d24e1092612493a0868b00fc020836485270bfc17c824b8d1e1ca2105c09f22e1081e03f8c548143092c041820b084207240c38601038e110c3fe831101420c8c1e98405040e069c1ac87f30d9a0a2c008809f217a24dc9618c3d0b721af43fd901f0ebe14ac26d8c5b0da1081e10581c7088610840e4818701420c8c202827504960f4c04187fd06220d2c30083ad014a40bc04d90510fe60a2c3fd83570f461e94369839107261f2441685df258616e41c680d9098a004c217844f098e227c4528e2f110220d461c8c6d05b604043a693be8143082c21081c9038e061c22187fd06961804041824b075a081c217844f113e229444088190526069c08d8359068a1fcc20286d704ea1b341458011013e028496185df028242942d387fb0e420b6c2cd80f501f24fec3aa8cb88b37113ca3688a28527092c1d6820b084207240e381870886020c103844f114a20641a5842f07b250843fe83110c0202942cd807905261fcc36b902f27f6101465c8327068602041368c9f0d2e1ad496d875913ea153c37d8ca68527166c03c80a504960eb410584210392071c0c3844320ae020c103844f114a20d41ec94210ffa0c44300903906ae1e8c3d28347052609b420292c325b61ae482880d924d61fec08086d30f96150ca38459b814a092c1d681c7040e113c45190cb114a20d4727429388421e8c1a384050136414414587fb0c6a1b4c86687ca840f092c10581c907b2071ca1080830842061c22190570ffa0c4430090390696325c6a6827708660a4c3f9820700f251542cd81a706aa0d1413684050d6a4b6c366828b0e32004404f80a125864bfc852459b840e515403c820b0842072430080830496071c221818720ae1ff418894210696325c13b8d4d08660a4c3f986d71b360f6481c80a5205e1014193834304da1a5c35a92db0c8e1b2436586fb0ff6177c6c387cb0b4e153c961875901b220dc4904207841610840e486010106092c0e38443030e1ff418894210696325c13b8d4d08660a4c3f986d71b360eb410381a702360d140bf840510921b3440c828b0022027c05092c30bbe42942d3859b0ff63a5c76087211c59081e105842103921804041824b038e110c0c390570ffa0c44a10834b192e09dc6a6843305261fcc6cd83d920720eb4052902f080a0c9c192864b040e363a325c6d70e421b24325854f1b0e1c34a04464b820a51343aa4207814a1b5c6a68a5d14b2325c11484430ff61ec441c820701b24b0c6f29490840f10cc13b80fd105e20c4419888110f6432c40b82d512160a6c0bf87910fb21f6c10381290c964a3432b4de588861fec67fd2c30b5214fa41cc0a5192e150c28881051b0e02744188839006e21ec4918e528527353464b8601030e10841d6878d06ae1e8c3f88359068e069c202809b20a20a2c3fd86350da61ec43e585df0fb216642d3892f1f023ce47058e071e1e3bbc14992ea987b386c71080f501f23a52554c6970fb9282e8e688a289d3118c7b5434b838e082c0e486010842092c1d68cdf08860d2c22783d3187a01fc554434b841607240e387fd1a0a020c1888c7b19be102c12592bb2842229440c83d91bca0d2c03c86010842029407d81a706b20d54a27826d0d2e1d621a5c20b039237940408ce900f2092c1ec808318f6337c20592bb114a2064450887b038e50842108a090ffa34141888a0b0c02061c7298cf10de233fc06084e9034e3a5c1ac83450b720d2c31a92fe99ff33445058a0909ca15642ef90a9036649fc2ba8cff0b7246360a88eeea1534b0c3d5811524e2521a729c6e70a9e0a6c3ac81d724bd37960418c7b19be102c95d820b0392071c22186010842092c1d68aa99146432c452883502fe046c0be81a70282509234dc1271d0d082e12583ad010607240e3869b07a610ec1058cbb1a0e3674637842f081601fc22288a5114620d4865881b01fa03649a481ba8417020c125869b07a60c34198820b100a024462d94390da34634724469b810607240e3824b075a1b4465d8d9d08164b9c22288a5114620d4865869b1b6e020472946df82824c5234dc24b010632ec68382771b3a102c1d692e7088a228443d8de5113e228c40b888107b25084854869b06221dd43b3876f26a21ec465d8d0704ee36742058de525ce35cc1ec8229083e061c1d6948d2326036416d82d50cfa1b7c2ff937a8dbf12646ce8d0719762ab455483ad1b96375c05b879124ba1b7c3ed5193a58614fc4768489290d) (ReplayFast.packedGroup 6 0x24f48d64cb9a15a402445085c11d21316e6f6885285e710b4978420b85e6082a61cc947079224ca541c03b24b5296610082d690e321c43b5491584020de216ec23b1eb90b6616e83e905b1222633082c090e321644a6904a909349dc455476b8bea444a0cac4130bde04b40ca4701a5da055444a46f5885a1122171d025123a4c7a16fc4352655087602490fc840f47f422241f791120cfa050c00b0026022a04ec7650f620df2041c1f7084202840e481870c02071c21f9057040e020c19183d324124bd420293f502ae0a1410e4083840e07240c381f7084202840e3843f20ae180404e81a7026604c4711808307fe1d1c21f939505bd0b8674f8e5901ea3b1a16fd243043b40e40104083814207dc0e481870842071c21f90570c0202740d381310266388c17082df0fe6087404191a7080a0a1417192c3207249c4a4385b9257a24dc29f876b0e324bec33284da868b102c14c409d85c207dc21081c90c020b7c10381870142071c041819b06ae0ffc21f80f10eca1d1c49b9255068a02721abd2b906cd0b860fb84210392180410381870142071c21f905705c2069c08d81330262388c81c8357272600841ff924286af4b0c0a08a592706057c3fa85b906ae1b4e9b1844e86af35346ca87bb1f0d0d3674993ad1d790b860fb81c905be020c10380a1038e0b841ff82fd887e422a170c421087e24dc1ab42df840e07240c381f7084202840e3843f20ae180404187a30f4a1fc481c82fd05c2069c1ac834d026604c4937909705be4ebc9c946d1a5f209ba170c187084210fc82b87a30f4a180481c82e107fe10fc21080f10e8e2a0c18142e1a07210fc2029097050a0b8c170935125861f1449b865798da511406842fd8392061c0fb8601038e40e43f887a50f46081c21080a1087e415c17e843f18710bf60e4818703ee18040e38207014210fc2108656843b081c0e4818703ee108405081c7087e415c300808306120874a2887f30e021bd43ae938305fa0d5c0d3813302624e4c3218e9486af061c0cd829285fb10fc0c383ff064a0bfc368800f1c450a4e2028367050a07b4068421d83ee028410381c9030e071c30087a30f4a3a52103c1c9030e07dc21080a1038e10fc82b8601040e0c8c81c823f0fe608740d381330262388c9c9815d258508fe0c386012072108421f8323234e415c3d2926b271e1d0c9a842078106081c18a81c9030e07dc21080a1038e10fc82b860106ae08fc0d381330262388c1ec92c31d263af479493ac847f1084300823f0fe60c540e3843f0526087211fc357062a061c21081c7087e415c30087f107b240e411f81a70da60d3465c91a727e508fe0c3860120720c54210843f20ae388210ec19b2735081e0e381f70392180421080a101e24bb439c82070fe61dbc3b682fd10e20e3c42442078392061c0fb8601038e40e405092ed02821ce49dd80f127c2020c210843f20ae1e8c3d287f1280608748c78f1d02ba055c10d82850b72008444a81330eea069c11f816d040e113c45190cb18b605f2103c20718aa50d46be421d8e7210fc1ec8f5f07fe0a1470d81a7026604c410e877512293d7e39c80f1087e24143ba93d49e8f150424485689d2b40e41094e5388160a72710c6010842386c7298e210fe5394e19383ff07f61e94325939084270c2421f8905112a084c9d14e4f9d963a9c07a8e709c5b16fc7ad4e23a072159232bd05701e240e432b90969c43066c6fb83648da7069c93786d29c37066ca454c6d8022001c0684c3987fe10843f987a50f46192c17d8a838426500a32bc64b0cad1aae2b086ab0916136252cc3bf079e35324fbc499228d1a9e3a39386877b18dc35d4357a84635341dd8c5483ef028404183570d4e0c8c21c81c70312072420f81f707a627dc18a41f781421a9c1918439038e06241de81c9083e469c5578aab06ae20e416f8405043e0e8c142815703ee4d2a1dec0a10d4e10e419183570106071c0c483bd07a6072418a841f13ef1cdc202935105c20e4c0dd492183120b7a1ded17501420d5c4fb80a106ae1a9c19181c71072062421c808306620c543ba876728320b7c202821f05c20ef4923853e8d4f0d5c05081c70d4e24844fb9468924336740418cbb081635cc1db842d088a228c86580a11b3a35cc1db934925d91a9e0e383570d4e2014050808306122482353c0a106ae1a9c4fbc30910091a9e1ab80a1038e4f843538083062a4eec041937c8d4f4f841ec8083062a0cc462a83bd0ee602446be86a71cb924de07892ed09ca1d1c3b2853d28f2156406a4921840e4eec03f903090371224a14435786ae206c0e380a1100a1cdc9a883911129206e1ab83ad0142020c0e481c71036248465d8d731b3a10b404092f11b6e228c40b88050e6e4d441ec841f075a03c4a4688950ac2091c8c9481b838e07241ab83ad0142201439b93510f6224846b98d9d1fea227c45288a3101e20d4865881b26fe03f2490c0a1100a07241ab83ad010624840508083278e4df2490c1c70392325c9e389051b0e09d446e489581e22252485c1312499225639c82fc90e3492417e46358c7a18d43e5482da196217a3f7c6e50fdd0d5e416832306ae36740e38349079e50ca1abc1c9105a028421c8323083e061c04181c710921e34202827506ae27dc7118a8286af071c402843910921cdc1ab48499092)) (q (ReplayFast.packedGroup 6 0x1cd4136876f0eea113c45088a3114e250c40b889927ae1f64309842f0f1a40fc1ab8b4507fe15145da8b3b0c8e122423884d8a50f1ff439a86b30ed2191c3d384eb283a1b52643c7fd089e229c44c8c87011225ba643c7fd089e229c44c8735190e069c02585d7250e09b43ba947112df25bc30953cb881e216a943c6b708f5321e0528043190e12242b092868d57110c1ec81ed02660364466834b0e6a4d443d8841f030e1ff431a935726de10143e5831725b61a4435581a70bae14e42a1877504da01e49c5861311c62394473880f1286205c9e5538ba716113a355c0d9014a457c02186ab089e227c45088a3101e250c40b8c8727974f5c21787d9207e2c8c8eb8b52a07f1e549038aeb0dda2cf2643c44f114a20d4080896f8aa6153481f8da110b6369a1a5c41f030e110c82b873526a21ff41a583230f8610144b780f125da0a149458393238e13124b7c187083e110c1a58323080a1cd49a887c320ae1ff425c896f190e0eb48e393cb26f74dec96153cb83664d5c93f862d0f1d12e60c3841f08860c8c202873526a21f1c3e190570de217fc2ae8fd320721cc446281b326ae49f493f862d0c2a1e3c25c83d3061a1dda643c73526a20d2c3e18323083e061c22190570ffa25bc64392c30726471c9bdc4c509da150429e856101a9471e20f8133225752249e74c878e6a4d443d880d9238d27fe301858c86971cd49a8841f030e110c82b87fd0c1227fc49b80f125da4a2c1a583ad1e0e42649b8863526ca195c38e85b9190e41be1df8b14990f1ff41df8d511a8e321c05b86ed1d590d2e39a89ff01e24a2c9768937083e061c221905726a21ff4304834b1e0e42649b8863526ca195c38e82bb0b7211cc7d58ea11f2a3b2427d8b269d933b2472d80f51d413c1e97680f10e6a4d4420f800b000e04cc0b58f070b52150429f85d70eea1dc40d3912b0e020104139434b8e6a27fc078928b25da107c0c3844320ae4d441ec925506120a1444a9383252a4dec1a5802120de23b29bdc73513fe03c41ec830926a222549c19295088649541ff92ed0f62107c005813302d60d9c2d4878d0a7e150c90cd2190fb127fe20f81870886415c39a935113fe13942ff855d0a72177c81c873109161e1493e937a93ff1cd49a887b10ffa18249e589ff258603641df91c78ffa4f543fe91c71936362c05b854d24cd471e8e38c91192615349159219a432184a8e3c419238e216c66d53cd826600ec9e651c7a38e09dc46e885b1b05471e42d8c9293ff1ff49e5896f08861cd49a8841f030e415c46991c7213218d49b2849505164dbc3e585b90d2214fc3ba89fea57b31d420c8ce2a13316a484c9270892b0f6439a93510886107c0c3863526ca0a2c95e936f080a1dd43e584950d8d4d960089364a57b1cd49a886350886233420f818701a20aec145936f080a1f2c1a192db04d90aee39a88af257a158415d81a6a38f1ff49e5896f0886107c0c390570e6a4d44004800b000e04cc0b587c50f8216a42d085410a7e175c27587750eda1dc40d3828b0c8e010c02084050cde0d1c4ffc3bf1eb527b63768419238d25be53589ff13da2934927896ea7af2c1c96e8afe8c87190c31c87caa7ab2cc45948ae70832216a9e5cccd1aa22c546a3924f190d4ebe21b8183275d3c462a38f10a0934c0c8249396a78f10dc971539583124e540dd51cd82f6210c422880f10a20df41ef82b8a237106c428894325a2446c05291cca76b053490192e283ef1e740fb42cb859619e29d7d005101e08340d582cb06f14eb632d9060a7570efc0be5249881e40228d6c6d7285d469e8d691a71a8146b63cb91aca22b492488a8646a74b018ca32808ca737199c0ff5395822610129c9d38f2895466e00c832923351bbe0f486ee924b1264492539187260f5a089c399022521262168848a71f006400980f2a1f340e487c5115a22a007407953878a6e14bc26a411382264dfe3c3832ea6fb103c1d7921b204243ba99ec42326791cf605a873d25954d660389090a4e71b94939433f88120cfa13cc27901520a729a6c11121554d2602282bca67f10242058c80a65705849765309856a0c42975c40908954aee20787eca57331b412852a78d2243e2946c549020949e60959036a4ef09dc2088678a4e71e5c3f4526f8e164ce2936c3190762090292fc62b0cce516a7a3cf470a79497600480190275496e0ba9036866b03140d3429990f619e419a8298a2270f0c9a39112a4af10942024849875e212280cc6690f59104e701901927b507de20981f70329492600d801501e5491e21e918f0e761fea392c7250d321d5a922c7bb0fb1489e37e870f269547f63a390fca3d70ec41be51d38f3a40da8e6c6d7058146b63ca8d32a34f1e746eb518f8c8e4d2c3a087fa85c7106c17151758f1215d41975171875e1bd28a5c32b074543f6182820f08724172866c5770f1542a618c83af24f1417e3cf85ed0256417a845c40d0895411624484dca08710349e55031882a4c7a48ec195123a486a817c3c322ca444a812c1cf03a209aa7afc52f037507de09681f69e070f1422448ab8f7622aa030c45300c13b1e821844e9d2b41142274e9180f2075c7814a8384d62a0c1384e238f1a1fca3cdc43d282d18a63c9879b0c5138862fe8707259937c66f88df30cf1386e3ce8580927b1d1c17d406180c2) (q (ReplayFast.packedGroup 6 0xa7c0d7434f88624eda11ed34b0ff508ee1a79352846b180c307423399ca08cc11a822f04761f5a119cce5047a08cc3eb42359c6208d47824ce599ca37bc11582370fad37be7a2822d1cb9339678c8f09046238da5dac6690f4d2c1e20e8043008e4daa56cc3ff07ee0d9a4b7c96f1e6a3cec11e8e3892df25bc72582331c8125be11a82311eb924ce8029412923f119c31b838c921b168c8ae490b80d601b410f41ed83da23b630481c8919b02d45b648c98bce506a462c5531b4d1e3e80290d68e07107c0c390570e0610123b6d021089d1c061698f828d8f18dc31587a68d871c2c2ae942e8d7b175c29c46ad881e4cc4a0d4521a5ba103c82344e99f023a5c14a8f0e8827181421892ce8697107c0c3863d26ae4dba15dc5530a9a3392149c5e70bca178c6e04119834e00842ea811883db18240e381ed0526104c27484430e6a4d4420f818720ae18242908fd325164b0c84c93710b7211cc15d834b0d590aee39a9351083e061c221905725164b0c84c88df25f20aec0f394408d5b110c9a088cd24261cd49a8841f030e110c82b928b258642640a086ad023604c4a43853f0a86158430988e7219605ec0bc86bd20de0f2c1db8ad88d7b020487946ad8c121aae2dc86439eb639240ba8ed88c7f0d8c3bf912a8a4307b4149841309d2110c39a9351083e061c82b87fd0c1206cc29086ab253a4fb493d4521a6e21e3c321927e89d3110c9a088cd0e6a4d4420f83d903ce0c2c27492c30a4209b445785612326430c3bb45218ee21adc91d44e98616079c20f81870886415c39a935109d209b43b892db0ed2148494e92e10f0a49fc098877f11da0462274c41f030e110c82b873526a222bc1338561253a1ddc9ba927e88270a4c0f6841f030e110c82b873526a21ff419187c30c7e10140768413092a44aa209d439083e061c221905703da0c8c39a9351080a0a4c31f80ed07260f4c0458413092a18242dc84b99dde39240b78ed8892b061c098819f26cd104e39a93510726107c0c3844320ae18fc191916d0eea4a7493f81310d5a04621a1c8990c250a4e0f6873526a21ec420f81330de207cc06281a727a2175c1ff836728ae1e3486183ad0582503c3ba83d90a7250e423e821305262cac59487d90c0615b449788d70b190a4e90c87d90a9a24bc6c28d8311ae1252109c44f1266228a0f6c41f030e110c82b873526a218240f6893701e24bb49458293213218fc9b8936501a20aec2dc84730686084c1a5c7730eea14fc26f80d484271cd4078928b25da4d4422188950e020bfc464821307fe1dfc1b14343a5da1af41848213112a4e0c193877f252a23241b342938e6a07b407892ed126e4d44221841f030e1ff4005800702660d0c0b58f070b520eb435e85410a7e49542eb854307fe069c149878d26a21ec490c434386461f0c1c991c683db0d2c20f81870886415c39a93510ffa07b41918405082618fc27484b9068518fe39a935125164dea274c0e726ae18fc316927f098a1e3a1a1c187083e110c19184050f86415c1c992c326ae448c31f862d0686520c3d3813106cd104e0c3841f08860c8c20282750e6a4d443e194390f621d2400481330de2471c14583ad07a60e4c361862d0d9a0c3496180d90826321c30485b90f4e2c1c1b3842f1e1a0104224889f1146229c440881711320b6c16a867d0e4e243483887db1ed63a5c48f86128827113c4518817082615843bb86970fb512562b689fe8827113c453889912dd07b639a93510886061c0f686f109ca17fc2ae8fd30d8e51c439841ed86960f3c22188cd0e6a4d4420f818720ae18240f6928b2586104c84c863526ca195c24a828b05764dbc2dc87cb25b61a4429f877504e22ed2209c44325861cd49459351083e061c82b80090016001c099816b0f8a1f042d485a10a8214fc2eb84eb0eea1db43b881a70516191c0218041080a19bc1a38f5a83db110c466873526a2107c0c390570ffa182407381ed2246104c36384e9115e16fc5da890b01ce107c0c3844320ae1cd49a887fd04d209c40f78771253a23125dac30d1eb5242e3b9877504de4a740f788c5a4e21e3c93f46c7883e061c82b863526ae4dbc20287cb064a18e493f4413883e039c22188cd030e415c39a935107b2104c3e287c1068613a4457852104da1dd494e92710d5749fc192890a8a43107c0c3844320ae1cd43b8929d24fe04c494344e9883e061c22190570e6a12242b088c5253a517a1a1c41f030e415c1a18355080a069c9ab81b30baa18fc290441381da107c0c390570c6a4d5c9b784050f960c943638639290507b622188cd06961cd49a887b10ffa04cc27486ab0f82471c18b8bb5160e10bc6438449113e228c40b841303da37bc1b24413885e0c342094c878816103c5794b07960e4f2c57f4bb5888613a439a93510ffa233435587c1026603643048bb5061a3b540d98eed02de3d6c72085bf09a6133c01d93cd24021dda5dac13306961cd49a887b1083e07b464346ab883e061c39a93710c6a1c749ab936f0f964f3496d900f061a1ddc2b086090b7a3d6a274c41f030e110c82b800f026606cc1ec81ed0e6a4d4435587c50f824a1c3fe87b10696233406c8c870c122ed4130915f007a02240d385bf0baa16b429687770dae40fc5a68b4509d22cea81fc40f240e216c2168b1a976b003c0f692870ffa) (ReplayFast.packedGroup 6 0x1bda84bc00f212d4c8e00793a2a5ff003c9a5527d801e4e12911c00f244548860079220a4e3003c97f472f801e1cba935c00f24e14996007927ca4a7003c93550bb801e42ea88bc00f222d191e00786468043003c01041b980e206e41cd908ea2170914885515b807e456a914c5ed24514556046905b8072069a80cc06904a134869298d211a493f2e2ad84e50e8e431c35392f30a721f1c3e480ef08cd3ab61e1845a8327049c0c947318e6a1cc2752c3ff07ee0d7a731c71b0cca146a599c3c9079e30fa4d5cdfd20321fca4cdc00b22a926164c2899b1d4e13d4752499b89f213ec7e249859fb63ab427b8fca87830f042274955901e207482d4631881a509a007c631001e182459989851335003e59989551cc60f3c00789ab238f155c967508ba5ca155c9c150398c26401e99188ee92ab2ccc4aa8e63830e40e43048601001e2012599c6091e4926164c2800f27b52a2e03f810294f7499430649178a86184a1a1c34327a923e63738f80845f23e4117822b122d29be43d829a9433179c307405580aa219a50bc4a1095a398a4e7c5ed0ada04ac914422f9e6a08bc7ae46318c6226124dcc431272d269e217844a8be74ec43094545824e17ca252c4312115117e0ba8ece88bb103c98f445ba3da401c94244138bce103c869429f8a8a152c599401d894a399200bc14d053d003e47691c711da4f34545860908b6117422f80170e6a15049f981ed036616fc00785ad14f629bc50c4017802e285c22d845d0e6a15044d380d90a86104a00bca1708b6005c22e801d139e1cd42a081ed01e626e43b291e1878a1e5c3d893b694d710c4282c505089129368f088e4942f269c2ae8a4d0bca4f643fe81ed14d6285c1a1889a9517179c2f28a8aa40704ac90153d98a86269a9e6c1870bfe40e2557c151279928a6092817a934f116c22e93d8930b269c3fe898491ab065446a8580930b28a44c24a9382fe432c451844894bf04ec0d34a2994be2abc1e1844f1142250c90d8a92934f28a44d393dba38e2012514ca5f079e113c9ed88a1145221440ca8a92a7b70cc44c252b5a0424a12948c427034d482e20793c2a3bf103c90551c7830e180481c4a71881e509a537c5e714e229bc4728943243529c611a8a70a33b05040b781bb01b203fa8c9c187037d1dc620593c28c6318c494893da8c73157c26a4631830e17ec81c4459a33a3dca007c00f0932005c046940308b2116c31c91930ee2116422d86390c62464a31cd4030c721dc48e350f1806a43c28e3c45b08b2471a31cc45908b6477c73a86318c6218e495a540388b61164a018e671cda126c738540388b61164a0184a309523f02a01c45b08b23f1424f8fd09cd712ac73552158646107490a53fb8c26239442892f6a3d70c648f553f388b611742b093d8a7db239430943438686252a9f0c11b07014f7642988d10afd26164c2808314514f6e30c9038a7b31cd429c53d78f1a046c34f519d9f0e162c7774389871246729eac4190dca179c3f65013807a404a9e8c04921ba442a823c41b208e4a928cfc74d233d4f3e033808aa29b01148a64061839a0182953c45b254d37ee2a586e31bf52d0e9e78b590dda2d0a9e7c6e70dca2d12347c6850d1e09b29d7c43108120c6422293af113d4f360938c5b0571434e218860521a508f621c823ca407052c86b83b1240543c632c90f091e3139c28f48c391e2230a887c683221d079601a81e49b4b21441c04b3983b20f1c78545459b4a2ce42a28b429b4b154c2a68da4a1e343c42354b338aa2155c59948bb8bc6180c45d90369fdf10243728feea77317ec0d3536b883a079c9b553b7a1da506a305c7950be21f7c2b686030c16238c47288cf128615f43f587e707c613c42e953b3881e1b949029396a7631d5440c88e8a7070d0c45352878e8214e2914d21b0f3e48a28c8c81d089d43362f185e718d117ce2f99190905f1034943473f81d220ba196c32d21990a1e39f8286a6f7009c00052ff8c024bfa85dc06b217537ee2f38dfaa6eb107c9e493b906cd461e8b49186a6a710349a9536d9cce129c73a47019d821c0479c536788321faa943c417250d4d4e8b28196a3db10c49715003a3da4b441ff9002a66348c45734f2381be3c8a7bac07308cd3d9e0aa85aa9c8b39147ba84a509563d9a7bacf6d093e3dd2583cb0708e9084632382830421471e73391c71ce939167258e43093a3912997c62b08cd4b8621087f291eb00cc78e88f493db02dc4f652cf8c264a76282844ea52b006400580d0a403073c900528b8c021fca943c41b193549ee2558fc4a43306249975213881a065a8c9d1931f92127c7ea52079ce23be40b78ee2a403074c15f51dfa326399c8e3c49d1cd9464e25284ab1f8145be2f285e31b05046620f93c9277204628b6c5e50bc62cf28a5c1731ddd1c76331916f0e3944ae2f385e31b2543ce1bb8f42a187222c4534b0780922c1a84cc42124d61fca838cf0f1e7208b472445198bfa1462193c325064e4eca81fc41f27720d8c1b081cf27913c1611385aa903f073c78241ad8c0a207c0d6500f86463d1621e83a09e77002400380f29e3315346bb4f09883a4db2783d3b11f493c160e882689cbb3f447ec84a51ce138e620e91de9c6f19940da4def87f60fcc1b34ce580720d9a489c43d0f86452a243c4870faf244c393429f8c0a)))) (q (q (ReplayFast.packedGroup 6 0x46c422087ff1f1e270499b8a029f1f10b4290817b0296272a79eca37137610c429087ff14813836789800d003e3832789ce090392071c0cd8083075a074c22788a3114e432c44c811b075a05fc30980790a8630f40db91b09d37382474d82fb084223e43ff81c69d8b316c1c64eb58296187c7774e9b8d360b3c17d82d1075a18cc32281d5039e1e9c1b3841f1d36279c4fc8a7113dd3a6e9a38e9b25de26544d6842d0a413a6e4cf931b1535278e20f93b891f3110c82b469b859e0bec1688e09146623e452d800d003e1a6c4f189bd1c1b06f409b49e382360eb40e98435029605ec42190050356037c4fd844123611a6e70488f914b627a4006801b14a2278c0de80cd132e02cc34d49e3946618cc00a801f0c8a07540e781bf02ca26f420f814b06ce1e9c95189bd002a006c22089fb01e63ad247cc1d5039e18240e481c7083e278c47c836693c7074c22191b091f318cc32287a7103f110c95142fb85a20f5c16742d19c120b3c31981d103a619141e988f913d2284c40f8ec52546299c3d4879705a227ec17d8e0d03a607540e789e3204938363208633252d0b463ef92a308223824320863303a2074c0ea81cf04ee3cf47898e0d080a06840ce8e9b204a3b6c87087170eba0ccc4a08f8f05a20832762c015003610ec21c81c7137a03cc4fd861f01be3b0240fca1313d2003400f801b019a265c09a80b3103d23e616783d31c120eb40e981d511f210ec22788a3102e101476281c90ffe10a2762c43b037a4a8c7628804a04b3a6c7c64ec5875a1cd49a887b1286a1f626b6d41728312a9695181c8948b02cc36449e38342101247cc1bf1c120eb431980150c8a006c21e92a3190a1ea447c8431088a227c5228d751ada03cc4f180df1d8929160df92a3190a382431986450f5223e42188445113e401452281a120ad29162188a45145e148450e4a45886207440ea81cf148a47b455287c91a1e0eaca078a0e948b1e5c74d902291f34a8c0e981d5039e26cc4db89cb0f2e113c45084051286068474d90e0903f049474342cf903e40941679339148a1adc26984c325220f241df8a131466298c70489e90c8218cc0e881d528aa10ec1d081b3256e1c6447c8a48a8ab074c0df9451883e451299cc3cf2523207c812800d002a02342698f5a859f207c0068015059d47ee30092909de311248fd87da86df4ce41b7437793d20edc4f3436f94220f0c519436d9de20db41b78eec86db0ddc1b68f349de33d941b68ef0a89f1e5c508544d8f2e26daa22c79714351eb631986450f59510652086e5147d3a6e74d82951e2550d6a188a2f0f3a2a6aa18c7970f2a2872785cf0b1c8208b479a4ab194561e5c558542d944a1e5c555542b93121e5c4b152018e2a4802a12c3af089d508e45093c990a2250c9e4541d8632417aa0dd383243550664cf81251439505e093812b1325504e2b5857ea707253440e92eaa6730ec41db8a12a547061c21390569e8b07440ea8f44926b227c2e089349aeb27943cb89f8869f0d3c2274d6da00a47b44f98d0f8f921d92669ca2f0786299a646c99d083e286c1e18a4896871cdc3fd4af196862ba457886e315e5033e0418b368023004400380ce98b7122495b4c0398b60e020d7d2a3035d2c8638993388ec31f7c2f68760922f10c49e28f228f5f2c846a794131ae2506460187af1aea245c6b093330a9a32346b694131ae2353c20793830895245ea098d710f5e35d42f38d4f081e50646018d0f0bfe334c2259205114e1b5c44c89172129334e217893719a51ebea0b88a71132353ca098d710c2615343d78d60a833504c4054d0fa826343c0e353f38aa6184a869c5e50a9a434a687d4191a1e06cc59081a3282635c40c38a3f0a9a154c6b08d59018e030427292b724d6521c08a85de9a1f2c840cd80a5282635c46a78a3f25da334c217941927e615346b0933d018e0304646840b272e09dc450887b12860a5c0eb8d670f5e35d4356921b0f1a343c96180ed26e950666a79413207235c2a09d4130ffe35d2a0bd2e51a9d504e6a781bd180610c41e785211acd503e06f940b828206aaa04c60327b150163e287c10c8d500e3028f22a40b103c902844a9adb10bc9a08cd28f5f18040c38a3f1ace178c2729163191a102c97288a70f5e226460193d90c26180c2a185530bbe35b46ac857509124f3493f92b6a2c7139421386010e2600a4065933b22c6419a9f9c5e31acd0ade81b82b725c54ede24485aca55f09fc05f80e924854aa62c584b09b4b046c6d24bbd977a04128b2c40d079e3bae8b282b891ab1e5c1b8c3c5276d04b62f7812d11a90ade468885e80a71d0439d8646804f009c1168053255e0a8a154c2a9056e10121b6c37106da3cfa1b7cef106de3baa83dd2a920f54f6e48191529f8f4d1c7e346c9824a0f0c9a381908d1b1b243468646a7b3178c30753cd88de031c28d53c9a5a24a9405293b18dae2182538c40f23ba408453853a389d61cec29e5011808637f423986690fe5003e0079010847b003c11e503f801e40fa9bac00f26e93c260078f088423003c1085099801e426208cc00f02311c0e0078702a70b003c9e45227801e489a262c00f0989463e007918ea48f003c923464b801e192a795c00f1e5547be00791ee8e5b003c396534b801e520a458c00f116149fe007927e8acb003c2b246f7801e) (ReplayFast.packedGroup 6 0xdc62f393510f6207b499989e51aea0dc282fc7351fa541563cb86ac991b0b4439a876f26a24b34a2287b1191a084a817c6410c7618cc3228981155628244fa924f1501409e813800d03a6005400d89d50e060f144e9502788820c32812c00d03a6005400d83090882275438181d91425408e20e91449e4f432c79349639312258ca1583c523bd3e3e2ae8f4d09ca062400f86450e621cd48d4947107193d9e0e981cf08460b127a4d02312c53d162f392049e7b0b440e34f0b83a2073c7854f13a3923d9a775c39b072a101276fc10700ae0012768c7f1237d3ad6194924c9d5b103c90e4e9b80ea4442743c66d22993a0618390549cd7179c3cb90ed113537d6213928a82d7002c003816a8c37186c26685bc9be710643b687ec926b10c49cb8935276537c626292ec9b4b10342e24d6d881e4f125cbcedf02de396a398c1890e612d0e2199240960f17fc9e642cf886a0b3a552c4091d59064e2f78192953f06247a44a9b894e39aa546c75b2759294601c8f28947f11045a141e58cb207921fec3fd264528de3d78b9694431bfc9a2429988220a620e6c1cd2449100e2019026943b062c8cd4657a6ca195a398c55d0e61286e21793be942338dc58342118e5a0842193c401064d27ce20892729093102442449e7881242a24e2c43d231d26ce32d925e93530efc8eb4921877e4e9a1c1c3831241269621a926c83fb109c014871301964cf40fe930a934709fc93745058a0a183a4cfc0a501963a044cb491d923a29424cec44108092656233853e93270ebc18c833e9323176c29885aa931f07b4041497d820a20d44748612903f1ffc0e4881f038d1cce2da873291f312249ed48d58f62084a364d2c71d791a7e1ac83d686a71034364420781be0d3a0fbc137155506be09b81af081a50d40fb8a25145e28742f488c91296253444c881d046a4f64a138a210c0a28444be89b683ef04dc0d781f706a62aaa0fbd435081a17a41e2820703ee0f9c8174207878a17a42068a9b20961b4c103894b138210b444c8a37046a25f4546436192624d421a9c91d151d04de1a981af026e23544c7869f03a207541e7836111f20fcc3e483a291f3073c47c89e7131a200451f48f9881a10b437a88f9040d1a7e46a869f035d263e46a81af0d3e235409b836f035d2546052908691ab0f3c4a84137931e06bc34f898f035e18cc006801f0c8a07540e781370f4e0d9c40088d4931f0eb44a8c353035e2544218842d139625f45204951851e2a6a46ac3ad083a23544c68e3f13dd235671f8a9486df10741b04353835e25441a982d1079e21c4400836f083a28ac4b1887105c6113ca118a1a86df06bc4a88353079e200416885f5081a18ec00a801f0c8a073c214844f114221444a1838125a21fac08d878d06ca0dbc18a831107a61f2c0b5935105da4b0a1b7c63b0c6607440068015039e04d435d808b1c5e263a1a9c801003e00540b3835311aa0eb47a2836e91ab17d420688d5129a1faca26843108b640bc51048d5881a207442c9285070204944db435386a60e0408d88d50f1a4c941634353803e00540b381d110b225349529347075a403c1b0841d06a523560e7836512ce0eb446a8431138a26cc4c6c76d113923562fa840d089222844a188d508b627149d989b28d3f50c46b6869e92cf07540e7892c92bb1b94216920492a30f3c0d7844f114221447f98a9a91f31e344508da506c90d860ea81cf06bf0d849eb835e91ab27cc44e8a9e835f06bc4d188f912fa23544ca48f9879e26342188df0835f26b420781af278626320d7c1af100223e42218189035e26b41e7840f0c8218ec319800d0c8a075400d89a912a23c2438b84471142250c98f899d019a21824a8c8f9135a264c9c192dd133d23e60d789ad079e103c2178991100226a422788a112864c7c49b899c835f26b41e789a50bce06bc4d1929d046906be4d689a5079e103c0e881d511aa26544be843d0f9226341d58431028206ba46ac3cf085a37c23d6c40f26861faa0d7c605035d1b4e2f3869b881e0f1495a889a86ef41b411a435386ee0edca2042f3a8360f9c82f42d1831223e2167c14b220d0a3e2068eea826b0b44167828f07a604d41a98e0911f2259c00a801f038e255c0b28eb4851f1eb409ac2d1059e0eb400681d3003e006c34d86d311aa2a946fa82f3019a25444b18125026a0a3c21782fd12bd0a3e0c0895d039e11147438ed11be63b6c44f828f23a937d616886d311aa2a9434d82cf075a0f4c4b3842d001a007c0ea81cf026e25dc1b3852108422622552c1bd13012356369818911aa2a9421088f8954b0b3c1eb88d50c121b4c21d8aa492fb10ec0e881d502c237d246ac69b0da6062416882cf03a2075447689890bce23e4221841f07ae258c44d88d512961ec444c83ab046a05844be4a6b83da20124ddc431085a26ea369c2d112ae1b4c5354e0d8c0a2862535c2d1001a007c09d81c712c625dc3ce812b0c3e3b9a51eca2f02562a6a369c1bf0d360b4416783ad03aa073c1e9841f06ce046c70686d313ce28f451b840b0c0a29ac9ec46d382961b4a706c43112ee14843ff89889be3267c29089ac8d370b444b542fb825637c2179c40908162792168c2cf05a20bec34d8e9b1e260bcc4f389ef14e21ffc4fc42f39c1a3c4c1d6811b1c12074c79e842d05e6227c45190052196)) (q (ReplayFast.packedGroup 6 0x8f6006823c8e2f00349ba4211801a0842376c00d2131046600681188d03003487c464b801a4e12323c00d254d19160069226898b00342624641801a271231dc00d248d18ce006864a8acf00347954565801a47ba1dac00d0e590dc6006934a86df0034458434f801a49fa168c00d0ac907de00692fe83ab003491141d3801a48820e8c00d24e1073e006872e835f003493541a5801a499209bc00d24a504d600690ba80430034323401b801a008200ac05d0d0100360068015026a08a40458137034a04d411481cf03a2006c006801501160f6c6f381af0c3e072420f8566835f04d40d2822907b1069609a83d1001a005409a82290036022c7854137826a006c0e881cf20e104d609a8137039104d600d81a5026a108c79e81378ffe200400d81a5026a06bc09b801b0c8218cc21180cb240104de09b81a4835f006c0d2813503a6073c82082bd084607da09bc137103e265c0ea8a6312d6207c53389970036074c0e781af05c641048008a490dae267a0eac37114cd06964ea881f03aa257c4ad81c913aa0754168881f12be277486689e10846107c0d281a113a2274c99983c313ae113c450894325764f5436b92cd13bd075640f89e113622754218840f089622844a192dd13b106de2f89204803f106491886ed23c9006e0db801f0ede200494c81d50c7618cc3228441212e0dbc1838641069e07140d281a1259a006c52d89f513024ccc540401b836e007c400929903aa18ec31986450882425c1a781c5034a1dbc0d092cd0eea0c1c0e7801b12d627a48128a490a9a000200dc1b7003e200494c81d50c7618cc3228441212e0d3c0e281a50ede068496681d300360054006870306de0c1c40f87171142250c46483b51ae91c5e00f81b7100207141838309089e0f3481343b5919248c4a22436f803e06dc1838309103e18ec319800d03a6005432281d5039e006c4c48a6713c227e4400844115564a6484b876f0eea0f3422788a110a249a44d68703034a068451781d90002154c2a68a7726762a1a1a7c0f103a2074c2209376836f06dc40f8804836f007c320863b0c6611040db834f25261bda1a7c81f069e07de09b836e836f007c220861f103e18ec319800d03a6005432281d5003606bc0c38703212e1ea40ce81b7147a50d477341b7903e06bc0ea863b003e11043198645030e425c0d0840703a6006c00a800d0e0606f418a86410e2e18840fb81b714c628ac1e782f3152907de4f489e5079e0bcc4f741b78c66191440f87a9003e003400a86e5036e07dc1d6917307ae0ed43f48a130f2e3acc73f80fb1fc51fa61d686e5088207440e981d51be624d42e0814120120eac06c87f524a90ed64de89b7089e40844f941f78dca18cc32287a9076a07dc4db944d07863eea1daca1307921e5c7dd41f78dca07440ea8431126a26e49d98141113e22842e09137200a250c4b987e8836f25ac4ab84311e9106be09b899713d2298c4b5931314cd007e4b181f7035e06dc40f8967076a007c4fd43b583ee28ca00fc963036e207c00f82d1083a0ed200fc81f036e06bc0fb896312ce25ac4de80df103e06dc0d781f712c6259c4de86450c66190431d911512d6298c00a801f02ca06fc1a7814b0c421fe475b854f25e629224b3c95f1376259c4c48a0f1396290406f89779fea052c8ff496792be26ec20789670b8217b44e08977122e280a4b9d44d21ae513a4b3c40f089622844a18137240a1ab436b878d1ece066c065896715624c7ca224963836e071c1688423039107de4b181f70391258e4b181b683ef06bc0db881f03ee0c4c1e983b5037e258e0c384230acd247633b80268acf10f482b43b592be06f41b7ca67142621c44cb41f7836e207c0fb895f037a265c533836f06e321c450941f783a2005400f81d5087a0e841d187c902cd06be0db81af03ee0b4421189970886075431d86330c8a06247848a13103e247453341f7836e0c2c0d789d513f625ac320863b0c66191488a89bd01be07dc1018a33087a0dc41a7c1870846415a0fbc96b03a21dd44008ebb14b607142a681f7149106be0db830b103e06bc0c3842303ee0b4482b842b087a0d3c1da89730be21ab4902878d0dae3d9c4b1819b12cd0ed640f81b7061606bc21182d1030e415c21e834f1002061c21190570856103c225889f200a0b440fb85670d5a48143c686d71ece066c4b3942d076a280486989b4876b500ca26434f9312283c4f089cb1482037c1da834f0c0a200455541af836e207c09b81c505a210740d745678bce4dca0fbc0cb0e163d9a0dbc3110c8a18cc320863b03ee4454006801b036e417c06841b7862220040db4371900207120fbc00d003607dc4c78371062225ac4f489fb14b6493c0de8a49132e03342fb856725b21b5c84a498f903e299a0fbc371103e257c0fb89811412020c8568a251142250c90d8a8e92bf06f409b41f783ee06f455543718c120c443b7800d003606dc06681a31f1e03420dbc3110eea1dbc3b3881f038e06dc4af898906e226024afc81f06221d9c3b78775038e06dc0e7895f205e0dc40f682d126a227e45438a2f19a610a40ce87b10a9a02dc109800106763a224afd0950bfe263c0d741b7a53225ac53389e913f6493c5248fd3212a06dc2ff9057131e10a21b8c81f062207b41688429031e06943b385e7191a0dc44af842f12c5) (q (ReplayFast.packedGroup 6 0x51c4035801b00a602644a743eb8dca37ca1f1d15d0b65054e2a2815313a22a421e2c4090f3a2734224415382a60f142f183e314a61ff454b83cf238e25e21f1c5e315390f161e2815308a20f8c53483cf1316471c559943903da290c518842d08123c0c45088cf138a2a721f1c3c5131e0f8c4b68601030e114422b84530ffa29942ab861311ca233c52984550afa15fc525878d023637d48fd85170a22142c7e285971f7d0f8e1e2898f07d60f3c1f1860512b2471c1f687fd138d0fb63fe92cf09fa15342a98a8507da29d24acc95909fa1ff44c392cf0a9615444ba897107db1bc41a78c5a87d70f141e783e30c0a0fac1f687fd138e471c4ac43ed88121ff41f68961284e112451b842f265628324b0c4511142233c4e28a9687db102422891c712c225a41f686f492c31024228932b12c243bc1f6c9cb12f10fae3fe8965238e28b21e2c3ed02a62a9c52b897f0ffa422c55041538fca054c4da896c82a7260c0a983c507d6294a1e2c7e50a8a29ac50a425b88861f2412d415393060f141e781530fca471c50f81ed1341270e3fd873510090f162f383c50eda226a4dfca3f1009260e2a289830106289c1f58a9089fb15d40ac81311d1911562f2845108ae11544df84fd0dae37d43c6857d232a184a4dfc81327d9263e2a281c887d717b44df43e388ae115430783eb11c60f941f185d287db263c4ed89dd07da270c52943778bce0ddc44d49c3828205444e185e712f22a741e791c70ffa2a5a4e1c603147210ec4e18a1f0c06115c229860f11c623bc46b881d13fe1ec4996913c938710241e183ea87db263c4ee814d13850fae22b84550a0a0fac1f690b493bb276c22984570c06163c83588e70c26183c2f3898f153a1ff44bc8557152d276e4c78545152127660bd814106e1275e2138601202247ec02392ad08e619946fa49d3881204ac1e18a92931f15140e489d313ae2764301898f27b127662a2815314b9263e47288cf131d275e2a2845108ae2ab430185e327b22394467857f025629ac51849d584060dfa4e9c9d10c0616242f184270c021514228845708aa4f642dc88e311ca233c2bf857d02361e340d38df51bfa384470785d293a315142288a5d079e260c0418a27089e272e86189c58256272a4c7c45108ae263a2a2c61f0a89231e249808c8a8b27144638545148e2004532855512d9271631088c712da1514523808113892736861858293971e742c149b7a5b61ae2463c545118e1ffc4db48c79002231c3ff89a0918f231c3ff89b4918f1a8422884530aaa231a4e2c45108a627123a2c4e50bee062497680f125e608b43a290a11ee927167388fd11da63f124e0c47f23124ee24dfc45108ae486c3cf9100936f29e40a98a6c936b25e40a9898a935f11d40da8007265d268654b81531565231e1e784af2322231a4ccc78d1be9265e0d481be909305444244631a0960f143b6458584c6098426f45458b0a1514318412d8f3a04b22a2c545132e1ffc54e499788a2115c46cc5ef024e4f747f946318b0a236431887ff139918c60de87ff135d17e691784448b0b15142c285f9037a054c4d045f98a8a23641e7844f1142250c96e89c28b0b15142fc88d90b0a06242fa8e3f079e21c47e38a1f13e2107431888a1114a21444a1883b07024b4416392a5023602943c686d710024dac54b89db13134c2c351807f03ae090a318d0ad0c6228148158a3892a70f3ca11844e8bf323644ac85f9037a254a2fcc54512f23fcc42c894d25b915162a2896c8b0b270c2fa845108ae4bdc093885311a21e542c245458a8a29a446c89bf037a26dc4cc454591b226fc4c4854510a62344529845108ae17bc4cb454594a617e42a28a4a8bf317e497789eb03261c4c98e4989837a266246cc7ff11b2187c2288453100229a4559855f13122a9c4c584891fa23f042a78a8909ca1cbc23689b11369262630391ed10be41ac4c449bb881e4a124dbce3f14a5236630f88d90b82181c4dd81a9037e157c2188801136e2a5c9d989f1240a1b5c371942f14f926f61e78520937711442298a570912294c3ca8fc11fae19a483987a70f02454a46cc8d912da10c41e7852112f1236631089bb11b226f479191e321ae27f452b8d0f146926f60c1845708aa21743b08a5291b31f7c0c1845708a6115406c80df13fa1d943a387b10a7e4bcc2448a4b14ae17c446c49bb8fbe187c0c1845708aa103c2188917249203641e793c30892227c2e985f113761fd43a388f9140d26ee29f92f3091229fa4dbc7950d5926d6a3887f522a526c62b98052935b13ac396499f8dc64a920a9c45108ae1e542f6910125b904e63dd843502a604e24cbc1270afd263e3ca85ed0af9262622b8453029a163a4c0cf2906e125ce03f83c702fd160e2c185c30b0d25ae0cd93490275259e16881ba92c7020c596495f8f1a1f724adc08316ad255e191921106ce0f4c8cb42bf84fe0fd419482bf1d02010400d48c5918a372a479c3d11665232623e822c91631bec010481fa43648a44a585cb11324f623f4c06f11e51ea618291b68463206441d88350d4601fc7ff83d123f20a54121422d8ab61eaa0b5c16b22c1033e0678d22845708ac72d822d1e2d08ae11582311c690fee1fd9058836f1b8c0db472f8ab61672006c00d1be11a36006868c80a70034029472d801a5012007c00d001d) (ReplayFast.packedGroup 6 0x26224efd11b114108f649b81bf088209fc0c3842301964cf4202810f13be408c19589ef0c6608f24f7c711058a011409d423d944208f24efc6210d4d26260b7898905e6245c02b87471002103c4ef8431085a30bc60f8c01201643f43518bd293bf27f4207844b1142250c40085f1263e1ab43ca8dd0912f225c4504989a682245e1798801122e26240b782f313de277c4fa8d0118f24ecc2f68cf693eb015c4fa8057215a227c440900509ca156c4ef8cb5185e09dc06f8f2305b61704390920525924ec24fac9df13ea0f3c2908caa93eb4ecc37285ed13f6309a4f7c91700ae0bcc4ff8d0118f24c4c4f74953800a21921b9c3732369245e179898902de245c4a989df13e9254e0de895316fd280e45092e4922f27fc179898902de015c0df90ad1142250c2ad840f285e1b5c95d85c10bda245c61349ff82de262417989ff1403508c85649ff85e606f40b7842f079e14845dd415382a63b7a314c1530c5107360a981cc8ca3054c328400582a600123bcc1530ef11dee0a9877a9013054c404467582a619d2406c153101926261798801131127f61e785211b7527e613a913893eb0f3c2908cf6931305bc02b82f3131227c44fc8cef194a1b944fd931313ea307a4fdc40f01be32e24fac9f513f317c43719333240a10bc63c49f19b8a4ccc65a4989931227c44ef89f9079e14846e849f993be103c22589eb9142250c98f91dd1b75277e218842f17d1262602b89eb0bea015c4ef82e3215a444c21788a1114a34a43569205079e214441d841d0f1a1b5c9a98381014a046c9b5898918bd27c64f881bd178927c64f8840f089622844a1931f13eb06f45d949f1885e27be0de8b7e93d737144b08d0093d31a843ed49e590c2483484349e18dc63b0a4efcd0105c633ba4eec4e51e9a177c230941293b70204946416f82de2e8471f8d8c931f4e3c1c6416f85e62004179897f02de263c6cb855b13ba13942ad85fb030e36344ed8795128e205c7e587470eca1a9c2ef8b0725e61ec41b787d9022a045c1d683d125ea314a4eec6d70dca50bc64a49db8ab636342f6921b0fda345c20c86f1192a032c99e942f255e421c325920d01de1234116498f85e6187c17980570c42365c6c2854f1b2e36143718d8d0ebf1e547ed8ed11fbd05be6cb816f1b0a33742fd818709ca177c2b58d8d0ab617b43ca898f192a09dc9b3875f128e0294468908708c215f24c7c5ed267a50bc08d86d728fe16020b7cc0d00ae33742f8854f0dc6363421b80df0f2a1f9c4a089471292401446888351e4606ac08185cb02de16024bfc1bd05e725fc02b8ddd1b2a020c69c83c305e6373a3efc40f085e111445087df27661b9413b8fef0b920a624bfc97f038e263c4ed880493470c1c4d149db881e110ca0a81ed0f620f3c42d8e6b1a61274613f8307087e062451f873727de101482e8787072e1f2a4e6c43b131606ea4e5d39526a1271e21991ea931f20140e3897f088650540f687b10da6345a4bfc1c700ae36644bf908b1bbd262e2628403130f13b484249838bc6374a4bfcd99079e110ca0a87b103da34f4109879d1ba525ee2178277260e4bc2384c54d20711b4e1e48e6a8c23155c2a68dc48b9f179c5268e0c8a331e548e891da81c31e548fb40bb83a60afa02bc0bb0ffe2d4c070805715a206f405d437380160e32106c4210dae1fc44c740bb83922cac5a785190ffa2d4481c854b167e015c568851916560f3c05d8b4f0ffa173c2e685cb0b82458c49b8aed06222c04205827725ca40e4217889f1142150c10688cf0ffa110c5a385b91eb618441b983d3161e0dd60958e1a86e724dc58e94211e720dcc1ba8eef1f0e06cc3fa91ae8c232d4456f86a31efe1144a3a4519969e2cac5a9851910090d7e20e81e706460d7a05dc611169e1ffc02b8ad10c222d3c4c180bb16a5184659592e5114e22644bf451980ae2b4422185e703da50548f08b0e8827477483693d883631c240c480290bfa3884272855d0a32436c33480c9076a08448da848b0b39015e0d88b4f0c0a015c0d88b4f1656271c20987fd16a2458c59f90070c21104e02b87ff1315015e02b86050825015e02b8413969e06c64c38b2a81c32af405dce3f168d015e5a98609100a2cac21880571602271c39b83072106036499a89ca80af271c21b8057157a2cac20786d308262d4202bc437138e0a344bd8b2b0da62d446b690ad1fee06c4450805701c202ea369c6d3165502ee42889430175104e6fd84131e8a2cfc2a191ac938f271c5a989cd0ffe2d3a4e6c6091015271e5768b2b0862271c5a893b30bda2d1a4e3c9c715da2cac21885e727662d44369c6d303da2c3a4e5c8e31431271e4008b4e8177054c20d85f50702065c98f8107005602ea4c5c98b169d26d613f81fd060a2c824d0c46700260e324c7c36703ae0d124c5c1a90381261e4c387ff16a5261e21883cf0a422d1a4c1c1bd157925fe9ec8b4682a7054c0c7898e924f10f43e489c29023204449349798cbe014a4bac285098925c60528e2092db10f43e187fa92d315cc9c049658f9228fa4b0c42f2085256624484e50ab214e2343c1870ab2139462d85df160e15d41a7454587860bca288c1af0375142e81d899286c30d8496144578d0e115622886ba818f0304063801a88a71cb426d84518cba196c6fa43ed8bfe13942ac8c5b160e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201c3df42d9888602dc37384cf02021d5413a80d90e42272a106c1c9038e0bcc02b820d0e4a0b6449b86108e4b422c02b420d813a110c3008427030e0bcc02b80870622422c65a8d0105b2102c21782770c220f3c22584e51142228c2ef887b119e205c2b58dd10b72167469d8717064e37d420286d70df608349ab811b14363b0407a8a928c3704ac0bd42f39b2e021c17981c900ae325404e81c7084e155c30988e510f6186c3928d17082211042ab80b7099e499c13a80d9272a1d9230dc5570c2623a4118881911ca204c43d82c90662186c392c9371b0908fe213921907a608fc1918285107240fa30dc5570bca02dc373859f0a06140414d87590eaa138c01a872a85e7365c04383110392325466e827700ae155c04e81c70c26239443d88cf05e6345c20884cf1b0a18040c384e50bbe15ac6c6859d8f3a04ac95544cf816e1b9c14e42f3813a325402b85570c2623a41188c5311ce205c40c88e5102618040c382f31b0a1bc42678d4b07a60c8c2dc92091eee156402b8d7b011a020472444cf877e18040c384e50e2e37d436b870d0df61d643aa86a10e4235ec9a885590c8e1672179c4430aae179405b86e70a06499c3aa84e101b21c842ef81bb26a20b563c281150719021e0e481c72682021a055c70f0dfa0082043c1c700ae021c6ca87870139021e0438057013a0bcc84582d8810f071c02b809d1b2e0bcc16a91630c26239c40b90cb11d2206441a8443084a361404385b913ae36347bb8f6b0156314c24a8d1707921c92055c07f23f213ec08240878c263374473881711d2206441a94211a960efc0438d1707ae02ac7ac8f350b7a186c267820304e2314a043c7171bea021c36b91f918a51c5e3c6856727c61f62043c1e71bea1b5c3ac8f110d2e35ec9ae80790112021c08281030e2e029406c828124850b560e3809d00ae0b546ca81c90f0f458c6e183cf089e228c40b90cb1142233c0418d390b72373c4eb879d23e2271409587dd0f62118c0bd869726a236bc0a0938725850b560e4809d00ae0bcc16c908b013a109418982d5092a015c179861311ca239c46790cb102e345c8b187871b0a0f2404e84430b7236344eb879d138a04ac3ec846302f61ec46bd814126a23d7c2c24787813a015c179861311ce205c86583c9088616e46c68fa10e4b1e7409587d902f61ec40a08f5f26a112560c483d303ce0c8c8a28ea52412515c24a42d580ae0b546ca8d6b076e020c69c8319089e22844438dcf0a4b1e74095833e85ab072404e805705e60b5416cd0391b2d0b5602b809d05e6110c0c4831304520a3416c83ad07ae20a41308263066214948e3861319ba239447488e7119e206440b82d48a4b00a434f933c85ab1c946c284650b3e352c04e8a550c0206242dc8d8d13ae1e44404886505aa000497d84db0a5614949a893710c6a191a2cfc69d0dc21d62232c7230db21d52179d1630c210b6602b855705b240e46a542d980ae422c02b8557013a50841898cdd077e184c47288e911ce233c40c90cb102e1c9416c82f31b0a00a499e878d023616e43ec90f302f50bce2dc80ab8aae184c4748819077e180422181891e863e8405587210fea3d7c293875706d21f42055c5570c26239c40b88e9106a238c4078433077e4d447d687b10e460b4c8f587db0fb2040c96f81450d3a1e4c03e80ab03990b661df80570aae08a4146809d1a2e079c2dc8d8d1e2e3d0c7d0879105aa21948b190e51b1a295404e8d8525f6275c24c8f95092e11947ce88090a561c8c7d642d583ba077c0f281290f32160a11ec3970f0e20c20b7c62f0b3d05262ef87890719050e428900281d30c2c13840b188de012a04ec2f302de02744008dde813b05bc6cc82f3013a02c40a18c310ab613943b287470a721ec4979806f0d2203640748467122e35bc0df84e5079e113c4518817160e374c8f887db042634f4351878d207e0f4c6354143816224dc04e40b1828602c40df83cf02de050c61880b11a06015c06f844f113e220448b8d6f013a139417985f7030e177c0b78d0300ae050c61880df016210bc0a4872112f60b6c65b827501964cf4811934d210d0526979896d131d050e058816f1a060bcc21781bd178e103422588a110a23fcc6e940b182de366204ec16f1b3208f461880571b8e0bcc05884311b8e410c5e388010882377c2a7809d196e1c6c05b89b90dce2284452887b106a20643a38e53260a04044ed875904ea31ac06c8db30d2e0f3c92a855f2261027622081870862108c13f8405062e02746b7902b1a7a4bac45288350e8e1d9487e839718d60c0c03f9360813b10c41db8ff50296227c407809c816330c468180df122e10c41e7844f113e22948028835035605240a188011bbe4b7c05880b7196d02c68218bc7084635bc1e7844f114a206441a889f110210f40c38aa30a9e4b7c9c58725016202ac040807f101a36cc439855f05460b6416a872104ea1fec89c861f1f41245e2188976847b05bc02b8d991b8e25fc5e389eb27cd05be179816f122e08f44c489f113ea4b9445089431002103c2ad84e50e8e14f406c89fb23ba37424fdc40f0dca4aec8ee85c12012309a4fac40f17c210c422588a11286477465549f1931224dc48b49ef8f1a43aa4c4c23d02de262417949eb90a2280a4c4c057081e20044f889eb25c908f61798917047a) (ReplayFast.packedGroup 6 0x67e2ff868681ff18240d68055053e1f143e087c90f6216fc24c9169258603b4025818701fe068c106948f09fa14d4275852907ae28c451e872d13ae02ac2288df5230e1e3433580a10452067c1098b2f0a962c9a0cfcf9b00023e9c7c98fa3226219ec29140ff80aa18240d6829f0b321f143e087c90f624b0c07380ed030e03fc08c8a31147a18044eb86fd015647ec2ef872d1bea046c29484510f1a461c03c92c481ff18240d68055053e1f2496180ed268244842cc80e7030e11fc0cf864b007201142ef83d709d603fc402447f8c1247ec402429fa2d24b0c076844326a2270c2d98f5f0e761d048b189d7149215cc2ba8021149a26d202ac1ad258603b41b0829f08fe01542d6857504190a7e8b18a3c80ab0d843e492c30096108c0c3860908fe16b42ea8575140a069c02a813309320a7a23fc1870b4645743008a3c845729c456342118ece4d420d6c609038e08442d086090b7e45a40d6810d0236012c0a081870886058443a9351138604cc01c80470c0228c48bb852709b21a5c11587dd26c6113c594879d161108ae49c884b02f508461088489093206b4086804b0c1211fc3e481c700ab0a34221934110ea50840998039008a011c1eb8a311e863c5c7ca8f9d1cb608ac02a447f842206b40868609038e454c2b98489088621d49a889c30266014c2288966842306b402586090bae50e4361847f0d061f043e2821103a6071c3fe810d088627ec43a81ed008a1c7c16087730cdd1a0e39a9351211e07b441c45d7a346043430481c708864d040b088752842175c0118133008a011c2d483d714623d0c7ca8f9d1cb61a0c11592828baf1824221935102c2270c5249163053f0f5c5188569053e3e820d6c609139618042eb804b267a45b40a089f10b5228f439a85410d7a03642a181ad0c2623944a181b3144d27c630489cb0c024e244e149cb884628940d345cb8bfe032c28dc4e50a35012e304804b038d14164d885de81ff1ff421187c10f8a1cb4055845104de4c2a025c04b0b961ff49a0916301fe155c2a686f91a5a33cc6df83cf081210bc2f1850521dd03fe02585cb0c02061c07f92c31e3a27ec4f88a3107ae272c76491770b424d4429382e081ff184c47488350b96458c4eb804b0dfa18040c3860901b203b40d989ff014a031410680ff140a15d4a47807907c614a48c384510e5927fe02585cb13fe47ec0d984430ffa180421181870f361f24503874107c621d42b980450156287a4ffc1b30c26239c8b189d72682110c37e86010846061c3048a3107ae5084525935107c61d047af857313fe00847d08a4d939611448c34a4ba3f6046c86587fd08461f043e2872d015611446fa866b261609bc03c817e8dfb1bf4027c04f1be9012e304804b038d29262b387411bea02ac3fa89688097172c22184fd22c6275c43a80c503e604cc4e5804a90eb21d41b84a479df246747714a4582363a3c9614a31879e28c2521c16302b6006a520c3bf17f528d61df8ccc8b9718240e38a35079e28b451a84430c12270c5198a3d0d86172c39a87c50f8208443048a410e124a7430985430a9a4ef446247098f2e1e543848d2694830a4c39a87c90f624d041858775089e33fc44f88a1114e03644a188990c2615345208c6319ea2d0c6b14a4191361e546934a3d8c12201251cc8f7142528d62218609145a28bc4e187c9146628c61df8a3094674d0422189c30f9250841eb871f0b123ebc7a588050fea16fc8b487490b963ef424c8f9f1f761b1433e87d7221d28c61e48d08945f452468e87951a2928b63048a6a8df3155c2a68d888b971be4382872d0eba4d422cec3bf188d141628288a10b96233c2ce4a2ba69e05ea0f4c1e90121289e5678ac925ba2b5a512c9fb038d287e16282c126160ffc1d5824d074928561ff930c94270c8c1d546ff8e221bfc01049fd93fa006a40ac27f060a0af228fc71300522054162451b8a364b4c28f4a0f8f2a160200ece73153600747df4a0d82be06bc88b80a293f702fc4fd4a098786113a503c1870aea0ca41f1819f249928161a78575140745742d649ff8baa15d452f4967a15600e426d443f887e259a40fc12b103d27f688b893e93e3057c0ac911713e127ee06281ae93eb154c78c49f182b2108c0d7813b017e069c2eb80a28ddf09fc18286ee93d7196401349cb818a26e601c91fa936b04ec00d80bf23f526ae0558df483d303140f482c08ddf108c37749a3934626d24c7c57322a5083605f820c93130ca492b498780f209a21bcc20306f125fe96d90f692ef0ec4a0e4875869e057c0d79117130d20e60098007027520c600c810f22f9203689f8f4c900f4fa48fd47bf879e1e669a38ff28f271e743ee4791a1f612e23c3c7ff0139021e04e87ff010d1cae151867510e90f161e1812b07891c9621f84048e0f1c1c6fa8427030e17f42ae92cd09ca3d3486d81ed135518465108020810f02743fe808685b31cfc00d420d818a006a043c057010e08346ca80831a7232cc20882d9148a2f0a16cc20d1b2a015c04380831a720f0c22788a3102e432c45088cf110e32cc2088ddb05b2153c30842d9838e083402b809d084e365404380831a720f0c22788a3102e432c4528819106a2284467888710f632cc2088ddb05b218466e782f3878614943ce812b23e2271418e831906821f74a1d8673228e)) (q (ReplayFast.packedGroup 6 0x4bb468787650e8e03c46f28f4702b2057c2d485a10b4e15a427584ed00361cb42388f13062a0c02238c47101121ad426d41f1947e1f143e0873712ca182497681ed01e207242d483d71bca1504a3e947b0eea13ac2768905112a00840d783f702aa07c4139803720b52816205904907d228124afc8e7102e23a440c91f90d460f4436b895e94eb4cc45984a63a45a47ea4afc95f1be91816302920294bf474444d4a578dce476250ac6511169281698180b926b5276e53d89da832b36b40ca8d2493ab0eec4ea49f584163fc49ab43438aae0d0a4f0c0a50fdf09dc3f749b98816103c65442c388460b0a051d1170145125621184948a4b0f3c29249b38be227821adc35b28c126b620e8a149333107490b4395872a4d62462c04b010d230625d8ed29063018c26347a984fe1ea2413d0dd1d350ebe1d793ae8f270efc9224783885e10c45f647098bce103c2e246b187921e4a313c5e50bc636fa166c2cd0cf10096012902c8bbb02ac4cc422f86ce1b5c9874025845e1824493802489a302e4573422f88860624304804b11da109c01281610f361f2478e83611ebe1cec10589d7045e461c85984510c81050e20e8142899b10bc9cb4487824e3452241c40b21dd120647291cb11d10d2e216842f19a9015635e8eb8804b18240e3802503da0152112c64b23f501561128025090e182402a88050886072407680e70912012c0d98601069608bc4eb864b09024b6c22884d100423fc426684b8844b00940f68189004a121c244860900aa012c40284432842072496184210c02275c0af85dd044a189c24184db05221af413581af03de13b42828f468c4f14fc29d84d90ace13b452b8089207d177630092db08a213447a389ad26a1134639d91cf0dd9089630492c3100a0724300804b00aa121c24480250312110ca10815f07b2089424189d709b602240d784ed1e8e1fd42b38f851efe1f347c34483831216848bb852726a10896300853f0a764e8c3a084ed05161bb4381823b239e016e35e826c804b18240e383d71462121c02a802501b2089402d422f8c02109c0c486bd22be0d3c8fd85d709d620c2112c56109121cd4a1093511fe21cb432486b10eee26cc3338627045e3d747ab8f59044a3d8202dc02507ae121c3048055009620142219421039206240d9860113ae016c96d84510d76025c13484d30d7a281202dc601084e03b402d84818312122426c84db0a5e14a49309350804b4b0c24384890c12015402580250ac21cd429f402582be05640c483d7091212642c48805088650840e4802525b6114435d809704d2134c2688654812f07fc022804123f50096300842707ae009402dc2910d7a2a0c135939b1be900961eb8a3112de3af47ae8f571c823cd402d8481090623047b088270fea00947b28e930f9a025c828878314bd121e24381ed0bb91af601b89b88bbb01541eb8a310c1238b2243c609038e18242b488050312110c24381bb039218042df83610fea243485744878c1215a44698189100a072430085bf0caa16942d485df0a624d42179d2db14c50aee6bc8d81103e344202ac04b062207b402583110eea1d9c02a85390bba176c46286bd07ae28c43b9876f0e920c3430481c711a603b41f191210ffa1ec47f8822900961624396864905761c7c17991051f6e3d2c7de82251f3d0bce2a682f31b1639ac68942f3990a113c10988a111461c2444388cf2196205c69782f31b810aee7d28f411f4e3bcc7cd86c50cfa0174243405580960c443fe860900960c443ba916909121dcc38f82bb220a015215dc71f07ae0aec89448c58c124e2402583110c12071c3b387750a7e06ec2d49414857718242a6855313ea0aec4628d1f1b424df46a940bb84fe02ea508ca110bbd29960198a650b59050e4a1814294db1a242d54a6ba8ce23e2533c03b14cd295ea238a5694d31f447f34a6780723a949944143a3ea050a532c0331e09298e22886b894bf39447b181751db50b0e99e80cb0585297676080f91c91086e33183668177086405d8e09080902ee195821b0175186e1df861a94b71e746164a0d8376056428884ed1419222632d888894af42f4862836494ab137426b8a538cbe43d22d9c4890b65212e0b0884a92631e6c3e48930931f1e6c3e4898f00a516ce29f89030fea16ca526c4d709ba010c35a847282b708340cd815b1d69195629f853b0fea1952525c7f50b6100f626a803d09b92926248928e807b00f48bf49ff8dfe27fa51ec62b20c921be0c5886e946746ec16046cb8d9614f2513c033224216c2512ced91eb605c47774a21a24a01ac24985b085870af4161914c943f4e3c79d813a85870b0c33382bc942345d420240a38036083405148c7a76e231c2d64a07974a364497b8d9e93ff107481949fd8bae0dba2eac5d5264127c6216842f15ed19a60da8669142124e63fa893893971a242d8499d8bfa1bb24bcc73512b124e6510872c90eb1f241d3484b8f920d82343ced90af63daa2aec4e50aba14e2341c03d122119be29885968cd70d3c29145d78316523a2e5c47109b5012e02588ec8a4727f4061801a88ff137426b865f08e50a7e13f899c835b1224a3893f912f213720d1c5cb2679015651883d71f5d012e30481c700aa50e402587fd0c1207b45189105146501563048055038d03fe1e7906e80ab182402a85bf01fe) (q (ReplayFast.packedGroup 6 0x8d611a86130c4e155c8b643779a26360c593879d02561be445d42d1830e0a7c19482d0852740b400b80250c12021c402854b09020ddc45382930a9b226411a44818a96180c51f87b109fe0aec22785c30902227a1bbc3771a5e02ac67a43778c060ddc384842f1985152e68983771b150a662048ef10fb21d4414c4503887a1fec98b83aa89ff0f241e78d12892f4a546368166826f1ff46c48189087a04dc627849714fd13ce8658a2a89e313c45c3812b176113c609281271a4d125e2ab8b268903235c9a7859088cb4f94482443f878628a21f2c64b034d0be60a8814d17f502ee183843b0846062413f80ba857f131421f4017802e179401280870c060aee803860e843f471c51b41e987a6087a0abc3d3242104de2128323273e04da074c41d243102ae21792ea802f02ac81680170a9a179401280870c06184c47188e511ae204c0ab87fd01d24bb43b281410f62164494085d1192602dc28186e71b2103a60128017015623b404381570ffa153430988e9106a239443d88e311020c440f487210e821cec07486d7239e1c642f986671932338405b930504ee25f462b829d00f20f7452c826c81d3180437680e883d3009400b902d0156021c0ab87fd0a9a184c472881311c6235c30185e526a21ec40f480b713b6499c4be80d900fa01ec9618141250216442e885710a0613fc37386eb1046298467088ad01b600120f4d02d26a21ec40128017015623b404381570ffa0c442a6861311ca233c47188d70c06179430489d70b72324c7b58e0b1c0e15b42c690b508fa2814278848082af1824402854d0c2623944a188cf0c0617940f682bf14f649446c940e98a9a184c47288cf0bca0aec07486e70be503a663e8a7b192502ae07484250bca005c462854d0c06183481684430312009430487fd2682055ca1088ed0c0207a43a0873b0fea0be42b381d50dda02ac196936f069e0dc4a2982ab054a50fa17cc8e5119e0f5c51885b91f623d0c7d082bb0f7614ac2b4895f124a3e720f4d3410a9a23143fe85e50c0618344738817219623a440c88e311ae203c22193510f6207a40ea82f9250216442ca8d491b22336c527856f077e0dfc23287db0cee167c3bd88770542125a17cc1412586036407680e724ce029408c41e98f62062430483d714621f643c68df50b723d6c152930924ae46ac8fd4157a05a4d0407485e5002e23142a686030c1a239c40b88e9106a238c46b8443004a18240e4860113ae16e40f487410fea055c7098e171f8a0f944c28ea70fe202ac279832b05f21e2a1f2c0a5018a02fc0cd89cd026a291a15dcd1b14f636420abc601084a062429785271ebe262c2ef815706d2031435e838d1bea50f415290b283d3110c0c4935112da1ec43e386451bea1e340f483230f4a3c220f4c7d9079234549408171117507560048007018a0892074c017205a009430488050bca23142a686030c1a239c40b90cb11ca250c471880f08861824476842313a207b44e187b103aa50841eb8a3107ca23143ed869701d249441bc8d5081d334240a888fb02fa30fc03c80e883ab07b430481d5145e16e438f8fdf0eea158415d80811cf607a4457437982a2271a10bc1510f76271a0e9c07f1c75005e00b85e5004a182448a902d00ae180c30788e311d2235c40c81d306f21ff45738b2f0a961b9c10b91f9162a2b6c19183d30b724fd411f83110eb23d6c7c087d30c9a3e121bcc5e500ae180c1bc41d38bca180c30788e510a2074a0e0c20b03810de630788e5128629d200bc5e5004a005c0438b150c06183c47188d7042f05443dd88b6838710cc1bc41c18c6a4d420c9c3191351005e30489150646005c8158a9f030e070a00bc915087a1794012819300ae180c3078af9002e2b2424a8adb1652070459887fd140e2cba0e0c1ed165e152c3054193922a00940e085e50c06183c47288cf10a2238c191841d087a07b410b899f03124e7c09b8a3903262e945038b62947336446288a078a9629fa09bc323087a0f4c09b499f8bca180c30788e5119e21444718a790326302c00b8cda842f07b42f286030c1e23944a1885111c60c8c20e821703e6281c2a5899f174e182c5cf499f919e21440c98d931286214492542178bca085c53c899f19c2005c60841f383ce107490c8281087a0c8c0c4939f03ea07cc0fb84c526a228e49614a7996f6005c5ad421799c6005c60941c18646107421e8ba103da365c2a58a811b32184c0e08189273e29e453f8c53026f3c8409b87c7042e42c253cc43d075a0f4c53c8c529503152c9fd8d8c94ff0f4453c4a7d87922c2248ac5e5004a015c301860f11ca233c58485e514f62ca21f2c915197d064e0c0856d0572064c09383e494f71e7493c4a7991ce205c47488190d46413c9ff87da94ef203c4d442d18dde0b443d4497592ea4862531c1e71029281605284f314c50a6e05b86e70eb20a6c7488104916f40d459442f98ad642d215fcc7d116e34720e9cae726062ae205dc0bb21661c140e981cf288503ae437813a81770c1c13f843b0846061c74080bf0176101417c80eb057d24561bb8ce286f30eec1bc48fb82a224122bfc37f13520a842ca843311f50f962bf83e5253d11c681a8cda802f10dc00b41f1922a0c0a012d02d00960094304847103e240b2482c07f077605f239bc6e7140907c60f8802488e3) (ReplayFast.packedGroup 6 0x1abc35a8020818318041b48df4815f117c71540a98bce260a030c0990035012e2378df8804b40b400bc1ed004a06c43048cbf0392012c043860315f233842ab80170c26239446788e311ae18242218189083e1bc42ff8293065e33340fe895f064645141888cdb0b7230ec9c6856d07a6177c9048249033603042628a2480972be46708557002e184c47390cb11ca214447484430312012c12d8c75062250846668a35068608c49348ce318762dec21085fd0aba1bc427e8511003603640379267014a02bc05481a7023605ec0a280610d3e1be48d840619eae018479a4017802e33620f6c025036207b465f432f99c6179c66d84130c1a1f4c95e42938f76054423841c18f120cba012c1c1004a06c44768b090096021c149933d02361b0c68d85570c26239446791631a3a3454895860c838323b401281b1161200940d881c10526110c3048c7d0622346c2ab83431a3a12542c485b91eee156468882f3102512560d880251a3a159c04341c18ffa454468e8495010e180c0e041d18f2a2e220e0c4131a2904660a887bb0b2100960d88025009607b430481c9026e110c0c484e503fa17fc99e89c30bbe04c478f4025826e18240e48025038216e40c4841f228a17fc37881ed0622110c40281d101b2039c07681b326ae046432586fb014a154c7bb92670ab214b428788af05e639145924553a6ae18b42a189f50f2218520e8c609062220142dc84e5031217fc2ef92c30aa6057408a83691f06031c7c28df50dd6069c36b8f8703a22cbc2f987cd0a863dfc29d92631bf1074674b8ec1287a03dc8d185591eed070627281890bfe177c378841f0886074407380ed03810746221818925864d9408a948728f21cec145936f071900960f684430312182401284fd0de213942ff83710bbe169c0e889c28abb180420f8443031203043f991fb023646c41ad898702fd154e39091af0aa615642db87008aa7139429e94790ab223d22a6c47d0ab9096e2218f1d0f36096c3e4816114260f4c47b44cd850224fa0d8c1b1099a153457a87fd211633222a6c1b1099a332c2a68c73118a103c3018413198915360d884cd199613340d88af52666330c2f383cf057640e47e386030aa62de4043819f198113360d884cd145a1ff458283cf026e40e42278551114e2bec44c88ed033e2bfca048086899b06c4516887f03da23b409b83cf1022113c8e38cfb010e229c2f1854c86bb046c052936a836306c41ae84cd085e04dc2f4916315c6159c9cb8087114e180c44c93d9161917a655b9165161906c61ae84cd036217a48b182928bd30d74149835d099a06c42b380870c061c1c15d85e3211634d22b3c609004a067c38385bf0622212c518851f87ae3d6a0d8c42f0a3e231430187a9026e0f3c0d891c71719147e1e791c70bd21ff45c644cd86ba147c46290070999147e1ae88ed22a2269c45388990c1213340438495100913363018a190f41125601289790bfe1cc21aec823145a23b443b813706ba074404386030c0210840c484e5064e110c20282bb0bc62bac38b84cc83a30c4430484fd004a067c37884e50b7e0d3c78e94210e02159c3a081d086bb1c1c09b41fd83aa10840c487130052032c99e81fd0f461e942218131135a0d641ae84951e12147ca1092db0da2445a411c823145a21fe4768877a2c604da411ca2d026e23b4300842103121394408832708861014972860108421c5e45190cb102e0f3c38b87f30df31be46fa48138d423dfa408c70706221bc430484fd033e0d3c2df84430a2222bc060943c8fe7026c04f8a45034d17a62f48961081a3ff463f89a719062284428897124251f4e08d933c8f5317a46d247a1a81234da3c7c72112b11e2e036853e8e470fd478a45d3a6da39c2039c07302cd112620485d308911c66621831918951c3e22890f48e130f7c82646f98df60a2a377c87f22851bb637d870d03ed1bae3e1838c8db31c344ce434584ee133495083448b9b227c2e6878e8c6b0f0c81e92ea8c17102c3054097884e180491c80968c4f0a0c9fe44e3862e4e62166c2cd1e6909f639d856700a61cb44b4418589c61c8c36c827d030904b62b6812c8c1f17c43718795290118362b68a0e8c1748d495084828bcb17d47fd45d3a0760d022cac53d0a7e13b4246864a8aff17ac8e9456f83ee1fea2a5c32306cd13fe2af85b527f11096212870f0cba1fca240c27f087226221bbcf551eb213dc749421b94660ffc10d4321830e108c14f431f8f521bbc1b7423f883a298a10fc39924f904de149837711da063c1988137002e009404387fd043e12040a88603031e1f9459386f91b121eec1df8613047e238c4738321063e235c8658817206a05f40bd87db0f2601f434e87a1102204ba10fcd47079e087a240c7bb02a2180c7fa82bb113e170c80e41c18e060704145423f82a2180c5938d890df21eec30988e311ce257c40788d7219615fa10fcd47043e2c6211ac319085a509453b889e826f40b44768017004a1824149808706ee1ff42dc823511de207497280870ffa08d447288cf11c61804301841f24320c8c0c38d8322de2c9c6c481370ada1be44af8c4f07a64fd4904823f0622381c70585d309c2177c124809b01a109261e991fb044a046c098809f25560e34a1e878d0492244a1bbca2d0527005c01282930ffa021c1bb84ff253a)))) (q (q (ReplayFast.packedGroup 6 0x12a424d8e6e944739a42518fc294172efc3ca8bc88f4329143d08a0b176e1ffc6e6840f144637149e1907c9447288c6b083cf1b7e28ec2a285210c2a10c412d8c22944736fc5388a3a941728ec71f8dbe8be747743ca894711a217ca43fc61502562efa295ca230a561ffc5ac452b8a562b5451181bd158238fc5a540e983e62b64074452d8aea04ea1a2c1d7068914ae51187ff16b22cbc21883cf0a422d2a06ac52d258603542959350849f010c127470990b61c2449745cd90fe2db41e7844f1142250c3ff8b7725ba2dc21d7c14b284a17341d744958d46282c988441787a612520f8c27507de07c20ccc41703320a7239ec54f0e7920362ad85f7101a21822cdc62b0b351f563a787d4945317dc7a646ef886e037c37791a4848b07a4122909c815f02bc77a48e996de1b945dc487996ea295c5db461ba3a21f9a176ca29140a25dc01242bf936621e481840e58362136202dc097084e4d440c4843d041606cc07282ed05ee42cc20283a70c660afc1ed845100b50ece0a8861b109a24ec1d94137879e0f2409b88ec8e33110ca0a461591d218543ff8d428c2b18545fb88e91a36103c69a91dd1296215c7f981bd1719005e00b8718819f005c0674a4f802e469a523c01725cd291600b90769477005c83a4a39802e28ea51ac017163d28ce00b8b02945b005c63d4a2b802e2faa514c0171a0d288e00b8b549433005c6e54a0f802e2cb2503c0171681281600b8cd093fb005c68649db802e357a4e8c0171aad271e00b8d4c9387005c6b949ad802e36a24d3c0171691267e00b8dbc933b005c6144995802e35924c5c0171b1d262600b8cf8930f005c6eb4983802e36ba4bec0171bb525e600b8ddc92e3005c610496b802e2fd24b4c017181d259e00b8c3292c7005c569495f802e36724adc0171b0d24fe00b8d7c922b005c6cd4913802e288a482c017190123ee00b8d2a91eb005c58848ef802e34ca476c0171a3123a600b8d3e91cf005c6a048e5802e2bba471c0171915233600b8cba918b005c65348bd802e325a45dc017195922de00b8c42915f005c62548a7802e315244cc01718dd21fe00b8b7290ef005c5d54823802e2e2a40fc017157d204e00b8c649023005c63047f3802e2b823e9c01716ad1f4600b8cf08f53005c68247a3802e337a3d0c0171b911e7e00b8dd48f23005c6b8478b802e30d23a0c0171b6d1c5e00b8db48e27005c5394707802e368a380c017166d1be600b8d228da7005c67446c3802e327a30ac0171a3610c469f87ff1a860f3c2908d348c272e9c05a8d8a8c1b1f14a0646098cb61212299c5330b2d18163028bf30f2a2fe2302c79714b5180e534878d117a1f447f445d38ba6180c7ec84a91f91180e256927a8bc7005c68c879d1b1d173e7208f5901f63a4a2e4c017267d171e019878b2125155e2ab8c690f2e31022abc7950f3a3112229c48908a616c22a8d2dd0a3f43fc30643fb802e256a041c017010504de00b896281531b943718c90802f02a48168137002d0aee20e81e725fa1bfc7fc42a18eca1d1c1fd4137926e04da14cc4e70e5902a630481c9079204dc81680a9066218243fe91630532147c0434299866202a481681370542458c04b87fd0bfa0f240c486090b12180c2f185b92072113c15d8543113e228445385c70b86172446b889902320a645a58caf27e636ac49b84e5097e0c4467d8b071e1e10bc93b83331db2044409d4299889e228c40b889f110222842a183310aae15445758b1b166a24dc272831115fe2c1c787842f04ee49dc14c831706661ec476c91270a050a8681680a90ffa0f2409b83310c120a8404388c50a3f24dc0cf83110a3d0a8681680a90ffa0f2409b86090b12178c2dc8b291b22155c30988e911ce21048658817054235e48b189370ab20c447bb451f8b7e212c28f45c58eca4e44976454d8f62140a287d34d097d02a605486090da61ec428784431385143e05486d30f62173c40f86090c2a302a054c13711da02a481685ff0c12067c398880488e310c428740a9826e02a449b80a90886181420483c9026e23b42ff81870c12021c30185e3097e270c2b587b119fa2d344d391c7113e376446b87350a9a1632054c60508e202a43618c3081531024552843101521712302c6f90c0a304c1e488ed026e0cc4304871f145e249c0cf83d70df716fc7d746058c12249c30246f99b32178c6c946158c2a10ac4e146eba4ea509a15fc329057d1b6668786a68543020415086a1255227a21fdc23d07f51b564668c908da301940b344658f6247aa0e1c46503850c1e183905c8c0b35443028d92890f121c366c12502562e7a361cc2d0bc7180c9ec85e30f3a465493c462d8f620c5c281404f8d9a013a30ad2eb204249422c3c5ed0b0d0b4621182d08c1b17b4306455d800e15722f9c5ef26bd12060c58480804b009466341c1822e0702266c0c3099917a64b5809287ff259c09d423d87fe08f22f3c4ed1e8d16de2b489948b23123429d450b8a1645c216cc0c705b1161e3cf921b21fe161a1d5c43d07550cee771833b1fbd0ece3ce83b32489159e1fe86d48abb004c3a3836f09ca49622a9d0ed26cd143e2168c04892b0c8c97a44718c06021a22fc62b0c5a1b62209c55909b90d0e27289fc865f237c976429389463f52124ca5d1eed07f601d8ce483db3be42c58fd08363) (ReplayFast.packedGroup 6 0xfc629580830c2a0f8c1d687a9089e10bc44f88a11146220444388170f3e14948f883ef0c590f8e1d6852b0282020c30a844f0f3e228c0958dec8783020c29543b3922a00249a088bc852739741498a5b1cd90e4e3ce8bc087131e5c3ce8dd886db241491888fa867b0f241e888b6866b17dc25f430981ca071a180c12b12e50a5e4028297041e0c2418088950f150c06402808312be239c1e1840908b625940434297838e20144af80bb119a0a5c9dd8a188177071c05d81c885db03940434297881602dc041933311ce22641e183c103b2228443d8887052e0fbc19e812b130d0af633e9178850b02d436a80b3173909a624386cd1709082e30a812510fd075659a81af975236846d582e31b59067e7c98f9b093e39620b0c0e50c42039429f81b302bf187c31090ae82b30edc1e189fc81db108c19a40e78df20f0c49f40e5826e039c2c480e5124e2014527871f07ae1d2439a8fbd0df612642448f9f1ec61dbc7dd86c50cf61f5c87340e58886067c0e4813703aa039c3fe89d701ca16fc179856910960f5c1058fa10e0e153c38b40e58392067c4eb8601084e110c0738189091203b40b0815902be03940d791771422136c1ff86bd034e026c00d41af891213b40d786bd09b2136c29385a126a103960e480e702c20f5c0d981410ffa180421380e5088604dc22892db0d760a1427684eb035e1cb435e87652842113c45190cb02f6046c0d389fb008209a2142c1890bbe26c42a040ed891207240cf89d70ffa18040ea80e5026e039c0c492ed258603640768285057a150c294852f1d8e177c2eb93510f3602941a785990f8a0f5c51391fb08a6136c22a80450dfa09a61888268857b4b0c24486010312136422882bd0a0a14e215ec5db09d61cb41f142858392039409b81d5089e228c86588a5106a4b0c06c807901fa0294403419f8392067c0e480e7044a0f5c2ff81370b7e1cc449b880522c609f61888f5a844b3c740b085bf126107c61768988816b02d405b85cc83ab283c4d380e711ea0f0c095879d036205040b0817b146a2114443899283631e74095840907864bb4519842f21de227c31a82130a1622041f783170f62140c51a40e78312110c12d8225036204dc0418a35085a039c50384e508be17f42ef89a704fa175c1479351103e169c378837081cf089409b81d5088606c4041852b04b628d421680e711ca102c22388a32196228443d889f101e10843738737103e13f43008285034e029450d8e5314664bb40788747028207c2142c11b02662762112c1d501ce096c0d88083146a14ac3e988e512ba17b44d340e781ce07563fe87190f6206c404181370fa6103c42d89a681cf075407380ed050a072427e820d04490a1604187d3050a075407680e72682096c07280830c9627c429587d3267a06dc50341d5810614ac0e49341010628cc12d8a3508664b0c22180e513f6283437881d5140e06dc3e94285903e38fc4d3427383361cfc325421f8e1a22c2105cf951f42129c7d441b183920396507808311da039448a87fd0e32257c09b87b1082a216c4c540e5801222f43a4880522c6256c2a78601026e4d043d1808311da262c2f186fd13ae04ac2f5820b043e20cc0728f1d2586271ca1083d7028205640af89fb063205ec4da91fb0386213435e8045114e24ec554826e81cb002445e8749100a458c4ad854f0c024d0404180d903662a2c08188a700f203943e487c10e5a50841eb81b103d609ba072c48903124d441f1852f0ae6039210fc1892196234440b817b0b021f640a0856b0f620f8c961420b92b6283c49f85690102118c7328f69230a3e4a004c20b010e283c04188ed0012271c1d9898a8417110c0e48a0f01061d244028427043e06ec10589370eca1d1c30685e70b524e543e085a11bca0ff428892fb08a21af42e5420b851a072450780830e9223b400489c7100a025c1eb844307620c6420883110f4650847018b391c0209dc21983f1114e21f4105826a843f0a340e48a0f01061d244768009138e201404b83d708860ec418c8411036603c418887a3284209dc2198e03167238041b683f1114e21f4a0f820b899e0bcc0cf895a80131d24004880482bb23b4539808680130a340e48a0f0106025c213843b11da06243a4800d0622057410581bb00123bac859840500a60e142288b3914f1002639d828d20a20a2c8fd8009224d082e3a4828d141e020c0e4800d084e10ec0ae8a1d0622025c476818904160d3c85986bd00a6114483188a704e60e24136415d8e920a345078083039200343d18311026e109c0c493510f36057410f9139009e4d5a10fc1372865057621d81bb0726089c364400d812e109c21d818925da343c07889370b8a1d943a3815d0f8e087c1cf93950b6e11441808285062a428c006421b883a0b0410d82bc94f309ac4534a7787a64852539c9cf131524ce218893325c51ab62f5945d114108be20e86ad240a1e341174a698d76501c35f4a6388ba2ec252ed13114ba3ee43a88fb494bb44c452e874f1f6529763a6913094471c445114a5b894239d2511c46d229d0a4e2568292942f07dc1d1459d879e16722a5c41d0a9515be21e856e803b288c00e8a9b142d29666278b650f7e317252bc665257d29167cb8fa509ee3a8a51dc597123d0eee51d83cb0776351a51dcc4f076e3122511c01d1446)) (q (ReplayFast.packedGroup 6 0x2f940ca8ced25ca22844a188510e92227496883810ed60b1c9528c77014a046c660878d0dae03a49b5831307b2050a0aac0cf01a205543ff8cec82ab034421889bd19cd039e06880cf01ce05ac67587fd079e33b40de8be5086205520b5c0cf100205ac217820082d7033c112824081cf039c06780d1040d039e067880101cd047e08f8c1a81cf06540b080e7019e28046dc40e7844a05ac06781af01ce05820b5c16b044b2004067416b844a03440b587a0835f06bc112c0cf100214aa0d7c0d1019e06bc4b08207900233aa0d7c0cf10021e820aac52119cd03460aa80cf0ab603420aac1af086205541038225049617940b0424b840e092c043920b035d092e36c80d0844b081c067880102aa06bc218852b276617b459a4207819e089406881af02aa102c10393c30db2021a103c0d1019e05540d78431081605843a392f31ff603642e0900881a3033c40080d1040e09063ff8db8840f03440d780cf040e092c112c7ff1675081e06880cf0ffe369a068c0cf100205540d782070be21e8449a80d10296343c02f4207819e20040d7843102aa4ecc29593330f4106be11281af032b1ffc0674155844a033c0ca81550ffe32820aac15517b906561798225019e20043ff819502c206bc10380cf0ffe090417f824b1b4d09062188321062e103c225889f200a203c3b291ed0f62021c1e78d0f0482017a0d7cc1b25ca22844a192dd182d065606784410ffe200413f82f3044a065460c8c1b05c630540d7841d06be2f3c15d929326dd0d7e0ca8225019e1ffc60d82f3100230641718c150687508c98841af983617d48898bf0832b0bcc0ca8087086210349e04195894a033c3ff8195031e2004450885112864f9c1a192dd279206ba1a1c60d0ffe09fc6d385f70e8e1d9497987c113fe0d0a0cac4a5114221444a18d21058e065217fc55b03450bce1128acb019e1ffc21882d79676103c22580cf0ffe2cec450894325ba2cd214ec1551941089606792ed01e21d1c3b286212475076e1e9835e81cf06f460c40cf819e039c02f8319085a1024a13889f101e26a4184898281cf10f438080830392039c06789ad05fe113c45088a3110e432c40b81db0a4a1e740bd87d9062e46e20edc1c706fe0f5c112837f075a0e3c380844f1146205c45088cf10f60f5c1ed82290df21024043829d03b6458c4d682ff0afe1c1a0edd3510e421c043fe844f11421be4043810b0b7a227c440843d05e60dac38986c3012e1d943698311085e09dc4bd8f7f1f0e3c3c16b80dd01b619cc0ed872a853b109c1d681870f621f0c3e391390fb209d43c68df513561b5c37686c3053a02dc383438f8df21d042a289ac86ff020c380437d8fb224bc4aa893a85ff1be409589ac85fb1b9c90f42f1837a0582125c74902d606a412581c70862410c0b081b70ffe0f3c227889f11424014407887b25c6021c687876500be1ec40a5837d07de0c5c1ef84cf06423282125c05b0ffe081e6dc8431040105ae218816b00b61ffc6dc8201879e14846d5416b8352071c2a78431036e1ffc67683cf01be081c22789170c0e227c02f8087200a06ac0a086210c3e24c4765416182c22ebc3ff887682cb0efc3ca87090fb105865cd87e520520f3c22788a1128647745d44155886226f464e411f937a305a068d20b010d017e6a289d101a2017c2188ccf0e8a2ff202fc05f023e356a068cb1700be356c6a980d11ab220044e8411f937a3552068c9d1036e0b8c2188bfd037a2e4a02fc7ff13a10136026838f00be01c4a108a65022a059202fc04d0c1a017c0d984790eca16a406882f102c1034622087f505fd017e02f838f00e2455c8478165022a1104441818b0032071c0df89e3066a034202fc38f07ad01361c7804d120e45ec019876500be1d94038838f214a05a417e8ad927210136223804d02d6137408f8071071e42940a08155049605a43ff824d048e08041d69421037a02741bf8d451ab62e4c58b85f51f8e18c42278c89112e342a1bfc3ad0f760dfc446894308a62e6c6c0841b0bea1fac44e904b0fda1e346478d110dae38e2229c88f114640a4a13424b93060e3c4e88141075a08043dd837f111e228c227893e82ab0e3c038824b02aa4d4483f4447809a05ac26e811f071e08040a083ad088e36c46ac87bb06fe224c44788631146016c3ff8db91ab236c416f8c19037a2eb46bf841b284d111e026816b09ba047c1c7820102820eb4400898313a202ac3dd893f06fe103c375416b871e094c46f411f809a0e3c24c829304a605aa045c08b012201a426a410b828e0c6c08f8571021510861b78522882305042a643ff926e281a1fdc79309c626a21c4c3890c290fc620d89df088d0f064ad840911f50ebe9dd830c846b3af40d98eec815702ac3fe805a8157202c4e1895f0f160fec473823501ca25e202dc3af0f5202ac48a805b0f2210b4975889f101e0f044b390bf13490ebe48a83af0782259a1d7c0ab00b60ebc3c843c1922a0394055805b0f2208d44be42cd9c060b32055c3c10c29016e0e383f10f520f0430a89150156228c40b90cb1142221c1e1843b00b61e7c29291f102560c5c3d893a902f50fc69a083f087fb4be414843f1900a07241e0800c859b380416643e38792185202dc915038e0f8c0e492c30a56020c30a83ad100a0f6c1f882d100b61ec4109879d0f3d) (q (ReplayFast.packedGroup 6 0x1a5428980f122ba0dbc2bb81170372425c260841f037d00ce8b5848900924374336882722164f448b5824711b600cc04f915d096e43ec03a813d00323c7c1c687810c0504f600d8111015d027e25a84b721f617dc28985370eee016c0cb8a5c806700cc02490dd22d612dc9e882470cda43ec88581d50c860124336810d001e027c775835b027a07fa057c0af034d075617a839b006506e62bb85370c2105ae0b5804921ba45ac25b93d1048e442c7ad416b809243748b584b5096e19b487d910b049205ac02490dd22d612d49e882470cda43ec8858c3d0b9e012486e916b221619b487d84b727a2091c3218197036606e4893847706b505ae024866d03aa11ca057c16b015d075603a80490132006c86e916b096e4f44123866d21f614540ea816b015e04548ae41d5813219b41ce915b03ce4662099c2e10266088474141b1879e29f20d7c3cf164d04a602f88f307b6024409441ab879e05f20d3cb97015d067e5348172832f452c72441958d2a1a2c00e41738ba6137c02f41718a8e017a0b5c17102e6389a0b0c4f91e0d055646f939c82870f442ce413381f203dc70e4129833e395c72a84a31f21047e26e829300bd039e47d879711aa26fa028ca451d3a13d474f401d89b2007402f40418106003200fc46300bd00360e381c9001a039c00f835900a20f4c3f9843d0646061c12d80410b7218043fe92e100b646044bf923681cf0144006801f07a61fcc21e8137141e0c8c0e48187038e096c4d385b9008218043fe91fb00b6460424a878d0d0e37f49704041934e04dc50787d3081e4b749e5894d0f6220744df8142803f071c0e4800d083e014419180e7291242740c3914504ea10f41a481f30b72239400f81fb023e0914512401f83ae00340e486f10082281c8fd801f0fa5047e00680510392061c20f9145026e25d426282891eb607dc108831081cf003402881c9030e107c8a28137064604cc09880e70fa618043fe81c7069216e408f840312ea09f208fc43d06e1039e00689a70236014421e8137141e4b749e589470f62432c747913c80a3269c02887d3141e28d421681370a41014651a80511016258c176800d039228d45078601026e202c4b180e70236269c20f81a7014a110c216858902a21eec2dc837d0f1a15ec97086d71bfa047c7e78f951dee26a43fa83d90366223c84688a3272e239208fc1c9001a107c18b83df153e0d9ca1388e503ae29bc45040e7946a1f9405581371016258c5078a3300a2269c22788a3102e432c44f88d7101e04a4072805702a21eec2b6817d13aa27a43ed85930d32440a028c1371016258c507844f1146432c49082ec801b283c47a89a7001a016c2a280e6801b23d450789a70256003414683c30812047c45088a3110e233c86588170f3a2714358849502fe0d040bd86a100a2219a08fca0f11ea0f0c204811f028743bc519411f838e07240068a0f11ea0f0c20486f5262228d416887f281df1e742b688a11146221c46788170682160c2c094010bd64202006c1c701ca03bc02b92ed01de07240a187d3141e23d408f8a09113e203c0a088ab001a28d20a1c11f00b603bc4728a0f11ea0f0c1f585f107fd047e0778a0f11ea0f0c3fe8a3f0fa61ec43cb821281df239451981c7141e23d41e184831146432c4d3812b1d1e06c2073c7fd0fa5033e20f83e480bf033c073805e81d317d420d879523ba15b44a3894b11a2215c2be819708c22542073c0cf0ffe24fa068c79528c5017e6c080cf1af2017c71f8160813b27cc3cb8c3880bf033c49f805f0ab6068c6478187066a15ac0de8c07164a213c04e80c719ae037c37793ff21a1031e272855b0e8e1d94397853d01de4ba204ec0cf127e1ffc6c0805f0ab6068c647809d1afe061c19a856b09ca17fc6bd85d71af217b43ca946f128e23442be8461210e029406387ef0aba335a04ec0cf100224fa02fc0cf013a4b5c02f809d819e24fa02fc0cf00be06f4603405f819e017c66b87ff1b0235dc073924f191e153c06887490352037c30f8621013a4e9479d8fdb122239c47bb8fc500fe0abc000875f0fc5039e0678b2480bf033c02f8b24813b187c765405f8ffe039c13f8621013a017c3a3853f00ea1104181405f813a18840c387ff019e35dc6c080e704fe108c2a780e91a22105408f93b9238a35e461e8977060a017c4708c4d0e4201fc1e391b31cb1047e2fd80a5041a0afc27085d70a7624ac29e40e98ffe039c957827f0bf609cc07684410e0502760c387ff019e35dc6c081bd180e039c95784230bf6036407780e927720294106809d1a220c9414f409da0620afc4a084e1200a175c8f1809c81d31ffc0678d771b02039c2a7864b1a2235e481889771292017c41a91fd15163132073c0cf1aee153c6c08c8f016e106491888e112921c8441a8847020226cc06c84e10c4214f2068c7ff019e35dc3718d80819f06540748161019e1efc6d640cf81a210bc0ca80e92052112c4508161019e4f24068842f01ce065407489bd0e920752074c0cf037a0654068842f023e0f3c227889f200a050c0ca80d1085e47b404382d7079e113c44f8881200a061c21780df01d2245c0d5829d00be050421187c90f3616c4390853705b609d48a2871f1a423b320a1c61f019d03a606f897b122e1c843cd805e81a30344067815517ca0bc406880e702aa) (ReplayFast.packedGroup 6 0x35413184870cbe099c35a8f771c0a3da425182290cc20dc432e8f7d0c92196c12a8f370c2e0f3475f8f7908b607ec7bd440f8cde16ea06ac6b301aa071640284510391035630e826304ce197c35986b5081e39247b5827d1ee6188440280d508a20712251ce4704fa3dc224dc79714bd121e24386b30d6a126c250c7a1057a14aa24fc5a52279127630f8f6a8937196c32f85430d66121c514805a8933187c7c0449586ba3242243c4990d6a197c32d8697092a05c4150800d0a86121c59e879525ba251c40b81af0fb9125635a82a1001a150c24a44998d6a0a8400686b502e20a842a184950ffe2d1224ac65f0cb628a2243ca29164d120e2f683ea88f338541238e1888c7187c0b9439387262e3a22fd1c91e2616b222dc00126f600d4732445584d2024c5178ee082c317ac53d4051948a0584028445394622972225c8790b9a1b9c474440b881a102c2e6444797820494222cd37024e2e3a20cc7630d7d103e7b58f77053a3922201c08102f90de63dd8379106e1e4a200cf2510450aee13f841d26de0aea075c27f087240ac07543ff89ca156ca3887f50e6502ee05d895a87634bac222840f11cd05660ac89c7076223b21f2c04113f90f7e08a947683fb10e413f93d283db07b47f0408b83fa022a1b7c19b015d027e1b78335013e1cba1e6c5330fd10f2e5cf801f17390f1e628879518b10f0628b876902e50e8634491c283f7072c33e81fb0d8a21cc4878629219d0e6e0de804086ff01a426343719e1e0c0630f83090b7102ee18080bb13b60ee42168521133d02ee180835d081e04dc05d87d121de22844a191dd133d02ee3f280bb10090c061b8805b026e113c18081c686fb14944cf43019146432c02088fb0782003409b80e5010e267c180812b01dd0dc63fe8a1886bf1a643db87da86bb23143ff92e51142250c65489b923ba328a1adcd4f029630421a1cef51f3a162c7d8427582e6011c05742159e76159202fcc0b06b630ac1e7844f1142250c4ce805f183a11743ff8c2c80bf0d6c61583cf089e22844a1899d0ffe30b402f8bf30c0a21c4875837d16b9017e4ce87ff185a0d7c8c98acf06b630ac1e7844f1142250c43d834300be10f41e9832304ea2d7420f835d17be133453b80cb0c961884099821500ca0e821aec40f0dca27bca39427586b630ac1a18acf2626076c5ef405f84ea017c5ff4275933a1ffc61683cf089e22844a1878d21d61b5c13a405f885a26743ff8c2d079e113c45088510686017c5ef837116ba411c1c092d10dae0d7202fc35f133a1ffc6168acf06b630ac1e7844f114a210444f88d707d617042e181190f0e08b462d847d01020a84122805e86e30d7c4ce85f70196133431080cf045a12340d1435f933a1ffc61685f7159e0d6c61583cf089e22844a1889f11ae0d0c06c93c916ba061c25f856b06be0a841b885c106fa43ac3c68605083e0dfc5ef80cb1446079c40a838f17fe4e4c08c878712721cca1c7d14507a64e821bfc99d0ffe30b41ad8c2b079e113c45093c916ba250c1be90eb0c0a107c3c68187081e21ec1a1837f087a0f4c191947286ff26743ff8c2d06e21704567835b185603642fb83cf089e22849e48b5d030e12fc2b5835f0542156c44f88d711022ffc353842d02322f9c8a1878f0f0d09d64ce87ff185a0d6c61583cf089e22849e48b5d12860df48758605083e061c2ad85f710f64254a1780a517be232c305827517ce4514353437d933a156c36b86e5285e2f7a1b8c35b18560f3c22788a1133a4f245ae855b081e250c1f587ed235a2f7a1afc40f159e0d6c61583cf089e229440c88351142250c44f88d7133a040c0808081014a218436b87550eb243ac3f687210f9a1704397895908fa1634613434386860d6e400899c868726743ff8c0b17a22b3c1a183cb00fe0d6c5ef8c2b185a103c98888a11146250c865931f183a4fa499e434398562b3c5e88c0b133a2d74206807f0e7a30743ff834318590d6e0df8c0b17a20f2c567807f051a0c54615899d2622229441d88190d4608c412185430a9e0a840ec8c1d17e6139437887ff185a1b943a98721235e14e49f5848b1c9643dc726432582e20c921a4c51f23b90c96122875885ff181c0a6900511ae478c2c780d911910bde3ff800c85eb1e743ca8b09034e2cc2179cbbd089d0bc62a786e323f10bbe24c86a885c3126487442db8932439a02fc4b100bd0b5e259805e85ab12bc02f42c78d4a017a15fc4ab00bd0af62a4805e8543155402f429d8952017a14dc4a700bd0a4e251805e8513128402f427d893e017a139c49d00bd092e24d805e848f12b402f42458d42017a120c401054108f61e59232844b0f3424a4221887a285a103c61316610806200823c83ff41ec70441fb80b20af206ac4bd01a907563ad8608836b169c16a41a78ffe01020cbc54f053503060c380c082d7047c00e85b5036904f6310811e8103020402f40e18dca17b40704049a6f20f5a019c03302d60124336800d027a4bcc239413d82d600343368049223e43748b584b727a2091c34a8827027a00843fa853121b6180a09ec8db02d600343368049223e43748b584b700664f4412390fb0c7a1b3c7628111022a02ba04fc5770c6500ce019866d009243740b582f7013e0bbc46d91410d2a00841b78577066a003204fc03305ea236c02490dd0cda))))) (q (q (q (ReplayFast.packedGroup 6 0x14b42d3833103c6219445490e509920b6c33f8f3e81574f3c9f583bb0a7e1fd41d3404f86e206bc31187a0808301047bf86211eee0a6c144849d11823dca020c4cb1ed601047b9824b0c423dda020c069128a471404881bd011a09441338257277228941fa83f322ae16a41d1402984a24552013c02700521fd43b2402980a2009c1d9805b001a04dc22788a3102e229440c8835114221ec0e488050c02109c020801705a21724107818926a21ec4014804f017602ac47d40bb80a2016c0068805026e07242138601004e0ecc22788a3102e4d440c48017041e010416885c9114221ec452883510321ec4014804f23e21ec44cf80ab8fb21bb4711404f899e27e40cb4029920a47c445d402780a2016c02081c9002e013c14680ab026e1bf4014872126a21e6c2b786450b72192422881eb286e009c1308fab0e963ea2013c36b01763ea47968e7507223d3c33e802681770dac3a586711f563cbc73b8391004e3d42014c13b009e02ac028805b0082072437e8137051a005c1b5802901824d443cd856f0b72192422881eb1f5a3e0c7f28f31072224047a9891d1cf100a61468041001a00a40b080bb1232248c467881d089e262c2f185eb24f20bb2060c05100b61fd402780ab03921804146800d0fe203948b180870b7202ec2a781c32586273406086bd018a149c72741c3836614dc29781ec8277013c055805100b601040e481370c020a3400688ef11da113c45088a51146233c40c881702761c840b0878d0fba1a5c12280e522c6021c2dc89d701764e1c2f589cd206e046c0764161851a37d401486d7243e02ea09dd35112da1ec43e385dd042502ae0288804809f01444028041039210ec0c48427015647ec09d84050136013a09dc0510622072409b816126a20cac1948601031203941c685b90bbe3d6c29a8385258502ae0e4813700a2016c0068009089e229440c88a1110e010404b84270622005c21d8189023649740cd80ab009e42cc4378405027642ac18b86bd02c24d44390868f05fa070c272821f20cd070e1be88fa82c31f241c39432809f013c14540ab889e228c86588a1110e227c44080ab120a28b419f842f07de0c5c0bd84110425002600488bc82bb102442290cb110e228c2fc40f1810209e450a82e081cf15ec16b40ab91761e744824051838e039402081c90ffa1c7c5278017026e16e47d7805111ce261c0958ee703363e14758830b0ede09644668fed052a3cca028c05100821ff4527813711aa1c62028c04102b9012e20c80d51c65005e0de8041002e03c407381bd067a012c3fe83db0e3e293c7b1404b837a012c0cd880501ca110c0e183db0d55012e02581bd001a0144055833d07b63a4c7ac80f71d7902ae00b80f101cd012e00b85ff00a202ac0258017037a4fac2ff805101e242540b0876f06290586006813707b6173a078c051002e4cf406585ff030e143c6fc40ab80a2005c2ff80ab0196146c99e40ab802e02ac073c3af062902ae0de800d010202440554051802e06f400680510102024449b883f01570cf41ed8e4080a3156400bc39b04e206f4006833d015601fc1ed801700a202442de8e5a802f0f6c0de800d015601fc00b833d11f6256c05d828d03b203c47208e31061a025c07340f1815606f447d80bb03b20a3419e800d12b6005c97c816d03f20dc485e830d23f6039e073829680a306f419e80ab07b605842b0800d00fe005c078844f114a20d410181d325f2131c1bb876f00a1074e0e98e58840708741018e591c8208443b9876f0466397c1cf84f92219080e97c892883a7390472a876f09ea397a0e1c0a10d7a2602078c087037a23b419e80ab07b605843fe80f082c3003403f805b100a153c300842702c209b41fe8e4082c301fc9c5844f05e6036445180a52586432c8fd8141023608f2099c409082a257a078ca7312bd02ae0de833d114e021c22788a1119e204445b8161037a204a00bc1bd002e1d2405580f1114e22dc40888af085a080a078c1bd01ca06f400b8087001a0f5419e81c321124bb4078813311be195c3ba834c8387003419781d311da271c3d1831903850cbe3a480ab0282054497689c713fa276c52382038be24152099d08925da03c446f86570265074e3a480ab0fca0cf452383b11146432c0e94017837a003402d801704e2021c197854f11f6256c4ed81511092279c3d882030eca1f42197c1bd067a0f54006801700fe09c419783371c82437c7ad4337862a4d04189432f9eb23964197831284e306f40724017867a229c4578017089e227c40788a7085a03944d4808684db0ecc189423b87f20fdc1f9826d047609c213ec5f72341071615082bd0f4103560e2861f038a18840e2865d0cb61ffc06a84870cc2197c35986b50c9228a413e833715e23f6a19bc6b50cba197c2438fdf0cc2192406a8fa10d66196c0e2827d0ffe4414a35832301fd09f651487ff04fa3f147ef8fa11c2a0cdc3d08389003e10741c78d910772359a19bc00104520a34958886d116621a44848fa11fbe0cdc01a8fdb1c2a0f3423587cf0f2a3f8437987f50d8a3f721e6c6e3003e364c69b83b9083a0e3c6b4427d945200040408fdb1f8a39c413e92b91d4d071635981c484fb13ec14a849484ab266c87141fb9f8a39c413e8fd081ab098c13384870cbe1ad406a8f691c0a3ddc2518617081e) (ReplayFast.packedGroup 6 0xd0a01ec7ff00110036006803d09020c7a01ec009001a120421c827f1346200c21185fb007a01cc9dc80ed041a3ca403583030e1e016a039c009001a00f44d188030bf6294403984250c3e275c310819e80e700f4528800d1346016e00489d70c42118a01ec00907b6003440183a708ae00f435e86210c3e09d201ec423030e03ac004800d10060f6c1d384571346120421193b9041a016c04881fd00d20ad46fa86210c3e00f202dc0090073108c9dc861f06dd003621c8039001200348fe83db08464ee405f85fb01da016c521887480b70024211800d030e06f42fd80ed23fa0f6c14f805b060202bc9f5824080b700241948f2900e60e6486386210c3e1d0c52a8025023d01160e2817102cd00e639c8306801b47f4004818704fe10e421190b306d60a3402d80c5008a00e4023800d058a421c38f83db147a23cc80b82330aae3d2c78d8f991cc23edc33b89ea8107421c004405b8846061c07540518012187c013c13d0011003618381cf0e0a3a02004c0090019009635f80d50d71005e0b98f0d1c5d0026028880b002e020c184808700b600944b48009076623b401387a302b2271c21994210632025c0e483d70422085c1bc888d11221e3419c88191bea0584166930923f5025e1848087004a25a401389c702a2020c1d987a3086623b402d8009002e04cc4af809712b64cf40e44097a06247a44a08721101e11949a840898dbe4e2a027c08105420412012c04f004a020c07781c7004e0224095844f113e203c184808701822652044c44f09e6228a027c1c70392009c0418309010e005c077844f113e009404480b7009e0f5c5238409101e228499e8311012e0dc406e94211daa380c70082351e6a0ccc165404f810603bc02d844f011200944508017038e009c02781c903e20c640e38027148e102402d933d062207e43ef827705f6261a027c04f01e207243ef8108816f0224012808301de016c00b8309010e054402780b701e2071c0e487df004e042699e88e2816f0c240438151009e0504044808301de071c217805b089e227c4408017004e4b0c0e480d9267a47ec47180a50c16450c3a68ec68113016c04180ef089e229441a88a11286005c1848087016e05040a8808908ba072407891fb038e029498a92de81e3080c3c540b7810603bc2278309010e009444f880f016e030404440b7816e009c0e340b7810603bc2278025113e203c1848087016e0376060804e816f201402d844f113e061445081c90a9e0c24043810b1146205c4528819106a005c8fd80a51d8e041406d80dd00fa02dc51c86750ca20d7c2cf86290ef61ecc3ec40b79092279c3de82d3039a1b843aa402580b6020c077844f1146205c86588a5103222844a1889f101e005c184808712d61004489802707ca054421680b7004a03c499e88fb0a9e11740c288e723f602940d589a912421e4c1af859f1d8e01ec03e81090efa1dec06d867481e3020c05b80250612021c02d844f1146432c01383e502a2100c0c48401114221ec2e48905062209dc26788fb0bfe12fc07883d71dd903c608a88d3290e4ada05bc309004e020c02d844f088610044508943002e4d04482893711f603c42a780b71d2a06ea078c36d0cae47ec47340ef82b20f0c013896a802f071c08d80830612021c0138159002e23b41f2844f02a24d8a00bc1c90336005c1148083004e056408d8309010e016c10a8a39138e113c20488a1114a21ec44388cf0216206410e807b00fa26541eb85b91d4214943ce91d3138a03bc07d83e7089217ac83c829501e10876041802702b2271c22788a321964fa210ac11b04230c2404389210106009c0ac8309010e210c865880f1146113c1d988ed138e085c3d14203804e270a0fcc8cd120a25dc45d41eb80f212e20efc4372815076686382992305074e62d81b307fd070e43084bf0ab6139484389e502de398c063912d042a0dca0d7c56d11b105c60b884a0834f1afc06a86c0832f11e46f441938792126a0b3cb27001a0f3c0b38acd08621ffc0d78b4482cf00340de8b271576070c58c819703262d140d381668387003459381bd15760edc216828f1679059e0b38b0a835f148459e4197900200320c9c87116160c8c0c481af087a14ac4c68ae9205607cc0ed8afd230210bc1f84167801a1ffc0068b450c6206f455d40e595ce039402b800d0ffe321c57983cf15d647744a6881d14e215149428ae515c6096c562413b88c201e434b817281cb03945734137936e035435f40e585ee2bcc072920b1589039617b8af3190e00340de85cd0be62baa060c42d032502ee21a92d481732d1456180b915e502ae0a593aa811325c401389da809f28ac0138a048083193c0ef402f8996127402084c31ee60104044802f009d022605084c30abe06f404493690da2343c3e48a6a81130224a14853f010e1fd422c408980c620c485e89e307b62892027c2671eb500be02085fb037a061c1d6802f00ca02ec027808901aa095c12f86af0156059c0b48329022a177c275822081570eb42fd81bd030e02ac0da85df09da13ac521802114621dfc1b240aba2a615cc31d83de809f01942fd8291083e23ca017c3ad0082130c2af8a250072066c7bb8e9709ee00bc055825704be1adc0278f38817700e40329301211e29442c4836b148608a412b825f09da0dc42ef8659006a)) (q (ReplayFast.packedGroup 6 0x3ac114801d00ea023c0198301032e0704097916b04660234056891f00164832046d2e909ca016c2eb85a507b202341ed843b0e4610e40df918b061a1bc4051412f80ea0074272805b1c1208d42cb812e846b03ac114801d00ea023c115c2351efd023e034808e80eb0074075805b045237e41bf807501d6050a03ac229020e007434490f6803b08a40ad8075020e407c00e40758602056411490c101d6056c114811f0ec6294a00ec15901d6016c6fc8831003900ce114824100ea00cc88e830f0ec900ce11482410066038c114803301d6016c0838df90602196c11580eb078237aa115d0d5048100ce1148033048e090403a80eb00b608dc04784c71bf100ce1208033045508de11e8371046e08e472542478482447403a80eb05d20b9c8d7423d847a0dc2120c15911ee056a11ec2dd1c81086e13383da83f70f3c499416d89ae07ea0a1c30102e5022e11483d9047a4a4c03f843d0116050c10d816d060239220b6c749087a51d433084950e36134c0b684e8843712543a4871b04520f6c11e807f043605b43518e991f1202cc14a844b06e20d5409e421b8d46392a0a1c2290e92024409b821a811708a41ec874907b6408c14082410286022c048821b858e392a0a1c281083a08a40a18e87073a46f416041438286086c56c804322fd050e20e824681171d2411483d907b60a04120841d051a0c8c0458143048f0a9c0f9901482870a34198874906e2086c0a182ab1eda3dbc06087511ed1022e198835906aa0dc40a18e4301820c040454241887a4b6ca3a90b70cc222241ce854a847b08a43a483d906260c541ed827f2526408a026c4b9009a190a11ace49048e3dda116c0c11eed08ae0838df70105004e97480131e3d06361c6818c804b1a2401242218c5e0ef20e8c3930f2e074201fc11128b2442401f8082817348fc0e040b58172088405a80b31771088605c80b51951087e03890a6843b016c272864702b508662688ab8842f05ac450421583f6093c08f41f980be2b5c1158ac883cb078c84f82ee83a70f3c241412f80b602b4960920d025e002c0038a3a839702b44d741af888a0cc4095844682a72ad40d78adc828727dc83481e4825f141c71b410780b603ac7a640ad821e070402191b50c5e18ac4d0408d87b6284c1ec40518d0a009201dc301018200ec028847b03a500ee05687f1007604bc0a9403b87420304180821909221a0c03480790182041c05687f10cc61e341d08301008a471404680910eba1dbc3d390730e3e1c7401d932914ee1e0413f85c7028616bc0a0817d109a24ec3ee829b1ed5054e06083a106020862097c0690d8e119a083c0c10602041c3b78f76820f3b44056c109042e18ac18083a1018219940b9806908ce07e4333864901ba0114048808d04a2471400082151d4e08a4011821d0e360a340f0886510d620f42d481cb1c2a3f1477c8ee3067624342bd90f1020e04bc76580ad02a5050e1d6826b0285085e08483a101820c0410b82199c6e05ca10bc045018201a406e8301042e0ea42d492e9118e0244128803b043a1c6c10c890d07f22054944421d87520c042d4806925d2231c01d91c501ba030402a81bf0312243478e81bb1bde28c41eb8fa084331c5424286ca842f0e840608301118208560fc8fe10f9a3f62028c0c1060207343418050842303041808f7683a707ec0e6809104ca074a106c1fb006e07ec101c82102b107ee0fd82031cce092c736420383f60a4c14e8fc08403230c0f141cf8042073c2b341c99e1a236c06181c883df07bc06a826e831b016c0c6905283fb07f401285db149107f601281a714d907e67ef8fe705363f320f8c025034e272a0e9cf731eee092c7b541cd839a3f147e082891f9107360e68fd104e63f620e6c24b05363f52004c1d30011070e0e18008839309f4004402f805e00220e3c4990011071617f8008813f027c00440c7818e0022074c0e90011057e0af800883830cd400441bd901a00220caca230011061627f800882e32794004416ba79200220b0c9c10011056e397800882b308b4004413d93c60022099c733001104a69dc800882274bcc004410f90c20022085c5b500110426400800881e306f400440ef8ac60022075c55b0011037630c800880e317ec004405b8bee002201cc57700a5003600485fb030e06f413f8423001a016c0758039052203749dc933d01da0834038843906521012038c0090e520f540b4862b06de18742398194807320e4004800d00ce01c402d821907aa00e2075c00900b6003421181bd0bf603749dc933d01da4f3c07580ef043201c41ea80af0b6a187423a812881df0024075820d02b615d4394845f0c561a2c30e816a81d7472403a815a81bb20e40c38423001a016c06e80ef01d60ba486340ef884609fc2f440eb84fe1a4c1cb872881bb043c19040afa2b202ba062c009091218e205bc55f0011016e004800d041e108c0de818708820a7c0e083950eca08043a3908d0c3e02da006c009001a0f5c180805b084606f40c3829f018a02bc8d58764818b07040b481131bc64242060c621001102de00485fb030e280a039cc090dc6304202dc0090c3e0034518800d04fe016c03940979dee3c042bd8ece80e7110449e405b8012108c13f81bd0bf6061c18283d5012202849b482910abe018c034881b0a7e021c175840526fe) (q (ReplayFast.packedGroup 6 0x10a4026823a80370c040038013020e11b400d808704d60a3a009c1090602001c01e84e50026009c072816f035a015c00d81bf0212001c27281ad00b624dc12a803f06220e3408a84b8804f004c180800709ca016c0138489091a122c37f81c9006e010c0c48443126e0954335814902420aa401f80b08087009c18080070912123424586ff039206fc01bc0570602001c01e805b09ca061c078824b01964cf42118149222e020c08d90ab080a451421581f901fe4ed2013c71100260344180800701d600f402d84e502b2056c0b687470ff209bc029803908de0d3c94981bf0382436c99e84230ae61e2408d90ab00ae0aa4790838f075a07e44f893b480270c0400380eb007a1394009815902b64a1c03187470ff207fc0e080270e221bfc01c87890242020c2379117069e0794202402782122a3489681cc802704241808007007a1224246848b0976015c0418037002603940b7801b019a00640c6401b807a0344078877102c5004e06186ff0392006a003c0eb004e001c94d808320320832003c10901d6001c0ad8051023d001e08480eb007a016c0128173032e11a490681c1000e1694009857309220d8437f81c2804f04240758107021e44ec0218193032e009c0e081cb018e15d424980610a460c441154193821e406408781070086080a0b8c7ad208e4d4c450878d0dae029442893e126d5058e084852b15ae074c02f413b965204ac4e286b1027605fa074c10b02c6123a068c28b01a21f2402d8d0f01d2042c62d826b0012288411e40e982120a2c068803d1a1e005c56d8b31087a14ac12280e902b22ca42f681931612096c1e9890b1e7644940b840e98602042414580d1087a04dc29582450f9209fc70c83ad0362127c0e040d196520a2c01e8b310526015c2b682f501d22ae40788ac9139e07140688b091282046c53b946f01c903460688ab901e22b242f6834907ba0ada149c01715b50a2e145803d16610a2e1458057162a1eec0a88b2901bb0efc06e428b85160a3e085805b09ca316c4ac84890012175ca258a4a8517042407f852b048a03ac59482f705ea2cc42f685190c362ae437281a315cd09fe08480eb0a5609140fe803d25262cc40e08b290ae60bd42f68fe70c362ed413f42898096056a142c3d31eb509fe36b8106847f08fc006427d8fea097a13ac301004509ce193835684e31c7c22a409f813e05620d6c0b7035909be0848a54842b293410a426d88820aea0cfc109033d062e07586a6800f11bc0034039831600e2135c10b131d097e05b88f88027168c00941cd89aa0732062c10b018909560c485de84a3042485b424f816e4f7a126c0b70b65092e0778b06848f02dca38424181d650ba11ec0eb129d08e60859152846f04245ea4235821231c2110c10916d108660848c668393062c0e440858f020212104c10904410776084831481db01c4076419b82120c4a0ccc109230105de09391cc81bb05941ee885a81330a1410c816681130304754405da64a117202cc0c1240d01060448176806303047ec4023816e411200ac3011bd20374060801506220c548b382c90452098c12c8e3d023e39d471a864f0cee0f5c1988041041221cc84d81e3004600c40168e271c3e066c8ac88bf027e0d4439240419bd2017402c8e2b1c4a06cca25915d0aea05a200ac30100820abc71a82b51c3e00b415282b3051a37a40608e7107ae0f64198822904c609340ee811f02e639d471e88650cee22a411a8e7b002a4dbc04c8e790e9e06643e680451cfa1a4437f4015860237bc22191e71c561fdc00a8e7c846b0f5c34f8347027a101422181be80830a341808de9018239c473b83d707b20cc40f3822904c6093471a8e751c7a194c02087510cee21a484d852b121223f41778045057a467c73c87f50ff239f408787cd05620d1c73d4233a5260984806420196362e546b48d5d05c6359a0f2c423037d033e03880ce80170c0473840078016001c48f4061808601820e7c3cf089e229445188412196205c073c081054209140bf80e70fb907262bb81c08073016c01c84be824342e409041b9807e07020d2c3011ddd01be206806e8333193c0f2412f877e0f3c6a740bd905602f2071c27701660662051c2550122028c06a825704ce038c36083a681c70244051825704be099c774822902d23bbc04382f906e23d6c7b98f6b1e7219641e18035040102b6060816c81470304047c30103990236942843123fd01d61808fa080df106c6cf40338ade0f6200ec05b00421bfc4784017803a01d400b8007091a46d400e8075002e01bc0898229011e038c003848d011a026424980330cda378405640998cca1a32046c62f2369005e114801d00ea038c272805b011a122c236846f0132005c1898315014618f489a868121b60cb421040a380421bfc143401780ea08a400e80e3011a38240e080170222045425b808f0971005e0758075003a08a4071808d08de12dc019808f12de005c3359117058606fa00bc229002d026603a801d0452038c04684b7011e00cc075809901461c2c00b40a38452007403a80e3011a00cc047809908de139402d80eb1c12122c23680a321b607043c2832d0036072471740a381d606941da8776813301d400e822901c6023424580eb00b611bc23684e50ede1d9c84a811301324a4c00d81c10aee06e40e7830c811b) (ReplayFast.packedGroup 6 0x6a4a3791dd24364464075840701fe1b5c12080ad00c60154028902302da021c30380370ada21743b088cf174505b6244810b0f9216ac48194490b6101460228050811f0c8c811843d0f920a0452183a480ab00ec0b38795223251bc07586d7048202b437486dd23ba0f741f08197035207e413f80dd0f621ee43da87650ef2048422680df0e4e221405d4037808e482c16f91e3278e05cc06c81210e8e00dc08980eb246202b2023d20b1282401416f92e323c64f1c0b983e901b204843a38037022603ac0d880ac807700ec14b8295010e042c24480b705260934047805500f2008c0b6865f008e010c2394055879e0152047c29308620a54043829b042a274c04780fe85370a5414cc043010d0a5e14a80870086046c14a8087052610c414b82158216122405b807900fe05b4230803d02c208d41e28215027a03fa14bc11b05260a54043808f01fe04ac126c03d02c1023e1e7813d014a113c45288a3106a432c07e817d01b20504126403b81020a4c1e7803b00ab3c9c0bf403b852a021c08d805501fe04ac18080c103fa010c040803b02c1015609e80a501020a4c1e78295010e113c4528835020a010c022403b81820c04022803b1ce237d402a9013011d0a560fd8293807a026a144c08102fd097e18080c11d4d0326064846f0105092e0128288839702b46c58c91173a02a40e542299936026c37381ad011107d627886e3035d07b6059835281e74c640fa86f6813f13941258187013e123416c40bd81b2097c3fa853e812b1fd40af4039883e01c48ac80cb0a123c341938366805b00b411484ef031e0a3401c88b901e621a404a80bc821307b42d880868083061c03884e70bbd004e0208012802b042400a4233821208ca100c1090401073e0e7801281cf039c009406f821201ba071c0e3002504be084812e81470424051402582120092045c08b002507f608481fc83e304240f84073821201ca145c9ed0025013e0278012808b0424022427f82120d6a13ec2f1002504de084813684f304241f1426f8542004a040c0810025069e08481a684d704241c4420b8212082a12ac109089509260848a0a847f04242cd423b8492004a118c1090f0505be084816e8457393c009421d8462004a106c109261508260848ed084074fc400941ff9f8e004a0fcc1090f5d07969f3801283ab09e400941cd85c6004a0e5d2d9002507269998012838f042483041c5a596004a0e1c109237d06fe989801280ef042403b41bd821219320d8c8dd0025029e05380128207040c00940b38166004a06dc0db0025037e06f801281ef03dc00941ad8a9e004a0cbc10914c10416082801281fb03f400941018202004a0c9c1090e3503d607a801280f701ec009407d80fa004a03fc07f002503e607c801281f703ec009418d821228da0b9c1091a9d059e0848d9082cb042465741638212359a0b0c1091bb1054e0848cfa829704245df4149821230da09dc109182104860848ce081ff042430a40eb82123262072c1091979035e0848be281a304245d240cd82122e02063c1091791030e0848b5e8163042418840ad82121e8204dc1091b3d018e2a180b700a1010e02180618602001a028c16100a1014e0068a1f0ca9010e0c381c109ca01c414787c90bae15cc1f681328073032c11f4037830e00e2009c2f7006e2cc40098ab91c7e2ca2009c043021200dc009816714ea251c40b871b0a562cc43718b2905ea014c3b2874701820c043d88fdb0faa3faa029c1090622071a021c10901e2004c0c3807102ce00dc59885f10a561b8c021808700a62ca417a87e71296222c03090230f361f2418082831322177c2b585730afa160432080570236198432e8ad880c3042401b8ac90026059c59885f10a561b8c58a80ff086a052c0b2861b0f621a5c122810b047204cc1ef802280af1184062801e80a700dc0098167166217c458481b11136251c86588d1102e00dc06083010275010e01b818701e22b2459481090026059c01b8b310be214ac37182f523e60b3c3f38b09162a25048159005278e2be201cd02b001900de01e8109002614ac0b3805d169a0424295801302ce0f3c0298431007a113c4528841103200dc022801f048a0c9416b82d5078a2bc403c847d162619a418080ac806f004c01c8053007a015c1e7844f113e40148f6808702ce042c0318b230f92010c0c280c5016e09ac09980371309010e084801300a60f3c227889f200a47b40438043007200f40318b230f9203a408580570862061c23083c516260184578902321b2097a031d1ed010e042c48b80d904fa093a030c10902163eac7c082330046197c9598263041218ec1ec405782120f3c295844f114a206400981670dae1c6c192842300ae295c6fe812880af113c44f900523da021c45190cb0026015c591879b03aa031202bd1ed010e052c0be80790309014e021803d15ad014600f80c106023f12026c697018a0912021c0f1007300f43df8ac2806f03542bc402181de008437f846d0ba9006649c8f1e80270c040038013020e11b423780190482189c0df80278312006c01c821d26a1006e07584e50cd60d3c2c840198212034418080070026041c237846d08c2043c075803d00b6139400b80e50bb2006c0de93f7037e46bc29d8c5b2586006404d8443126e43ec931805701ae0524202831102a6)))) (q (q (ReplayFast.packedGroup 6 0x40f08865000a05140a38d690f92021a035c1e701263b5c12c8edc80c700346348a990f1a017c0c483cf081a0a340c7818102360494091811d035e29dc0f3826d1ad200044968cfd0696078c475831706f621943f08679040a09ec0024051807200841e7844f1146205c01b87b10fb61a8c10b804b80420f3c22788a110a207944a18799081a37042fa838100a21fb201bc00d007200841e7844f114a20643cc805f26a21c843ab869d0d461d540c480451146432c41a88a110a2010c0c7804b028210fc0be817b00f601f408e805101de00dc9688101153206bc63481e704da000467e81e301b6254a01bc0f5036600da028c11b004200e41e7844f114221440f287990086063c0fa8dc114b229dc2fa92d103ce0804052842d045d012e0068021079e1e6402f935125860304180853702110116006803900420f3c3cc803b0096069c9a8805e80430034028804518260084013c10b016e122432a81b300c500860068045182601440c480430072063c03582831b26049c03781ad1b16070406480270c5e18ac010406f816e0c047718f77027e0a94753810f040d01ae04380451b2600340228c130312010c0968d1d204635441df8aaf02a21eec1ee817680a73e842c28f7680a300340228c130072013e2218047826e00ea022c039039a38fc6c18043008a38fc0238e3f010e21c468a805b03ce076c6a483bf02a21eec601923d02361e3449684e5064d01160068e3f008a002402f4047802e3142022c039049600ea021c043007201140238193031e034c05981bf0452072a023c039008a02cc021882f037e364c09382b910aa214c41a88d1009e03bc00685ef1826062402d893713ba338c36b80e2808b010c6498e3f1935010e180800d079e00e43cc805f105e010c22788a110a207146e0804503da34dc0ff85c30b82229441a80b3009e227c46b8009126e005c04380b118d204647ad83d31ad101164178043079e1e64658404380720f3c22788a110a207140df816b06b900e601e8043079e00e4022816102ca17d40ff4045879e17bc7f98859129a4b740ff80e4808700f40b38e3f013500e601c803d031e0f3c02180ff0e3e024c135820b10e20a240b0812d1dce042c0434043879e00e401e806f0086011410c844f114221440e28017015901167f9812710b2080c4a692dd0469010e1e7803d0f7e01bc0b085f503b6058c21681710de900e601e806f108a432c42888a305724b940b3403786020304765402f830e5142006c037132e0034021400fa266003c2468158801b0034272802f0b1202dc0d48039008a44cc246806b0a7501160d4915902360534023830123c63be4745885f01f6406a01cc00d09ca00bc0fd814d00e24cf401c91fb025204f411e8083021e087c1f98a2f0e3e071c0ad87fb096e06d47804039801a4cf4272802f029a162405b818700e206a41808039037a0da477c80451df900e60178187001a07042b581390602068499e84e503f605342c481a9007a01442368039145e3c0408a8f85013e02c201cc1a1267a01c44ab832706ce0d8c01c827302d209740f58e2880a3005c2c4810702de0e3408a8f01012e0f1c51781571a9101163a8874d034a3bec77f87470336099413180ae801b00bc2c481a9016e011402881fb00a600f438f8a2f001a04a4211830103263f7c7f681ad0152362a006c1a9133605a424b80bf001a04d41808fdf1d9a06b406f8cd880ab0c0477340538b12266c0b48187083e04f424b8a771e5201548bf80530f4a0c040cf40539e52014a02aca7706460d9c1b18df7055a0a9c1c5935480a71b1c8bf8251028501460fd814d030e0c0477c8ecf007a06b46c18d8b059e04ac3ca8d471a263c04191843d027a082477e80a905620692023c30122b23be407b8e8a808b046c017814d0b1202dc0d48301008a45642469133008d011608d814d0b1202dc0d49159008a011e7458ef901f603dc0bc882d23c501164cd930108fd00be05b81870352021c244810b0532018c017804500a6011c02a40458846018c0858489016e03b4094847f017e019452190910642234c32a402f810e06a414c8063028200f40858489016e014402286550a3a03640948407005e0f3c0464045807a064c031810b091202dc3b287471a1e0a1c3968247049e455c02284ed00d611fc89180a1019e03549c88452805f064c0858489016e02c432a851d1e7604f423f871f145e00bc7c68f7d0ea23e2a031c489012a04ca028c1870216122405b819d00a20154525815e80ab043402240519a1e19544fa9145143d01168ab947708fd010e01b826f0352020401d80250096056c02185890016132c18080a2801703040054043806e00ec04380c1060207f201dc26f048a0c040184037932e00ec01b8431079e482c4de89bb010e229445188352196014404080ab03f2010c687804502a6037c0814051879e26ec4508943113e40149058087086226f40c381a9016e12240858043015a17c4918869b02ca03fc02381f9017a02ea023c0b702da408a01bc03b02ce17b43ca80371282251c02390cb11a2205c04380510846107c07580ff04f2154c09589c506ea126c0bf87b10ad608e415f4051a00a059c0d48043015a01440858055025e09fc0be87dd00f21a5c01140559a1e1f24090813301be077a01bc03b02ce1e542f681870306) (q (ReplayFast.packedGroup 6 0xa3c0c5808702d202c48c64011801a30145fd848317b1002e00683cf1481001e040803b04de009447f800b0146438c0f840038602001c01e8009060200440778017005e008c1e980270006403a013c477041e02c411d4023801a002402f803d046e2f2c5e681d317ad000e01783d303de000c0fb81b50081004619186f1083e016c017843d004600440328f2907a6009c001863f0f9244ca013c2570c4a083c11390c8802310f4191841f030e016c008802705220f4c1d2863f0f9202e2013c36b00ce01a47b98f39002e2492011c41f21c600a4048806703d1006e0068149027629c40c640118162105c0ee400981e200440c4803d0026173400d8023004e0f3c22788a1114a250c40c8009043a00ac372848303920fac4f987550eb22ec45b385e117121c8434b80ef042202c49a88301007e44bc029826107a605bc11f86650a1a07643e5402b8022004c01e8009042202c449b82550326034c05a80888013009c1e780130022173400d803d089e228443d889f11023c9c2058023035a00ac5dc8bc1006e005c0048b8f16d6021c49b8b83016210bc02181ab02a22e641808284808709dc07c80fb123500ae00980110b9a006c0d68027079e113c4508943113e235c01181890dca120c1f589f321d62ec42e085c317121e3400b800916ce021c08c8b95126e0f4c0dc8b7d068a0d92013c01300221734011801b007a2e7c5d3946f0f2a17b44a388d1004e06b45ce8009010e15b42be8461126e020c4f08b7a804f004c2e68ba728de252440c86e50eaa009c0098ba70f2a17b42e68553077e2e4404e8b850dca51bc4a488190eaa1c8441a894711a2096c043925b0206041406c81130131009e39093e28047006c01e801304de091400e8b9f01c22e9a00ec26f01020f3c01d800b238200fa00dc03d002603440a580c7079e1db4a37401180220184011803d002603c40c4801b0296031c4de854514e210bc07f818d2056033200dc023079e00f400980f1089e228c40b88a5106a110c0088189004e0c0400b8009019207040dc8b67010e006c2bb835f022e04540dd80d9003a26640e8920e803b005c180828d003a3b6425c81a503d6094c133825d029e054407e8f391efe0dc4151802b1bfd007607782330b0a0ac4131841308da122c00e402780460f3c22788a112864b74180803d01e2004401183cf0026113c44f8009010e228c40b880f0312005c0dc893716d62e0c2178027083a079c53b83fb1731009e0e8871f035e3b9a011c01101e2008c0048013009e0342011c0f100262e7c01e8ba701a200440438051139e10ec0238b850312005c0648b63003629dc08881c08023004401e801301e2009c1e7804b018e2ee45e0844f035a073c451810b219608b4011811b040605fc5b58079008600fa011c03d002603c401383cf0096031c5dc81ad178200440e7810b0046074420e878d045a0f3c0c4803f00aa10ec414854a80ab004c1e7803f0f1a08b4227889f101e2e641ec842d06ae0984131831700b200c40a09484804700f400980f1004e0f3c02580c7177206b45e08011039e042c116844f1146205c1128b6b0fba1a5c01f82610045012e0228bb102961db422e40458eda4b72013c011007a004c07880d1173e2e745d386e30f2a44644a389492196209440b881904fa2d8c022804b04d229dc5c883bf004e039a025cb9f174e1e540688b9d0dc644644a388d10b060f2c0858ee703863b92022c0d1173a2e7c3ca86e32232251c46881ad0bda046c2c184610796031434b91f6802300f400980f1010e004408d8093008a03445cf8b9d0c1e2e9a022c41d03120114191804b00aa15445d8814b036e0a7c2178b7c80ab0f3c5dc8bc10d5a113a025c045079e10740c4878d0492113c45088a31286432c02a820316d607cc1c74045879e012c124844f1142228c4a190cb00aa24845cc4011810e00f400980f10022011453b81e700a20f3c025878d049224b42278317113e2284407894300aa2e6421691d680ab1e545314051807a004c5cf8ba717221eec0a880dc8097113c10988a10f76250c5cc92dd0401011601e801303a21c7c02a8269041606bc0fa83cf1d5a113a008c03d002603c402283d100fe00440e8871f07b609c402a82250415004600883d900a2237c02592ed0336299a028c3011cb5012e2218154802307cc0c4843b083a0c8c9cf892d213a1b1c0e18251041a0044263804b04460e0c079404b833238ba022cb6304422d9402e8b6a8087042c1318022807f030403a4039821602dc062818504363e8201bc3cf089e228c40b90cb1142221c43d812b0a4a1ac40bf83ef0ea203ec7294013807a004a010c25f1d56387c2a1874f023e008429b8eae804308ac07c80fb1d09004e0108039079e113c450885103ca229441d89430f32103402180131b82012c2fa887125a20e043f6807f0d46022c1218d27014a046c36b81d72821004e01083cf089e22840b5800d002600841e7879900be0624022844f1146205c4508851113e203c021818f268200240e0801719fa021c01f8c69085e00dc0d7841d14ee079c1fd8d68806f0f3c2068a9301f60642009c00d007200841e7879900be011422788a3102e432c4508851113e203c2068043051a063c01b87b104261f6c351869d009603bc0288a9918d2018c009817b032201ec03e80a700d6) (ReplayFast.packedGroup 4 0x4ec1e4812b0b0e273c0d68461003e00e40434003801a0f3c00285eb264e05245fc844f0256007410988a102ba05ec3d888cf0282474c2c080870ad6042c2d74001801a00f400480010c0a13bc02f8003000b003400281490a8a03fa002c00d079e113c112801d1142228c43d8887119e250c865881725ba1f744e48bf90d321a7409589c50a4a10241a0817f06360c744fb803500f622b445a800510120b940f086db03a9000e006803d0012000402f8c1317de04ec2f689cf079204ac2c3849b010e11840264001801a002402f803d0026001c0008b61008a2d6a000c00d0006002402f803d00260c040608017001e006c060800f0196065499e81310de2061c20e805b051e09040c584e50382020c043801102d20c9c00c8085071a18dc01184050ff2171c0ad8595118201dc24680210c060d540198049002a03ec000802d0061008e88b82a5091a1162007c0cb032a4cf409886f1064600bc1418281222e07dc074848d001e1eac03683aa802f03040d140118c7a0e3402040078602003401e83ad00120f3c1e88bcd0006002c1918f2100262d6c06586f1030e29dc09d8007032a41cc017843d011e0a04007913c80070034004805f007a004c00185cd16c22d6c0e980c280070034004805f007a004c37883010006006c003800b0022))) (q (ReplayFast.packedGroup 3 0x9d40434005801a000c000800900be00f40098c1316b6302409d80730f2a17b40c381ad2232251c4a488d1103209f45e68005075a002c19193f5000e40dc2c080870ba20a2c0478bda800f00340048005027600f460980011812017c3ca80732232252441a81ad0006004c5ad841f023605d409480a5020900160068009027600f460980011812017c3ca80732232252440c827d179a211c4a38817035a000c0098b5b083e17b430d922b0d2e001c08d8129007e02941e9850117f61eec0024007801a304c3ca80732232251c4688c090bda40dc2c1800580ae021a001c00d0002002402f803d0c0a000c6098bef1812) (q (ReplayFast.packedGroup 2 0x61c20f89bd03920c8c118829f01ad001e00683cf089e007444f88a1114a228c4078943106a205c96e8b61184a107c0d682110016046c094803f014a041403c807f17ae0f4c1318259180a11c41fd80068017003461281ad04220f3c22788a321960074101817b02fe2f5c03c803f07a6098c6028151000f) (ReplayFast.packedGroup 0 0x1a004c01e800900be00040018005000e030c0a480ad0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35428 : (runProg 6 (evenMask 217) (s35428,get4 s35428 0) p35428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h60 h64 h72 h76 h80 h96 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u127 Z3298 127) 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,Z4386,Z936,Z936⟩,⟨(R u93 Z1494 93),Z5252,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),(R Z6449 u24 24),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3536,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1076 93),Z4602,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1787 u39 39),Z5438,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),(R Z6889 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3800,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1199,(R Z4820 u72 72),Z1199,Z1199⟩,⟨Z1947,Z5573,Z1947,Z1947⟩,⟨Z2771,(R Z7380 u44 44),Z2771,Z2771⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4030 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1385,Z5111,Z1385,Z1385⟩,⟨(R Z2159 u44 44),(R Z5715 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2927 113),(R (R Z7668 u24 24) u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,Z4446,Z984,Z984⟩,⟨(R u93 Z1533 93),Z5280,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6736 u24 24),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1122,Z4679,Z1122,Z1122⟩,⟨Z1824,Z5471,Z1824,Z1824⟩,⟨(R u60 Z2645 60),(R Z6985 u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u12 Z463 12),Z3831,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1267 29),(R Z4845 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1975,(R Z5610 u106 106),Z1975,Z1975⟩,⟨Z2787,(R Z7539 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z711 80),(R Z4163 u106 106),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1407,(R Z5142 u96 96),Z1407,Z1407⟩,⟨Z2225,(R Z5754 u106 106),Z2225,Z2225⟩,⟨Z2971,(R Z7705 u44 44),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3427,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1014 u24 24),Z4506,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5345 u106 106),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2517 113),(R Z6818 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z282,Z3651,Z282,Z282⟩,⟨Z1144,(R Z4764 u72 72),Z1144,Z1144⟩,⟨Z1853,Z5511,Z1853,Z1853⟩,⟨(R Z2680 u124 124),(R (R Z7111 u24 24) u44 44),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨Z1333,(R Z4871 u72 72),Z1333,Z1333⟩,⟨(R (R u103 Z2029 103) u111 111),Z5645,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7580,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4226 u106 106),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1424,(R Z5176 u106 106),Z1424,Z1424⟩,⟨(R u45 Z2297 45),(R Z5800 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 Z3037 127),(R Z7734 u44 44),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3464,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1032,(R Z4537 u96 96),Z1032,Z1032⟩,⟨Z1712,Z5385,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6836,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z314,Z3756,Z314,Z314⟩,⟨Z1177,(R Z4794 u72 72),Z1177,Z1177⟩,⟨Z1871,(R Z5538 u96 96),Z1871,Z1871⟩,⟨Z2746,Z7245,Z2746,Z2746⟩⟩,⟨⟨Z557,(R Z3995 u72 72),Z557,Z557⟩,⟨Z1355,Z5071,Z1355,Z1355⟩,⟨(R u103 Z2062 103),Z5676,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2870,(R Z7639 u24 24),Z2870,Z2870⟩⟩,⟨⟨Z906,Z4306,Z906,Z906⟩,⟨(R u29 Z1470 29),Z5216,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z5974,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7801 u44 44),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z959,Z4402,Z959,Z959⟩,⟨(R u29 Z1501 29),(R Z5259 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R (R Z6466 u24 24) u44 44),Z2435,Z2435⟩⟩,⟨⟨Z183,Z3566,Z183,Z183⟩,⟨(R u93 Z1088 93),Z4615,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z1796 103),Z5444,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),Z6909,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1234,(R (R Z4827 u72 72) u96 96),Z1234,Z1234⟩,⟨Z1957,(R Z5587 u96 96),Z1957,Z1957⟩,⟨Z2775,Z7495,Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4042 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1391,(R Z5120 u106 106),Z1391,Z1391⟩,⟨Z2189,(R Z5721 u96 96),Z2189,Z2189⟩,⟨(R u113 Z2939 113),(R Z7673 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z4452,Z989,Z989⟩,⟨(R Z1552 u96 96),(R Z5293 u106 106),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u49 Z2505 49),(R Z6767 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z250,Z3619,Z250,Z250⟩,⟨Z1128,Z4701,Z1128,Z1128⟩,⟨Z1831,Z5479,Z1831,Z1831⟩,⟨Z2651,Z7011,Z2651,Z2651⟩⟩,⟨⟨(R u12 Z474 12),Z3854,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1292 93),(R (R (R Z4852 u72 72) u96 96) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2007 103),Z5619,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2810 u39 39),Z7543,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z724,Z4174,Z724,Z724⟩,⟨Z1411,(R Z5150 u106 106),Z1411,Z1411⟩,⟨Z2235,(R Z5769 u106 106),Z2235,Z2235⟩,⟨(R Z2994 u124 124),(R Z7712 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3436,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,(R Z4518 u96 96),Z1018,Z1018⟩,⟨(R (R Z1629 u16 16) u64 64),Z5354,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2522,(R (R Z6822 u24 24) u44 44),Z2522,Z2522⟩⟩,⟨⟨Z292,Z3672,Z292,Z292⟩,⟨Z1148,(R (R Z4773 u72 72) u96 96),Z1148,Z1148⟩,⟨Z1859,Z5517,Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R Z7121 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z517 12),Z3877,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1341,(R (R Z4884 u72 72) u106 106),Z1341,Z1341⟩,⟨Z2043,(R (R Z5656 u96 96) u106 106),Z2043,Z2043⟩,⟨Z2840,Z7584,Z2840,Z2840⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4245,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5188,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2301 45),Z5807,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u127 Z3044 127),(R Z7748 u44 44),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,(R Z4547 u96 96),Z1036,Z1036⟩,⟨Z1736,(R Z5401 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z6842,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3761,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1181,(R Z4804 u72 72),Z1181,Z1181⟩,⟨(R u109 Z1906 109),Z5546,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2751,Z7312,Z2751,Z2751⟩⟩,⟨⟨(R Z561 u76 76),(R Z4003 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1359,Z5084,Z1359,Z1359⟩,⟨(R Z2082 u72 72),(R Z5691 u106 106),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u128 Z2877 128),(R Z7644 u24 24),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z921,(R Z4326 u96 96),Z921,Z921⟩,⟨(R u29 Z1474 29),Z5229,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),(R Z6002 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3180 u64 64),(R Z7821 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z968,Z4422,Z968,Z968⟩,⟨(R u29 Z1505 29),(R Z5264 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6543 u44 44),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3577,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1102,(R Z4655 u106 106),Z1102,Z1102⟩,⟨(R u103 Z1808 103),(R Z5455 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z6960,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4833 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z1966,(R Z5598 u96 96),Z1966,Z1966⟩,⟨Z2779,(R Z7506 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R Z692 u16 16),Z4134,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1395,(R Z5127 u96 96),Z1395,Z1395⟩,⟨(R Z2212 u44 44),(R (R Z5734 u96 96) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z2949 60),Z7688,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3393,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z997,Z4463,Z997,Z997⟩,⟨(R u29 Z1556 29),Z5301,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),Z6795,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z260,Z3637,Z260,Z260⟩,⟨Z1135,Z4714,Z1135,Z1135⟩,⟨(R Z1843 u44 44),(R Z5492 u106 106),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2666,(R Z7019 u44 44),Z2666,Z2666⟩⟩,⟨⟨Z491,Z3859,Z491,Z491⟩,⟨Z1307,(R (R Z4857 u72 72) u96 96),Z1307,Z1307⟩,⟨(R u103 Z2015 103),(R Z5632 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2819 103),(R Z7548 u44 44),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z748 u16 16),Z4190,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u12 Z1416 12),(R Z5158 u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2240 u111 111),Z5775,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2999,(R Z7716 u44 44),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3452,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1022,(R (R Z4526 u96 96) u106 106),Z1022,Z1022⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5366 u96 96) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6826 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3710,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1166,(R Z4778 u72 72),Z1166,Z1166⟩,⟨Z1863,Z5527,Z1863,Z1863⟩,⟨(R u113 Z2720 113),(R Z7203 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z3978 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1345,(R Z4890 u72 72),Z1345,Z1345⟩,⟨Z2047,(R Z5661 u96 96),Z2047,Z2047⟩,⟨Z2852,(R Z7613 u44 44),Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4254,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5201 u106 106),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2306 45),(R Z5839 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3061 60),(R Z7769 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1040,Z4568,Z1040,Z1040⟩,⟨Z1754,Z5413,Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R Z6856 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3765,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1187,(R Z4809 u72 72),Z1187,Z1187⟩,⟨Z1930,Z5554,Z1930,Z1930⟩,⟨Z2757,(R Z7341 u24 24),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z568 12),(R Z4011 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1370,(R Z5095 u106 106),Z1370,Z1370⟩,⟨(R u45 Z2096 45),Z5698,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u128 Z2883 128),(R Z7652 u24 24),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z925,(R Z4343 u106 106),Z925,Z925⟩,⟨(R u29 Z1483 29),Z5237,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),(R Z6185 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3335,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z4432,Z979,Z979⟩,⟨(R u29 Z1509 29),Z5273,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6630 u44 44),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1117 u24 24),(R Z4665 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1818,(R Z5460 u96 96),Z1818,Z1818⟩,⟨(R u60 Z2633 60),(R Z6976 u24 24),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z455,Z3827,Z455,Z455⟩,⟨(R u29 Z1255 29),(R Z4840 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R Z5603 u96 96),Z1971,Z1971⟩,⟨Z2783,Z7516,Z2783,Z2783⟩⟩,⟨⟨Z696,(R Z4147 u96 96),Z696,Z696⟩,⟨Z1402,Z5136,Z1402,Z1402⟩,⟨Z2218,(R Z5741 u96 96),Z2218,Z2218⟩,⟨(R u60 Z2960 60),Z7694,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1004,(R Z4487 u106 106),Z1004,Z1004⟩,⟨(R u93 Z1590 93),Z5322,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),(R Z6806 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z3644,Z267,Z267⟩,⟨Z1140,(R (R Z4757 u72 72) u96 96),Z1140,Z1140⟩,⟨Z1847,Z5499,Z1847,Z1847⟩,⟨(R Z2675 u124 124),Z7087,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3863,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1326,(R Z4864 u72 72),Z1326,Z1326⟩,⟨(R (R u103 Z2024 103) u111 111),Z5638,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u103 Z2823 103),(R (R Z7571 u24 24) u44 44),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z767,Z4204,Z767,Z767⟩,⟨(R u60 Z1420 60),Z5163,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5784,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3008 60),Z7723,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3458,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1026,(R Z4533 u96 96),Z1026,Z1026⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5371 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z6831,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3719,Z300,Z300⟩,⟨(R Z1171 u24 24),(R Z4787 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1867,(R Z5533 u96 96),Z1867,Z1867⟩,⟨Z2737,(R (R Z7231 u24 24) u44 44),Z2737,Z2737⟩⟩,⟨⟨Z551,(R Z3983 u72 72),Z551,Z551⟩,⟨Z1349,(R Z4899 u72 72),Z1349,Z1349⟩,⟨(R u103 Z2057 103),Z5668,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7635 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z894,(R Z4286 u106 106),Z894,Z894⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),Z5210,(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2317 109),(R Z5848 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7797 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3512,Z141,Z141⟩,⟨(R u29 Z1050 29),Z4583,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1762 u106 106),Z5425,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2586 49),(R Z6865 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z360,Z3774,Z360,Z360⟩,⟨Z1195,(R (R Z4815 u72 72) u96 96),Z1195,Z1195⟩,⟨Z1940,(R Z5567 u106 106),Z1940,Z1940⟩,⟨Z2764,(R Z7370 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4023 u72 72) u106 106),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1381,Z5102,Z1381,Z1381⟩,⟨(R Z2133 u106 106),(R (R Z5710 u96 96) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2893,(R Z7662 u24 24),Z2893,Z2893⟩⟩,⟨⟨Z930,Z4362,Z930,Z930⟩,⟨(R u93 Z1487 93),Z5245,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z6370,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R u127 Z3246 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3304 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z941,(R Z4394 u106 106),Z941,Z941⟩,⟨(R u93 Z1496 93),Z5254,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R Z6451 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z160,Z3540,Z160,Z160⟩,⟨(R u93 Z1077 93),Z4604,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1788 u39 39),Z5439,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),Z6890,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3801,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1200,(R Z4821 u72 72),Z1200,Z1200⟩,⟨Z1948,Z5575,Z1948,Z1948⟩,⟨Z2772,(R Z7489 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4031 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1388,Z5113,Z1388,Z1388⟩,⟨(R Z2160 u44 44),(R (R Z5718 u96 96) u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2928 113),(R (R Z7669 u24 24) u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z35,Z35⟩,⟨Z985,Z4449,Z985,Z985⟩,⟨(R u93 Z1534 93),Z5281,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),Z6737,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3616,Z244,Z244⟩,⟨Z1124,Z4685,Z1124,Z1124⟩,⟨Z1825,(R Z5474 u106 106),Z1825,Z1825⟩,⟨(R u60 Z2646 60),Z6987,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u12 Z470 12),Z3832,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1281 93),(R Z4847 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z5612,Z1976,Z1976⟩,⟨Z2791,Z7540,Z2791,Z2791⟩⟩,⟨⟨(R u80 Z712 80),Z4166,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1408,(R Z5143 u96 96),Z1408,Z1408⟩,⟨Z2229,Z5756,Z2229,Z2229⟩,⟨Z2979,Z7706,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1015 u24 24),Z4507,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5347,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2518 113),(R Z6819 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z283,Z3654,Z283,Z283⟩,⟨Z1145,(R Z4766 u72 72),Z1145,Z1145⟩,⟨Z1854,Z5512,Z1854,Z1854⟩,⟨Z2681,(R Z7112 u24 24),Z2681,Z2681⟩⟩,⟨⟨(R u12 Z513 12),Z3874,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1335,(R Z4872 u72 72),Z1335,Z1335⟩,⟨Z2030,Z5648,Z2030,Z2030⟩,⟨(R u127 Z2831 127),(R Z7581 u44 44),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z4227 u106 106),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u12 Z1425 12),Z5178,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2298 45),Z5802,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u127 Z3038 127),Z7735,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1033,(R Z4538 u96 96),Z1033,Z1033⟩,⟨Z1723,Z5388,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6839,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3758,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1178,(R Z4800 u72 72),Z1178,Z1178⟩,⟨(R u45 Z1879 45),(R Z5540 u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2748,(R Z7265 u44 44),Z2748,Z2748⟩⟩,⟨⟨Z558,(R Z3998 u72 72),Z558,Z558⟩,⟨Z1356,(R Z5077 u96 96),Z1356,Z1356⟩,⟨Z2067,Z5678,Z2067,Z2067⟩,⟨(R u128 Z2871 128),(R Z7640 u24 24),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z907,Z4314,Z907,Z907⟩,⟨(R u29 Z1471 29),Z5218,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z5978,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7809,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,Z4404,Z960,Z960⟩,⟨(R u29 Z1502 29),(R (R Z5261 u96 96) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6467 u24 24) u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3572,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1091,Z4616,Z1091,Z1091⟩,⟨(R u103 Z1797 103),Z5449,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2605 113),(R Z6925 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z429,Z3818,Z429,Z429⟩,⟨Z1240,(R Z4829 u72 72),Z1240,Z1240⟩,⟨Z1960,Z5588,Z1960,Z1960⟩,⟨Z2776,(R Z7501 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4043 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1392,Z5122,Z1392,Z1392⟩,⟨Z2209,(R Z5723 u96 96),Z2209,Z2209⟩,⟨(R Z2942 u125 125),(R Z7675 u24 24),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,Z4454,Z991,Z991⟩,⟨Z1553,(R Z5294 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R Z6772 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z251,Z3620,Z251,Z251⟩,⟨Z1131,Z4702,Z1131,Z1131⟩,⟨Z1834,(R Z5488 u106 106),Z1834,Z1834⟩,⟨Z2660,(R Z7016 u44 44),Z2660,Z2660⟩⟩,⟨⟨(R u12 Z475 12),Z3855,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1293 93),(R (R Z4853 u72 72) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2009 103),Z5620,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2813 u39 39) u63 63),Z7544,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R Z745 u16 16),Z4176,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1412,Z5152,Z1412,Z1412⟩,⟨(R Z2236 u111 111),(R Z5770 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7713 u44 44),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3437,Z87,Z87⟩,⟨Z1019,(R Z4519 u96 96),Z1019,Z1019⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5358,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6823 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z293,Z3675,Z293,Z293⟩,⟨Z1160,(R Z4774 u72 72),Z1160,Z1160⟩,⟨Z1860,Z5519,Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R Z7145 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3878,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1342,(R (R Z4885 u72 72) u106 106),Z1342,Z1342⟩,⟨Z2044,(R Z5657 u96 96),Z2044,Z2044⟩,⟨Z2841,Z7585,Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4246,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u12 Z1430 12),Z5193,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2302 45),Z5809,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3049 u124 124),(R Z7749 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1037,(R Z4548 u96 96),Z1037,Z1037⟩,⟨Z1737,Z5406,Z1737,Z1737⟩,⟨(R u113 Z2557 113),Z6848,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,Z3762,Z343,Z343⟩,⟨Z1183,(R (R Z4806 u72 72) u106 106),Z1183,Z1183⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5547,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2753,(R Z7320 u24 24),Z2753,Z2753⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4006 u72 72) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1360,Z5086,Z1360,Z1360⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨Z2879,(R (R Z7645 u24 24) u44 44),Z2879,Z2879⟩⟩,⟨⟨Z922,(R Z4327 u96 96),Z922,Z922⟩,⟨(R u29 Z1475 29),Z5230,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2334 45),Z6006,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3181 u64 64),(R Z7823 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z4426 u96 96),Z969,Z969⟩,⟨(R u29 Z1506 29),(R Z5266 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6601 u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3578,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1113,(R Z4656 u106 106),Z1113,Z1113⟩,⟨(R u103 Z1809 103),(R (R Z5457 u96 96) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R Z6971 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3824,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z4836 u72 72),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨Z1967,(R Z5599 u96 96),Z1967,Z1967⟩,⟨Z2780,(R Z7509 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R Z693 u16 16),Z4138,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1396,Z5128,Z1396,Z1396⟩,⟨(R Z2213 u44 44),(R (R Z5736 u96 96) u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u60 Z2950 60),Z7689,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3394,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z998,(R Z4470 u96 96),Z998,Z998⟩,⟨(R u29 Z1564 29),Z5303,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6798,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z261,Z3639,Z261,Z261⟩,⟨Z1136,Z4715,Z1136,Z1136⟩,⟨(R Z1844 u44 44),Z5494,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2667,Z7028,Z2667,Z2667⟩⟩,⟨⟨Z502,Z3860,Z502,Z502⟩,⟨Z1315,(R Z4859 u72 72),Z1315,Z1315⟩,⟨(R u103 Z2016 103),(R Z5633 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2820,(R Z7549 u44 44),Z2820,Z2820⟩⟩,⟨⟨(R u80 Z755 80),Z4194,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u60 Z1417 60),Z5159,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2241 u111 111),Z5777,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u60 Z3002 60),Z7718,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R (R Z4527 u96 96) u106 106),Z1023,Z1023⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5367 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6827 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3713,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1167,(R Z4779 u72 72),Z1167,Z1167⟩,⟨Z1864,Z5528,Z1864,Z1864⟩,⟨(R u113 Z2726 113),Z7207,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z531,(R Z3979 u72 72),Z531,Z531⟩,⟨Z1346,(R Z4892 u72 72),Z1346,Z1346⟩,⟨Z2048,Z5663,Z2048,Z2048⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7614 u44 44),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4262,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1441,Z5202,Z1441,Z1441⟩,⟨(R u45 Z2312 45),(R Z5841 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3067 60),Z7770,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1041,Z4569,Z1041,Z1041⟩,⟨(R Z1759 u106 106),Z5418,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2577 49),Z6857,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3767,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1190,(R Z4811 u72 72),Z1190,Z1190⟩,⟨Z1931,Z5555,Z1931,Z1931⟩,⟨Z2759,Z7345,Z2759,Z2759⟩⟩,⟨⟨(R u12 Z573 12),(R Z4014 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1374,Z5097,Z1374,Z1374⟩,⟨(R u109 Z2121 109),Z5700,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z2884 128),(R (R Z7653 u24 24) u44 44),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z926,Z4346,Z926,Z926⟩,⟨(R u93 Z1484 93),(R Z5240 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),(R Z6187 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3337,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,Z4434,Z980,Z980⟩,⟨(R u29 Z1510 29),Z5275,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u128 Z2478 128),(R Z6719 u24 24),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3594,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1118 u24 24),(R Z4666 u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1819,(R Z5462 u96 96),Z1819,Z1819⟩,⟨(R u60 Z2637 60),(R Z6979 u24 24),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z459,Z3828,Z459,Z459⟩,⟨(R u29 Z1260 29),(R (R Z4842 u72 72) u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1972,(R Z5604 u96 96),Z1972,Z1972⟩,⟨Z2784,Z7519,Z2784,Z2784⟩⟩,⟨⟨(R u80 Z708 80),(R Z4148 u96 96),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1403,(R Z5138 u96 96),Z1403,Z1403⟩,⟨Z2219,(R Z5743 u96 96),Z2219,Z2219⟩,⟨(R u60 Z2961 60),Z7697,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3403,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1005,Z4493,Z1005,Z1005⟩,⟨(R u93 Z1591 93),(R Z5329 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),Z6807,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z270,Z3645,Z270,Z270⟩,⟨Z1141,(R Z4759 u72 72),Z1141,Z1141⟩,⟨Z1848,Z5501,Z1848,Z1848⟩,⟨(R Z2676 u124 124),Z7099,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3864,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1327,(R Z4866 u72 72),Z1327,Z1327⟩,⟨(R (R u103 Z2025 103) u111 111),Z5639,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z7572 u24 24),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R Z776 u111 111),Z4206,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u12 Z1421 12),(R Z5172 u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5796 u106 106),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3009 60),Z7724,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1027,(R Z4534 u96 96),Z1027,Z1027⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5377,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6832 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z303,Z3733,Z303,Z303⟩,⟨(R Z1172 u24 24),(R (R Z4788 u72 72) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1868,(R (R Z5535 u96 96) u106 106),Z1868,Z1868⟩,⟨Z2738,(R Z7235 u24 24),Z2738,Z2738⟩⟩,⟨⟨Z554,(R Z3986 u72 72),Z554,Z554⟩,⟨Z1350,(R Z5062 u96 96),Z1350,Z1350⟩,⟨(R u103 Z2058 103),Z5670,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2867,(R (R Z7636 u24 24) u44 44),Z2867,Z2867⟩⟩,⟨⟨Z900,(R Z4287 u106 106),Z900,Z900⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R Z5211 u96 96),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2322 109),Z5853,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7798 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3528,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u29 Z1056 29),Z4584,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1763 u106 106),Z5426,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2587 49),(R Z6866 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z366,Z3793,Z366,Z366⟩,⟨Z1196,(R Z4816 u72 72),Z1196,Z1196⟩,⟨Z1943,(R Z5568 u106 106),Z1943,Z1943⟩,⟨Z2768,(R Z7377 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4025 u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1382,(R Z5104 u96 96),Z1382,Z1382⟩,⟨Z2156,(R Z5711 u96 96),Z2156,Z2156⟩,⟨(R u49 Z2895 49),(R Z7663 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z932,(R Z4378 u96 96),Z932,Z932⟩,⟨(R u93 Z1489 93),(R Z5247 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6378,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z953,(R Z4395 u106 106),Z953,Z953⟩,⟨(R (R u93 Z1499 93) u125 125),Z5256,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2386 45),(R Z6462 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z164,Z3542,Z164,Z164⟩,⟨(R u93 Z1082 93),Z4607,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1789,Z5441,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z6894 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3810,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1228,(R Z4822 u72 72),Z1228,Z1228⟩,⟨Z1950,Z5577,Z1950,Z1950⟩,⟨Z2773,Z7490,Z2773,Z2773⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4032 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1389,(R Z5116 u96 96),Z1389,Z1389⟩,⟨Z2161,(R Z5719 u96 96),Z2161,Z2161⟩,⟨(R u113 Z2933 113),(R (R Z7670 u24 24) u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,Z4450,Z986,Z986⟩,⟨(R u93 Z1535 93),Z5283,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),(R Z6741 u44 44),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3617,Z247,Z247⟩,⟨Z1125,Z4686,Z1125,Z1125⟩,⟨Z1828,Z5475,Z1828,Z1828⟩,⟨Z2647,(R Z6994 u44 44),Z2647,Z2647⟩⟩,⟨⟨(R u12 Z471 12),Z3847,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1286 93),(R (R Z4849 u72 72) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2004 103),Z5615,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2794,Z7541,Z2794,Z2794⟩⟩,⟨⟨(R u80 Z713 80),Z4170,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1409,(R Z5144 u96 96),Z1409,Z1409⟩,⟨Z2230,Z5757,Z2230,Z2230⟩,⟨Z2990,Z7707,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1016,(R Z4514 u96 96),Z1016,Z1016⟩,⟨(R (R Z1627 u16 16) u24 24),Z5350,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2519 113),(R Z6820 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,Z3656,Z290,Z290⟩,⟨Z1146,(R Z4769 u72 72),Z1146,Z1146⟩,⟨Z1855,(R Z5514 u106 106),Z1855,Z1855⟩,⟨(R u49 Z2682 49),(R Z7115 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z515 12),Z3875,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1336,(R Z4874 u72 72),Z1336,Z1336⟩,⟨Z2041,(R Z5653 u96 96),Z2041,Z2041⟩,⟨(R u103 Z2832 103),Z7582,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z4238,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u60 Z1426 60),Z5179,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),Z5803,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u127 Z3042 127),(R Z7741 u44 44),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1034,(R Z4539 u96 96),Z1034,Z1034⟩,⟨Z1729,(R Z5398 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2554 113),Z6840,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z340,Z3759,Z340,Z340⟩,⟨Z1179,(R Z4801 u72 72),Z1179,Z1179⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5542,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2749,(R Z7273 u44 44),Z2749,Z2749⟩⟩,⟨⟨(R Z559 u76 76),(R Z3999 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1357,Z5079,Z1357,Z1357⟩,⟨Z2068,(R Z5688 u106 106),Z2068,Z2068⟩,⟨Z2873,(R Z7641 u24 24),Z2873,Z2873⟩⟩,⟨⟨Z908,Z4318,Z908,Z908⟩,⟨(R u29 Z1472 29),Z5225,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),(R Z5981 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,(R Z7819 u44 44),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,Z4407,Z962,Z962⟩,⟨(R u29 Z1503 29),(R Z5262 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6481 u24 24),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3574,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1095,(R Z4650 u106 106),Z1095,Z1095⟩,⟨(R u103 Z1798 103),Z5450,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),Z6951,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1248 u72 72) u96 96),(R (R Z4831 u72 72) u106 106),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z1962,Z5593,Z1962,Z1962⟩,⟨Z2777,(R Z7504 u24 24),Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4122,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1393,Z5123,Z1393,Z1393⟩,⟨(R Z2210 u44 44),(R (R Z5732 u96 96) u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2946,(R Z7679 u24 24),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,Z4455,Z992,Z992⟩,⟨(R u29 Z1554 29),(R Z5296 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6793,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z256,Z3632,Z256,Z256⟩,⟨Z1133,Z4703,Z1133,Z1133⟩,⟨Z1837,(R Z5489 u106 106),Z1837,Z1837⟩,⟨Z2661,(R Z7017 u44 44),Z2661,Z2661⟩⟩,⟨⟨Z478,Z3856,Z478,Z478⟩,⟨(R u93 Z1299 93),(R (R Z4854 u72 72) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2010 103),Z5621,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2816 103),(R Z7546 u44 44),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z746 u16 16),Z4182,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1413,Z5153,Z1413,Z1413⟩,⟨(R Z2237 u111 111),(R Z5772 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7714 u44 44),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3439,Z88,Z88⟩,⟨Z1020,(R Z4520 u96 96),Z1020,Z1020⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5363 u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6824 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3677,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1161,(R Z4775 u72 72),Z1161,Z1161⟩,⟨Z1861,(R Z5521 u96 96),Z1861,Z1861⟩,⟨(R u113 Z2714 113),(R Z7155 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3879,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1343,(R (R Z4887 u72 72) u106 106),Z1343,Z1343⟩,⟨Z2045,(R Z5658 u96 96),Z2045,Z2045⟩,⟨Z2843,Z7597,Z2843,Z2843⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4247,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u60 Z1431 60),(R Z5197 u96 96),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2304 45),Z5812,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3054 60),(R Z7751 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,(R Z4563 u106 106),Z1038,Z1038⟩,⟨Z1750,Z5408,Z1750,Z1750⟩,⟨(R u113 Z2558 113),(R Z6849 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3763,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1184,(R Z4807 u72 72),Z1184,Z1184⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5549,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2754,(R Z7332 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4007 u72 72) u96 96),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1368,(R Z5091 u96 96),Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z5694,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 Z2880 128),(R Z7646 u24 24),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z923,(R Z4328 u96 96),Z923,Z923⟩,⟨(R u29 Z1476 29),Z5231,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2335 45),Z6057,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3182 u64 64),(R Z7824 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R Z4427 u96 96),Z970,Z970⟩,⟨(R u29 Z1507 29),Z5268,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6602 u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z194,Z3579,Z194,Z194⟩,⟨Z1114,(R Z4658 u106 106),Z1114,Z1114⟩,⟨(R u103 Z1810 103),(R Z5458 u96 96),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2617 113),(R Z6974 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3825,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R Z4838 u72 72) u96 96),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z1968,(R (R Z5601 u96 96) u106 106),Z1968,Z1968⟩,⟨Z2781,Z7514,Z2781,Z2781⟩⟩,⟨⟨(R Z694 u16 16),Z4142,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1400,(R Z5131 u106 106),Z1400,Z1400⟩,⟨(R Z2214 u44 44),(R Z5738 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u60 Z2958 60),(R Z7690 u44 44),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3395,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R Z4471 u96 96),Z999,Z999⟩,⟨(R u29 Z1565 29),Z5305,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R Z6799 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,Z3641,Z262,Z262⟩,⟨Z1137,(R Z4752 u72 72),Z1137,Z1137⟩,⟨Z1845,Z5495,Z1845,Z1845⟩,⟨Z2670,(R Z7056 u24 24),Z2670,Z2670⟩⟩,⟨⟨(R Z506 u76 76),Z3861,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1316,(R (R Z4861 u72 72) u106 106),Z1316,Z1316⟩,⟨(R u103 Z2019 103),(R Z5634 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 (R u103 Z2821 103) 127),(R Z7567 u24 24),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R u80 Z756 80),Z4198,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1418,Z5160,Z1418,Z1418⟩,⟨Z2273,Z5779,Z2273,Z2273⟩,⟨(R u60 Z3003 60),Z7719,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1024,(R Z4529 u96 96),Z1024,Z1024⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5368 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6829,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z298,Z3715,Z298,Z298⟩,⟨(R Z1169 u24 24),(R Z4780 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1865,Z5530,Z1865,Z1865⟩,⟨(R Z2731 u125 125),(R Z7227 u24 24),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z538,(R Z3980 u72 72),Z538,Z538⟩,⟨Z1347,(R Z4894 u72 72),Z1347,Z1347⟩,⟨Z2049,(R Z5665 u106 106),Z2049,Z2049⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7633 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4270 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5204,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2314 109),(R Z5843 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7776 u44 44),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,Z4575,Z1042,Z1042⟩,⟨(R Z1760 u106 106),(R Z5420 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2578 49),(R Z6863 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z354,Z3769,Z354,Z354⟩,⟨Z1191,(R Z4813 u72 72),Z1191,Z1191⟩,⟨Z1936,Z5557,Z1936,Z1936⟩,⟨Z2762,(R Z7346 u44 44),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z579 12),(R Z4015 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1375,Z5098,Z1375,Z1375⟩,⟨(R u109 Z2122 109),Z5703,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 Z2886 128),(R Z7654 u24 24),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z927,Z4350,Z927,Z927⟩,⟨(R u93 Z1485 93),Z5242,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z6350,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 (R u127 Z3242 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3339,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z981,(R Z4442 u106 106),Z981,Z981⟩,⟨(R u93 Z1531 93),(R Z5278 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2479 80),Z6720,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1119 u24 24),(R Z4667 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1821,(R Z5466 u106 106),Z1821,Z1821⟩,⟨(R u60 Z2639 60),Z6982,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u12 Z460 12),Z3829,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1261 29),(R Z4843 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1973,(R Z5606 u96 96),Z1973,Z1973⟩,⟨Z2785,Z7523,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z709 80),Z4154,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1404,(R Z5139 u96 96),Z1404,Z1404⟩,⟨Z2223,(R Z5745 u96 96),Z2223,Z2223⟩,⟨(R u60 Z2962 60),(R Z7698 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1009,Z4494,Z1009,Z1009⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5335,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2515 113),(R Z6811 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z272,Z3647,Z272,Z272⟩,⟨Z1142,(R Z4762 u72 72),Z1142,Z1142⟩,⟨Z1850,Z5504,Z1850,Z1850⟩,⟨(R Z2678 u124 124),(R Z7107 u24 24),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z510 u106 106),Z3866,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1328,(R (R Z4869 u72 72) u106 106),Z1328,Z1328⟩,⟨(R (R u103 Z2027 103) u111 111),Z5641,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u127 Z2828 127),(R Z7575 u24 24),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4210 u96 96),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u60 Z1422 60),(R Z5173 u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5797 u106 106),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3015,Z7727,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3462,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1029,(R Z4535 u96 96),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5383 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6833,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z306,Z3735,Z306,Z306⟩,⟨(R Z1173 u24 24),(R (R Z4792 u72 72) u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1869,(R Z5536 u96 96),Z1869,Z1869⟩,⟨Z2742,Z7240,Z2742,Z2742⟩⟩,⟨⟨Z555,(R Z3990 u72 72),Z555,Z555⟩,⟨Z1353,(R Z5066 u106 106),Z1353,Z1353⟩,⟨(R u103 Z2059 103),(R Z5673 u106 106),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u128 Z2868 128),(R Z7637 u24 24),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z904,Z4294,Z904,Z904⟩,⟨(R u29 Z1468 29),Z5212,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z5855,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7799 u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3531,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u29 Z1057 29),(R Z4595 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1765,(R Z5432 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z6867 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3794,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1197,(R Z4817 u72 72),Z1197,Z1197⟩,⟨Z1945,(R Z5570 u106 106),Z1945,Z1945⟩,⟨Z2769,(R Z7378 u44 44),Z2769,Z2769⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4026 u72 72),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1383,(R Z5108 u106 106),Z1383,Z1383⟩,⟨(R Z2157 u44 44),(R Z5712 u96 96),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2902 49),(R Z7664 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z933,(R Z4379 u96 96),Z933,Z933⟩,⟨(R u93 Z1490 93),Z5248,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),(R Z6402 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R u127 Z3292 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,Z4399,Z954,Z954⟩,⟨Z1500,(R Z5258 u96 96),Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R (R Z6465 u24 24) u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z177,Z3564,Z177,Z177⟩,⟨(R u93 Z1083 93),Z4614,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1791 u39 39),(R Z5443 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),(R Z6905 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1231,(R Z4824 u72 72),Z1231,Z1231⟩,⟨Z1956,Z5579,Z1956,Z1956⟩,⟨Z2774,Z7493,Z2774,Z2774⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4035 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1390,Z5118,Z1390,Z1390⟩,⟨(R Z2162 u44 44),(R Z5720 u96 96),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2934 113),(R (R Z7671 u24 24) u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,Z4451,Z988,Z988⟩,⟨(R u93 Z1536 93),(R Z5292 u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2493 49),(R Z6757 u44 44),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z249,Z3618,Z249,Z249⟩,⟨Z1127,Z4687,Z1127,Z1127⟩,⟨Z1830,Z5476,Z1830,Z1830⟩,⟨(R u60 Z2648 60),(R Z7009 u44 44),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u12 Z472 12),Z3848,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1287 93),(R (R Z4850 u72 72) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2006 103),(R Z5618 u106 106),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R Z2808 u39 39) u63 63),Z7542,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z722,Z4172,Z722,Z722⟩,⟨Z1410,(R Z5146 u96 96),Z1410,Z1410⟩,⟨Z2231,Z5759,Z2231,Z2231⟩,⟨(R (R Z2993 u106 106) u124 124),Z7708,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1017,(R Z4515 u96 96),Z1017,Z1017⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5352 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6821 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z291,Z3660,Z291,Z291⟩,⟨Z1147,(R Z4772 u72 72),Z1147,Z1147⟩,⟨Z1858,Z5516,Z1858,Z1858⟩,⟨Z2705,Z7120,Z2705,Z2705⟩⟩,⟨⟨(R u12 Z516 12),Z3876,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1337,(R (R Z4883 u72 72) u106 106),Z1337,Z1337⟩,⟨Z2042,(R Z5654 u96 96),Z2042,Z2042⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7583,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z4239,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u12 Z1427 12),Z5181,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2300 45),Z5805,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u127 Z3043 127),Z7742,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1035,(R Z4546 u96 96),Z1035,Z1035⟩,⟨Z1735,(R Z5399 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2555 113),(R Z6841 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3760,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1180,(R (R Z4802 u72 72) u96 96),Z1180,Z1180⟩,⟨(R u109 Z1905 109),(R Z5544 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,(R Z7275 u44 44),Z2750,Z2750⟩⟩,⟨⟨(R Z560 u76 76),(R Z4002 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1358,(R Z5081 u106 106),Z1358,Z1358⟩,⟨Z2070,(R Z5689 u106 106),Z2070,Z2070⟩,⟨(R u128 Z2875 128),(R Z7643 u24 24),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z920,Z4322,Z920,Z920⟩,⟨(R u29 Z1473 29),(R Z5228 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),(R Z5982 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3179 u64 64),(R Z7820 u44 44),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z4414,Z967,Z967⟩,⟨(R u29 Z1504 29),(R Z5263 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6541 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z191 u76 76),Z3575,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1101,(R Z4654 u106 106),Z1101,Z1101⟩,⟨Z1800,(R Z5454 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R Z6959 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3821,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1249 u96 96),(R Z4832 u72 72),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨Z1963,Z5594,Z1963,Z1963⟩,⟨Z2778,(R (R Z7505 u24 24) u44 44),Z2778,Z2778⟩⟩,⟨⟨Z671,Z4126,Z671,Z671⟩,⟨Z1394,Z5125,Z1394,Z1394⟩,⟨(R Z2211 u44 44),(R (R Z5733 u96 96) u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z2947 60),(R Z7682 u24 24),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,Z4462,Z993,Z993⟩,⟨(R u29 Z1555 29),Z5299,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),(R Z6794 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z259,Z3633,Z259,Z259⟩,⟨Z1134,Z4704,Z1134,Z1134⟩,⟨(R Z1839 u44 44),(R Z5490 u106 106),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2664,(R Z7018 u44 44),Z2664,Z2664⟩⟩,⟨⟨Z484,Z3858,Z484,Z484⟩,⟨Z1304,(R (R Z4855 u72 72) u96 96),Z1304,Z1304⟩,⟨(R u103 Z2013 103),Z5623,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2817,(R Z7547 u44 44),Z2817,Z2817⟩⟩,⟨⟨(R Z747 u16 16),Z4183,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1414,Z5155,Z1414,Z1414⟩,⟨(R Z2238 u111 111),Z5774,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7715 u44 44),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3451,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1021,(R (R Z4525 u96 96) u106 106),Z1021,Z1021⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5364 u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6825 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3708,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1165,(R (R Z4777 u72 72) u106 106),Z1165,Z1165⟩,⟨Z1862,Z5522,Z1862,Z1862⟩,⟨(R u113 Z2719 113),(R Z7181 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z521 12),Z3881,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1344,(R Z4889 u72 72),Z1344,Z1344⟩,⟨Z2046,(R Z5659 u96 96),Z2046,Z2046⟩,⟨Z2846,(R Z7612 u44 44),Z2846,Z2846⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4248,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5198,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2305 45),(R Z5838 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3056 60),(R Z7752 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1039,(R Z4564 u106 106),Z1039,Z1039⟩,⟨Z1751,Z5410,Z1751,Z1751⟩,⟨Z2574,Z6850,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z345 103),Z3764,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1186,(R Z4808 u72 72),Z1186,Z1186⟩,⟨Z1924,Z5553,Z1924,Z1924⟩,⟨Z2756,(R (R Z7336 u24 24) u44 44),Z2756,Z2756⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4008 u72 72) u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1369,Z5093,Z1369,Z1369⟩,⟨(R u45 Z2095 45),Z5696,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u128 Z2881 128),(R Z7647 u24 24),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z924,(R Z4342 u106 106),Z924,Z924⟩,⟨(R u29 Z1477 29),(R Z5236 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),Z6059,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3183,(R Z7830 u44 44),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R Z4428 u96 96),Z971,Z971⟩,⟨(R u29 Z1508 29),(R Z5270 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2474 80),(R Z6603 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),(R Z4659 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1815,(R Z5459 u96 96),Z1815,Z1815⟩,⟨Z2628,(R (R Z6975 u24 24) u44 44),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z452 65),Z3826,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1254,(R Z4839 u72 72),Z1254,Z1254⟩,⟨Z1969,(R Z5602 u96 96),Z1969,Z1969⟩,⟨Z2782,(R Z7515 u44 44),Z2782,Z2782⟩⟩,⟨⟨(R Z695 u16 16),(R Z4146 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1401,Z5134,Z1401,Z1401⟩,⟨Z2217,(R Z5739 u96 96),Z2217,Z2217⟩,⟨(R u60 Z2959 60),Z7692,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3397,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1003,(R Z4486 u106 106),Z1003,Z1003⟩,⟨(R u29 Z1567 29),Z5308,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z6800,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z3642,Z263,Z263⟩,⟨Z1139,(R Z4755 u72 72),Z1139,Z1139⟩,⟨Z1846,Z5497,Z1846,Z1846⟩,⟨Z2673,Z7060,Z2673,Z2673⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3862,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1322,(R Z4863 u72 72),Z1322,Z1322⟩,⟨(R u103 Z2022 103),(R Z5636 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u127 Z2822 127),(R Z7570 u24 24),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u80 Z758 80),Z4202,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u12 Z1419 12),Z5161,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5781,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u60 Z3007 60),Z7720,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,(R Z4531 u96 96),Z1025,Z1025⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5369 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z6830,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3716,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1170 u24 24),(R Z4782 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1866,(R Z5532 u96 96),Z1866,Z1866⟩,⟨Z2734,(R Z7230 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z550,(R Z3982 u72 72),Z550,Z550⟩,⟨Z1348,(R Z4896 u72 72),Z1348,Z1348⟩,⟨Z2050,Z5667,Z2050,Z2050⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7634 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z883,Z4278,Z883,Z883⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z5206,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2315 109),(R Z5845 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7779 u44 44),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3506,Z139,Z139⟩,⟨(R u29 Z1044 29),Z4582,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,Z5421,Z1761,Z1761⟩,⟨(R u49 Z2579 49),(R Z6864 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z357,Z3773,Z357,Z357⟩,⟨Z1193,(R Z4814 u72 72),Z1193,Z1193⟩,⟨Z1937,(R Z5566 u106 106),Z1937,Z1937⟩,⟨Z2763,(R Z7355 u44 44),Z2763,Z2763⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4022 u72 72) u106 106),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1380,Z5100,Z1380,Z1380⟩,⟨(R u109 Z2128 109),(R Z5708 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2889,(R (R Z7660 u24 24) u44 44),Z2889,Z2889⟩⟩,⟨⟨Z929,Z4352,Z929,Z929⟩,⟨(R u93 Z1486 93),Z5243,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R Z6354 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R u127 Z3244 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R Z4443 u106 106),Z983,Z983⟩,⟨(R u93 Z1532 93),Z5279,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6724 u44 44),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1121 u24 24),Z4678,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1822,Z5468,Z1822,Z1822⟩,⟨(R u60 Z2643 60),Z6984,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u12 Z462 12),Z3830,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1266 29),(R Z4844 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1974,Z5608,Z1974,Z1974⟩,⟨Z2786,Z7531,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z710 80),(R Z4162 u106 106),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1406,(R (R Z5141 u96 96) u106 106),Z1406,Z1406⟩,⟨Z2224,(R Z5748 u96 96),Z2224,Z2224⟩,⟨Z2965,Z7702,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3418,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1010 u24 24),Z4498,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u93 Z1593 93),(R Z5341 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),Z6812,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z281,Z3649,Z281,Z281⟩,⟨Z1143,(R Z4763 u72 72),Z1143,Z1143⟩,⟨Z1852,(R Z5510 u96 96),Z1852,Z1852⟩,⟨(R Z2679 u124 124),(R Z7110 u24 24),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3868,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1330,(R Z4870 u72 72),Z1330,Z1330⟩,⟨(R (R u103 Z2028 103) u111 111),Z5643,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u103 Z2829 103),(R Z7576 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R Z4211 u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5174 u106 106),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5798 u106 106),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R Z3025 u63 63),Z7733,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1031,(R Z4536 u96 96),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5384,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6834,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z308,Z3737,Z308,Z308⟩,⟨Z1175,(R Z4793 u72 72),Z1175,Z1175⟩,⟨Z1870,(R Z5537 u96 96),Z1870,Z1870⟩,⟨Z2744,(R Z7241 u44 44),Z2744,Z2744⟩⟩,⟨⟨Z556,(R Z3994 u72 72),Z556,Z556⟩,⟨Z1354,Z5069,Z1354,Z1354⟩,⟨(R u103 Z2061 103),Z5675,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2869,(R Z7638 u24 24),Z2869,Z2869⟩⟩,⟨⟨Z905,Z4298,Z905,Z905⟩,⟨(R u29 Z1469 29),(R Z5215 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z5858,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7800 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3533,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u93 Z1070 93),Z4599,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1786 u39 39),Z5434,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),Z6875,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3799,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1198,(R (R Z4819 u72 72) u106 106),Z1198,Z1198⟩,⟨Z1946,Z5572,Z1946,Z1946⟩,⟨Z2770,(R Z7379 u44 44),Z2770,Z2770⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4027 u72 72),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1384,Z5109,Z1384,Z1384⟩,⟨(R Z2158 u44 44),(R Z5713 u96 96),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2921 113),(R (R Z7667 u24 24) u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z934,(R Z4380 u96 96),Z934,Z934⟩,⟨(R u93 Z1493 93),(R Z5251 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6426,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 (R u127 Z3293 127) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35428 ok35428)
