import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s40245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926084087873) (lf 127555697705016) (lf 57349)) (node (lf 99517413499013) (lf 6715425574329711493144) (lf 99517413499013) (lf 99517413499013)) (node (lf 855787295240175770) (lf 117659958689846) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 17114603743) (lf 8559964864919107715080) (lf 17114603743) (lf 17114603743))) (node (node (lf 84122371432581) (lf 3424565) (lf 882795695508586532) (lf 84122371432581)) (node (lf 95119232770189) (lf 6715425577628246376478) (lf 95119232770189) (lf 95119232770189)) (node (lf 56630687899719) (lf 139654083887216) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798631) (lf 936823497874341896) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175854089) (lf 3277173) (lf 972874285125926960) (lf 26939175854089)) (node (lf 7583703085) (lf 7896026213243641315372) (lf 7583703085) (lf 7583703085)) (node (lf 51132458639373) (lf 828747553519894548) (lf 51132458639373) (lf 51132458639373)) (node (lf 140203907735783) (lf 972855593428254734) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118207768879239) (lf 98965710602256) (lf 1044943973791891526) (lf 118207768879239)) (node (lf 1499191) (lf 112161863598126) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 936845489918836784) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662517) (lf 130851950936086) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 129755660517446) (lf 1409392645)) (node (lf 126456052433063) (lf 105563317338136) (lf 126456052433063) (lf 126456052433063)) (node (lf 4362592303) (lf 7896125303430559924288) (lf 4362592303) (lf 4362592303)) (node (lf 123709890961617) (lf 6125057697579801018376) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624270987) (lf 3547567) (lf 8560081975002093977638) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 9371765731446508404766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 40136939708425) (lf 828747552714588168) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145191) (lf 6789068428839538032652) (lf 16175145191) (lf 16175145191))) (node (node (lf 97316510998665) (lf 3473791) (lf 8560226100085774745656) (lf 97316510998665)) (node (lf 132503030833297) (lf 112161729380396) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707800064226900869260) (lf 972862741730230294) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 70926084202601) (lf 135249863294996) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 31337759301641) (lf 7527172381168909221904) (lf 9076843038133824847960) (lf 31337759301641)) (node (lf 135802102669463) (lf 100067638165556) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348761) (lf 936856485035114564) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783975) (lf 7305739397988488773654) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7231862348606289805445) (lf 3178773) (lf 129757942218856) (lf 7231862348606289805445)) (node (lf 7046832165) (lf 117657945423896) (lf 7046832165) (lf 7046832165)) (node (lf 12819226783) (lf 112163608428616) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 747672313524437000) (lf 1925351) (lf 1925351))) (node (node (lf 112711552868493) (lf 3244369) (lf 1044926381605847078) (lf 112711552868493)) (node (lf 105015240155303) (lf 8855355976573503766558) (lf 105015240155303) (lf 105015240155303)) (node (lf 57730333745161) (lf 792718755963994124) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722712141) (lf 129751768203276) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161207443) (lf 9371630615761105649680) (lf 9076689904751377694788) (lf 14161207443)) (node (lf 16308953267) (lf 9371909854331165917228) (lf 16308953267) (lf 16308953267)) (node (lf 12396716465226405969936) (lf 15570526312) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 111225898279995991998988336) (lf 9076590799171296296980) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 119307280507017) (lf 131951059927056) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953558553) (lf 112162266251316) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 1071975468972752984) (lf 14564270233) (lf 14564270233)) (node (lf 16443580633) (lf 108862657576996) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 8560036937906308562980) (lf 10134610055)) (node (lf 11745452171) (lf 7527046288075924013086) (lf 11745452171) (lf 11745452171)) (node (lf 106115624272048) (lf 139651667968076) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638241477) (lf 7674728314962298044424) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387275) (lf 3195235) (lf 7674737344151785357360) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 95669054717996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311039013001) (lf 792718756098211854) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175177933) (lf 1062926486464200716) (lf 16175177933) (lf 16175177933))) (node (node (lf 1237015) (lf 94567664025616) (lf 1062957272789778500) (lf 1237015)) (node (lf 134702322573477) (lf 100067235512366) (lf 134702322573477) (lf 134702322573477)) (node (lf 1080987069898653840) (lf 1107975678689460260) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085497268139327664) (lf 8707754996888236507156) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 156136825651212) (lf 6715389545532692463640) (lf 156136825651212) (lf 156136825651212)) (node (lf 864792845495992472) (lf 9372026952319524274228) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 999920077649821850) (lf 6051198663690790535176) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 16376365244) (lf 130853024677926) (lf 16376365244) (lf 16376365244))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 12349079608) (lf 1106053)) (node (lf 125356406571173) (lf 98966247473176) (lf 125356406571173) (lf 125356406571173)) (node (lf 532541) (lf 131953610063926) (lf 532541) (lf 532541)) (node (lf 17114587295) (lf 96766150443016) (lf 17114587295) (lf 17114587295))) (node (node (lf 684626317392527492) (lf 3359035) (lf 891802894763343908) (lf 684626317392527492)) (node (lf 130304007577765) (lf 98966650126366) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736550504451858438) (lf 139654083887216) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257863) (lf 9076770936559321677832) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 3252619) (lf 1044931879163985968) (lf 44531361882121)) (node (lf 4362477585) (lf 7527136367765052981292) (lf 4362477585) (lf 4362477585)) (node (lf 130306155323595) (lf 1044920335634071572) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452463) (lf 7674521155976508391444) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488007) (lf 7084369458605781860368) (lf 8560262142076933308496) (lf 100615985488007)) (node (lf 65424633258007) (lf 1425454) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 1098975076504469552) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547829) (lf 7305649325995941199894) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 118761215164496) (lf 4630683653)) (node (lf 3288653861) (lf 9371810764144247308312) (lf 3288653861) (lf 3288653861)) (node (lf 4228309023) (lf 117660629778496) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 8560027915313891016712) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 3020005387) (lf 3260741) (lf 7674674288259443916838) (lf 3020005387)) (node (lf 26941189316623) (lf 105563719991326) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745223) (lf 972862740790706184) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175145161) (lf 7969660049559096819724) (lf 16175145161) (lf 16175145161))) (node (node (lf 792713258540826760) (lf 5829855753602429288464) (lf 9076770962947600744504) (lf 792713258540826760)) (node (lf 1080961229026328720) (lf 8855355984270085161004) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1712209) (lf 1107970730551590934) (lf 1712209) (lf 1712209)) (node (lf 70926084202545) (lf 8560027921910960783380) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 48929945329673) (lf 8855337954478412857360) (lf 1071975467160813656) (lf 48929945329673)) (node (lf 135801968320663) (lf 7527136372163099492404) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549291054346977304) (lf 1107993270875504708) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16577781943) (lf 7305793441184017317910) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 3277079) (lf 130857722298476) (lf 2617319431)) (node (lf 3825606665) (lf 117657945423896) (lf 3825606665) (lf 3825606665)) (node (lf 1581121) (lf 117661166649416) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 7674638242969750470664) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 3277145) (lf 7969822198936891752496) (lf 7527046280383705464964)) (node (lf 131404458762415) (lf 131951999451166) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035271) (lf 936833944040112140) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429734148749316948012) (lf 6493992581253686394892) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 3556941843) (lf 7084261372214724771856) (lf 9076734940747651481668) (lf 3556941843)) (node (lf 31339638579237) (lf 7084360467899201519662) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579145) (lf 16510050422) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 7674674278363839266836) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119309428007049) (lf 6420178589958019465240) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825639449) (lf 1474612) (lf 3825639449) (lf 3825639449)) (node (lf 778315) (lf 1108013062084804712) (lf 778315) (lf 778315)) (node (lf 135256306680024) (lf 129753378816036) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 7969786163542802956324) (lf 13355901063)) (node (lf 26941055131661) (lf 8855211861385427648542) (lf 26941055131661) (lf 26941055131661)) (node (lf 1459208065542299652) (lf 139651667968076) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15906676901) (lf 9076680864566774104072) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 3211625) (lf 8781541988576371720240) (lf 96217938911371)) (node (lf 3288719405) (lf 9371729710346070769708) (lf 3288719405) (lf 3288719405)) (node (lf 7969930299079227113608) (lf 936833944174329870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676909) (lf 91268994875406) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832447000599) (lf 6641611572038928285712) (lf 9002947965552190685254) (lf 47832447000599)) (node (lf 134702591025317) (lf 7379562416274619760686) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 828753601303609382) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 8560262109091584475156) (lf 16443662547) (lf 16443662547))) (node (node (lf 1288081174635470870) (lf 94568200896536) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 417835) (lf 105565330604086) (lf 417835) (lf 417835)) (node (lf 761933) (lf 7305577260705321746440) (lf 761933) (lf 761933)) (node (lf 70927023792239) (lf 108863462883376) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 127556503011396) (lf 1204359)) (node (lf 1368103) (lf 7379517368183718068248) (lf 1368103) (lf 1368103)) (node (lf 12953559221) (lf 9372026953419035902006) (lf 12953559221) (lf 12953559221)) (node (lf 70925010280529) (lf 114358336749576) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 900803498022609030) (lf 3506491) (lf 972867688056160292) (lf 900803498022609030)) (node (lf 103915460010125) (lf 9371756724247253647390) (lf 103915460010125) (lf 103915460010125)) (node (lf 117661167575174) (lf 698134917183275016) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040911015) (lf 9076842994153359736840) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389073414974177288) (lf 3449251) (lf 7305793459875714990136) (lf 10035389073414974177288)) (node (lf 106114751783085) (lf 8855301941074556616748) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323589) (lf 10403102742) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788374702) (lf 101165002326036) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7896026205551489900690) (lf 100065222246416) (lf 9076843033735778336848) (lf 7896026205551489900690)) (node (lf 93696104730989123407855638) (lf 117659421818926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 891813891691561016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798732086116386390102) (lf 6789149499130388987926) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 134154378182736) (lf 11074084997)) (node (lf 3825606695) (lf 8265042148516679974936) (lf 3825606695) (lf 3825606695)) (node (lf 8523341855) (lf 123158187999296) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 6494001586253917896712) (lf 876645) (lf 876645))) (node (node (lf 3020005381) (lf 3211591) (lf 7969876236634862157862) (lf 3020005381)) (node (lf 91276186993368266130636814) (lf 7527172388865490616350) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729796874309) (lf 1107970729612066824) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 90169349013516) (lf 16040960235) (lf 16040960235))) (node (node (lf 936845489248256136) (lf 6715299469142098378768) (lf 1062950675720011832) (lf 936845489248256136)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 11141341222) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 7305658332095684329492) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573011789929414664) (lf 8265060158517142978576) (lf 1071986462277091436) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 8265006135112823734324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 1044943975603830854) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805189939383) (lf 8560181045397803286550) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 135255903092846) (lf 4764852231)) (node (lf 10920940896786848186376) (lf 8855401009271242670104) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 11806492703664705601584) (lf 117661166649416) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7047258149) (lf 9076590792574226530312) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3318163) (lf 828759097049808944) (lf 1171471)) (node (lf 131403384971407) (lf 139648580960286) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147913) (lf 1098963530625744908) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873101) (lf 8560081960708442816524) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516071190675) (lf 8855148803294062952464) (lf 8781623064364780814404) (lf 99516071190675)) (node (lf 64325255864341) (lf 98967723868206) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579089) (lf 792723704772952100) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 7305793440084505690132) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822186296669536392) (lf 7526983234382605828120) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416639157) (lf 139650057355316) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 135250333139062) (lf 1810635) (lf 1810635)) (node (lf 135255501242552) (lf 11006902308) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1677860873) (lf 3391789) (lf 7305739405685070168100) (lf 1677860873)) (node (lf 59926403915789) (lf 7084333437505344225310) (lf 59926403915789) (lf 59926403915789)) (node (lf 125907840344261) (lf 9372026965513663807564) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 8560181037701221892104) (lf 1892455) (lf 1892455))) (node (node (lf 783705509597364358) (lf 3244397) (lf 8560226095687728234544) (lf 783705509597364358)) (node (lf 4362477615) (lf 98967589650476) (lf 4362477615) (lf 4362477615)) (node (lf 8560262142083443753096) (lf 1098963530759962638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 130851414065166) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 95667175669776) (lf 8707836089169320017990) (lf 84023517546404981246148614)) (node (lf 134702859460757) (lf 7896071250339426730030) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254343) (lf 972868789379727398) (lf 65426915254343) (lf 65426915254343)) (node (lf 1108019665060905138) (lf 90170020102166) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 999886538786652302) (lf 6641611576436974796824) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548459) (lf 7896107283534492270646) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 666607520231620616) (lf 1826911) (lf 1826911)) (node (lf 140204243271902) (lf 129754184122416) (lf 140204243271902) (lf 140204243271902))))) (node (node (node (node (lf 872488965) (lf 3514795) (lf 13154385988) (lf 872488965)) (node (lf 127005875364007) (lf 7896026202248525037592) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548469) (lf 7896107289032050409536) (lf 1548469) (lf 1548469)) (node (lf 12987084341976450695248) (lf 130851011411976) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 5033287691) (lf 3408193) (lf 6789194543922755797030) (lf 5033287691)) (node (lf 8707709976289488486564) (lf 100066161770526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 10402988040) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 5534689831825006821388) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059469) (lf 3359103) (lf 882806690624864312) (lf 114908697059469)) (node (lf 132504104607919) (lf 109962706092076) (lf 132504104607919) (lf 132504104607919)) (node (lf 121509793800333) (lf 792718756635082774) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946281) (lf 118757188632596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 105562780467216) (lf 1071971069114302544) (lf 1253401)) (node (lf 105015777091751) (lf 9371909855430677545006) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 1071957876786708536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113039213249465437307715638) (lf 7674638250666331865110) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 13221601413) (lf 3440913) (lf 129756868477016) (lf 13221601413)) (node (lf 7046897703) (lf 7896125281440327368728) (lf 7046897703) (lf 7046897703)) (node (lf 17114341567) (lf 9371909865326282195008) (lf 17114341567) (lf 17114341567)) (node (lf 1594336947366314084) (lf 7969741112153366380552) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 112709673787531) (lf 3342663) (lf 8560262118987189125158) (lf 112709673787531)) (node (lf 91277957943850287122137102) (lf 9371846796239801221150) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259970569) (lf 698140415009931276) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 108861046964236) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 83572547584016) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 12282405043) (lf 123156845821996) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 13288824902) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084153425) (lf 7305703368091958116372) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 84122774184073) (lf 117657408552976) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558581) (lf 109963242962996) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384921) (lf 972891879123910736) (lf 14564384921) (lf 14564384921)) (node (lf 16577896633) (lf 91270471270436) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 16509829238) (lf 9597689991)) (node (lf 7181017131) (lf 6641602572536254922782) (lf 7181017131) (lf 7181017131)) (node (lf 869299194305118384) (lf 8265105225299742343240) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564517) (lf 7674674271766769500168) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961376916589078724614) (lf 3473761) (lf 8560172052492199690288) (lf 9961376916589078724614)) (node (lf 131404458745999) (lf 6641611587432091074604) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107668906181) (lf 698140415144149006) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307900154029) (lf 8781587004781436207116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 98966248267922) (lf 6715389541134645952528) (lf 8781695121958818873412) (lf 98966248267922)) (node (lf 93091568025198314593337364) (lf 7084369475098456277038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353681) (lf 972867689868099620) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 9076680871163843870740) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269907) (lf 8855148807692109463576) (lf 1269907) (lf 1269907)) (node (lf 106115288703129) (lf 139650057355316) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 6789032397843495747592) (lf 1826971) (lf 1826971)) (node (lf 16443613373) (lf 108862791794726) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 79791760533807327459983364) (lf 3522861) (lf 828752499980042276) (lf 79791760533807327459983364)) (node (lf 90673421238059478307651596) (lf 95668115193886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1026932878649892996) (lf 2080894) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047274535) (lf 891787501600555016) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 3285391) (lf 8560262124484747264048) (lf 1187857)) (node (lf 62126769446959) (lf 7084369473998944649260) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679437) (lf 10403086356) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995246) (lf 7231862345302922264590) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 87421443301511) (lf 9371729694952907980816) (lf 8707908146763358076998) (lf 87421443301511)) (node (lf 9002857885867424759956) (lf 109962840309806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 91269868027942) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1675403390463279156) (lf 108861718052886) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1351717) (lf 95667712540696) (lf 1351717) (lf 1351717)) (node (lf 1564827) (lf 7896125297933001785398) (lf 1564827) (lf 1564827)) (node (lf 8523604055) (lf 7231799291609604079624) (lf 8523604055) (lf 8523604055)) (node (lf 1148553160883421374) (lf 107764488110136) (lf 1148553160883421374) (lf 1148553160883421374)))))) (node (node (node (node (node (lf 90117) (lf 1729453183866896448) (lf 129754720993336) (lf 90117)) (node (lf 125906229502117) (lf 7084360455804573614104) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548349) (lf 131953610063926) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 9076473698983914684424) (lf 15101321375) (lf 15101321375))) (node (node (lf 110510650499205) (lf 3359031) (lf 7969885242734605287460) (lf 110510650499205)) (node (lf 130303739125925) (lf 7084360459103108497438) (lf 130303739125925) (lf 130303739125925)) (node (lf 1468229559387750471) (lf 131955757547606) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 6912794663) (lf 8560262102494514708488) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898505) (lf 3309941) (lf 8707908134668730171440) (lf 44531361898505)) (node (lf 35737416605713) (lf 8855256905078282829868) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928551661581) (lf 882790749048438804) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192058031) (lf 82473304375316) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782161559) (lf 98965710602256) (lf 8781713137456840015942) (lf 118209782161559)) (node (lf 31339772698647) (lf 7896125293534955274286) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 972874286937866288) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007269) (lf 135249997512726) (lf 2007269) (lf 2007269)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 130855172161606) (lf 2483134469)) (node (lf 126455515504774) (lf 105563317338136) (lf 126455515504774) (lf 126455515504774)) (node (lf 4362592287) (lf 8855355995265201438784) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764496) (lf 6493992579054663139336) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624500363) (lf 3178821) (lf 9076590809066900946982) (lf 13624500363)) (node (lf 1433647) (lf 7379562407478526738462) (lf 1433647) (lf 1433647)) (node (lf 48933703852103) (lf 882790748243132424) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257865) (lf 7231790286609372577804) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697043081) (lf 3506559) (lf 8781587028970692018232) (lf 114908697043081)) (node (lf 132504104607889) (lf 112161729380396) (lf 132504104607889) (lf 132504104607889)) (node (lf 8707854109071898132620) (lf 1044920335768289302) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 9933160468) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48929945346057) (lf 109960827043856) (lf 1044953869396541528) (lf 48929945346057)) (node (lf 100617327796375) (lf 100067638165556) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106505241) (lf 972885282054144068) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114783959) (lf 7674674279463350894614) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1105927) (lf 3195157) (lf 130857453863016) (lf 1105927)) (node (lf 3825508361) (lf 123155503644696) (lf 3825508361) (lf 3825508361)) (node (lf 17114325167) (lf 8855355999663247949896) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 6789194527430081380360) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835717) (lf 3490135) (lf 7231952435987167510576) (lf 112711552835717)) (node (lf 97318524477583) (lf 9371864810638310735902) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147973) (lf 828747552983023628) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722466349) (lf 130851279847436) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7748434236364146507923) (lf 6346391609265000529936) (lf 891820486949388356) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 8855446056262632734764) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078722576) (lf 15838961772) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192107241) (lf 792714906867990548) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428007063) (lf 139647641436176) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825655833) (lf 7896125296833490157620) (lf 3825655833) (lf 3825655833)) (node (lf 1008925627905540248) (lf 1098997066737025112) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443580601) (lf 114360215797796) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 8707610890496253411364) (lf 11208351879)) (node (lf 15772016811) (lf 94568603549726) (lf 15772016811) (lf 15772016811)) (node (lf 106115490054320) (lf 117661435084876) (lf 106115490054320) (lf 106115490054320)) (node (lf 15638241445) (lf 7969876220142187741192) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365063) (lf 3260771) (lf 7969885249331675054128) (lf 87420906365063)) (node (lf 8781505959783715618958) (lf 95669054717996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035209) (lf 828747553117241358) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175177901) (lf 6051198666989325418510) (lf 16175177901) (lf 16175177901))) (node (node (lf 17044108140563) (lf 94567664025616) (lf 1071964472044535876) (lf 17044108140563)) (node (lf 134702322573461) (lf 7896026214343152943150) (lf 134702322573461) (lf 134702322573461)) (node (lf 8855446076609772716176) (lf 90170356400164) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7986913395) (lf 8781541973183208931348) (lf 7986913395) (lf 7986913395))) (node (node (lf 1279072875734794252) (lf 7084324427007554584600) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 516157) (lf 7379562420672666271798) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 6493920521460625080328) (lf 1810525) (lf 1810525)) (node (lf 15839494332) (lf 135251071254566) (lf 15839494332) (lf 15839494332))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 108864805060676) (lf 1138821)) (node (lf 125355869642884) (lf 7896017195049270280216) (lf 125355869642884) (lf 125355869642884)) (node (lf 4094074925) (lf 139650191573046) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 101164197019656) (lf 1843297) (lf 1843297))) (node (node (lf 7379382255801213173892) (lf 3391803) (lf 8560262117887677497380) (lf 7379382255801213173892)) (node (lf 103915728511117) (lf 98966650126366) (lf 103915728511117) (lf 103915728511117)) (node (lf 1468229559387742214) (lf 8855446079352376918102) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15638257831) (lf 972852294893371400) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398541) (lf 3277175) (lf 8781713125362212110384) (lf 44533509398541)) (node (lf 7583834161) (lf 105564659515436) (lf 7583834161) (lf 7583834161)) (node (lf 114912724082829) (lf 1071941933398343700) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788374758) (lf 8559964871516177481748) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118209782210711) (lf 7379517363785671557136) (lf 972891877311971408) (lf 118209782210711)) (node (lf 65424633159703) (lf 117659421818926) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 1107982275759226928) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 7969732112650693017622) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 127557308317776) (lf 4630814725)) (node (lf 3825524773) (lf 7527172385566955733016) (lf 3825524773) (lf 3825524773)) (node (lf 8523341879) (lf 131954281152576) (lf 8523341879) (lf 8523341879)) (node (lf 123709958062288) (lf 8707601867903835865096) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 3020038157) (lf 3293509) (lf 7969822193439333613606) (lf 3020038157)) (node (lf 61026184060967) (lf 7896071241543333707806) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933166964745) (lf 1044920334828765192) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461640) (lf 8559955859918876213260) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 936828446616682632) (lf 6346364587667236257808) (lf 972878683172438072) (lf 936828446616682632)) (node (lf 8855301943827497320592) (lf 9371864818334892130348) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750395977) (lf 85222218530838) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 8707601874500905631764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48932092846101) (lf 9371846788543219826704) (lf 8781713156148537688168) (lf 48932092846101)) (node (lf 7010591510958326464662) (lf 105565196386356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549287205854838808) (lf 107762542444612) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16577650871) (lf 7674728322658879438870) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764803079) (lf 3326231) (lf 135255768875116) (lf 4764803079)) (node (lf 7046897713) (lf 123155503644696) (lf 7046897713) (lf 7046897713)) (node (lf 70922862534705) (lf 123158724870216) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315726437) (lf 7969786148149640167432) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891648401546) (lf 3293529) (lf 8560118009296671146032) (lf 918828891648401546)) (node (lf 131403519221903) (lf 139648580960286) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 972862741059141644) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429720636300764741676) (lf 6789140486433576091660) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3556974613) (lf 7526983229984559317008) (lf 936856483223175236) (lf 3556974613)) (node (lf 31339638579221) (lf 7379508373079091216430) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724066449) (lf 1269888) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192074417) (lf 7969822183543728963604) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 828746454143238280) (lf 6641539518842936737816) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543129) (lf 117659824472116) (lf 4362543129) (lf 4362543129)) (node (lf 12765696389844770111562) (lf 1099009161364930670) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 135256306679992) (lf 130852890460196) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13356032135) (lf 3326247) (lf 8560081973902582349860) (lf 13356032135)) (node (lf 26941055082509) (lf 9371720695450234617886) (lf 26941055082509) (lf 26941055082509)) (node (lf 11953940561512800755716) (lf 8855401037858544992332) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16443547845) (lf 882780302345797640) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 3228009) (lf 9076689893756261417008) (lf 96217938911367)) (node (lf 35737416622125) (lf 6715425585324827770924) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560226109437932765320) (lf 972862741193359374) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307497500845) (lf 96766553096206) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 30238650327059) (lf 6715398548333900709904) (lf 9076734941847163109446) (lf 30238650327059)) (node (lf 134702591025301) (lf 7527136368864564609070) (lf 134702591025301) (lf 134702591025301)) (node (lf 133055269986450) (lf 882796796832153638) (lf 133055269986450) (lf 133055269986450)) (node (lf 16443662515) (lf 8707836061681529323540) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288081174635470862) (lf 7895981166252251250712) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 11585104751533025017898) (lf 7896071254737473241142) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101305037) (lf 7674512142180183867400) (lf 15101305037) (lf 15101305037)) (node (lf 115457138711704186634616894) (lf 114361021104176) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 129755526299716) (lf 1204363)) (node (lf 3691372583) (lf 7527091320773662916632) (lf 3691372583) (lf 3691372583)) (node (lf 12953559213) (lf 7527172407557188288576) (lf 12953559213) (lf 12953559213)) (node (lf 106390194929471084095537232) (lf 118756383326216) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 900803498022609028) (lf 3522875) (lf 8707908128071660404772) (lf 900803498022609028)) (node (lf 130304812884133) (lf 7084369466302363254814) (lf 130304812884133) (lf 130304812884133)) (node (lf 126457260597382) (lf 698136016694919176) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577781959) (lf 1044909888931430408) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389090457605750796) (lf 3187075) (lf 7674728341350577111096) (lf 10035389090457605750796)) (node (lf 97318524526737) (lf 9371810775139363586092) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724033677) (lf 10067337238) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788341934) (lf 107762072190996) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7896026202252887867526) (lf 8855256889685120040976) (lf 1044949471350030416) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 131953073193006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 936849887965347896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086116386258998) (lf 7305658333195195957270) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 135253889826896) (lf 13221568645)) (node (lf 3288653833) (lf 9371846792941266337816) (lf 3288653833) (lf 3288653833)) (node (lf 12953575607) (lf 131954281152576) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 6789149491433807593480) (lf 942181) (lf 942181))) (node (node (lf 5167751181) (lf 3227975) (lf 882796795020214310) (lf 5167751181)) (node (lf 91277957943850287122169894) (lf 109961766567966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535120437257) (lf 85221279006728) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 91268860657676) (lf 15906726091) (lf 15906726091))) (node (node (lf 936845489248239752) (lf 7084234350616960499728) (lf 1098979472739041336) (lf 936845489248239752)) (node (lf 3691421747) (lf 131952938975276) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 11812429872) (lf 53331750395921) (lf 53331750395921)) (node (lf 70926084186193) (lf 747678910594203668) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10330573028832560988180) (lf 8855355968876922372112) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651826838) (lf 8855301945472603127860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 1071965573368102982) (lf 15101272279) (lf 15101272279)) (node (lf 9372058511608756486326) (lf 8560226081394077073430) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617434119) (lf 3440925) (lf 15972958318) (lf 2617434119)) (node (lf 1400875) (lf 9371909843336049639448) (lf 1400875) (lf 1400875)) (node (lf 11806492703664705568816) (lf 123158724870216) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852630117) (lf 792708309798223880) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603766799) (lf 3375457) (lf 7305793455477668479024) (lf 25840603766799)) (node (lf 105015105872015) (lf 8855401012569777553438) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311039013061) (lf 1107970729880502284) (lf 119311039013061) (lf 119311039013061)) (node (lf 132507057873069) (lf 7674674273965792755724) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190661) (lf 9371657637358869921808) (lf 9076770969544670511172) (lf 99516071190661)) (node (lf 64324987297813) (lf 7896017207143898185774) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353737) (lf 828752501791981604) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 7674728321559367811092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 972878684850667656) (lf 86871619387416) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719513) (lf 117659824472116) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 5460866824533992112136) (lf 1810587) (lf 1810587)) (node (lf 134155989614776) (lf 96768163708966) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 40133852274697) (lf 3440941) (lf 7969822192339821985828) (lf 40133852274697)) (node (lf 90671650296583557193433100) (lf 7379481342685233922078) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 112713432342661) (lf 1753174) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 8707754990291166740488) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206245908618) (lf 3309933) (lf 8707800048277673082928) (lf 783713206245908618)) (node (lf 3288719377) (lf 7896017206044386557996) (lf 3288719377) (lf 3288719377)) (node (lf 15772262603) (lf 1107970730014720014) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 135249460641806) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 87421443301523) (lf 95667175669776) (lf 8781623065464292442182) (lf 87421443301523)) (node (lf 134702322458773) (lf 8855301942174068244526) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 1044926383417786406) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 96767089967126) (lf 2007157) (lf 2007157))) (node (node (lf 999903581552459926) (lf 6715398552731947221016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548443) (lf 9371846809433940754486) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 82472499068936) (lf 6510338135) (lf 6510338135)) (node (lf 140204243271870) (lf 130853695766576) (lf 140204243271870) (lf 140204243271870))))) (node (node (node (node (lf 1409359877) (lf 3547567) (lf 114362497499206) (lf 1409359877)) (node (lf 127005338427527) (lf 8855256894083166552088) (lf 127005338427527) (lf 127005338427527)) (node (lf 1548461) (lf 9371846814931498893376) (lf 1548461) (lf 1548461)) (node (lf 12987084341976450662480) (lf 134149546344456) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 9597722763) (lf 3440961) (lf 7305703377987562766374) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 100066161770526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453701) (lf 738675560167014408) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 81373255860236) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015049) (lf 3383707) (lf 7674737348549831868472) (lf 97316511015049)) (node (lf 132503030849681) (lf 7896107278036934131756) (lf 132503030849681) (lf 132503030849681)) (node (lf 130305886822541) (lf 828747553654112278) (lf 130305886822541) (lf 130305886822541)) (node (lf 70926084202605) (lf 127553281785876) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 13745439023113) (lf 105562780467216) (lf 1098992666878574672) (lf 13745439023113)) (node (lf 105015777091735) (lf 9372026949020989390894) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 1107986673805738040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783987) (lf 7969786155846221561878) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 130856380121176) (lf 11074183301)) (node (lf 7046750217) (lf 8855355973274968883224) (lf 7046750217) (lf 7046750217)) (node (lf 12819292335) (lf 8855446067257749012544) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 8560036922513145774088) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835723) (lf 3539277) (lf 972868787567788070) (lf 112711552835723)) (node (lf 97318524510375) (lf 112160789856286) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333810761) (lf 10403020812) (lf 57730333810761) (lf 57730333810761)) (node (lf 15772246187) (lf 114358605185036) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 83572547584016) (lf 8707755023276515573828) (lf 12013707411)) (node (lf 12148170899) (lf 131952938975276) (lf 12148170899) (lf 12148170899)) (node (lf 62127843385361) (lf 13288562758) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926084153393) (lf 7674638249566820237332) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 101715094462613) (lf 123154966773776) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655861) (lf 109963242962996) (lf 3825655861) (lf 3825655861)) (node (lf 15101272265) (lf 1044949473161969744) (lf 15101272265) (lf 15101272265)) (node (lf 16577798361) (lf 96768029491236) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 6494001601647080685604) (lf 10134560903)) (node (lf 11745468587) (lf 6715389548831227346974) (lf 11745468587) (lf 11745468587)) (node (lf 869299194305118384) (lf 1671244) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778560549) (lf 7969822176946659196936) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448974183116652550) (lf 3490145) (lf 8707746005082144538672) (lf 9961448974183116652550)) (node (lf 7010555477762724118670) (lf 6715398563727063498796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119310502109321) (lf 10403037198) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177957) (lf 9076734909961325903884) (lf 16175177957) (lf 16175177957))) (node (node (lf 810731505810817156) (lf 7084324422609508073488) (lf 9076843027138708570180) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 7379517380278345973806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1080987069898653896) (lf 972867687720615972) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8892402629997261095088) (lf 7674737328758622568468) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269899) (lf 9371657641756916432920) (lf 1269899) (lf 1269899)) (node (lf 12953526453) (lf 8855401024664405458996) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 7969624018563054534664) (lf 1728715) (lf 1728715)) (node (lf 16443482301) (lf 114360350015526) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 84122371432583) (lf 3359023) (lf 7305793448880598712356) (lf 84122371432583)) (node (lf 90673421238059478307602444) (lf 7895990176750040891422) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 125357748953220) (lf 123159664394326) (lf 125357748953220) (lf 125357748953220)) (node (lf 7986864231) (lf 7969930263337716285448) (lf 7986864231) (lf 7986864231))) (node (node (lf 9346855575561) (lf 3342703) (lf 8707836077074692112432) (lf 9346855575561)) (node (lf 62125695688721) (lf 7527091331768779194412) (lf 62125695688721) (lf 62125695688721)) (node (lf 59928820162629) (lf 738675560972320788) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538450182190) (lf 7305649321597894688782) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 100615985504407) (lf 6715425569931664982032) (lf 8781695123058330501190) (lf 100615985504407)) (node (lf 9002839869819446395028) (lf 109962840309806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 828759098861748272) (lf 119311441748167) (lf 119311441748167)) (node (lf 204517015322676) (lf 114359276273686) (lf 204517015322676) (lf 204517015322676))) (node (node (lf 3557138469) (lf 95667712540696) (lf 3557138469) (lf 3557138469)) (node (lf 1466539) (lf 8855355989767643299894) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 7305586267904576503816) (lf 6376054815) (lf 6376054815)) (node (lf 70927023743073) (lf 108863999754296) (lf 70927023743073) (lf 70927023743073)))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 130854232637496) (lf 90119)) (node (lf 125905692565637) (lf 7527082313574408159256) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575925) (lf 139650191573046) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 90169080578056) (lf 17114587351) (lf 17114587351))) (node (node (lf 110511187370117) (lf 3408183) (lf 8560181053094384680996) (lf 110511187370117)) (node (lf 103915728511141) (lf 7379508364282998194206) (lf 103915728511141) (lf 103915728511141)) (node (lf 1468220762355195910) (lf 139652339056726) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040927463) (lf 8707836055084459556872) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398543) (lf 3211639) (lf 8781695110963702595632) (lf 44533509398543)) (node (lf 62126769446957) (lf 9371765739143089799212) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114947084) (lf 891797948303196180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 6051207677487115059220) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488019) (lf 8855247882485865283600) (lf 1062958372301406278) (lf 100615985488019)) (node (lf 65424767508519) (lf 8855355985369596788782) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 1044931880975925296) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 10067378198) (lf 2007221) (lf 2007221)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 135253218738246) (lf 4630618117)) (node (lf 126456052375686) (lf 7896071238244798824472) (lf 126456052375686) (lf 126456052375686)) (node (lf 8523358271) (lf 9371864829330008408128) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714764496) (lf 6789140484234552836104) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 792724802472640550) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 7527136360068471586846) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874311) (lf 891797947497889800) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145189) (lf 7305577262904345001996) (lf 16175145189) (lf 16175145189))) (node (node (lf 114910844559501) (lf 3539327) (lf 936849886153408568) (lf 114910844559501)) (node (lf 864788446912544912) (lf 7896125292435443646508) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854107422429315212) (lf 1071941933532561430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913457) (lf 6789140490831622602772) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48932092846103) (lf 109960827043856) (lf 8781713147352444665944) (lf 48932092846103)) (node (lf 135801968418967) (lf 7896026217641687826484) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287234073) (lf 1044942876092203076) (lf 53332287234073) (lf 53332287234073)) (node (lf 17114783927) (lf 7969822184643240591382) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1006706695) (lf 3277077) (lf 135255500439656) (lf 1006706695)) (node (lf 7046897701) (lf 131951596797976) (lf 7046897701) (lf 7046897701)) (node (lf 17114325151) (lf 9371864833728054919240) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 7231916385199915925512) (lf 1990891) (lf 1990891))) (node (node (lf 774698310208405636) (lf 3178841) (lf 7305739412282139934768) (lf 774698310208405636)) (node (lf 131403519221927) (lf 1294366) (lf 131403519221927) (lf 131403519221927)) (node (lf 110514274869385) (lf 882790748511567884) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930162339885) (lf 135249326424076) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1220629) (lf 6641539514444890226704) (lf 7969930296323065118788) (lf 1220629)) (node (lf 1089971177462849682) (lf 9372026947921477763116) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 101553901350691461164236816) (lf 15973179502) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192107217) (lf 7231952420594004721684) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715094446217) (lf 9372026932528314974224) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543157) (lf 8855355988668131672116) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 1108004265991782488) (lf 778333) (lf 778333)) (node (lf 16443449529) (lf 118758262374436) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 747687706687225892) (lf 13355835527)) (node (lf 1053937981860438154) (lf 94568603549726) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1613893) (lf 123158993305676) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 8560172030501967134728) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387271) (lf 3309923) (lf 8560181059691454447664) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 7895990184446622285868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906121) (lf 882790748645785614) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057627309) (lf 6051207674188580175886) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 30238650343447) (lf 8855211853688846254096) (lf 7969930297422576746566) (lf 30238650343447)) (node (lf 103916265447589) (lf 8855256906177794457646) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 792724804284579878) (lf 16309215443) (lf 16309215443)) (node (lf 7986896979) (lf 8560226080294565445652) (lf 7986896979) (lf 7986896979))) (node (node (lf 1302559) (lf 7527046284777389129752) (lf 1302559) (lf 1302559)) (node (lf 499755) (lf 7527136373262611120182) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 6789068426640514777096) (lf 6510321741) (lf 6510321741)) (node (lf 134156258083004) (lf 11141120038) (lf 134156258083004) (lf 134156258083004))))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 114362363281476) (lf 1204357)) (node (lf 125356406513796) (lf 9371756720948718764056) (lf 125356406513796) (lf 125356406513796)) (node (lf 499765) (lf 8855401025763917086774) (lf 499765) (lf 499765)) (node (lf 53332690018385) (lf 107761266884616) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 900799099506311300) (lf 3440955) (lf 8781623046772594769956) (lf 900799099506311300)) (node (lf 130304812916909) (lf 7896017198347805163550) (lf 130304812916909) (lf 130304812916909)) (node (lf 127008023060679) (lf 9371954913417183887446) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 8707908112678497615880) (lf 16577847527) (lf 16577847527))) (node (node (lf 44533509398537) (lf 3309943) (lf 1062946277673500720) (lf 44533509398537)) (node (lf 7583703057) (lf 105564659515436) (lf 7583703057) (lf 7583703057)) (node (lf 112713566560397) (lf 1098963531162615828) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762366017710) (lf 90169885884436) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6715326495144419672198) (lf 7527091316375616405520) (lf 8707908152260916215888) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 131953073193006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 96767426166832) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260727) (lf 8560027923010472411158) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 129756331606096) (lf 9463472261)) (node (lf 2617548809) (lf 109961363914776) (lf 2617548809) (lf 2617548809)) (node (lf 4228243487) (lf 139650862661696) (lf 4228243487) (lf 4228243487)) (node (lf 123709823844560) (lf 9076536749378697986056) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 5167521805) (lf 3342661) (lf 8560118003799113007142) (lf 5167521805)) (node (lf 61026184060943) (lf 8855301933377975222302) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259986953) (lf 1071941932593037320) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 666609719254876172) (lf 1925227) (lf 1925227))) (node (node (lf 7674638247921714299016) (lf 6420151563962208682000) (lf 8781695115361749106744) (lf 7674638247921714299016)) (node (lf 1080969475564880016) (lf 1409068) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 62127843418185) (lf 11007123492) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084186217) (lf 8781388850795878055956) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 48932092846089) (lf 112159850332176) (lf 1062977063999078504) (lf 48932092846089)) (node (lf 9076653869361651925158) (lf 105565196386356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438467608) (lf 936857584546742342) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 135805995245751) (lf 8560172038198548529174) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1543626759) (lf 3424537) (lf 15838740588) (lf 1543626759)) (node (lf 7046832137) (lf 131951596797976) (lf 7046832137) (lf 7046832137)) (node (lf 11806208975238779568176) (lf 131954818023496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 8560081958509419560968) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891447050372) (lf 3359067) (lf 8781478938181588418608) (lf 918828891447050372)) (node (lf 96218744414351) (lf 117658348077086) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906183) (lf 1044920335097200652) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429734148748914294828) (lf 8560027917512914272268) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 3556941829) (lf 86871082516496) (lf 8560262135479863541828) (lf 3556941829)) (node (lf 31339638464533) (lf 7527082325669036064814) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 1048699) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 8560117993903508357140) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 972861642219094152) (lf 6715326495137909162008) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719541) (lf 123157382692916) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 1108016360619688046) (lf 1827037) (lf 1827037)) (node (lf 135256306548920) (lf 134151425392676) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 7305658333200028598407) (lf 3424553) (lf 792723702961012772) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 6641611579735509680158) (lf 59926672416805) (lf 59926672416805)) (node (lf 1459221259681832964) (lf 9371909871923351961676) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16443547813) (lf 7674737322161552801800) (lf 16443547813) (lf 16443547813))) (node (node (lf 6420178585566483398790) (lf 3309929) (lf 891809491833110576) (lf 6420178585566483398790)) (node (lf 26941189365777) (lf 7084360466799689891884) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560262138234951729288) (lf 1044920335231418382) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906480301) (lf 114358739402766) (lf 15906480301) (lf 15906480301))) (node (node (lf 47830836371475) (lf 7084333429808762830864) (lf 936857582734803014) (lf 47830836371475)) (node (lf 103915996881045) (lf 105564793733166) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 891803996086911014) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 972858891963138068) (lf 16577880275) (lf 16577880275))) (node (node (lf 105014031999119) (lf 8855211858086892765208) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 9371810780636921724982) (lf 1564861) (lf 1564861)) (node (lf 1843421) (lf 7969660047360073564168) (lf 1843421) (lf 1843421)) (node (lf 115457138711704186097745982) (lf 118759067680816) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 80273610948740) (lf 3326211) (lf 130855037943876) (lf 80273610948740)) (node (lf 10847144912193109417990) (lf 100065759117336) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1581245) (lf 109964048269376) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600517712) (lf 127552476479496) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3350935) (lf 8781695104366632828964) (lf 1138699)) (node (lf 130303739076749) (lf 7379517371482252951582) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575462789254) (lf 698139315229851656) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781927) (lf 78074720927756) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605734408) (lf 3219847) (lf 8560172056890246201400) (lf 10035389090457605734408)) (node (lf 132503030849709) (lf 7527172396562072010796) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323533) (lf 738675561106538518) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 108861583835156) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7896026205551489900678) (lf 9371765723749927010320) (lf 8781713142954398154832) (lf 7896026205551489900678)) (node (lf 101717107957927) (lf 139649654702126) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 972878684984377400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 8560036930209727168534) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10000375941) (lf 3326223) (lf 13959692368) (lf 10000375941)) (node (lf 7046832167) (lf 112160387203096) (lf 7046832167) (lf 7046832167)) (node (lf 12953575599) (lf 139650862661696) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 7231871349203642138632) (lf 942183) (lf 942183))) (node (node (lf 81000834017446539126980612) (lf 3260743) (lf 891803994274971686) (lf 81000834017446539126980612)) (node (lf 91277957880799342247591950) (lf 109961766567966) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57730333745221) (lf 698136016963354636) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 96766418878476) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 7379382255796850196496) (lf 7674737355146901635140) (lf 1204243)) (node (lf 3557187603) (lf 139649520484396) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418129) (lf 12349300792) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926084186161) (lf 6789194534027151147028) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10330573028832560988168) (lf 9371864802941729341456) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653868811560468630) (lf 9371810779537410097204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 1107994370387132486) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577896681) (lf 9076843001849941131286) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4764917767) (lf 3473693) (lf 135256305746036) (lf 4764917767)) (node (lf 3154485291) (lf 9372026936926361485336) (lf 3154485291) (lf 3154485291)) (node (lf 11806492703664571351088) (lf 131954818023496) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7315693637) (lf 7231952413996934955016) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603750411) (lf 3408225) (lf 7674728336952530599984) (lf 25840603750411)) (node (lf 131404458746023) (lf 9371909846634584522782) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035269) (lf 85221547442188) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726093) (lf 8560117989505461846028) (lf 15906726093) (lf 15906726093))) (node (node (lf 810731505810817156) (lf 6420241635954756255760) (lf 972885280242204740) (lf 810731505810817156)) (node (lf 93089501971846011145191444) (lf 8855247898978539700270) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085524113) (lf 882795697320525860) (lf 123709085524113) (lf 123709085524113)) (node (lf 132506789224625) (lf 7969876226739257507860) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972878684850651272) (lf 86871619387416) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953526455) (lf 123157382692916) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 5534653800828964536328) (lf 1827027) (lf 1827027)) (node (lf 1040507) (lf 101166210285606) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4899086345) (lf 3457325) (lf 8560118002699601379364) (lf 4899086345)) (node (lf 90673421238059478307651620) (lf 7527055295275178770462) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125358017413317) (lf 1835104) (lf 125358017413317) (lf 125358017413317)) (node (lf 7986815079) (lf 8781541966586139164680) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206245908614) (lf 3162479) (lf 8781587024572645507120) (lf 783713206245908614)) (node (lf 7583703087) (lf 8855247897879028072492) (lf 7583703087) (lf 7583703087)) (node (lf 13758980235) (lf 85221681659918) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324271) (lf 9530507278) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615582834835) (lf 8264925050528321617936) (lf 9076770970644182138950) (lf 100615582834835)) (node (lf 6936804533563976614036) (lf 9371810776238875213870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 1071947981182058534) (lf 65426915254295) (lf 65426915254295)) (node (lf 204517015437412) (lf 101165136543766) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 999903581552459918) (lf 7084333434206809341976) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564851) (lf 112162400469046) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 6051207670890045292552) (lf 8523620447) (lf 8523620447)) (node (lf 140204243140798) (lf 135251742343216) (lf 140204243140798) (lf 140204243140798))))) (node (node (node (node (lf 2483101701) (lf 3178761) (lf 118760544075846) (lf 2483101701)) (node (lf 127005875298439) (lf 9371765728147973521432) (lf 127005875298439) (lf 127005875298439)) (node (lf 1564735) (lf 112163071557696) (lf 1564735) (lf 1564735)) (node (lf 12987084341976316444752) (lf 135249057988616) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 13624254603) (lf 3506497) (lf 7674638259462424887334) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 7896026205547059920926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166964805) (lf 747682759421771784) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 6051198665889813790732) (lf 7584161865) (lf 7584161865))) (node (node (lf 114908697059465) (lf 3408255) (lf 7969885253729721565240) (lf 114908697059465)) (node (lf 106114751766673) (lf 8265042159511796252716) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 882790749182656534) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856946257) (lf 129752305074196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301653) (lf 8855301925681393827856) (lf 8707908156658962727000) (lf 31337759301653)) (node (lf 101717107859607) (lf 7084369478396991160372) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 101165472677944) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 8560081966206000955414) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221666949) (lf 3490065) (lf 135254426697816) (lf 13221666949)) (node (lf 3825606693) (lf 9371864807339775852568) (lf 3825606693) (lf 3825606693)) (node (lf 12819292319) (lf 9372026958916594040896) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 8707610875103090622472) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743109) (lf 3178833) (lf 8707908129171172032550) (lf 95117487743109)) (node (lf 97318524510351) (lf 112160789856286) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933703852041) (lf 738675560435449868) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071986469458493610) (lf 118756651761676) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14161191059) (lf 7895891089861657165840) (lf 8781541999571487998020) (lf 14161191059)) (node (lf 16308936883) (lf 139649520484396) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192721) (lf 13959913552) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 8560081965106489327636) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119307280507029) (lf 131951059927056) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772813337) (lf 7896107282434980642868) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622395033) (lf 1071971070926241872) (lf 123709622395033) (lf 123709622395033)) (node (lf 16577798329) (lf 101166076067876) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 6789149506826970382372) (lf 11208302727)) (node (lf 11611234443) (lf 7084324430306089467934) (lf 11611234443) (lf 11611234443)) (node (lf 106115624304824) (lf 117661435084876) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 8560117987306438590472) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448981879765196806) (lf 3514795) (lf 8781532981377116962864) (lf 9961448981879765196806)) (node (lf 8781505959783715651750) (lf 7084333445201925619756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 738675560569667598) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823949) (lf 936825696897597452) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 98966046916740) (lf 7379472327789397770256) (lf 1044942874280263748) (lf 98966046916740)) (node (lf 101716973740197) (lf 7527091332868290822190) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229187940496) (lf 1044925283906158628) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1085498367919390896) (lf 7969885233938512265236) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 156136825323532) (lf 6420241640352802766872) (lf 156136825323532) (lf 156136825323532)) (node (lf 12416622745) (lf 9371909858729212428340) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 78074452492296) (lf 1728667) (lf 1728667)) (node (lf 16376496348) (lf 118758396592166) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 110510650499207) (lf 3457327) (lf 7969876235535350530084) (lf 110510650499207)) (node (lf 97318390292645) (lf 8855220868584682405918) (lf 97318390292645) (lf 97318390292645)) (node (lf 125358017388676) (lf 131955757547606) (lf 125358017388676) (lf 125358017388676)) (node (lf 7449927751) (lf 8560226073697495678984) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175854093) (lf 3375473) (lf 8781623053369664536624) (lf 26939175854093)) (node (lf 4362477613) (lf 100067101294636) (lf 4362477613) (lf 4362477613)) (node (lf 44535388872717) (lf 747682760227078164) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 8560027918612425900046) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118208171548823) (lf 7084360451406527102992) (lf 9003056051943247773766) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 9371846805035894243374) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 882802294390292528) (lf 135804250415315) (lf 135804250415315)) (node (lf 2007283) (lf 118757322850326) (lf 2007283) (lf 2007283))) (node (node (lf 29140078338053) (lf 8855220865286147522584) (lf 29140078338053) (lf 29140078338053)) (node (lf 1466523) (lf 9371864823832450269238) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 7674521149379438624776) (lf 8523603999) (lf 8523603999)) (node (lf 70927023743041) (lf 114361557975096) (lf 70927023743041) (lf 70927023743041)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3195139) (lf 135252279214136) (lf 1161938600137375748)) (node (lf 98967590576260) (lf 98966247473176) (lf 98967590576260) (lf 98967590576260)) (node (lf 4362575917) (lf 117659958689846) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 91268592222216) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187435657) (lf 3424567) (lf 9076689887159191650340) (lf 110511187435657)) (node (lf 97318390243469) (lf 7527082316872943042590) (lf 97318390243469) (lf 97318390243469)) (node (lf 1468229558448218118) (lf 139653010145376) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16577798375) (lf 8781623031379431981064) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175837705) (lf 3228023) (lf 9076843016143592292400) (lf 26939175837705)) (node (lf 62125695672337) (lf 7379562415175108132908) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724082885) (lf 972862741596012564) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 6789077440436839301140) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118208171532435) (lf 9371756716550672252944) (lf 1071965571556163654) (lf 118208171532435)) (node (lf 65424767508503) (lf 9371864819434403758126) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 1071953478740197424) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 6125057705276382412822) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 13288603718) (lf 2483200005)) (node (lf 1035927981531652230) (lf 8855301930079440338968) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4228309039) (lf 1572928) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095064) (lf 7969732104954111623176) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1155085) (lf 3227973) (lf 7231952430489609371686) (lf 1155085)) (node (lf 61026184060971) (lf 105563719991326) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535120453641) (lf 936833943771676680) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241481) (lf 7674512144379207122956) (lf 15638241481) (lf 15638241481))) (node (node (lf 114910844559497) (lf 3244417) (lf 8781623057767711047736) (lf 114910844559497)) (node (lf 1080969475564880044) (lf 8265060173910305767468) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854109071898083468) (lf 1098963531296833558) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 70926084202577) (lf 7305649324896429572116) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 31337759285257) (lf 8265042144118633463824) (lf 1062968267906056280) (lf 31337759285257)) (node (lf 105015642742935) (lf 9371765743541136310324) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549291054346977352) (lf 1071964473856475204) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577781975) (lf 9076626829067826954262) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543577607) (lf 3162391) (lf 15570305128) (lf 1543577607)) (node (lf 7046733833) (lf 139648178307096) (lf 7046733833) (lf 7046733833)) (node (lf 9371810785588483047582) (lf 1638472) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 133056612319460) (lf 7305703361494888349704) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 918813498284261508) (lf 3211609) (lf 7674674293757002055728) (lf 918813498284261508)) (node (lf 105015240155279) (lf 117658348077086) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311039013063) (lf 891797947766325260) (lf 119311039013063) (lf 119311039013063)) (node (lf 110016382146554406048989228) (lf 9396289548) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1677893651) (lf 6715326490739862650896) (lf 8560226106682844512324) (lf 1677893651)) (node (lf 1482805) (lf 6715425586424339398702) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 16375832692) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107185) (lf 7305739396888977145876) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 119307280490633) (lf 6346391613663047041048) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953542169) (lf 9371864822732938641460) (lf 35737953542169) (lf 35737953542169)) (node (lf 761939) (lf 1071984265065775208) (lf 761939) (lf 761939)) (node (lf 15638143161) (lf 127554355527716) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 6789194542823244169252) (lf 11208417415)) (node (lf 1417261) (lf 7895981169550786134046) (lf 1417261) (lf 1417261)) (node (lf 1459221259950293061) (lf 131955086458956) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 15906676933) (lf 8781532959386884407304) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938927759) (lf 3178857) (lf 8707755012281399296048) (lf 96217938927759)) (node (lf 1450033) (lf 8855220876281263800364) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443769540) (lf 891797947900542990) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676941) (lf 90169483231246) (lf 15906676941) (lf 15906676941))) (node (node (lf 47830836387863) (lf 9371720687753653223440) (lf 8560226107782356140102) (lf 47830836387863)) (node (lf 101716973625493) (lf 9371765740242601426990) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 792724802137096230) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 936830094944108564) (lf 16577896691) (lf 16577896691))) (node (node (lf 1288081172555022350) (lf 94568200896536) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 516139) (lf 105565330604086) (lf 516139) (lf 516139)) (node (lf 794717) (lf 7231790284410349322248) (lf 794717) (lf 794717)) (node (lf 2089087) (lf 107763951239216) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 118760409858116) (lf 1138823)) (node (lf 1026919682631049348) (lf 7084369463003828371480) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 499757) (lf 9371909859828724056118) (lf 499757) (lf 499757)) (node (lf 53332555800657) (lf 108860778528776) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 900803497552822404) (lf 3473723) (lf 9076770951952484466724) (lf 900803497552822404)) (node (lf 130304007577741) (lf 8855247890182446678046) (lf 130304007577741) (lf 130304007577741)) (node (lf 126458200129735) (lf 9372026971011221946454) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040911047) (lf 8781695088973470040072) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035244958226898321416) (lf 3342711) (lf 1071953476928258096) (lf 10035244958226898321416)) (node (lf 62126769446929) (lf 7896071249239915102252) (lf 62126769446929) (lf 62126769446929)) (node (lf 130305886871693) (lf 1107970730417373204) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317913796782) (lf 96766955749396) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7895918115861830975622) (lf 100065222246416) (lf 8781695128555888640080) (lf 7895918115861830975622)) (node (lf 93696104730989123407855654) (lf 139649654702126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 882806692436803640) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975031351) (lf 9076536757075279380502) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 130855843250256) (lf 10000343173)) (node (lf 7046750245) (lf 109961363914776) (lf 7046750245) (lf 7046750245)) (node (lf 8523341871) (lf 117660629778496) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 738665114269679624) (lf 843877) (lf 843877))) (node (node (lf 42334217707533) (lf 3162439) (lf 828753599491670054) (lf 42334217707533)) (node (lf 61026049777679) (lf 9371810767442782191646) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933703852101) (lf 1098963530357309448) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976939) (lf 82472767504396) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256140) (lf 6641512492847125954576) (lf 1044936277210497080) (lf 936845489248256140)) (node (lf 1080969475564863632) (lf 117659287601196) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 44535388905489) (lf 11006861348) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695761) (lf 738671711339446292) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330428896601853558792) (lf 112159850332176) (lf 1071984263253835880) (lf 10330428896601853558792)) (node (lf 9076653869361651925142) (lf 7896071253637961613364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054346862616) (lf 972886381565771846) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 140204310192311) (lf 7674737329858134196246) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 134156391448686) (lf 2617368583)) (node (lf 7046897673) (lf 139648178307096) (lf 7046897673) (lf 7046897673)) (node (lf 11806492703664705601592) (lf 139651399532616) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 8781442887394336833544) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891648401540) (lf 3391835) (lf 9076626843361478115376) (lf 918828891648401540)) (node (lf 131403384971431) (lf 131951999451166) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502125705) (lf 1071941932861472780) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175177963) (lf 6789194529629104635916) (lf 16175177963) (lf 16175177963))) (node (node (lf 10182836929063844724740) (lf 86871082516496) (lf 8707836088069808390212) (lf 10182836929063844724740)) (node (lf 64325255864357) (lf 98967723868206) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556881) (lf 747687708499165220) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856721) (lf 828743703887020052) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 972878684850667668) (lf 7084261376612771282968) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107974297) (lf 131953475846196) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 134150821511284) (lf 1810643) (lf 1810643)) (node (lf 1108019664322756792) (lf 135250937036836) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1122313) (lf 3375405) (lf 7231952429390097743908) (lf 1122313)) (node (lf 59926672416781) (lf 6715398556030482104350) (lf 59926672416781) (lf 59926672416781)) (node (lf 1459221259950268420) (lf 8855446073854818779212) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 15369543845) (lf 7969885227341442498568) (lf 15369543845) (lf 15369543845))) (node (node (lf 711647915559436422) (lf 3195245) (lf 7969930285327948841008) (lf 711647915559436422)) (node (lf 62125695688749) (lf 98967589650476) (lf 62125695688749) (lf 62125695688749)) (node (lf 8560262142083443769480) (lf 1071941932995690510) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855504637150434525356) (lf 118756785979406) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47832447049751) (lf 7527055287578597376016) (lf 8560262136579375169606) (lf 47832447049751)) (node (lf 134702859460773) (lf 105564793733166) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587159) (lf 936839992360697894) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880243) (lf 1044916486001197076) (lf 16577880243) (lf 16577880243))) (node (node (lf 855771350710796430) (lf 9371720692151699734552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548467) (lf 109963377180726) (lf 1548467) (lf 1548467)) (node (lf 1810637) (lf 8559955857719852957704) (lf 1810637) (lf 1810637)) (node (lf 115457101795695841518534718) (lf 127555160834096) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 135253084520516) (lf 1089541)) (node (lf 100617059360903) (lf 100065759117336) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058221) (lf 109964048269376) (lf 12685058221) (lf 12685058221)) (node (lf 12987084341976450695256) (lf 129751499767816) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1006739467) (lf 3375425) (lf 9076843009546522525732) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 7527091324072197799966) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 126458200121478) (lf 698140414741495816) (lf 126458200121478) (lf 126458200121478)) (node (lf 15503777959) (lf 6051171644292049518604) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 3416479) (lf 9076680890955053170744) (lf 79724190736521)) (node (lf 106114751783057) (lf 109962706092076) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306960629957) (lf 747682760361295894) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 114359142055956) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551422750854) (lf 7527136352371890192400) (lf 1062963869859545168) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 8855401021365870575662) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 1044936279022436408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13798732086115580952630) (lf 7305703369191469744150) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 11074117765) (lf 3408145) (lf 127557845188696) (lf 11074117765)) (node (lf 3825524745) (lf 112160387203096) (lf 3825524745) (lf 3825524745)) (node (lf 12953575583) (lf 8855401031261475225664) (lf 12953575583) (lf 12953575583)) (node (lf 942187) (lf 7674593206973476683784) (lf 942187) (lf 942187))) (node (node (lf 95117487743115) (lf 3293511) (lf 8560226090190170095654) (lf 95117487743115)) (node (lf 91277957943850287122169870) (lf 7896107270340352737310) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933166948361) (lf 698139315498287116) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 101164465455116) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 7526956208386795044880) (lf 7969885260326791331908) (lf 1543675923)) (node (lf 7717953587) (lf 117659287601196) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192777) (lf 13154607172) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 7231916391796985692180) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573028832560971784) (lf 1179664) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1515577) (lf 7527172400960118521908) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 108862054072390) (lf 14564384969) (lf 14564384969)) (node (lf 16577896665) (lf 1044917585512824854) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 4765048839) (lf 3490077) (lf 16375611508) (lf 4765048839)) (node (lf 3020251147) (lf 6420241643651337650206) (lf 3020251147) (lf 3020251147)) (node (lf 106115691389105) (lf 139651399532616) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564549) (lf 7305739390291907379208) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750407) (lf 3440993) (lf 7969876242132420296752) (lf 25840603750407)) (node (lf 131403384938639) (lf 9372026940224896368670) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 698139315632504846) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 828739305840508940) (lf 15906726061) (lf 15906726061))) (node (node (lf 83572884127876) (lf 6641602564839673528336) (lf 8707908145663846449220) (lf 83572884127876)) (node (lf 93091568025198314593337380) (lf 9371756733043346669614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178546321) (lf 891802896575283236) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367919587536) (lf 8560172037099036901396) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1302683) (lf 7895918115857467949080) (lf 1302683) (lf 1302683)) (node (lf 12416639129) (lf 131953475846196) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 76974940848136) (lf 1827019) (lf 1827019)) (node (lf 16443613405) (lf 107763280150566) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 4899151881) (lf 3506477) (lf 8707691955289546227748) (lf 4899151881)) (node (lf 90673421184014633310388236) (lf 95668115193886) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112163609419908) (lf 1966192) (lf 112163609419908) (lf 112163609419908)) (node (lf 7047274567) (lf 9076689871766028861448) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 3244399) (lf 936845488106897456) (lf 783713206178758790)) (node (lf 35737416622097) (lf 9371756731943835041836) (lf 35737416622097) (lf 35737416622097)) (node (lf 128656552321162) (lf 698140415546802196) (lf 128656552321162) (lf 128656552321162)) (node (lf 69826438291503) (lf 6789140487533087719438) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118207768879251) (lf 8855220860888101011472) (lf 972886379753832518) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 7527172397661583638574) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 1107976778201088038) (lf 65426780905495) (lf 65426780905495)) (node (lf 204517015437364) (lf 107762206408726) (lf 204517015437364) (lf 204517015437364))) (node (node (lf 8191210140077751713934) (lf 7527055291976643887128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564843) (lf 112162400469046) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 6124994647185017716744) (lf 6510338079) (lf 6510338079)) (node (lf 140203706269886) (lf 11812208688) (lf 140203706269886) (lf 140203706269886))))) (node (node (node (node (lf 4630585349) (lf 3211529) (lf 127556637229126) (lf 4630585349)) (node (lf 100067236438150) (lf 7527136356769936703512) (lf 100067236438150) (lf 100067236438150)) (node (lf 4362592311) (lf 112163071557696) (lf 4362592311) (lf 4362592311)) (node (lf 123710025179345) (lf 9127854088) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11476787339) (lf 3522881) (lf 7969786164642314584102) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 8855256897381701435422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259987013) (lf 792718755695558664) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 6493920523659648335884) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 114910844559503) (lf 3441023) (lf 8560181064089500958776) (lf 114910844559503)) (node (lf 132504104607917) (lf 9371846803936382615596) (lf 132504104607917) (lf 132504104607917)) (node (lf 8117504253868195217548) (lf 891797948437413910) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946225) (lf 130851816718356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48929945346069) (lf 9371810759746200797200) (lf 8781695132953935151192) (lf 48929945346069)) (node (lf 135802102669479) (lf 7527091336166825705524) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 891820488761327684) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880247) (lf 9076590800270807924758) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221798021) (lf 3522833) (lf 14496563288) (lf 13221798021)) (node (lf 3288637449) (lf 1245208) (lf 3288637449) (lf 3288637449)) (node (lf 17114325175) (lf 112163608428616) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 9076545756577952743432) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787525) (lf 3211601) (lf 9076843010646034153510) (lf 112709673787525)) (node (lf 131403519221931) (lf 7896125284738862252062) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729796874249) (lf 747682759690207244) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 127552744914956) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 8855121781696298680336) (lf 9002902928456405270596) (lf 12013723795)) (node (lf 12282388627) (lf 8855401020266358947884) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632368042000) (lf 14496784472) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 70926083956785) (lf 8781442893991406600212) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 101715094462601) (lf 139647641436176) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543159) (lf 112162266251316) (lf 4362543159) (lf 4362543159)) (node (lf 15101272217) (lf 1044953871208480856) (lf 15101272217) (lf 15101272217)) (node (lf 16577667257) (lf 107763145932836) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 7969741127546529169444) (lf 13355786375)) (node (lf 15772000427) (lf 7379472335485979164702) (lf 15772000427) (lf 15772000427)) (node (lf 106115624304816) (lf 131955086458956) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443580645) (lf 7305793433487435923464) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365067) (lf 3539297) (lf 882802292578353200) (lf 87420906365067)) (node (lf 8781442908838841073806) (lf 7527055302971760164908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668971721) (lf 747682759824424974) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507057823917) (lf 972854493916626956) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 98966248267908) (lf 7527046280379342618640) (lf 8781713136357328388164) (lf 98966248267908)) (node (lf 99517816152213) (lf 100067235512366) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080978823225868432) (lf 1071946881670430756) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1085498367650955440) (lf 8560181044298291658772) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 156136825651220) (lf 6641602569237720039448) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953526425) (lf 8855446060660679245876) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 81372987424776) (lf 1663131) (lf 1663131)) (node (lf 16376496316) (lf 127554489745446) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 110511187370119) (lf 3391797) (lf 8560172045895129923620) (lf 110511187370119)) (node (lf 130304007577771) (lf 9371729702649489375262) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 139652339056726) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 9076734907762302648328) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898509) (lf 3482023) (lf 9076770958549554233392) (lf 44531361898509)) (node (lf 3288702993) (lf 100067101294636) (lf 3288702993) (lf 3288702993)) (node (lf 59928820162573) (lf 792718756500865044) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090799) (lf 9002749776382260445198) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615582834823) (lf 7527082309176361648144) (lf 9076843028238220197958) (lf 100615582834823)) (node (lf 9002857885867424645268) (lf 112161863598126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 891809493645049904) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662517) (lf 127553416003606) (lf 16443662517) (lf 16443662517))) (node (node (lf 10773348927599370608644) (lf 9371729699350954491928) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1400987) (lf 1490998) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 7969669054559328321544) (lf 15101321431) (lf 15101321431)) (node (lf 70927023611969) (lf 118759604551736) (lf 70927023611969) (lf 70927023611969)))))))
set_option maxRecDepth 524288 in
private def p40245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc416d4847805204dc23681711146244c423531380724c4a2c3c5870742064298dc8a5122a231c2d753198d5e1b1a98bc2c324954c561cb8400a627146c23c45198a3214342f045898b121782988c67d090d0af615e827f013e0992987c70b261b1e6c323530b80964bea940c4c30d55243e44a890e91c30a3494048ab922a238431c47998cfe4b942bb88b70f3223444864813902622aa984c7ab092d1e4e3c98078a60f1ac43775305873e0892981c6b10e1d4a5641e885a8f2f098c2004793a52a229231ac7970c6a1e4a980c01f25d14bf601e92fca5ff1a2c92752fd89b211ea97dc67f0ae2122297cc2c524954bde0e48090a5eb111430481f2a5e7482c45852f18c524bbe2eb851ca5db0a3c28d80c8a5d7191438a52e98cae11b22ccc4c5251d165e2cb85d50b3148a60359228a5cf19ac94852e58cfe15dc24452e383824b8602d808ea5bf1a4c1d9c05f09290ec61d883f507654b763fa87149067242441952db801a00240c652d98012063a424c8f910914b5e2728090a5ab0194249437f8f461e940c8437b86fe0fbc1bd52d38bfe1892904c06b241124160be86070b29160e2c1848e8f2318e43c888e1122a2412968c5cd259f10fc3fa52cd805a022400780c8832b065478881a91ffd06560d381ad1e3106460ca8011032149363d2924ca5974b2c9668fc704864002966c247049e3ef2965ce151c16091470252c9a0ae3f441a98f22a58f00dc10352c5884617dc93752c387920eec1e28a0ea5834b0478c8fff033a3df2960d2c11e22069478152c18356067c7ba52bf8aa64af62dd862aa577189c270862890eb23fc43a4879914221e2107c66f041d1c36358870ca573026c06241f587e60fb430181f4a56f273c4e583b913994ad621d83aaa56704e40c752b18ff6276a957c13902b543ce87990f50e3243c28f0c1d723c21782934c43524d118b62f5847c8c5718b42e6862a91270fac4508892923f247c443c911110d4ab6335847ca557180c31240c78136031a954c09b01dd4a9e12e8014a54b10d422c52a38d06121a950c0570911240647c8900a53f0ce4200529d807a055a94dc6910c8d15fe0a0857f0ad54a66348929780ba088a94ac915103d22be457891310394a4e008801301dd4a4626d928f806611ea902d20503fd4a36204844ea517244c4575289a5124a2c7ef82291f8d4a2e12082351f714a267dd8fef045e3f4a943c5d30bbe147a942c05b01154a0e32784b108d54a0613f8400a4ff1da42f0527d8272055a93dc1f3088a110407a527982fa181c0fb40cf8c1211143fb40cb8196002c06741138a66044a8eac43d23a949be93786168f5f18143d787f4a4ef10a40b281e8a4eb1aa42a48760a4e710e43cd87f4a4e31864937c45124db236c46e889c83e7075c0f9526b8c02499a934c25b06220b82933c4390fed118e2f787e282bf1f843f187670cca191a0acc159001a057a230c0310cda0da4106409388c60fb4230409181260024048526580b60242404c03d08ed201e0038809100d498e35b84f6a4b701a492d52618f361fd42ea8770a4bf18643f6925da38a234a8fcc31123f12136488884ca4b7163c90f525988861fe292bc66108e9495633186aaa4a748c441152518d2e088a927c39d0449493621f87f2a4971a2c11148c986821002407c80f119216aa924c03f0029145e333851708e9491e2619238a48b096c14b4843922a210a47ac91311e9204e409890299df33bc2f052438cde00fc23c524191a222aa91fc75506592196463891510c948f62b685aa898f16142638490a477132491cc689092548de09d8400a46b0054052c1db014948ce16082bb080148c647c88c890c70284077481b90c6186440d88dea4430894345869709d921669108858a45f1bc4170522d8cd21bba915c6b10e15089e11386910d2a1fe2914c6970925489e34a8224a44b04e40c652238a8e1892910c91b11a5487e3498496a43b1a5c24b521b8d2e089a90cc5eb0a8e147a90bc8a7105724244155215882a117a909c14f242322a4422c8f9108923c648488f0a41f17ac28f49279212249a906c4190fc5482e48a88a4a4131a5c1125207907a2352438c91710e1230e46e88c2a40b22ac4688866a40716ac900c8a5122a231a8ffc8a5122a23a247ec1d703b603ba3a0c8fd0e8147f612d82dca3f7190c322870a923318ec31e870a91fb246448d88fca3f3104c22c51f787b247028fac3b523e70fec17251f184b60a728f7c3f105c947b627a85e0a3d7106c37687e4a3d308bc7e751e780b2023400580eea3cb018407751d7883e475a40bc8171076044a428c899107b245c4284819903220f28f1c0eb03e947860a081f290ff226448b887ea3bf0c3c22851dd8672476e12d841708014766210841f16b5475e1998390a3ab075c0bd81f28e2719ac23d4711a37a114a07ac7110c821c4a079c0f3001e03d244fc81b113d21f647f887c90f7246c43d51d3827200528e8c1d703e9473e02c80eea39b07ac8e5c8972393246c42c51c79246218646e8860a38b246c48c51c387de0eb28e0c41108b146fe22891bd9232246c44b51bb884210241758451015622740f091b99032215a8dbc0ab03c2044c22ac851122e20da229c45507c6114a8dac5e70812077a30ec5f7084607a230dc4f30a39171630e85c50c3546ce1e0841f08a5) (ReplayFast.packedGroup 6 0x148c77cc5d70c51246e33c8683210905b648d81c9038e3be40b6908f0f824eda847c1c9005a423c77d81211f7a48d47e3508f83923ef47e382391f713e3e2bb908e9f173e2c2b88f8ea46b092c7dd51e3916a48c42d64eff887a07ba77ccfc31df24eea77ecb8b02de2d7a77dc05d01193be60b6802d274d3bde3488225002a3b9619f81429dc74eb49c34e97a3c641d482e823520cd05b648a8fc32752246c0e381c927764eb40b68e971df23b947718ef71df648d477e87c11dfe0dec1a88bbaa46b015494c416d9d623f0c48a93a91236071c9dd939b275a3efc7b88097004a13f40268c491346020403d9235156605b47e08805102a228c45c9394a77b18bc23553bba75a4ee67e0849b1f7d202e419880aa767009433b939725e612229d8c5d70c494a6601293970cee4a62843c05d23ad246e9d68fc32752246c9d8507f8ae615d4843507d9182229a48dc91b00be244483f907d0962422a9d4d3a92766071c0e492e7276f0dec5dc93b71f7948d60f885d524694ede78683511f994ed630181f0a7674eb49d493b1922a31249d7cfc11f8a15cc7b853ad80be12429d5c05f12214ea601993a7a71e4e96330847aa46b07bc0f883f507ee175c0a19234a74718240fb5387a70e3f0a9c7cfc32746017c9c753a39f8612449c753a189ea02929cfcd570bc147d621d91f4a73b13f4235539588d618bc2434915a73a016c48a800d0326063c21e9395005a00cc9d0539da72a2454016939d1f854e5602d939512222454019800d1f86246c0e0818f032610f48e886030b854e569cf805b122a00340c9818f087a3f0c019802d272a4e867e191d10b9a175c28f8c3f1f7e13f4758539f9f862454019802d272a4e7604089a327373b9c07f8eb0a72b016c248907ba72a4214258907aa0ff12ec257907e922b016c48a808f037e3ef284ac73d0e56425248ad2e31229470e8e1845a922b24547e1539984d20d2c4064915922a016c2488fc51dce4e1c7e08051189215c47e78687011a0ea407c8fb9254608c44598fbb10660484758809701b60a8c1578fcb11ba1d2c98f491580b6124497189151f8a3f047e38c490ae208e47e783a91f714e5e27e92828ecf1f4c3b387d0a72b129424d907ea727008427e8468a723199c23c538f9f8e12947e053879f8a128c7e0538386361aaa9c0c351140d4dee09c92b303264d8621e93498c0647429a1c6852455245648a9083094a422a8f1d1e320d608c483051e38472092c82d51d7858a46de34882229237246c841849b20f9246e25784a320f5245e4228006922b12ec251908492271a5c24a49118d121252423c19f108d242e03393869213103c8db48ff8cfa1be23ccc0550f3123e6031938291cb00b49c048e380b24dea46ec6852691236e38f934291a30ee48eb48cf8882478a3f7c7d50fdd1fae3ea87ea8fdb1f543f648a1896a4d8241fc8a1107d225646e88da902b225440a4835912a20d2412c8951049204646888109197234446548b791a222da416c8d1105920ee47f883a91032444440486d922221b2447c917111d203648b880c8b97246c2e548839236220a466c8f91215230648488c09053245441448059226201231cc8e50c71224647186388b9723342e5488f919e172a1f5c89107d5223644683ea9117223c1f5480d91160faa003c80d000d202e4058006900b201400348119022001a40ac815000d4e36347848ea623014498852d783924b5a985c4ab26154a8e02b92a2a4f3075c93c51f9886a47e2263c069098d493e033924ea4ab1a2c92a414383b2050a0f8c1d703e107de0eb81f683df075c0f743a980ce0ea22c7c6930b1d4bfe03392fea62f018c98b47af887e1eba90dc06b243547ae2f791eaa717144c23c538987f60fdc1d653878322039c10f538582e600529c1c11b01194e060908088a6ff18c437c5265837e49921b1c7670f650a861b1840085370a6c1f882a0a6fb4c6c974537b823602229bcc7190d3d4dde08d92f6a6eb025c06d536180524d829b6c05f26271a3c2495299a5e6121a8eec6672625215e21d91dc85ab215c1f588dd11210b3e02e92990d220b3c16a936ca6e70174982486b912a21aa9b8c1c7005e4da29b7c4f50a454db61128395872a10029b5c03309b64b8a92cc60524b1243e34686b10c8d212e3ca890f10954da602e808ea44f022400580f087530ea49135367900e22c21cfc39f26cb1a541105363844a088c1ca92328b071a4c2c153618c9e11b29afc85108994d7693f85e126b705042b5535980d648729abc13d0bc10af635a82bca6ab19dc24353538ae612229a8c39d24114c1634a9304a69f04dc0cf81708b1b071499545898b1a16222c7c0690b1e12529a6c6892697017c249525f8bea497a9a4c74b0d5523be48a88eea68f198494853458cae1de2417c913105d23de48488f6a68709bc32a85032631161e0e18586a5fb198497e53418c0218a2444c91b11120faa99fc43908bd4cf609b819f0052053a99dc1a90b554ce69909310a66b4cd403c53378cba1ac43a186eea66b209444a88b909094cce322870ea66306ac452532f8d121344249490d8f560ec2463c1b9011d229601485ab118e232c48a88d1114a243423686330f294cb64098778a65700bc04753298f56165a993d2f325d14c961579323890e4c8606d883311654c7e31e870ea63b)) (q (ReplayFast.packedGroup 6 0x196c23553fb8d124fea9cec65b2739501e3aa84d50d55501627986bca8071a24355540186720eba9ffc06b26c54ff60928755065d4fee26492d4a7f3019c9e553f7a7ea4d8c31d820d04160d7413e923308020e6410f53f5850a0d9410353f3898611e291fc27d0801115e1638457247d4fc600c80fb27d94fbe33e804b003204249f58486a7db011498893eb915e01e2148c36505214fa60e09284a7cf126c95153e589ca00c497153e38cda083204cc09901194f8619c843b075d4f7e2e68594a7bb105c8f853db82ee050a9ecc05b037e023a9ebc03100ba4f2a9eac66304154f4e2ea8624a7a306e404453cf80b60232148c291040d4f362b984a309114f2e345866327930894111820d10ae082a9e3c66f04194f16175892aa7831d5435553bf8cde082a9dcc64f27714eee143820aa753067c9cdca2d0ae6203e40788b4a6cf04dc04b802126cd4dee02d81bf01114d9e9b38a2ca6a700c410351b780660232847c029026e245c99e4fcd902a22e42454fc980ba02227c7c3b1034a0e0c50c4f8b80be13440464f7180be4cba773c03309ba0232293c2cb01e1148629085d10a4d0b5e16b91b69a5f3e2c2b98f8e98f710f41d74a2d80aa4d4a466c77d0c8d1e563b192e90f2a2334454400380063b9a447c3d308b11d9601284fd0c19183e43a888a8c1b150445f88bd24164a2c9ca45cb80a24c44156932082db0ce41ba40dd84c6191a027c78708f9000e7e680511f86013c02e816d000603749b984991f8a3f3c27284db039219fc7e38fbf090e193c458928b2416239c48a869f1d621cf44728fba8b4f4bcc98840dd80063f340288fc3009e05b402e84991f7a3f1427284db1f8e3efc33b864f090e092c9458fbb11ce475c34f87231f9502662e0808880073f340288fc308fe013c02e816d093216747e4846509ce1a2c111822505460e0406e809926e64bfc6978fcf275e4bec00188b52462169a06ecfcd08fe05b42ce8fc908ca139c0278fc300ba1264847939b23ae23947e58199262222d49e092311e1a06e49d785ad0d5214f463e409982da013c7e6847f1f8601742ce805109323ef42e580991f9e0ea49bd93af1ee2021c0d28a4081333ef42ce857123c606640d28a2d18f63dc2001c6110c1a183c028867f25f615c445888b3116a482c41988f7119a037406d87950c6a000c04c86370c661d94218846b111e14c448e88ff0fd94dee31589ba98f74dec63d4fc99f9205b47df84dd1f8d3f262ce8fcd00a23f0c23f804f00ba05b424c869b0cee139c2438033116622d446092311f924dcc9d480f901123f3c0cc85710b554ea67e1816d09324f14027805d1f861cf439193ba9f9319dc02884872516239c9cb8033277e4e6c7e4851b27514efe9df824b1f794efe33b8051090e22cc46093bf0e464f162e58542a77f01749ddcfcb23ae3eea83fc673117a230447a88eb0df218c434f4f89a0fe3e227e6cfcd1f814ee64509393a3fe1a7a7e6c04f00ba487248dc43708bd013e7738fb91f86013c847891b02da12649c984dd1f763efc02892a3055222cc41980db000622c490592e904623ef43e18fcca7274e4c11a8fc6a727013c7dd52178caa025c012826f016a485c235491b82da246c0279288a5db08d4845528389f64a0a900d28320fa1502027c04f1dcd15be2d7920108d1013e7dc856f25da05b42728fc51f8605b40278499254622d491893bb277e22c490584d109ca4f149dc808302423ac49c98097004a201c09a8156a78b4e6c472805b275e172c2d353b99f8605b424c92a3116623049dd93bf277214fc27c84fd09f63ac47e493c3851e4b329dfc49909ca3f1495188b524624efa9e0c8b5246222c490580290b5e14cc23453bf8332172c2d753939e1a4e4c75853bb89ba3efa9c7c5eb0c454bb60b6856f123713447e0456fa5da15bc0b68fc327763ee424c891b1f824a8c94588e71f8e3efc327938f0d3d4eee26d8fc4a7032b1c0b28c00a3c74bec2b891e2a3f747ec3d952ed9f7205b42b7859d09ce246c9c092ed1f8d4e9e2f687dca5db4e9c0b684991f864eec01980f9273602247e0800f25464bb49458fc911ce4e5a9ddcfc302da126401993b91f824a8c45988c10a8614fc39784f927523f229dcc5cb1f854ede41e91b4a753199c23e53a782da06fc9d3464d8c9a1a7a9d3c1990b3a12647e18fc1275e4a8c45a92310b9616b29cbc64b0e5e1a7a9c7c7391fa115be7dc856f1dcd4e1e1cb81928adf05b426793811f8a05b402f84991f864e1c2b788e527363f1c758891509fa229c460853f0b9718447e8456f82da06fc0e28fc7009e066424c8fc30b96029c7b88d2f1e1a00a44508137114622a44028845246202642b745cb89323f0c7b88eb10b963c329c3c16d098a3efa9c0d3871f8d172e014809709fa4e022b7d33d0b5e16ac20685e703c218342b785cb109d4e1e11c8fbca6374c6c4505381826e3bfe40288a308d13b8e34784969893228c94592a297e3111455bc60923a128b67868fbd03563f1248ac025272d05b60b689151dc63dc46248a2c952b2a5455b816517e12a560b4816715293126624816902ce2fbc77f8ab2a46b0fb41da480b9016036a771d38f1dc61f1c91a52e780664a663308478a46b3ef49c793ad1dc605b448a8f711f864ee497392fd1f9a0dec786819d2701423e0828fbaa10b) (q (ReplayFast.packedGroup 6 0x5656182896cab23561cabf8d3307fe0fe4ac8953705ba56243e19593847e09246a955918252564426f85d92a761d3c2e986270ac15646a9d874f0cba1bbc32086aaab0f55fca9d95871a65563e2a588fcab0f32b43a783ff07f2561cac48c9d05ba0aac57183011725563665083f307f232cc22d872908962dcaac5c3f307fa511ca9a803b06f156261f983fd0d16511ca9a82250f0a00ec1e88378ab0f0fcc2e98c9b047a3284ac2c7c30fc155fea9d86b10e8a55fcabe5583ab0612ac2508da2ab07367c25b8daeab03007400c8cbcaaff1a141f985d907f2174c38587e10f6a1fd2abed5791a814c8e04b93229b4355f425c84bf1b4155f665384b1194555de3339576aaf702cc4aa55799a66093464c55778a2211d2abac10d020e3322ab9c107197555c60808107196955be09988fc8b97025c07e85caaadb0144991448980961222ab5c1d90076055aab4c6b12535559e1178d50aacb0e740cb93510b21558e0ec8156aac34fac972555f83b2075c2c2818eaabb080414b555b809601240238d7f1aca4d4468c540f849e091c6bd940f1aa1556633384d32aaf144423c5555855e3592aa9c68b0d5555463a786aaaa9f0fcc2e987c10fc155363369528aa9725740568b14aa93025c07e80b49b7334e424f8d409b5b36e46d684bd1b5d36e625384ab1b71485e2819216aa8f23cc920846aaa8b551401f80331935551665180311aa9550e1ce92daaa8307640eb8199034e066c6a98d15073a0632a9fc03d19f554f6a9b8128aa770fcc2e987e2aa7354e415682a91ae954e62ef85d90ba6177466f82ab19dd54de0ed81d701ed54d60ec81db002954ce211844eaa6354c4114823f193954c66a78233193554bea978241046a353aa97cd5d045235ca0f3c16703cd203e2b8880f25f554b634b952b80d6508aa94c36904111b7605981e08da31b4436e86469137221c44d55278d6e1782a92c5e728d5548e36d86cf0c8d54863c087890c8d547e17f80710229547621e8607031607caa8dc5f30bea30e2a8cc4f109d21a2424b55178bce5412a8ac43d02f607baa89c60702fa07c2a88c60702fa07caa87c43d031207baa86c5e72a0a481c30b550b8bce5414a84d2070c3120fe41f88deaa0f0bfc03a811487cb07ac13dc8590c2d09de13d83e504ed541620780ab03c1540e2fa85f7155d54068a38e7d0942459aa7fc745260d53e624d84b31cad424e05380d1025d418e20382eb29f138ae71590930476418aa7ec44305c71e8c30287f485bf0b8c1fb82dea9f719ac3e454f984aa09e2a7bc70529eb110c3fb54f38bda4d02a78c5bf292953be2f687e2a9db17fc31354eb8ace050aa74c4350651524e20a85ed29261f82a73c02f0119539620a943ea9c710543f154e18b9e1652a6fc41107b21172a6ec6f329b710c42fe87eca9b3153c31554d788721172a6ac435062e1162a69c669041547de21a91f6a9a31db42b554378ede50da917c0d1245d533e1ed845ca99b019c10f54cb8cd20822a64c7a50fe9531e104866d0cd21f92a62c4350632117a8fbc31723ed530e12a82ef04f15306382924ca97f16fc31554bd842e4ad2a5dc6df0da6191a461c4250fd5223e219888e8af3230c2bc54b9863e4cfaa5bc5ed0836180421f87e30fea1fdc36b949aa947106ca51538f8a9e4e3a05bc0bd016d52d612d831308860b82a59c6f30fd902de05b8014a963175c29154af8a3e52b6333847aa957106ca54c5ed0fc1529e3008626a94b221c42e54a38bda51eaa50c6910441527e382844305ba527603182e0a9371a340af5499a38a1fb2312c6010c49525e11690a0a92b156431554938872180422e87b90fe952461ef845ca91f19a4106546188260c44a30438f84260e3aa46c62b2917156463b54898bda5192a43c5ff0b6a189aa42d3b10a45520e0318014a9031bcc3a0547f87be024aa3ec55f0c5551ee37187e2a8f30d9c01d820ca8af04bc099829700b2515aa3bc0c105391d063a087eca3f71a348fd547588660f5422c54738c064752445c3330426222c43e82b2a8e310cc1ea845ca8df10bc2188a72a8c71054a31545d88825172a36c693091d51ae0a581dea8d30f6c04954678f0a1f82a32c5ff0b66189aa31c31728c310d422f545f8f1e1faaa2ec0e72691516e07382e0a8532464a1454598d160882a2bc031011d230e4618922a8ab1a4c9a5545389ee1782a28c39d03e5470621983cd2381513e01d8206a89b0f54049544b82c251263c583aea88f198c1045445966602cc62f544388660f5420a845ca88301a4248543f88660f4c22e4113815e034c17681eb022620ec42f45af8b5e48c401488a908d94ace0dc92b2a87b198ca1dc031041550e69d584d10306023a9d5c4d12755474e03091d2a86f04ec1a25435856e21f444554338c021fd216bc06305ad4cce3219332a8631d24355542f803612dc236542d806e082aa15c66d041150a634286aaa503198494054178cde505aa08c03b2821509e30391d08ed71dac1a25425806a0572a11c66f007e4f22957c03b06da4aba1b9c03b0cda0dcc1065421807211daa0fc66f007e11f2a0ec6b904c9506e2f09419827a15aaa0bc03f08f516062c0857b0bc14e2e33084d52715505601f93caa82700f4389538b80724e2a9f9c66127e55046331940f86ce0832a06c06b248d502e0349238a813) (ReplayFast.packedGroup 6 0x18be1188ca08c1b1d0c62f873f196514fe652849b004a042c0ed81d7195a1cac33e85cb2b3a324c45f88bd01ee482c47a82a326fe11aa244cd33028e324461d8ca52af248845db83ff07e617642ee81f904d60a5c11e953119424bfc9828c970b3632c42bb8b2e828f34ccabc922118762edc0a3954f1b59051e69992212aea55e461d8bb703b2076c0a38cc7009608cc11f8249197e32f466192491a0255c466287170c19051e699823f028e006469992212aea55e461d8bb70bbe0ffc0ec83f30bb2174c2ee81db09120a5c9cf804b049254c4ac9953d25fe4c1445c8d150b363584412857700f22c94aa080152a7e4a1a244cd33244255d4abc8c3b176e12240ed81d92492367c00c8233049235b46c892ff2822347caca8d048913177c91085d303b60764924851f028e006469995751876012c24488b1116622e441488c1104a552403c81db03b249240eb85410a7e1cfc2f38b21187e2aec27485f7002a167430b820107ca23545df83e3107a51aa244d221028e34ccaba957918762edca9d82490096076c0ec9249003218bc24488212546121c9de8d6a9043504402581db03b2492497f8d010e2e1d0c3b285879b4e340c68e819b27dd1226a08804b03b6076492488ad104a01e4119848925fe4c144108d1d25ca36a2244c19903b2075c67e819b0352345c6b88587031e35dc2b6867f0911208602593051041340692a87c709d1208630684870e7e19fc6e8462f8096076c0ec92490032363c1198d691042207c45f80790c5e229c415954919c60b5cace8d988c5f06640ed81d92492363c0eb846b0c5e1224ab5856d1a02063c0cd8d1a9043482c9ca4147803234cc91095752a7655e461d8bb70cba177c0ec85d303b6099c1358147103e2074410920b25162304acd953d2492147c99b81db03b249246e5959d8e5615026e5cda71b324ba4a948dcaaa7b177c2ec85d30bba4e7c6a9804b2a7a4bfc9828d1525ca3582acdc2491a6554f69518d4e828f34cc910957918762edc0a3804b0092011c6b68d1f25fe342e1248d90828f34cc1358019244255d4abc8c3b176e01e41198249028e35b46ab8d9125fe504468f819b1a09051e6998301049209ac91095752af230ec5db953b03b2076c2a088bd2516121c338867d028e49246af95911aa5051e699826b04ce55e49108c3b176e54ec2ef85d30a3e4cdc6d381471abe3664a088d0a828f00640a34effa5fe34920a3c0a9028e3bfa5dbc1d903b6075c6668cab1b7636c400c9575094e012cacd8bb704d635749248da5002a00ec6848469103e01e411982490332066c6b9953d1b2d2ede6668cab1b7636c4aba959b0096129c00c85df03b2174c0ed823f1aba492428f84eb1b4a2c5400a803b040234245db814b2afd566e0ec81db09fa36949249597847e3572acac047033655fe03c881f08d3482c2344c3baaf23504abf953b18761974358929b07fa1774904879f26a31df43b84c3baafe48842ec85dd248e30ec9a887c7260a1654a8c8910987748e43548d332442565491c84cd0bbe174c923851f07e617641fc845b0c4630ec1248d931b32363c6ce8d9509fa1cac3088c6e9877174c2ec86231992333c6618ccb19aa1cac22586111875565691c85df2442174c923851f1a6632446538cad19461cac27e86a919420fcc1fc8cb308b6112c611558f9aa606b46ac557fab1e32749108ca7192255fc344953b1a66177c1ff81d907f2174c0ed82312a623284924851f194613f4ac882dd195a0aac5c055918cba0ff42ee86b10c8e1f0c3de8770ab1f488469985df03b2174c0ed9575046654c465f8d6f2492147c6b584fd026626baac6c6472b0f1df43f0557faaf234cc65582331ae54886abc92211a8155ce1248d96aa7b550c691553789a611d2910d57f1a6654ec1ff83f30cba1d3ca9e829724423244ab99587194a32b433e81db03b24924651802507fe0fcc1fc86ab0932137c2e58ca9192654dc16e82250702563465883a90f7a1eac64b8cb308b632842b98729089630daac6c6ab093215c43ca8caf0f860dcc6509331192955ce65683ff07f21a2c3448687193a0b7415595730f8e5632ab9ccb1194a17642ee8ca90b2215c45c85221aae634cc910957f2b221a2c344958eab2355cc699922107fe55fc1fc82e12a761d3c32e95870446563e1198cbf1aea35b42e58cdeab0f1324355557383b607641f983ff2a7a0a5c924953b0e9e197424c95732806560aab9cd3307e60ffca9e82972a761d3c24c81db03b2492432e87c70d561a241248d910942363a910c3f307fe54f414b953b0e9e55fc1fc92210932495416e9536aae3006400f8cc4a443076c0ec83f307fe54f414b92492a761d3cabf8d331a6e32ec08392212ae222c490582491a6a1f0c9808d46aae335149fd8d390cfa0ffc0ec83f903b6075c244856d031e03dc68882dd0ae6495426f8d3ea4434fec69c804b03b607649248d37003e0ffc1fc81d7033201e440f920b01ee0b7492a84df24420f5c98081d506e6351aa9ecd332b0e55ccabf953b2b0e5644ab8874f0cba0ffc1fc953d2aa60b72a9ed57f2a761d3c699953d2a6e565aab8c54b2b1e55c2177d5952b32256c177899cab330bac17c8964ab2b2554aca8976aae334ccab883ff07f20b84a9d874f2b2f565c9259538ab2f25541808976ab230fcc2e995910fc1)))) (q (q (ReplayFast.packedGroup 6 0x174c37786650fc1355e6c18091093235f44718d5700ba35c41ff83f928ae1d4468082e506520a3c69e805f00ba4a1c65d80ff19b5360e02f805d1afa238c6b88d570242360ca2bcdab1a594e560018dab9a6208bc6a04d8381f234043e38d3f1a7a34e425192869afb35c46ab953500b2017402f8d7d1b061f1c0b085d90bba164cab18cfd0452000a6c1cd0100be017402c87bd0bb205842ee859b07f20ffc16d8ce11afe35946c38d8b055e36062bb8b8a9afb54bc6c295671ac935c66ab86691ada082c14a814700ba35c46be8da68e1f1a343874d7d89ba52b26b8c295028e01641fc83ff00ba0b6c5db8d7d1b0234046b8953900fa25c26c0cdab028d35f62ef85d30a3e051c02f8bb71b0233046be93951afd35c61ff83f328ae02426abcd570246049c0a3805d07e6174cac28da69493292467c4d5782c217642ee80910112126427084e30996010c02c805d0b26558c67e8cfb0cd235b410582951aae34246d88a491b7d355e33c823519c233046c18d7f26ce33fa67dc5dd0bb205842c98cfb1aae29246ac822f1b7d355e6d8822f1aad33ee684822f19f535b614494d299fb17742ec81610b2635c46b68cfd149315cc0cf8a48a783198c9e0553b8eaa049c2af55378cd654daa22c123005a02329dec1d903b601ac00a4c3b858630ea9cac4fd093626b403e8c3ea6ff4bfc34585d90bba01ac9828493092e13342ca53258bfa07aa83ec00901ed36e683e846a9877076c0eb93248913076c0eb8489187636e4161932580c603da6dccc3b09121d446dc811b264936e62448c3b0ea236e4992cc991b7b350411d8d309b73016447e4c3b891236e461d4d799b1a08cc6bc4d759b0e08cc6ba4ce9a396113a61dc3ff07f2051c03182dd00b2075c61d813301e530ee0a3806300b232643a78d8e92eb155c07948219b0a12b46bf44899b7212243a9874f028e2edc4108ce912ea04a445f805f187525d60a380091b7a32644ba8d409b7b22fc02f8091039223024bac4b9098209346be95591b0520861fc85d90fee0ffc17085530aae26646a28cdb10420ab4699482192ea20844bc4ce987fe0fe41708d3319b632ec6a28d41046a172c698907f1a71150e25c84c11b45122669e85431b7a36e42ef83ff07f2174c244831506360b9402e860d0a3e332666d8cbb01fe3742244cdbd19d2150c6dc8dbd0ea21c5c190848919b632ec6a28d31055e3322943ccdb197634e46a28d31012e19f40289324891303e402e907f0c1a32ec66d8d391876122469b45438256150a83fc06b24a1335644c844c99932b8405986e116fd150e65a8dbd19d20a8c18a8db907f217643fb87510e2e4a1c6488cc9199e333466a84bf133226fc3ff907f0a854a1e3708dd0a443357c1238dc69ba3258405989ac996b32d46e880fb01fe329a6e8cc9102063322674c6e3064932d66498cb5021233a26decdb907fe0fe40a38bb705c236f402e806700d60e7c0968dd112e20bc44cc4dd18bb217742cd8d191afe362c2bb89b89b7b0ffc6dc83f905c22edc6de8dcb825a372a6dec3ff1b720fe41708bb7028e36f403d8dcb9a6654e44b84dbd825e051c04886a91b5536e63a18747028e55f46d5c05d1b4f34cc6a082351a61367e1fc83fd07c21efc1da4d8f9b1e35941268d729b1f08cc11d8d849adf2df460d82f11aca084c5f94d6b8f8a1f826aac5d90ba618a2682c2491ad134063429590998f1ac434883f907fa1974ac8929b0f3e0eba65fc65d0d552ede0a38d33197603f40838cdb00b23262460cbb71182127c25a8dae976f367c6d284a91b4523065db8db0917f199c01984d72aad051e0a39535006222fc4608d32987736e469b4bb7893a36fa45fc8bf1a8123061208d2c800b13f400248bf828e174c69983f32b0a22f60ec81db002a00c4696823d1a6920863ff8d4a8c1b07640ed80330029161e4d080b312b912260288764828f34cc1ff83f903b6075c9108147194e55d42448dbd0b0e0b746b780f7055604b44b845879a664884abc8c3b176e1a2c24483ff07f2088cab782e0891348840a38ca72a7634ccabc8c3b176e07640ed8743046608fc1248d6f1f86364c9248d00828f12240a3853f83b2076cac092492ae1051e2448c3b028e331c2538d33244255d4a9d9579176e0fcc2e9853f0ce219f433f8ccf19a61506358815e8a7f012c2438233047e092445c8cbf197a330c412941125fe01e465b819b1971051e244814709f234ccabc922118762edca9d84fd0a7e367c2538541266e08cc11f82491ad6161c6aa45419a6655e49108c3b176e051c27e853f0a8212246cf84a72a760ffc1f982970c1a1d0c11982491ad6161e6c7941125fe161a306c3f307fe0a5c9108c3b03b2076c626801509d200ec1008d03179e17040a58a448a8334cc39f8daa8a7f12246999221028e13e4abc8c3b176e54ec1ff81d907e6076c9248297266e14fca22872b047e357a29fc1db03b249242ef85d90ba6177429f823f273d14fe25380b30d522c5a244c14709f234ccabc922118762edca9d83ff03b20fcc2ec83f903b6075c648810b09fa328c924829719364cdc1358cad12c204b465987f701ee2cd416e87e9196208f49828ca0828f54ec6999579244230ec5db85df03b2174c0ed81471922122464d92490a3e328c306853e800b126c01285410eca22fc00288290169) (q (ReplayFast.packedGroup 6 0x12ac0318d731aba00740d193ed244232d63a38d70914b14fc460848918de29246b488fd1aba00746df81a3008e17642ee93051b9216544528cb5103a01e424c84ab122636c265ad28b261648746d848a5891231bc47e80f9114a35cc07d8103199a36ec1478515019529260ec85d90bba075c03383a92ac923f61238d2c9183122452488fd118234f247ecca111fa32aa524c6691ada0a2401d820907e60ff43c283788a7f12241f983fd19ce354c3348d6d051200ec10483790f82292461d853e949329246558c9d0472328229fc53f1aa635b401f8037002e002401d828903f2339c24491d71aaa35f465a8d93049e36ea65accb519da093c6714cb5996a01146c18d97199a369468484fd0966069cabf4d83996a177c2e9851f049e330c0958dd09afb32d400b8ca72a8a324465684fd19561c8c6d092009aab0a24ac44d5399ce12241f985d907f20ff46a38d531936328447e8cab0ea21eec3e08d710ff232c41bb8caf196632b43f4834f17a1354e29f848919ce351c2ec83f91aa634f46c987510f7635c46cd87f91b3a353c6cc4d538a7e12246738d470bb20fe412188c11f861d443dd8d710ff235846b18d5f1a9f1fa43938c809a8f353c64d8c9d04563282673c4891a8e1f1c6734d4787e6174c3348d468c1b076c3064d478512351a69fc0f7025533ee01e956298df33ec6378caa99cf34fc64c453f8a7e137c6ab8ce70912230469e83f30ba635aa673c53f09be355c1f985d30cd20a246738d47aa521f8229fcd7d1aae35540928d530cd20a2429f87c70f82562a29fc209068e076c0ec92490a7e34dc6a0823b049e12e46988d35260a54a46a48d470ec64ba4409c8132689354e6a98d569afb355c0048d6d1afa354e69f87c71aa535f66ab80091ada137c69f4d7399da091c66e4d718d220b149814d699a46091c68a4d57891232626aac48919321d4c6aa86691ada0a2401d8209065e0f6c1f983fd06f21f04673cd35049e3502524ca4919cd355669f87c709be354e45e8d4f9aa6090c11b8d4e9aa735a41168d529a7f34b41238d409a7b365c1238d529183093c4604cfb99f635cc1168d5c99f708ec1238d4e99cf365c11d8d6898df32741178c9a9493093c11b8d7291fb09141278c9a918332ac1218d5c917b1d443458cbe914b076c0eb82c301d9183614780c4891b19a414a820a891322f447e848900b607640eb875111820ea434590870c1a35241128cbf1a8a34dc33d838109321394268848d1a7e34e40c792b30ae206644528cf8891323f445e8a49091231bc460c8c11a6131be664802f03b20fcc1fc83fd00ba1a2c11283af0f6a0ddc0ae4a4989120fe41fe88fd1a222304698805d0d1608941d788bd0ea232fc3dd84d1039e292245ec8c11a62017424488bd1a6523062448d35046208ac46048fd891234d46a08245049623066968cc91a6512262ec85dd091206640e481bf18de23f4982860d0b2a339c69e89131182344469c8d3f1a9201544074ce78d160f5c11248fd98de339c47e81170236051a673cc6f0912339c67d8d3d810a54d267dccfb010254d267dc65d07fe0fe4046802d028e1d4446e82e507be0cb2637c489037e072402c805d00be31bc673cda71b5633246964c6f8bb217742c983ff07f20ff468087bd05ca0ed46378d3119f6339c6da8db31b5e0abc1c5857516c533ee6a281d719f633ac67985730716300267dc2af1dfa29da637c5d907fe0fe417285dd0b26348466c8d171a3e34946948571055e2e2a244c3ff07f212246378cfb00b2017402d82db1a2e346466c82a9171133ee6378147005a54d2637ccc9091207640eb8d1100b6063c0c683a1073a34b46378daa999300c46b64c6f8bb217742468a4b0f8e1642246c5d90bba134427285908913355c004802d028e12343588641005e00c40198cfb0912177c2e9851f197634dc69e8d5509fa35141f985d30fc2352c3938c6f0c221f1469f4489828e0fcc3a88489298a35f2246cd57001200b40a3802f0066177c1f985d303b6075c2468cfb0a3e35c42448323298a34f40768cc89ae3177c01985d3005a00bc004814719f6147c6b84cfb824e4a1c0484cdb8ea219743774a4b8ea21974a01448d9aae00240168147005e00c42ec85d31b3e02442468cdb063e518495d8223012234b452584e51b55336e0488499001200b40a3802f0062122419682a3197633ec52584cf09ca138469c8d4111fa34f402a867719b603fc9914a4b99f2292469f84cb033e34f449d8a4d0a7a292a67dccf91a5a0fcc1fe8d830cca0df46a383530b7628240cf8d3e891b367c6ab802f005a00c4004848d091233ea246c09103b6075ca3080ed2766132c2689251091a4e529d9c09114921394a2b83d5043d33ee0488d57001200b40a38cfb06594a1e27084cb149317642ee81610b2634e45248d3e99f7355c0178031001205841fc83fd0d4633ec94383e104320ed2943c3f307fa1e141be4cfb8d264c143df8cfa9b3f355c004802d028e00cc0938083063a0c4c1908d9f276605841fc83fd0f861f143dc8785250e0f829d9c3f30ba61f82943c3b50d2e35044608d3d1a7232ec69f8d3700aa15cc9d94d9f9aae00bc018800902c20fcc1fc83fd044632fc6c1866506fa0f846cf83b50f564b7c67dccfb19f9360e1f985d32b19355e6ab95349afb088ca2b4d7187e6) (ReplayFast.packedGroup 6 0x35fc6c487710aee1d8c32c816283771a2cac841638f221ab432340d9aa6235946a8822d193d005e6a18017037603640b18d2d045a34c20b1c3f30ba61f8432e82890f0a082206cc1bb01b214541c2816300d64dfc6cc82431aaa357a1c2c51501b206ec3c587bd0f6a1a046b682890012562a0b1c0d90a2a36cc244853f117a058c6e085df1876174c2ec85dd19de12640dd83852b02357c1d4824303463bfc6cc45158d16475c1628067198e08821d4c045199e373407d93eb25f50e1632e868b117a126461d85df0bb2174c2ee8d6d0512002410492f9044a0f446778dc11b6637346cc8045035a203a06cc0d91ada00246aa40d98d1622f461d81bb01b20ea43de838500d64c249044385893214fc24485df0bb2174c2ee81630df6090c66e958f0f1903663788751117a126461d81bb0a7e12242ef85d907f2174c2ee87f901b2356466e8d61008a0e142c88163273e32f42b880fb012e31f463f86f326710e166b083f90bb21bc43fc868b0bba075c0359209092e4ef42ca81832a86563c52387e91ac503661fc85d90de21fe43a8868b117a06ec29f85dd03ae090c06c806b2412132424b93bd0b2a060caa18d9b1b26353c6ce40d98376090c45e8499187614fc24481d90bb217740eb859102c6036403392ff031e338c6c88cc303324fc206cc4890a7e22f40b185dd0bb216440dd824307f21bc43fc8385093230ec37d80d91b5e36d468f8db70aea068c3f48c0f07ae294a06cc53f037630ec45e8499048612240b186fb0f8600741c285150c1a01c406c451599e633d466c8cf10fd21d8c3cc40d982c6007424c80d90c19058e0ed828f0a2a049427480390a36033206cd311116620cc458804b003a32ec04b880701b2058c688460d89324fc49f680f919761456147860d019600e428a84e8870b22f424c868b187606ec29f838124120894110800900ce0b146b6867f0d020e146e28d6119e634a46da81a3003a4fc49f68cd301f218321c2c3f30ba60e123c6d39f27e232f237dcd1b19c636446ca8cc303464fc2340cd5f1b9a090c3de8d988cff30ec2ef85d9070248243458221058a08940048d6d00ce010c45e84990376197429f83f90ba617743c587f90cfe33bc6e08d5f1a4a36cc0d1930b003a22e4412807901f203ec3068cce8cff1a2c1c0822500ce010c904867f0fd21e34695867b0f160e1c6db92e51162367434583fd0bba1f0c3b88d631b9e191c32c86ad115519fe2ec85dd0b261a0433f8daf0aea31fa340c5d90bba164c6908d1f0ae231fa33fc57718fd06ee32e848907fa17740dd8c3b117a1a2c64984990d021ef497f87c31962325c3b88cb3009a1e541c092090442329468082a30cfe4b943238cad11661ab43f488f70df51e5624486810f7a32c40dd87c3195e1d8c1fc85d90fea32cc97f8c970a7e17742ca88bd093232a43ca806b1a02329465687e90f311a060dd868b117a1264244853f1952177c2ec83f90ba617746508681192e019c1d492f9044a32c43fc8cad070219ec3ca856d0b22130c26493bd1946329c9988c95006a324428f8cb309fa1fa463047958d16125c652857125f232b463f87e919651a062448ca103761a2c29f8ca907e617641fe85dd02c21a041c083bb070e48241128cb1194a164c00487b50ae635b41bb8bca8d0305840dd84890a7e32a42ec85dd0d02482465285930ae63002340c16107e60fe42e983fd075e0e163da87e08377122429f8ca907f20ff464e81bb192e0e1464a819f0d0232841d581d10706285a340cc97192a32a40cf8c9d0bb20fe41fe85dd0f7a16541da8cb1071615d40e68a18870b12240dd8c97193a14fc65485d907f20ff42ee85431a8e1ef42ca83b519620e2c2ba8c008377122464e83850376351c2a1c03b1ad906ee244853f03b2075c3de9411037632c464d8681114a0e044608ca32ac6150c0158009031e15b43e18795195d23060ec803d07a20552452c5d90bba075c912819100d216421c2c48907e6174c1c288152b0a351a40ac03f1ad90e162448c950a7e32a46518543102a1f0c6a38d6d00121ed46508c9d03b20fe41fe81d7075a32c40cb83850d0215b499848158a86122464a8029195e195c97488a9120220543de8cb10ec61dd240ac48907e60ff46a383790f270a24a234543891214fc6548499093a292c65240179a8614fc24481d903ae230445281f90cd235b4144803b2a52002400b8209068e150c6de9545195632a464a8caf0c9e12d423688a9108a48c4480933d268a325c3b18cb1074206340cb81992479150e6a188a50cd20a241048347118254a429f8d6d007e00ec00b8009006e07e424485d90bba292461d93050b2a23f440a879319da33ac66b8cf119ca150c48b9300902b348c68e8cf71a4234a4693864f285e1d8c9964793808a20546df8da31996341c6e1854301f6066c3c99300902b20542ba8dc91b52343c327942f122f484499e4815902a343c48b8cd2902b01140eb8cc51a1234346818cb70a8619d49808795012e22b4566816b1029331648b8ccd19a233142a193010ec6204a48bc1a3008a03ec04b908f1b4a150c99d925300f123f600b9545195232546488c9719264cf409b8097009a245a452c4891932122463788fd114a00240318d7319ce03e407d860d1999339e29f88c1091231bc5248d6911fa36fc452806b1b62))) (q (ReplayFast.packedGroup 6 0x358e8158fc3045e3f6a6b0c03727a9357e03193049abb018c1124d5990a2114a6abc6a90ebd35560848eb49aa70cf42004d5181a607aa6a7c1f323a201840784d47a39611326a1c41706ba48fa69ec013032534c62b090349a57017410f4d2986563fda693c8c10e1e033a692c35d08011fe630484450ff1348e12f94049a4317ec0f54d1f907a1e5268ec43d0801346e12f86bc9a3300dc9dd4d1782de17ec0f44d158bb61472687c3cb08a534363238d0b9a0e08641d64d0985360a7c12d832c9a0f1e7c3d486469a0b0cc41bc42b7856e21ec44b4c7b867231ea681c417062a080c680c25b053133fe057951e8dff1bfc3818646822710b4089476589361d9267ec7d524bd1d063fe87408d5b009c356451b89c6146a06cc4b701b133de34b93fe99eb014499c4cf3896a4c6a678c42f296533be21b8a488cff19cc33f4ced85ee5662675c4152921079e2fd81e699cf03f490b4ce5881a51aa671c4a727dd3386330940699bf01549e6402380464e7266ec02908d9336609f938699af103c36e4ca38bfa328a650c42b1941229620c88a499a700aca044cd180d2557a667c41529ad33363449280999712dc9804cc780524ba2662c05b2565330e2f694a6852300dc1484cc180aa4b9265ec437269132e638f867d055a1abc37c48cf83ae233a340c66b0d0132de01f93be99671054a774cb189ba4b9a489c06b1225083e01f820e921f10e4933890f0fe932b621891c9238a32b2657c4372a2132b62fe8ca303d21e2c0b085949957179429886188dbb17a436e4ca98bd24d7c36e4ca78bd2113c42886dc994b490c8ee8296994710c43f54ca18bf2517a64dc601259d325e2f5854d0c45325620383030899324e2fe91c9238a07a41c387ea8f2b17a43ca4c918ffe17d430b4c8d82ca1872645c5f30bce185a62cc705019d30ee1df8452976f17ec0b381e894970c1c4844a49863a117a48bc61711fb49743f54741884a1bcc17c87409183182422287f4915705ec21e83aa914b1e143ef4821882a10dca48480f85ba0b8404d9482900f1e8c3e647998dda118a3cac0ad03c11e4622187050fe51e363d0930c8df7111430480cf0fea1c0498646d3888a4e8a356c353029d0a4e334829304151a0601e847c8cff192c9bc460d89ba4d3229fc02b0cb611b228dc68b1df61544355451580b604e40dc81928913017434a9422870b018407b41bb8cba554206cc1a9145d010e327846a802f350c00b80431aae363c28a8163028e01ac0218d570a2a058c0a380d91b1e018c03383ff0bb20fe42ee81bb049a36c46918ced09120e141708dc70b3637241568d808377010c6ab8d8f0a2a058c0a380670375145628a8d85048e354228ac24d2b2d1226358804307fa17746c7869101b2493c0dd824d047e36c46768d231aba012c080866902c6051c66680090032025c94d820d06ce0da46848771026e0e7c151880a8377010c06c88211a3235fc6c2955b048e19dc6a884870cd2058c45c8147176e33044128009003201e4a07819b19fd036606c824f049a35ea06cd5731b09010e32e81bb0d0e010c3588743261d010e2448c990a2a010c6c382491b31010e24480d902c6326428a8147075201ac29f81bb0a36010a29fcd0b1afd146e24c92550e9e1eec6d640438cfa122406c81631932145429f8019028e010c5db84871172209428d80788a7f33041248cc28a3703640b181470912326428a83a900c601ac0dd851b0f761bec12481a11a3114563de81bb8a3603640b18147001219741068489193206ec6c582490466366c6bb8d010d160f4428a451b891203640b18c99028e019c03083a91a0235d428d8ce10466337a28dc14700c20fe403383ff05b62edc28d95392aa9146e0948970891b0f441ee81908377122406c81631932051c2468d19197209241198d1b1a2e3404345806b00c634940dd8d1f19b2348425585ca891b12341fe83f90d160ed42ec86850ff2036432e8163028e0024106848919321a2c1d486851aea0ffc1fc82dd0d121f1c35183db295a35e4ac187e91add123606c8163028e00249ea865d041a122464c85d907f20ff42ee81bb0b2a1234a088d0106d21fd43b886470da632fc1e883dd0a2a35d46bc87e90a36019467e8233071635fc2bb8c0e8a370ffc1fc82dd176e051c03684c91b9514561ff83f900c60b84110448d8cba03640b18147001208342448c9907fe0fe41fe85dd075e0ea4031822105c21ac4323877f0ee10ea61d48d051ac90ea611982371af506ee06c8163028e00249ea865d041a1f1c32e83f307fa17743e0877106f2191c3698cbf0b8255aa0b1c0370919036624480d90d16058c64f8c9b047a328497f8489047a32846598c970bb20fe42e985dd0f8e1f0c3de8595195232bc65887f50aea06ec3a78743194e188c65686110fd232320ddc489195215d465985d90ba632fc0dd83a9194d06ee24c84c909aa3294651805525ca00ac99341638912036434585df0bb2174c2ee81631aa2564c97f8d15008e1f1c3de85951ab235840d18575037632fc24c85150992203c9cf45159ab2358c2ec85d31f860ea6311873f0c22322a0ddcd591ac617642e9874f0d523f0c31184bd0c2231620b1c243047e35ec0dd8163070b0ffc1fc839f293a4c120b1c1bb1b1a361c97f8d190d1619741fe85dd1b164dfc3e1867b0fd2) (q (ReplayFast.packedGroup 6 0x56de1e38d5919c9561e20d9586ab6b0ee46a355b3883610020a0c1410bc156c6279870e91370ee444d55af8e423fba129c0a704a556b62b08eecab571dacad4c013002203c2ad3d29519c95696209947087230ef41c8557d881a052cabe8ce4ab47106c376957123d5568637195710fbd567e1a083ac86af0ccc1ab45698ad21dc21b1c7d106c61f4aa97d1c9238a36b22fcc5f92a5d371e2048dc690ff0ccc1dc887eab3b0f1c8358ce4ab370cfc1d755998dc21f72acbc16703651b9e2f786e6ab2b158475d46e78dce530e3c187dc919b17bc23187e10daa1b9c466541d87de0ebaa04c43d2811183e1a6834b0c1e09ca1a4c40b0691470e3dc87de8dbb530c6c786dc915710cc3d291c287d352c442942b184aa1084158880d04220cc445542d185a250721a4c84f10aa222443a83e9069209ca6d2d51502f636944555593852e56463349584ab1f085c16d558d867e1002ac5c6630419562615d9388907321b441c55858062083215cd1c9238a36dc1fd8dac856b0ae41f382b4ab071eac0c1890d20fe4cb244dc8d111361132ac0c41f089d36b62188dac9a2f10a468b425384a60a72abfc03f278d55f6429888106a952960b785fb072252940f4557986324a9243fc44d10fe0d5aabac88110b955ce0068011011155c614e8299006e4f8a9cfd39f200155be01b803506e955ae2208776aacf4a5466b546ba8d6225aab2c4350eed1dee21a831924291dde20c94ce8c671dec3198776aac710d4675555f880e09d2aadce531c921ce472655598012055aaabc419292e1f92336d27d0cd955561bc803b06ed4aa617082dd00c64aa2064c00f00120322649c42b1926213aaa8c5fd086207a2aa7c431192555160168efaa64b10c4992554380ce0b92aa0c43529bd54fe20f844caa7b198c32f837aaa7352941c6466d86ea19b4105553180b24aa2a97c78f0fdd06260c48185002954a6a93806705b50e2621585fd19460e240f4552785c20b6ca77c6910449381670a8e07045e3812a69c00901e153262f787e0a83b027ca0e53858bde118c36a9384a97b101c22854b390ba52c642681b2a43b10f490e549da37a3282a16c66d285a0dd26dbc5fd086247248e28db6a93710fca64466d86ea19b41bc4d1d86723472a4bc3770cd235ca0d7c85d109a06baa48c02f02ad520e2f786e10fc951ae8e28ca2a8bf363c13c418d80c20632a2bc25504e5512e2e086a90fa5508e0568ea6a81f13ec66954098c0e062c0fb54079b1e09caa01c245214136966d283aea7ff199432f8756a7df38cc71082451c754f3e38087f2a79b095416a53bf90aa21d413b53bba566382c7ea823b20014ece0ea81cb0b72065a9d1c83b022941ae428844ea0b7115408a4e239c4641aca4b8e4c9c47388c11d824720b523ae47888eaa73f08bc7ea539d80b2017416d539582fe52f29c3c3fb06c20a629c2c8c12936033a987c41706ba4c3a711ce23045e38c29bfc43708b94de620b87890dd21f7a99dc6e30eb1077605681dca67309241268233215938d61188e34a6374c6c42e53318aca1e743bf8d749b7710c42fe8dbb29b54cb62dc8596a64f127c73653239c82394c11a8e92a63f0ce41d5531b909a06d2987c28308014c360f9806123a14c2e8e28ca0a6133f4c77582af1fe54c060168088a5f700b40454da58d2a36927c8c1691f214b9e430892319454b962fd8431194205bc6dd4d51885a3542967d2cf048608dc7dc52cf9c0e08ac70252b3a56608e411b8e14a5673f7c1278e06a50f0d7c20052819106213a913c059244d42be2dc9216a0cb42bc720824320c9497e1228fb8a4b315aca93525380b6064a928c06723ad493ea5093650fe548fe17082db0d2248f602e8224a38f43f487c871921f535463798d51238e536a917c7a5118148862fc8cf09a071b7c681521d8f56062c1d7521b8bfa49da90bd3652436087c0338596a423107c1e0844ea4033f946958e1ea11f0cec1bb50638bde3bfe20c94668d9b10646e046c98dc62292318c6cd0c621b2277ec68d0f6537463c284190fc21734a7a84430fea1c1c45286e90f19373e3d292d10fc137361df844c9b971e343fa4dc98dca0a6a6e3cd8b0f29089e2228609044d37161fb829e9b8710241818ca89b831b842314dbf88121e526dec5cf0b25070e0e181f29b77471c0f44db79946512c0f44db58b8207426d9c83d060636ba6d8c1f906f536be44c84509b5b536c91793249b57110c30480cf059647426d4c7090e0e191a6d3c5cd2961361e18a8d869b4b018c1114da384be10026d0c41704061e1c1bb4d518bfa35426cfc1792709367602c808c956f11140688ab6902f205c42f4d9b903221da6ccc1d5279e073a6cbc42d03d536560ec833b23b50e4e15883e9072535ee0758d7a9b2708040a9837a9a43034c2168d209b23418c6c7c87510a9031e10080c69b1b1d8c40946fb819e1bf437d4d718c1247526b2c43f06721aa46b8924d0f4a359437e929b0759362e42884509b13472c2284d878f221e84382924d0886096c6ae4d858d620a62113c22700c62ada6c1c63b263d360603382229aff03bc1724d7d87f60fc41bb4d7b81d200526bcc1f323c2064a6bbc5c10fa535d619e87709027204c6634d7386ee0de401d820a9ae30cf43bf92609adf1e8c92c4d69867600526b2c7870f95357616e8d5d05c1) (ReplayFast.packedGroup 6 0xeae45295450fbe1b9c3ee85ed186631541d583c517ad0eae1d5841f16764ce463343ab875644ac8398c090f4a32243ff886d17bd0eae60487ab075641bc2c78bdb0b3e2f7a2c7c1fb16750eae1f683ef0b1e244c1d550718cba1ed4b43506fa0de127483850b3a16a12748595693845638dab48ce45093a391ab47d68f135214ac4d9568f8a7214cc62154e7ab92539a47ec5f511f95a361098fe4a40b481423749a18a6e14f44d0519b9f86466c1a79124ad17049c049568992261eac904555980225562844d2070c294206844849d21015a1e20a87dead0b0594214827aad07339494a8bb6ad030c14a5e567f882a3702b3ec4430fe559ee344848eacf31b54a025677881a077ab3ac063249559ce2178916ac9b593425c84ad21a557161038209001218ec112533b863e4cea0eec5e903b935961e88d64aa8b106cae2552582425512677c41319dd15a6206952486870d0c2b4567187fe005c35f83f30539222e213888aa6cf01449b34ca9881e32a2b37cc170b4a288ab36c42b16b141ae204906aa16f090411490b6a93317d4a4c8616acd71094210841f16cd59a673184b11d05599e20781e0accb0fb41d756639526328455744958b8216e424a566199ae2be2835d06b03c14f6e0a893daa14f3924116909c9c6b38d485382331ca938d61248e34acbf17d42fb85f315a959762fa85f712a5596e2118bb6a51b108c946565996b22dd49728b709b2f034c6cb565780d21252b2ac00f00120312b06d3ef0c3157562fb884f107a472446a81eb020a18626eed5d52c1a37740838e94aca727bc2d28b1eac5b58b44d25651848e08b485b564f9caa127c72b564da1b212848725633ac6258cab25c5f524e159262049270ac67398cb198e82ac8f3934722849f1c8d57f620781de924757f449148fd91fa1862a4cd49911a559161fa83ed06ed590e2e2926d08a5590609e8156ac7f08a411f8e36818f105c14c80c7053958f62e084eeac77109467e52a588224a9204fc09f080158e61fd83391ab945164fb91bb13c93f4e7048fef04763f4a850c4b9228934760eb8d1c994f103c6534e3b9c764282b1bc03908f558d620481e0ac6358c48a684a122dd58ce24f8e6eac6312b425c9136ac5f179460f56158bca2e02af9d5f306125852b16c5a5127526ae4da852b13554f6e2b393daac5717944d75629a48611d4404866b06f55806b008996ac4f3094056899eac4b288c2d08c2eac47259c4bc82eb133d581e2168b66a70f105c9c35339881e0bf465449178bea245a6aad6071aa938ee99c8e3b046a092c7194e3ba67238ec1188e5c8a3b17bc28e562182c209eab0fce112056091c7e1561d954a297666b8a5cac3702fc00a56198cd250ea9edc33b27b5585e2118450ac2b250c17e95f2a73f4e7c7de4c138a66304ab09c37b06f2105c1055611907a335a8b2d165231212b473d560f8cce11d2b06c10101fa375a83ad0752c1a3aec07d8e10ac1b03fc0818dd6ac17017cb04c03101194fbe42c81e8a0eb3bb474a81091bb909ee2fb827b03d141860188d9c9a4b0d946924e299c5241d4830822f048e4fba83ace29049e08e49f750619c4a08ec82e4e299c524184115824327dd4186856822d1cb938a683a9061046e38a2845d08b2c1208bc1238e38ac13389c11d905ea117422c741822d2171581eb038ebb020e3842b03c10b021a375a6aacfeb1aaa3822850d607213242841278e30ac0f581c72682391c85581e11d8237219558161db81d2ac070cec0a88142a63f0184031931eac0325bc175895eabf72dc468b8b58abd357ecaf455ff9ad21002154c2ad05523f82afec8950c3157a6af48add05fe25b2afdc30912a957e6030805903a157de2fb84232beb186442c81eaabe7297417f8948abe30efc53755ef99d207aaaf6c5390a662dda1c7c427071d0f962fb842307c9255617882fd12a957ae17b830313b934f60078d3cabd30bcc174895a9b5b47148e4825b062610ec6d655e7a52a345aaf2ccd710a252f29dfc0b30d864efc66b46dd81661b0c36e4a4988722922af1c42d176d29262098a48aaeb0ba4aba55e183ae06340fb55c188560c0420587d52b8155d612a82b2a0db32dca6592c70a410d560fd830120d906be199814b06aa578411681ae86ab0ccc206814b243655d41aa55e188620594a9c921aabbf0cccadc417f82fe085c1d855dd8cba19943e555db80c2063a0c6c3a5080103b6076818ca86b0954a1a55d98026575e222922f05c6064aa52d5a9123d0e961d294a49137107c44d55d59d6a382407d8eeaaba74f8c10686690fbd534e00594d2aba3368c38755cf8016002407740ed8026004407655cd84563f0aae5c1cd2b930044004815cab8f0d1420055c58dd2570e3c187dea9d350aca6587dca94b04fc48fc76f0689183e6d5947e8bf310a4a52434988561e3c2fc891f071d078e1a4860f03c509460fd830d00e20f2412850a58476429282dc0ad20b61e525a1c22f1cf921ce21585f8857310ec15c486d83f62d0a41cd4e908b92066a1594cb0fbd06be21585fd02ca06bc0f44251907209dc439887710da206412887392a3d20e6396873304a220e4a8f55c18de6095444555bf80760a5aadec40508a10e367258e4d0952391a152c2a5071956ee2978114ab730954205880ca5d7190c9754359877a0d623ccc41b0f31))))) (q (q (q (ReplayFast.packedGroup 6 0x5a02b89c2471fa15c462108450ae1f0fc4a6a570da29645b424f91928dbb103c36e570b902e07aab84c5ef0a3d477e211840923bd5c1e0738bf0adef179cb7b570582ce3e12b81c5e708124192b47c43919d52686b47853113415c062568e60adc3110cb7056ffa4da113ab7ed61111a9519e22282e2a86b519ca1a56f188725bc2b7dc5cd1dfd5be62f38908adef1854903856890b3216430a541d887e0f543d2941d28e95bd62169682aafb0f0c0fd83332af95bce0fd8f0cade30c8c90a41b3829606cab77c43d02f65002b76c41b0dc61f7aa3dc41b28f55bae0598e9aadd30c8ca3456e78f165002b72c3392db55b8e37194e2adc31c141704d018dc63402b6fc7c10f8a3972b6ec4452a215b6e3c296d988320de2b27d64f095a12e488856d79ff6382c2569000adab128470a56d39c163fe42508ffaada3021c0ea485190a2077aa67c437299d5b3e3548760ad9b481c2e256cb885e5262b64c41107b6535ab63c5330c315b160b0861c918717d446156c3a4ba184a7d2c5771f495b060568ec6ad7f090411490b89f373e6c87156bd8bfe164aa13c437284d5aee1ec92a491f70c8ca3f483591f620d406d56b988963fa2b5bcff908963f9ab5ad0e5096a434ab59c4412a215ac624f90d6a973104ca5c56afa06e127c80756ada1ae12848715631ac6212ac26084b722715aae24e84a91cc907fe01581fead5312d473856a7a01e40742508e12ac1b17dc214960cad4b11048e8532789724c9ab51c31527b9121e2088486ad43155431553b98822117a87fc425089d3e6e87f85771f3519d648a84b127250e6633a84b527710e561cc8394a603048c980569f8d621ad4170569d8c76190437753838d1619849c1924aad3701742c65213998e0d449095561808e5582b26c6030c4d591eb269646a1a3195486856999dde3bb43088ef4ad2f5a5c7bc857520495a5e2b985711f055a5681b8fed04963ffab44c531187d519e1209466ac13490c0608cb6aa9b14ac29b8c5eaa8f090411e9000a8cf50d412290c6a86b448411e90f0a81f126c624940e91ff1c7435788fea863137433088dca10317b484048eb807e4ef4a9646318c961a7c4758630a7fb13149d653d18fd23202967c7230d3d4a860e4808e88cf119c90588e9272d481602d93d0a337132c093960a8ecb014407f876492170e7448550d1804a4342000c8e911ce482c9458000a31706949cd5177aae6056a8aac127012144ce62786f3189944c63429430a2571f041bc46c78d5e1c64363486b90d60852868c50308d516162c294408ca706ac2d544678ca613ec2334db9a82e151ca0f454589f619546dc8544a10310543f04ed18a9a15643a480cb1d7e3b442ac854d0196375c86885590a9a032c84085590a9a032c11a8eb2a1a3154c2ac854d0196420485982411d6142d60289354a1670174b045091806611da840c74d1d6941e631085809da315342ac874d0e8a1d2406590791da208fc1248ecd1daa55349d35079849a3ad2461c7ff1185121e1ed95788003126c27d8655090e0004235481386a2204a83bc71d0d5e09c43634fb99c0a091c11d8fb8a0e3104c18f845ea0df1bcc67e5065884617dc93846378c6e1a1c3554e8b883217b4a334e4188721fd271ac603086e07ca32cc16524ee0ef4a5941ff8cb64812013c0270cb207fa463c05b005e231a717d081216a39e2478c26d16651b2e24c83ab0d0e1eec3558e3500121b2c01988f12d12088c1128e411a0e1d3c3a48263280a495a478c8f11c6a1b2c01987bd007e38ba720ce411d1645dc253918a9d1712ac25e916c9c833a2c74084a31cf138be8328237045638ba365ce3500121a1c24c87bb1c82124c365916d228612bc8bb4e419c6a0eac34384990d5623c43dd87551c8200c4837968920f208f4838506f9c6a39041d5868709321aac3aa80310f760024478906f20ee41e2838d10121da127486f506f8d0e124a720c687093238d400487bb2102390424990b49c6b0eac34384990d561eec838906f21661d5484887bd1c8242d4b4490d11c6a437a868c4b7217608cc88050b5a28612dc8bb4e4187561a1c355875511e239e4729922904623902859d0b31cd63a2c2578e80a16742cc25e84b7229542ce8aa84b32315424624c847b2103420474584a122a9420624e84ab1cd541c63dd906f20e240fc24e90188d971b2c8aa849b23151b2e23f84a30d9541e68409090a0ef08ac11e90b3213d41c634384992696409a837c3ab093211ea7eac4f30a453b862a890349b1701640454d61850e32da632c1a30ae616aa629c2871ac12f56213943496731a0c95048f18f7a40223bac503004a551c46d46cba29612748b64649a59e3ef47ea822d1c150eae31b83ab20e2197433187bd0f6a2294aa286e70fba17b432486cb06161dd45e08bd5016614b436188011dc2465c9fe910c8eeb0f140fd907720f21b0c4008c648d972ce45788801078a4022324cb0d06022eb460f81fb277d18de83886a7182e1ed43de86490d4e198c352865d0cc20eac6c586370fba17b46294637878a0c2c305880122664464898907921a200ac0fd846d114e22a447889010eea18dc36584f90a62140c8cd8ed7024a158a6c5c8a517752f7e6c591b4875741c4330865d0d4a198c35387bd0f6a1eec1d549238bd6189a436c5f51246230a2c7c1270119) (q (ReplayFast.packedGroup 6 0x96cb3888c92d1149be204926eaf1f0fd41ee96daad57102444b8899239220f430e819f03bd21fe202887ea3c318248f04c43ae86310aa67c411299d11be014846e8d8f12acb55464b8c961b1a993c4b1264d044e2fb81129b930c846e4572d8ff65cb2486c3d7121948160179204a6e3181cbc750b589ca4dc2359c4a52169009e1a980268a1f143c35955858cc65612691c6d91a455fa6265936c85630bac15841e3881e078a6bcd30d1af10e4e21383929a1b10ec6864469805211a243fc41f10fd58e61fa96389137101444d48ab87aa22aabf3c415087215062a09266afcb0ae444b57e388720b8ab7fd07f076151deb7f86168ddb106c37694769b9303046e457e188861002984d325055a536a774c16f1f090aa615493091de20aac7744e338bd241aa712ce25045208fc71955b5884656d468b471185f21c44a6e57dfa3d23f8abeec78523d5473620484230bee5c0c22880ff23995f6e2fa9508afb302acbebc1fb1d61340620d8d00afab1ffc6d957d3877232a2be8c0ad2f9552062fa948097bf10245ef564b884a592abe7c40d0f29592e3ff964aaf9b15aca29506f8a7a41babe5d7b901a6205aac1c3d72b055f2641e88d52f195f1e2cf8c8aa9c3538431157c58f7e1edc1bd57c38c0607cabe0c5f724ed5efe175844cab3317bcacc57bd8bee179c227906b112e227405391c9112a07ac30c80d10a5204b2bddc2eb19510a9e8e28889054e1fb2bdcc5f71b2d5d6e0b28f84a79b0ccc9e652eda5da417a84cce251c8608b484c56a7aeb65a9aa42c1f3088203c27dcc5eb290938167dc8e051fbe08b47e357b78ae2409a2fcc78f0bf1355e2a98d56af6b1e3c1c8508380e2377a0d7c3c9035d3e26b4b901d207a15dc7be4d2f9a5e3e2484157b382c25542486c18312195ec62dd96a099ab203466a559d881a5672680c3151a015ebe2a3862a87230ccc1c857ad8d9e5eb43fb85cd0bae1f8c1f886bcaf5b0fb41fb87e32f57174435e57a9948a14f449c57a7948a14c451a4fa3af4e37f47d181a71e115e9ebd38deb03423d22bd3c19d03363962bd2c53d15915e8eb558e5eaf43191cbb4868509cd5e7e6bd82e0af3b10dc301930d1c6a32f40eb84151966485422e82bd19b133a667481e8af37180cbb2579988420bacaf24d8988460bdc6c48d96acf311049a4426384c659e2bcbc42508423044b838b64af2b14e42e2579382ce168413d41ef8882039c0f74dbb8de236eabc8c5a10c2d15062a087f4af1f159c0c38594af1b1684645578ba4a600349f457898156517ca8b4db3881202ac6d99666af0f1ffcb9857818ffe5e02b44c25b2e660c4c16d91f12d120a5abc2c3dd039d39063008e40906b20d437c48518812214487f5783a39218728e9c6032692474c0f954b3a96607a2bc0c425122d5dfe1ce8d2aaefb1a1c3b7864694030d34500577b810a01fc00a4dcb8fc217346e557798c223f12bbbc7ab03064cb2bbac6770c9e127c34f446d804a11b2bb9c26f01695dc604d803523a535661818d592a095dbe20d95872a8a1f8cbb6c6d70c8d150634685410fc5326e3d28c9aaed7019424857698d625d9e347864688ab40cc77981031c39043e087845503c1478622291e0aecb17ac2a78628a7df17dc9f78614858b1a44162839504414fce33587e48d671acc04e84f6a47748ec00493f2aec718143d187f0aec30c6c16f575f823a3672baec03b2795489603381ed074e4892badd7591c1e12747065759896e12ac8055757a95a148c23b57558e4619d2ba9c3b92b015d4657880b31781282e345923c9403067450089cb02de282a8f1c04b0956478a932c11b24c95d3e09092f6ab7356e444c574d98fe2e2c3798c7ca26744cc5bc55d582464beaac7c4230812179c0f0883d2baa36baab7c30f0a7a49c298fc43b04b60ce442b8d9503b659c4ab78015263e563a9eec3fb07e20dd29e3c03f196e4f749e3574b8d0e0eac3555749812e33d283dd07b1f8509de0fd8276ac3702e4b0d57479eea382c0cd8f10ae8b0bf41858b289863589461856898cd255a296cc00d25b155363a787de98875534b448c42ae8713e4295968918993f4e7e98e079c0e38541198fde9c0f093411a8e06ae830f1417e8452ae7f05148da573d879e4f82b9dc3032979516e12d945aae73039ca8a5737815a5652b21c53d061e590a936c5e7192249b487f53b7a76e2352b9ac0e708825cce12d831305c15cc620283c7089d516e220945aa58b0f9496282ad29315b0e29b96c319e14dfe30087f0a1ff102487f42a981a20aa20e1c1c326fd5cbe3049266a0df1fec837548185f610bca40572b8ff65caab96c5f519e15cae217906eae533f8c82882af1de50aa61549308ae4f155c6ab572382ca5832b63c5f52d8d20fe41f8614ae3b0c8cb8e5403862e5132856c431176d336666c84009d2f3a5ca01823d048208a48565403ae4608aca0157258d521f4241cc83901251fce21c87f2ac7f1ca481a47758caa1dd2853c7c708b5419e25284bf1cbd147e060851ea0bb3f0cb1f90a6a0073fc422590029c4b417483382331c495c8e84c822f21955c860739408ae3f0f4c8fc563b8ffe58eab8ec4372429351e6a3965aae374484889849f22355c6687890d5093e4382b66d6cd0ad13b2617f81fb1d915a9607396a4ae2f029c0974ec189fa13ec76057158846) (ReplayFast.packedGroup 6 0x12a425d90252066017c2c741eda07a040c7fa80f7208a07b425484bb204a466c81941eda07a07b4261902483db040c7fa8cc9209619bc68c8ec503da00cc105826701ee411424190330e5e19dc318448381ee411433b866f02063fd468c8ec500663c8426b81272ebe0234779805b26ce3e0a0f6c4f909fe490c26b9032820703dc82288eb1f9e040c47b90250cee07b42b6860d207a12a449a84d720661cf42cc84828c1b040c4758fcf0cde4a42165c24b059507b64758fcf0cde040c94888f7020623ac7e7866f007e183477980f7126a135c81990450e7a409481e84a90cee07b47c18cdf0b3322dc476864d20aa118448541ed841a41142cc937b0f0a1f3a04fc0f103da027a2ccc5991217092c8034599810e242c2cc493591d6041247bc10311d6130c7e748f58932505a081c1031c3923ae07b82412089183607b90450c1a09047e7474ba4524092306c66f007e034417380f7208a35240818e1d0c1a017447593c9204a1a4402890510e4a0ab43a5849926aa172c4598ec511ee058c65c904a8e97490c8599609025e22fc2a893c71719183607b90450b3308d47f144c38cde1662081c0f7049a411207bc1031fea03dc81284c3281a3f8c1148105a82e3f3a07bc1031fea03dc7798f21020a40cc9c584d51d8a00843068cb12486387411f8fce8c1b4e2c762809701fa135433084f90a22412cbb9882711ea44c465c9050820b03dc779805102063fd43308f21020a18349478f2102063fd407b8ef300a204143068e1d094e08cc7f1874b0f8e22be12490068e9703dc0818529026238747fa8ef3020a3c846a4903d035208fc49a8fcf039a00fc9fc460d88fe352424c84dd09b2387481e801b046606a47f18079103a4a2c242969700ce4bfca0a9007047a3f3a081c60d02064d1c70e41039e4203dc30688af20661364779801b020641646719025094e1d2c342868b20a25ca439389a316f20c6c626474b89b219843e386ab200e1d2cc028d43a7da4142671cd490d121f1c803823704863f8ca958fce915f1f1c80393471c3a3384345867d846e3f8a306c0f71de61984790903d115e3874306803309ba2374812905100a219f447f938b024e3b140468021012e016c7c19697026e3f3247fcef30c1a409433084dd11ba414481984a3262222cc47b88ff1d8a03fcba489a32e5201749c148ffa0a24774a92904b2e5223fa457d03d01ee3c8400d81a9115e3bcc3308ce30eaa4e2c26a9131199a3b14828902509564fc2671cef300de40cc22a84bd300e24f60228079103a4a2c95193ed1fc64be482848af9e4240f40d4801b01ee3bcc022806f115e3e0c0348067204a3f8c255893d08aa4fac951493d8cc24e2c26a91311d8a4fc482848af9e4240f40d4801b01ee01bc0b081cd207a01b47e78457105308b47f144579de60114037868b00d63384812969708aa12ac99a406d80de40f47798c531d8a03ec22b806d0b2e5a5c345893d19c204aa22bc4c3282d03de79080f70012018402c806500c63e0c70e90251fc6066c00d980b1f9e08cc7fa93d52b1620a481e97f70956115c4578b3881ef46dc7e780f7207a20a626c941685974a8480340f79a9246dc7e79247204a50547f1803f1e42603470e801b035212acc098ff51ada314c9ea958b20963b14133828504fa115c40f881d10524a2c59c96971a8640cc0848ce309fe414405a82cb012a03dc0f695fe9a871354a0b445798a63b140248d49046e01e480380f90212350c22b9032b02746dc7e7980d1c3a3524a0a980f84663f8ac06c4dd282d46dec058fe3262e3fd48db903309aa08fc70e80332ebd46dec058fe3301e4c5c7fa980d047e46dc70e580da62e60347fa581185ae4142c07d3171fea603cc06c4dd3019603e98b980f207a3fd434581f90cc208fc70e860d022e32c435590251d8a3724251826b162d603e7fa9347301b08fc70e57fdaffa401ac05c2291fea600c1168e1cb0134a8c8125807a48e4092c02c1ad034e40f497e8f20b007016408d8ee69ac300cc6b058018f8e401abffc4b72ffb1f1c81e57fb8f824152bfcc03327493f2628994209ac3017c262808c91cf093c70e464ba10e41443399007048a3f3c664904b0e32192c26d84cf09c2405c812903300030004bba464b848a3f3c664904b0932421c82886af09ae358465b867f20663b1413388e909fe23bc32546afa07a1a6c24c90170d5e40942738677024e1be47f1908720a23f2480382451f9e3324825867f11d2239c905928b114228b479092051f053f2684390510cee3f240178f211142228c9458a2d26223e0c77982c32efd3f267e4937b03324e6e9cd8f828df319dc11782391f9e401c0188cc926f6412c7c18a2d273622c40cf920b1e4243441b38ec5050e4d4a357c499099640cc3578fe30cf208bc11c8fcf200e3324230904b08ce4152357c05f0c9e421c83f905105461c8c33986750d3e3b1447488e711ca482c47a88a10df23c8435781c52096401c0b182451f9d5fde03080652d2d5fd63cf8341075d1b2e3e686cb0fa55fce2a6862aafe30c548f857ef8cbe19743ee57ed801a00240c957eb80624da2be4c1d9016e59c2b44d7c90ad11486abf8520842f0c4c10b4ef782ea3bdaa1ad4351f85563621d83ef067e0d0405b9688842f10ec12d82db042e106cbf580b703b25632bf5c41b0876))) (q (ReplayFast.packedGroup 6 0x7fa036c2710036405c281802919ce552424e882d207a219c3e0802720a900160158ec50036405c6a493d71f9e196c02e868b003a3c8498b82d71fea4144002903309c606ec825850311b623cc920846e800b09ac00d901702161cac00280948057006c80b8d4927ae3f3c32d805d24961a2c91e843b07020074790802d00ae00ac98b82d7059a045c4078f8b1df60224812849909ca05d481e8f8300aa01b202bc4e3288900ae779802d00ba40cc0158057012b4cbc81240579f06013400d90171a924f5c7e7865b0d1648f41c0805d003a3c8423f849b00da40f427292a100ae023a036d697108d015e6a493d71f9e00747909007039e015cbfd402b805a006c80b8d4927ae3f3c32d868b247a017400e8f2125fe401ca1c9025093600ac66e40578036405c24d8cc70057228c11e928b1fea4c448439050803b00742b6802b1c3a42d401793ab207a5a5c0dc927c805700ac819801b202e3524037801f0966015c7c1804700da3f3ca08975d06e6401c03190550342115432b8079103e482c23584fb09fa412c0b18ec480db00ac8198243012a401a02bd2ff200e1a2c02b8d8080570074345802b1c3a0d3c26f84c900da40f21a7c02b1c3a1a2c1a7903d06be3f3ca0893c108ae401a1afc24330010d3e0158e1d003a15b4489868b00db5a5c97f806d1b0100ae00e856d216a138c9d5903d118e5a5a00ec01d00560d3c70e84e32d350d3e00d901725fe3e0c0f688a924621f1c81e84b7034616aa0f6c01b202e1f1c3e1903d19964152015c01b202e0074a088fcf00564bfc7c181ed1c3a5a6c24c84d1204a015424288b124164ba4111c7c320a907b600e94111f9e40cc04ac01b202e12cc01592ff1f061f1c82c87c3207a184482a81a326f900763459007003a38740f68ef3012a40cc22a80570036405c2598045003e41fc6c090251f06068499a4095812a007470e90070d16090c1248fcf27823fd20f6c01d1c3a401c02b9674812b007470e9007012a409402b907e812b126400d9017003a387400f90070d1611fc02580952cea36047c181a103da115499a41ed89be074c2cb8a40812b007470e806da00e015e6a4824304923f3c7fa803b27aa562c160835f23b5007602e802f24960a8c00e88c70272481424c84d1002a03e40709025012a3bcc02893210909007602e924b05461a2c91e843b1a924f5c7e790b5207a00bc8038f8327c20ebc0d2833f002a025400e849909c61344819902500aa015c7799317047a3fd202bc01b202e121445888b3116a482c419923119a6036c29985ac803b00bc02e868b247a0cfc00a924b1a924f5c7e790b5207a006c80b8efb01c256343a5847f093a165c5de81fb1635006e6a4801b007a007470e806d204a07b4822866125fa1374658903d2826415402b8fe30d164f5c28d969b00ba088c91e8fcf2066401c04788c72e7a5ddc1a784a32d2e2ef202bc01b03da411497e903d003a387426e806d204a084402b8683118e3e0cb4b84c51fea600ca1888ff2e5245540e2848b200e22e41c1886a898b006c0f6904504523f3ca088231200d07b600e8e1d03da135c819806d204a13147e784db116e23b41208ff50ca2126433b84ff1fc6421c967905089ff13148f444db898a3f3c00e8e1d03da135c81984db207a126403690250cee006c51686b31f063bcc902811b04823fd2262c01b098a0dcc82a44c583da126403690250cee007470e84db207a13147c18a2d116e23b426b90330c9a4e5c39e904b102a3fd2262c66f003a38740f6849900da409433b801b007a352409c805b0372492404a84c51fc60224105820d255e03e4953835f08020e9c9128d2b1de60a8cab644c5803608e407b900680db007470e84c503d9007600d84ff208a00747e79411200e352401e806d1f064fe433e406d803613fc82292fd207a00747e79411200e06b40378d4902c2074c11b8fe32eba018c036845784923fd200ec4ff208a0074812940d1051007600e801b09fe411497e903d00de12ac11f822d04863fd47f19007262e1a2c97f8ef319c23e0c22a81a308ae24f227fc4ff048e507c7e744ff83da006c23882471f9e51e427f4483849a475c7fa41ed803600f440481058dce11ea07bc66f28f1006e07b90450036401c0f68245020907b600d900703da03dc82284db11cd040e33b85992049006e0f681031fea03dc8228f211a92120c7f186311c3a19fc00d8fcf007e19bc9fa952d27ee3464105902500c6019c762827d095a3bcc7c182c501f6066c6a1467f89063f8c0f686311c3a03dc12390448c6300cc26d81c926d1120e07b904523d223d401f81031fea35b4825866f041607b407b90450476387426d92f70392455419090330e5e31320f6c0f7208a35240f68e1d090640943188fcf2a5a08ec7f1463181ee41140f6860d848e38722ccc6790ce63f8c828806b23ad120e0f68e1d01ee411424184ff849e401a241c0f7208a19dc790903d03da387426081031fea35241238fcf007e4ea411d8f831fc6019c9fb41eda07a07b47e784ff204a03dc8228677090619440818ff5048a401c2cc88b711da1a7c1178fe3210e4144391867f206622fc825459981ee411433b803302063fd45168f8327b24dec26b811b0b1f40cc3598ef289ff07b47e780f7208a131411784c3a4523f8a241c03302063fd407b90450932) (q (ReplayFast.packedGroup 6 0x482c941904a80db0014822824f200e09347fa8045048e3f3c11d8fe30036405c3278d4900d633dc241829120a25d547624057800a411412381631f9d01160028103208900a6022902500523f8c00290450036405c0368fcf048209147fa9007210e54948288ec5011240f40e4937722aa015a044c0291fc60014822806d1f9e0914803969b1e4209047fa908720a2011481286770036405c45088a3251628b49888f8324ca3bca036c045204a00a47f1805d000a4114018806d1fea092c1659007207a4f64b4b859718a101b68598031000a411400d9017210e549447c812720a23b1402bcef320661c8c3b2404984820b2c0188fce808b130c014c005208a006c80b867900523f3c11c8235200e3fd42308cc920aa412c02290252336011e2339032808b006c80b80291f9e001482282351fea332482580451d8a4344451928b006208e480393d91f0619e4516903d25ee4ddc093858e808b00a47e78005208a08e480382351fea006c80b80452e9e048481286f92079011600290452c16048411a8ff4805300141179044803b0704bc540058036405c0028fe3003a387402380291f9e08a47fa80491e4201140e280570b1a02448aa805f024240cc8128ec525464bcc0114057800a3f8c0148fcf04523fd400e8e1d00923c8402281c5008e006c80b84e309a240cc81292a31162503c905904b19a6008c27c8ec502424f0a022c029008a3f3a024c0051fc600a47e780490456401a024c04700523f3c00d90170a7e22a448087c320aa0d4c3194029809240f43e3802880a7169c8284029803a3874024903d27ca3e0c0298f21026e006c80b8029008e401c0ce92132ff5014e00e8e1d009240f49f28f8309ca50f402380051fc650440e39007076202441c18a11079608c45f1831d1fe9012600e8e1d1ee24094a1e8047000a3f8c00d90170b3a0124790941106e601b482a856d0b2e195c59c805b0272481445880b7241603ea024c0490d0a41440028fe3003a38747b890250d0600c402393a91f06016c029808909c65d7c02b808d1de65ca476280f92e91014e00e8e1d1ee2409402380051fc6006c80b8461013d012600e8e1d1ee2409402380051fc6006c80b80492822118404f8f2080930124029859d003a38747b89025287a011c0028fe30036405c80380ed0ada165c59c88b1116a482c91886531e420dcc09c920520aa02dc32b80fb88da3b12076c01d1c3a138c03680891e41027e82a8c49198d022680381ab206600147f1808904623fd2044c01b202e00a400e8e1d008e314c6648ec10ade184482c406da00e00147f1801d1c3a3dc48128683287a561420b804723163e0c28a8cc527123472029c01d1c3a16747b890252b0a0d1c02380051fc6006c80b805b00fe3e0cb4b8597254622c4421933d1e4250447c790068093198c355801d1c3a5614364943c808f007470e801b202e1264023903d093a4d3481240478932007470e80471f9e00c4024902500be1a2424a808e809300147f187c7200e007470e80471f9e4f947c1838300a650f413380310cc6126400d901709361a0c81991312ebe4144b94821510d223bc1188ff518a6332476290592096140c32a871b2631011e3e38045a00e00141158fe2803b006c80b8045200e5ffc023801d1fe9011e002980e803b00147f18045200e0074a08822d1f9d00760028fe3008e006c80b806d20961954790942f11464a2c024822d1f9e314c762801f035222b4412807901f63bcc084801d206501b60238045200e00147f180490036405c00f822d04663f3c7fa941102c61d443c982891e423b141b481a920aa331c456882500f202ac07c89e907b20cba023d7fd008b001433e402b80c2027c076401da7f66022002c0051c3a01147e78089008a3f3c01580051c3a007479092ff03da1f0c7c188a920aa04dc42286ac808b01140028e1d1a92011c7fa810702023b14779803700c64f2a023c045000a387498b8c531de603ec7624045808e00ac0028e1d0036405c00e8f2100521a2c03693171de60114111881f1046482c91881ed200e090c7e793c10932137c264903d204a31949f68f8324a24142111c01b202e01e424c84b7278240f41af8fce8113090c803406d8056001470e801b202e007479080291fea0224779804500da22b44128079049212dcbfe406d80da3fd207fc06b27950226023802b000a387400d9017003a3c8401493fb204a12840258079103e482c036c0051c3a07b44574047800a3874819806d008e401c0448456812b17040ea4089803a3c8400d9017000a387481984b300da011c80382431f9e00ac014931718a63bcc762804509fa01e4234881e80db40cc70e810d08aa4c5c7fa4047800a387497f8f83008e006c80b84b300560074790802900f2207c9058cc7044500ae0028e1d003a3c840d3819b200e4bfc7c140058036405c00e8f2100521a2c6a493d700ba48f47e7924b054600ac76280051de6025c036903309fa03fc0448ff5210e414404a80b504e2412c45e849909a25d24812409589fa196c416882b11e6229c83b80232096126445e40899de63b14819801b202e13f4173826b2a9204bc415823d114e401c01192d7095e40f2036c01b202e00a427181bb2096140c13880891fea5524036882d204a23ccbf488db20a10226271801b202e45541eb9007069a) (ReplayFast.packedGroup 6 0x4bd4a7b95d91a9d24f62128db2926b0ccc1c7490b8a663172482cda32bc256a41a248ff965e07ec5e548f9863e4ee207ed58f239a03f408595f691ef4a542b448f585e60bfc57248f387de3692475c5bf294d23a62f682ce91cf1104b3c81f302e635ea472c4392429238e35f8056854b216c42e880d110e0a92463c42505f246fc67841c38c0610dc20a979d0386194a45bc3a3027e22da45cc2f9084249c245bc067032522d6346930311491dbe12d84430e0a0c543c891fd25521dbc34a94bb2fe122ce0798ef4871310c43ea91c9238a0e2444448b1adfa32aa457c31107b64a92456c5e9086238cc649963491530c7ca3a48438d26210a451c41b0f3211d4b07866b0fbd21ae3e687d10eba1df4434c6a12a45219e2048425077e113a423c6db2d0d211618e947e9087125c92d80650da51bf63d2949b0baa20cc968924d0e021bf4a9194c30c8d20ce1a09350905b16e499888a50f0a0f74a9188298f4e1f32412ceff114a10643c285cf0b9a1b6c3678dcb0f1a0fd43b887f10e02548a411c7a70f3a191a40fc2eb2fa5205eb4e9302901f107cbe9480b8d6647423f2c6fd2f5916c621085b08f27367c0f94775869a3ffa3b2c41f28ed1d2e38097628df31e2c1ef85c12e491ace07186b28d5b545435686b381be0052357c30301111ab6071950e89b70f4426d46838ffe113a33fc31d238119f6abb95370fb919e63ae86778efa1bfa28ec54d0bd61b8437386290bae369cb1b851c8ceb00e438946738aea328a32dc5eb2c99194e2f686268ca324142c987a725a9193629494f28c971094ace463388120f1c9af8ce48c631e3c000460d86724872024c5eb0091172e1878dc68b630bdc6e345ab8bd6488a2d3c3b703a906de03883c9036d1666208929e8b1f10643c28dce8b1b2e340698ac88adf5afc9764541884a1f5412a840719a9146e8e491c5261113fe0568d9701a60bec40b44df85f22004b8144db86725b62268c469098b481cbe744c384b60c54ab8439199ca4a041c844959ff2400424f8ffa891717b43e287bf0fc20fb4a19448580ca2442241c5ed0fc911b62fa85f715a111ae17b927088d31794b634467880e592a22bc6e30eb9115621c84150bde15021c1c3db02b10d9e343800086cb048413080a486bf0d7c72d822d20e50d7e11582371c4d0d7682f824321550d3e893822b21190b5e12d82e485a70fd48f942cf8b7e5932166c53d2a150b2e5dd814b145d0b161a98d8c85230fbc3ec8770844717340f94215846208f47104207880a592a0f6c54b0265071e30181038bda156431441018c0603ee2f6862881db38ac07690bd045a3a32076c247045e38f2064c4472bfd027e93b91cb2365022620295b480db0f1499c40578166364466b4055885e41ba029c57f0bc10126301854d0c51011e22095b2808b105446640438bde1f92014c75f0d621d82011c5b125a5006e1008d68800b013404b880a8003006c80b8005208a000424c849f096212e481290331c3a008c7fa922923365f7a011c005208a006c80b80010972387424f902500be12d481e8499009100060148005208a006c000904b008641440228e1d00461c943918ff5206613843574045808a3f8c00290451a92093412782471fea401c0368fce8047000482580451fc600a400290450036405c02e80471f9e09041228ff5200e1abc26784e10392409481988e51d8a008c3b288a31de64a2c16193552efe01547c140478002412c0228fe300ba00a40219051000a41146a48cc902c619a401896191fea3b1410693c905260a0c1258697200e409498783950b9634ac1698ef2808b0014822823b045e08d470e8fcf19923fd2021c005208a010c7fa80451fc608ec1178e1d19923f3a022c0431fea00148228d4900a601b4843860d1f9d010e00290451a92093411a8241049638747f18fcf200e00c414982ce80030014822801b202e010c7fa824d046a090412587311c3a3f8c7e7900700023b14673877530223bca000c46120aa01740148005208a006c80b8d4905220b3c82886730002409426580468003001482286730052000481984e1260240f40cc81bf2735000600290450ce6006c0009016808700a400d9017000a411432780431fc608ec11782391c3a3f3c80386af0062072426784e111c640948198ef30e5e13ec359876511623b149058287258e11bc1b38f20808700a400d9017000a41143278053008601147e782471c3a1abc02e90870392239427090511d8a40cc38c8674808700a4029801b202e0014822864f1a92010c8eb90510ce61c649fb80371d8a4e4c8684053800a4114803864b11cd010e00290450036405c6a4800f0012018c02e806b1de63874812824f200e4fd4021828704fa3b14162805321a1010e9fa820704160d7431d863d2466088413283948053006c80b8005208a193c6a480291c3a007c126824f0476091c7fa90071fc63f3c0228057206601b482580890d3e23a4905804321a213e47628037050e049406493f6811335240029045049a3fd4127900704763f8c1238fcf00da412c396905880db19a41448d6d0412002c004836506ba4d8c919864104ca0e5410f4057800a41141238fcf04763f8c1268ff500ae1c8c39790512096120c0048d6c80af01b48128005208a09347fa80450036405c00f864f0cea5dd476288e900ae)))) (q (q (ReplayFast.packedGroup 6 0x3f4657831f012203628f5c1591c3e3c8c03a82ca81b3182c3cc83831146158c4d091eb201a3c5c06c8e10a73706846ef4195832a377c70581ab1c254e5e31f93938c861aaa9bed6af20394636aa78ffea1e746348795195a0563f6c11a8feaa31b463c8c687252329463e38f8731231d48de0ec9236a6f727e406989d290b317dc42c97b8a6ef0d7c71c536789de13a41d5847ca6c7392471b82351cf94d7e41187d0a6b70a743348296a6ab14f42998b84923f208c48f8da2a69b11b430c88d323925ee4568972b159d3b6e4cc87ff137d03f607e8c2686b30ccc0a583589cc3130425a8e6081fb03f476d95452dda1df499c933d8ffe31e299cc74b0fca191a99ac5a527dd3b6e07e8edb265f266498cc80113793b6e3cc80fd1db642cc305856126324c8661587fb18594c66a3394fd261d3b6e07e87ff1002320407e88010c161584859946729fa163476d52a3a546411a963c60b1a6103f696386c90f3203f298ad2a11de94c46298972a81fb46dc30580fd22ee34c229cc53918294c3e0798eed25434a8455352d58f0a4b52984c4e7260300cc277502586721eac21d83d1204a500496ac3792aaa49f268ac5cf1a29166e033859a81fb4b5407e52fd883e10844b552f9a5b649f2979c25f0c8d4ba637488a481fb03f496386c9236f182c2b091fd2069262e4c5852b1319172e349868709dd03f68db85cb0bce03f420492c725d253f46a5885725da0c2422852ed884a107c55051b7a58e1b242e585e701fa102496391b725da4b4c2288425083e29fc2c78a6ea5db172c96392e9afba179c44c883d1b7e03f455d40c78dfe0b8437180c6a08b10942108b8e8b97172c36492c69a3f0c3cb2545cba58e1834a3397dd0812179c2e585f5084a4114ab788d51a3e317a2e5cc611902301420f85caa5bb107c2108b5ea5af14f4a4052d5afba4b1e4db92c7184d4b4e17b9710a58f4b1c3cc92d18a66316a963d2c70bce03f456252c7a58e4b44268879918b54b46a338c78a59f107cace52c78bce03f454492cf11aa4b1a967c83d1b7e1e645df52c78c3217d4957d46717a120164028826a553179c07e52a3893e409a950c0d316d916562ca859103024c4a328c17d0c0e1942023c25b008d4a0e0ac92131e454a06299881aa32f406c815849f095a40340198e10a327464c38c9196a3d7182c8f5526593862704b958972a4934924928d251093e5b52928d01f0972383a924d00b202212b47065247806600f40e652318bce489620488b8a4475b5c01984948f631ec405d8014a42724ec0a58982a417505ca56829ea3fb26f429889aca3e7096cbf051eb8ac6268481451e98bee57d21a2d1e9068a4b728f4c6430c8a4b728e6c55d2069472e17b830f13f946fe35b80a109ed46de18782f714f9466e3fa87f7286e57428c5c5f7157545de29e8533184544d61dc9476a24f5ddc914890ca1a3109446988df2a9e227c341460d87a21832825c5cf27bd1bae35e86468db31bac36c86468f63412c00a47ad8f621eb432350bd884a5e1a859c53d0a66317a855c09100814236a8093272e0244d283bc425085e59b2839d2a7014941be82a8a1d0772283282fc5390a663112102c20505351a9e35186a70c8d41662d28c56a0ab0f041e38ba6868b0d146d150518f3a1ba2825d2a7274141162fa84690c3214f462f503d8aba3e8a609c539182540ce2b2877098770c2461d502583065cf2235c40508d5405e20297529f0706047c150078dc65fc27fac33f2b653f8e2998c609f9f14cc51a405981164fa402c81f09f9b14cc60e4f8f8bca2af27c5c3d90eee1e14452947f051259126b7c7051add3e0e0bb80149e4316e4bc24ef387ee55c240dc5f710365ee276dc0f31dd923261ca88c90dfe0b720adc0110012056a76cc02f22ed3b1659f87fb1681320e64187fb19093b0676e8ed90fd23b6a74ac6d51a0d396e1e083c71749130e20d86e309865bb271ec7ff18fd38ce38297ad29ee17343c887a10f363884715d5232985389eaa2878c9a0347ac680841b0dc25fc401b80c327c538863c6967c9c3b40d43a98ff69a93032c6638ec69177352461b87fb1871141606788c10dce141243cd545019e14144604849aa8a5dbcac38da90f4259f2003c849000d17262f38db28a0b1e6c6d44279880e14f42f280af0d86387465585c90a0a22ec44f887904f1387620388d511be21c444f827984f20f9cb404279815e1b0c13c476d8eda4d6a6c8c3d127c1363603381928dd31ba4bb64d4990021ffc6474d438d2a1eca3b7c25b08861dbc2004cf7881a0782678c5332fa1339e9038dbe99c700cc0ea4ce18f9a5d2c3e946378f9a1b2c31b87d299bf313474a4be388422f8a66ec31928fd33561ef957890230c44b5d4639902218e21c9c5f7158d0ad610982b507261bc43c587f2989b31345634cd3a52a545a665c27d050a1002663c0ad01562c92480c0911c512246212841f181d1de63bc8901112132e62248d28992b0f046004a7b8846108453d4c93886a104c12d931523f122a620988a896f3052c5e940c38882075c372841704b60c5468196a31aa6030c5bc4c6580e656ea312c5eb0a8e16ec3124c4d81a62e2a624c33f1af52f8e20f8b6296f31bfc6ca979e856f0bdc2108255056e325259cc30308cd064e6ca8857032528b607a974d20a528462228609261a) (q (ReplayFast.packedGroup 6 0x108c67453f582d25ed29f4c4412f3d4f2e2079788a63f105c98f52c58bce18524aac421084a108c53f47a3883e5e5a04fcc5b013e14ac6238c5b0bca027c29885332796309c3d1802b129a26f449c8955084616dc354940f0c6626023d1c09f0a62309c96287ff18f216dc3d152c58b6e179404f85312796309c9f4904527ea554c8228ac919022e342f28409258a5aaca1b53e98b6e14c43d1c7a327d231daac3c7ff2adb3f8c4df53cba796309ca33956d0ffe31a2ab6d4672ada16dc51a8b7f18c2179c204959d0bea231c5df8c5f0d52503aab6c421084a2e1aa18c5e7081251da9e5c09f0a6626dca3385e5013e14c461385292ada1ffc5c78c8128621aa49e5556da8ce41142db85e50a624fd463b95538d52503cace8bc8a7eb5e9c4fc93f50dc60c849ef53ed87824fb2a96cc1d2a0314ac60a54c399ae2c2aa07c785266222943e487a72a45503661585311839027e04f940f184e20043ff8c790f5e2b142fb8a3f18ee20942f38bff1792569c93b53e98d521f243c19500a463335c5894d0f8616343a04fcb89013e179462d4c8d881246d40ce9532813f48c4646809f281e4fa42fb861911be227ca1b53e988422b2c2fa972b0c32237c44f94232e622b2454586c914c948c6b178c8d24625034a07809f2a061864469851b11aa4fa4a61950f907a15a45d554c39c3a2292a0ad52b0d922972a06c09f185948c6a078aa6991b027c51094812829027ea968c8d013e27dc3d78b5d02ca5854b06409f991a54b4a6192312a1e1ebc51a8bf50bee027c1758b20a4633234a9685f729861ebc9188c670bee0be404f8bf4991b530ca9685f70bca186446991c92aa63234a0687af16c15036a9685f70bca186446991c92986554c64688df113e508ca06950f0f5e2bf2a06d4c32a5a17dc2f2940caaa727e4a9685f70bca186446f889f2986508caa9950f13cd554ea61952d09be2912a9bc89f284554b6a078ac4a9871ebca61552b99ca2a0aa87d6ed2a8a54063be9338a9873074a0794bb1442179430c88d323922f9c93b8aa6a97717dc55354818bca28daa22c14b175950e666b8ce515d950de1788d0ea81f309ca079467267950c62108a47166a0bac02b86330d7e22945e8542f91aa20f46728bd8a8471084a18540fa8ce309ca178b7f281e179c63094391641503e51a84210bce508ca07542f984e50bca1b8b8893bb335c4ee5439880e0bacb255437af322cb2a18c2eb297950be2f29467184e41145c4940f282a508eace86c917915056523840905e2592aa07d40d0bea31e2a06c409117231da9fbca452e56291a9fad79913cd48c69188a3aa7e30f0465453ed881256029f5d24305354fa661593e1ae5630b29efc5572d9d4f2e19086e30ec14f2650a83b9140d4f0e61187fb18494ea64de89710de626fa183cb0b05da0c1c5b952a78de630aa4aac95513313616b2589be81fb0c3c676830315cd00ae07e946100551c563b0875d0d42562c6c28714805700ac07e831f28d200ac07e9071a0e20fdc18f84132b4142beac190ae805703f4bf1802b0f324a9a9cfc1591e454dde83f839f073a165a84ed09d1f854d8e019847ca623179498852ef8de65b2a953d62b23fa499292fc14b12d132969218ca5053146564e285311369430612682332181088611094a10d161d6285bc50303fd427685b909d045e43c26c2c25f1b09006e052801b053d427e2138390a0d331a4be78bd8a0bb349414b4fc78b9a4bba515c3fb02864a9a4d0c5cf0b9a164a2cdcfdb2b9a3ff21afc25d01490a562998bbe805703f4a3080fd005616dcaa2829501260c7c1af95530c1603f401585b906be41fc2db8799052a024c18f89a10ac602444519545211a28ac048815905963d947a4824f1bd50d7e01585b70f3203f430585b908260a54049831f1342158c048859b0f821f7c144835e945722943c286d710461f2a2cdc02b0b6e16e414a809127750a5601585b90b6e182c07e80910f32104c1ea83db1ad61f141c182c50f8e173c2e696ed0fbe158c4d08fc7052a41fc2cd821e852b268430585630122417414a936300e201d451582cb28453f1e144961e805703f401580932a8a00ac07e841307b60b147e396e30dc65bb42e785cd2ae21df43e1859104be191c34787589f8f03f420982c5005641a43e187e10fbe173c2e6904b0dae1644a058fc70d4d41a607e84130f32182c2b090b3005651d490b91948adf15bc834909f045e43e2162c79d058940c656580d3171d3f1e81983f508bd1dae72590c9046e427a0c3c76b0fa500ae07e97e30826182c18f802b0f3203d4079856121663f1c0c390310d465dbc92f90518fbe41443e6525f8ba21df43eb8d1b0d4d40c618f97e301ea061c3cc85612a8a495c3558689205240bc806901b1fbf12748994fc7a1665f8c07a83d51f8e485c7ed9699205e163415787fb17290b163d387b905891dae273876b09dd3f1e859903486bf3f0c1af8e59045a42a21afc2432d250d769bb835f06b9247e9cf891f0472497a48fcfc704563f7a3b5c03325590b1637487de805703f421b8413005611720c3d5450fa21d9c3d388230dd25dbc12f97aa81b3502c2c8402b81fa32bc21b860703ae0c7c209860b07aa0f6ca1381f3030e036424c87992a8a0e0c48f800129a600ac2b090b32ba611f43b5900d1e2e3f0c162903081b3) (ReplayFast.packedGroup 6 0x2e9a5bdcdbb2e4d2d6e46988d5239220f493b8ce515ee3b745754a73879a4a9252bc0a720b90b162988ac8855702dc9ad40d9884e084caba409f813e5f8c06c42298a6214cc4bb40d9858a2e04162822901b2062e5ca87fb171903661628b95058a03644fd82c514ae00ac04f9553082a032c40c818b0555295e29989708317056401585e5058a027c305818b15c62d84abe8b5085570564abd94711d363ac4155958f24261aa442f853300e23afc41d82410229036604f9553058a4c0406c83232e3a51344fd82ab96f617d42f282ab0c2a14ac5398b5b059619645a542ab91a623548e4883d0556486c52b508999ae14ac8444d9b815e0bfc67f8d9b04ed0b162f382c4a8bf00ac59a42c5813e5f8c1628c78a7eb4a5493b534d99ae02cca2f42c584521fec1628c5f013e0b149fa95532a3e4d3412a842f0faa56ec49b8a13140a0ccc205946eab7756ec5e0825508162fdc199946eab7725fcabe898caa3f510c04f546f85aa54129fac2c504521fec63382c5013e28d4b8e8abd01b2554c191944d16462fdc5e0921b28de216a99acc0917ae55f459d4c658a564cd2162c2c504521fec63b483f8b4a20fc632503d8a5614cc4ae42c5813e554c162903d0056279c12a80b319ae103c42a88751272281c17693f4a07b027c20a82c5005620640ac80cb207a14cc4b0921313025026059922783f63a7281ec2c50056547c5964f338c161574578814b2dee3a9c056962c8317062ca0483d51e66489c2db903caa3f02cc66b88551076547c4db55858a6624e2aa9c785266222941ed94692a461d44aa942c5813e1f9c191971d289a03645199301058a10bc3ea89e704aa335c207884f1112281c1998a14a60316dc98055538f4e1f2a162cef30bea0b1429582cb17de2acc32c8bb89de7169462342c58bea185446988d5239220f4b1b40d986461054b7686e30d924f7c77996ed0efa5b8c2e685cf2a8a1b2420a845b2b420b143e2825f0b225d9c06c546f885e1f54aef53f583f609ca9a6c02b16414ca6209831d28e908a61148c5aa3d700ac4b050a78bea2b2a5aac56916a93cce3d583d52dfe4ca25abcae90cfe2d5a76ec43307aa51d41f78db69be32a242b489d293bb58544ed49a38b8a235441e8cd713ba5b3456c46bb8d7613da155ccd715b508a604f8415269a587c155859d134614ac299962d064651d490b8229146710543c288a50d924ee41ed823587ea525a114c2cb02b23ccc7a18229046a08cc7978f6f2b0a37c24d1c09f05561674aa9934d20b22dec21785e511fa1e2c51989a32c5a02448f54a338f0a0f6c3e649a38bca554c9a6809f055641642fa861911aa20f446991c916f610bc67e86f111fa1e2c2ce961f082a5c7419194752c6e0366b71933b0b9e173406c904a8557027cb0f934d2aa6179415585290a5614cc4d184152e3a0c8ca3a8edd14662ae4b428bf29dbb0c8cb8e841528de245ca4c878b0de21d7c3ae86a12a464cc43be8159059640cc7b683f5214d0aae04f9553269a587c155802b0196171446a883d0c163b72155c5e52e3a0c8c9fa82ab2b76291ab21d5cd0d922a42155c415064651d4b8e85c511aa20f446991c90bca10bca4c86f12c6e5bb499d87c1055558de780962b24362ffa9fac3232e3a17949fa85c513f6234c8e48415064651d4b8e958e9dbb1574afa80ad1db958ae66b8a6294db5b345364b7b93f616945bd5059a0b2293a62aca4d0b4a3152b0fd34d2e864d3430596198ab640d2b0ad6cd152156d666b8b04ab1b5cac60195b508660f34ac64a5799ae295aae6ccd714d550de2999194a7ef17942fa861911aa20f49fb972b1162295a9fbccd714d14fd6ae689fea69b554c04f934d0a6616dc85d9301136d42ee2988c769e03335c4f342aba2020ab41558f012cea42ea9a6d553013e16dc9fa93f700564d34354940f01965b04941534d8bca49949a68b88a7ef4c049fb841518f251c42f285f50c32234c8e494372b1f29e490d8b60a86f5cac63b53018d52155c19193df2e4e1b6c97594372ed24c0423e53f5813e16dcaa9841527ea00ac065958f0d52503cb0a85e50bea186446a883d00565b04afa561582b2032cae88ead17a2052c52355f599ae2582aecd5d11d8d55ee056957aaba302b40598966ab1f032c2f2860b01ea15848cc8edd2b1e17d430c88d52bb220f4ad3558f971e563cae855d991aa20f42f2972b2ba7335c599558fab1e02bc5a255d192ce1b744e255cdab164704b668b56ab772b2cb4296cd180a47045e855b5ad9a2f3a9fac43727e9569e66b8ae0ab1f1bcc36e8b34ab1b1714ac688d28d771aec20053f78bca4fdaac6cc8115925b346db8339179d562e5b3968514fd4fde9fb89f8aaa75f8c04f53f5a7ea40d249fc5310a6624fa9fac45f023e509a9bbc19d276d3f367e68998a06340c44df42c588360b124d5d05f135521b63ff886c8d07109434152879002590a463c7fd118d1c463fe8710a3fb179cb554307860e03f607c80fca31f4ddc90b47378e6e463a1acc40d06b142ce85991fc86db0db49434599886616621c1c3df07054b5e3fd92d6a77b10ac9fa526d8ffe49b2976c42325d9401e20d900689871b242614833805631ca3cfc79f106503fe9de80fea54b0c44952446f8cae11ba82ed1f904b610d4188967108264172158c407056150de35897a099d3))) (q (ReplayFast.packedGroup 6 0x185ca3b937704f551d66728ba8a8bf0f045cf47a3889e1e8c229540f9e6631a290ec071078606d28f5c9b32a0a2ca2799c7fb18cd027e04f8c5a92133394543426b99ca2f02128c9e52a1624da04fc09f04d62424298853304a23ccca7e96ab2a9a2672799c251121209ac04f8d6f2d56561c7e6425192120944303809f2d4a577c8594f019e0220043fd8a289e0329543ff8a269b0b291461dc7fb148d2426305826b121230ecb55802b013e1584a7e92cd01963aec057967499ff335c42a883b19fd30ee04f82510c0e5a94015890904d6182c2b097e301962ce461d9552967326fc3fd89c09213027c6b78909148e2424aef826b0ffe2882484c09f04a25aac59c8d851e023ccc6b786070882179461691d1060603444844f339ade26fa780c26b16725a8a6c2cb392d5600ac04f8d6f166a5aacb1b826a96732ce4b558251013e0c6490e84870bca335c42a883b19fe2644abe89829673027cb55802b1ade2cd4b55802b04a2027c18c80cb088217d420a845b090e0e0c40c8f3312c61aa40568af102963a7475582411d3d09ae13596ab2b0a2ce261dc0af1d7509e6181827896730944a33826b2d5600ac59c46c38d860c149a84b398bca291cbed8f008f470c143d1426b84d6519c128426bad5609ac29989b684d709acb55940f1672517c61d945f080e17944e283051b0930ee181827919012ce6a07826b2d5617942fa84250c32237c44f94751876101c59c96810d060f044c94c3ba8ea09ac2f285f50c32237c44f96ab23d630ec0158afca81f5aac01580cb2d825aac30590352506157435485b7281d09aeb55826b21665b1cb55802b019609ac3059736ad8f5aac4e1802b0bca17d430c96bf91aa576641e95f484d75aac015809f2bb214ccb5f8fcd0632121c065841502b2484c40c8f431e5e09ac75656bf8a6647aaaecd6ab0056027c06596bf2d8e17d4aec56c78bca5bf430c56bf80562cf401585e50bea186446a883d1616179424396bb09a22bc2b5dcce512ad5abe2fa8c2ca8eb5474128521d87aa51d41f7921cad57094430396a5013d4d4620395e507ce4d326cdc6670cd65a1a128c251147d323617e94bc906f335c4f645658aca4d4215cc40921a1094604f94fd106e09445688c8d0ffe2a9a128c837191a0ae4015809f086a577c3bb8a651b3602bc8128a9104a22b5a812c7fb159d366e4a987fb12a120de04f94fd191a0ae4015860b204a14cc6cd8837259a02bcb49c0cb2b294b369668b1310022d12966c7ff0ff62c4241bc2b91b36409464696932d4614cc057802b01963aec03882ff19fe375c966883722aa138c270883d281e41a2966ce09259a3ad2b51c7ff184d5a4e0158b3d2c6f00ac3ff8b0c9b37409464682b90056027c21a95df28861ddcaa993350ff61b0c6cd53358bca4cd26cdc5331b362f62aa9cb3b0ff62cf2812cc8d0572027cb1b90252aa655363ff880113894096015809f019659d4b4993310f0a10644529523204a1e9c000954d0e063b0c3f4956caa9b229499895230f4e000420c87850bee179475d954d0e8a503c761859d0fd24a9430a5693a426056474d5675816659b64ad87ff12cd58deaef82b900563234b1b809f086a1054065845d0eee0e0c90996eaac6f259c3fd8964991b3234a7e809e991b323415c90b305723234963562d8a66253294fc43b253d323615c802b019632344a1d6c11d8e02cc4a14c8d8572179404f85f7191a185c30c877b23fa3f32646c2b90056032c04f88d311aa237c8e491c5107a227c3bd8ec72ba2328caa8878b02c232342fb88d3239249dc46a883d2cc23644b0f55b58a6657d2a8fd51f0ffe200456b551f955a1fec55742b9813e0ae4a7e95b52a3e2a9cb15c7ff1595547e04f951f29fa554cb0ac7ff10023202aa9d4fd2641547e04f951f0ffe53f463c551f813e53f4616809f2c6e547c2fb94c3109e472493b955102c22f9c3d58d9102b251142f295530c2254042db8f18aaa7185478b85572cdd547e2fb94fd0bca234c46a91c9107a49dcb3092310f5655440b08d91287136b646a883d2c550ae604f95b51b5a0ae45624db7879643fa15cc5e50bee0ae46db951f23fa185aa8fc8d311aa237c8e4883d113e58526dbc5f71b6e32ac6154db78bee234c46a91c9107a49dcb30843b11aa20f4469961f19ae0ce41e88db70f5e2c4a15cc5f70bca0ae430b91fd184d0ae646988d511be472441e889f2c2a17dc46991c924ee235441e8d6f063648c4b3082b907a2587a6d6c09f2c6e36b4a8f94fd214e554aa8fc09f29fa36b4b16951f25da237c44f8409089e0f0454d551f9b5a027c189931f2a3d58b66d695b5154d4c7e1e8931e9b5b58dcada809f29fa17dc2f28dad1956185c61591fd881258b48fe9533109e0694bc14dad91a6235446f91c9107a227cb0a85f711a6472493b85e517ce235441e88d3062636b410b8ce501ca2ed4be48856ac6f130c04f562da36a10248fe81ab2a65587e46f889f11aa20f446991c90bca50e4b0acc8d0c39577e3bd809eab77234c46a91c9107a49dc6728cd715d556d6a31809eab1f17d418b84352772547caa95575907a4172aa9ccab159d547e46a883d1be14d6e0fd8f2e96b72354b088b5aa60349dc60152a591a623548e4883d24ee56d282ecce519ae296276ecce519ae2bda6ddc8d311aa472441e927719ca) (q (ReplayFast.packedGroup 6 0x58ecb9586f115420c4ca2d937721fe0f0454e4aa1a7da2d8a539d3ed1819295e0da8a57022127764ee88d494af36dc44c89dd907a5cfc26d494399ce11a20dac111013e06d420485f50bca16842128223879651da0dacbcb0bea0f1c21285e5080a51dc2d08c728223044461681b50bca027c0888c732cea1684a8d861711a623548e2883d1942598452e843d12860ce41e8878509b6106477f955524fa088a4a1c5e5013e31cc270c5a10c2e235422cc83d287106d62f2809f08b2044463996750b42546c30b88d311aa471441e8ca1036a138429992c690af2f9c26dc78509b513862f28949133a262467281d70a625cac4be885712d906d604f8459022231cc2d0860b133614cc20d86c90dc6056481f90350fbe3c8c2e184e10f8a387c0d390088223116408881b4923705a40b38aa08c2705a490e41b5813e270c0da85330c2617cca858b3c8c2714cc67f8b40836b270c29985e5106617cc2d0861511b220ec0da861311f322bc0568071022a0c341798b9a8c27236441d88d5107a14cc03880ad2f9e04541868be0836b17944e188330b4214cc2f9861511ae213446a883d063e184c21b88a911f2024c1db8071036a05a4be78ba68c270c7c4e188330b4217cc29988a928d2295c4ee45798f1e15e2088c45902222e942d085f50bca185c46a883d2b6a2e9408886130bca17d42d0861711a64714650950b28862bfa309c5e50bea1684b5f861682232e942d089430bca246c08885310a665e3446988d5238a20f46508ce5132626145398c7a82232e9448d8c9316a217d42d085e50c26236441d88d5107a234c8e280ad0f2a0f8c3f686f124d20344038811096a32e9448d85f50b42179430988d3238a32845a88c092e562d825a8cba51236324c2fa85a10bca184c46a883d03ba13440a28d4917ae5cac5a84d49879a5b92649c5f50b42179430988d3238a3284932898f0bea168453996f7130131ee2098977130a59cc1e68d1d0f164e243c28c7b0f96019c925491b863e104c48d8942974b027c5d249438bca027c5d296751926032c4a14c93813e2e942f285f50b42185c46991c5194259d4ad28a9a991f0f548fc4ba5937220cc6a44b7b8b42565a5adc8d3238a2e925abd30b11a528b6555972317d509de180827693470f443c28da12aaa341c0c494008cff235441e8ce51b762a4222cca2d0cfe268c61685e50be6168430b88d5107a339421b84590eee3b7222cc43708260c7422c83db17a1268e33f8a2d16b6268c2d085f30bca185c46991c519422f9c2f285f30b42185c46991c518565cb45b680e71162085c58549a3886e16842f985e5013e185c46988d7238a213465089a318062dec18b80e703de2d5c0b097ed1a7a0334094806f036a56ec1db970e96f717942f9861711a64714b968b7199422d7a4d1cb710b4210dca0185e50be6185c46991c52e5a14c4994877713452dc62f285f30b42185c46a883d19ae4ca4599467f813e31fc51681d716b6179404f85f50cfe30dc29888b10c325cac58788d516e20c4c41e844101ce07bc12d8ce505b636345d7467f945a2d6c04f85f50bca19fc63e853119565cac46a883d171650545abc317086e096cadd467f8bea179463e85312e5632ac46a883d03ae17944588ce50cfe0c5c0f791c119262bca33fcb530cfe2b92516cb5b0bca027cb2f8a2d16f6168430b8b5711a62354557921b239220f40f396852462034410b8bec96af597c5ab819114ae2a8461cc1691f09295e2f285a10c2e235441e97932b0a4a946dd83e32b16295c0f04b578bca597c2d0861711aa20f45ab8ad72b9a14c418e91c113b92d5e2f285a10c2e235441e88d3239256140f380d1187217944588ce516ae0c5c10b91c115ed30e65cd831719ca47045f04b7bacbe17946478c3915aa32ac45888d311aa2d048e4883d063a49dc6728c0f23822f72536d27717d528b604f8b5b0bca2dec516809f2cbe16842f29675058a184c46991c519425634536958f14dd29b62d085e52cea0b14a018a6d0cfe4fda516c09f28c628b2addc0e72a5207ba5d2cca117cd2dee6149675154d2d6e04f8ba516b62decabacc292f1a531646a883d29852dee5bd80e70882075c2f2825b2e6630a4bc688d5107a3394b558baa96f7130c617978d11a623548e4883d14ba42b49184b5b863610d45ad80e7289a07bca6283f12a512d6e243831b0bca597c2618b7b2f1a23545ad9575107a58da5bdcc852cbe51345bd557591aa56ecaba56ab9a06105c6a986feaceb10c4bc94ba58bca027c5d2971d2cea30e4bc688d5107a3394b559230aceb2e94b8e85e52cea5e342d088d311aa471441e8ca119ca335cb558af915ba50e4b3983d108320ce43c592d518f55aae3648bacaceb2e94b8e8c2eac8720f4a0accd7165d2e962f2965f174a486ca268c852f1a168446a958b107a56146729642a4372abc5ba958518712e962f29415174a5e3446988d52392471441e90ad1942339466b8a810d92296a5d2d41503222dec555975b17d52dee56683230bca2e9430c8c070a5605945bd8c50974b234c46a91c9107a486c6728cd7174a1b2458054158bca5134b3a978d11a623548e4883d215a5052b3acc2f289b0c8ca265637864622a48e0905cabbf1f441d783ad0d423602ac3c5f318fd56162169792a8bf0f1ca2f53778812179c2fb842323fa) (ReplayFast.packedGroup 6 0x335c578453fae3a032c20a809f137214cc6638071299e1c5c0ac881916f23a9c6e98e9d0122135c26584990d523a8c7528eab0a7e47fcbba4459868a027c38a8c2d185211640c88aa90b42059c8568f7d10b620f4b30878f00021efc1e18f7488b32aa441f85e5215a116442d483f88321e1445283d10672525a38ac415013e597c4ba87152ba2032c3bd947103223abc48d883e8e2b027cb2f8975289a5ba46428ad10bca28b438a885a92eb105404f8a670ef651c40c8883f14d21ddc3c283db11eb08d4452483f819617944dc8533198e23d47578ebb107e2a544ba8cde94cf027ca2696e914ce29a653485e520ba213c4418a8b277a2a6a534d0ad10b620f466b84310bca5a0c5784a67a89a17945348a67153a55f45464a69966e513466b884f23925f046004a2d9a2e30124a1c61511aa1c5641e8edc868b1c542f2809f0dc61b241a2951b2c4a250c5bd861492873f3419093df2a0121ce41e8568868b5bb436485e5013e33bc18f88a9068a20cc04985290be616843e1861512864cec46988d50de2471441e88730ad22e8a4a1c5e5128614cc4e149438be6185446a883d118741a44614715813e28b426186c90dc6179438a8aa912862ed4b7a8b74928716842f28167086231949f785290a66305c35487610642266238ac5a109861b24b2f88a9068a14a430a88d311aa4724441883d0e2a235c4a14715a15a2e9c9de8a8a868b22a418f96ed0efa130c364947b0ba6173420d86e308ae1d8477e95a10e2a1a141fb800d068928b637186c902b2597c2f2860b10662de419093df1146170c7798a2d0bca3dac7aa84fb0c2919fe33f861491af49dcb038bb68edf1584859903489c317ccbc843e39a1e0c1e17e8a6885df0c1c177411189c20f8c088809f08121dbc91788d72f1a235446f883d113e335c9088afe91af10245978cd7107a22649088c008edf4ddc5638dad2f19138604f811107c61c042f284e10be6168430b88df113e343c2f285a10be6185c46988d5107a15a48e4965b159e11145ac8bd689c31c042f284e10ede1114917887916b22f8cace8b5289c3106c15184e103ae1114304922f019e23045ac8e5b23361a345bc930323863d3a270cc7b0bca0e4c91284e08edf4ddc56347018fca51ecb7685cd2a8a389c3be87f10e02191a270d37715a50f8e08883e309c214cc07c860b1a6203e450843e389c214cc07c85e5174a17cc2d0861511aa20f446b876f14ba138407c85e5174a168429985f30c2a235441e979307c61e523b7c60b09c203e446b85e5174a14cc088876f01f234c20f3d2a103cd1dbe20d80f91a961dbc3648b4891af235c07c80cb2d81235e07c81110a66182ca5c8d3089c3235c04f84e12ae92bde68b8af889c3324446b85e5013e13844dc85f30b42185c46a883d19ae5aea270c8d70bca027c57b8cd909c230a266cc111013e324e3048445261a4bd45f881d7082a5cbc66782d119b12bde46b81110bca027c57b8c9319fe13862f984e099ff2aac61b85f72c3e32aa649c5e5192638cc5a44c93975e2d460a5939e95ef235c088809f2de22bdc2f285a10be6185c46a883d19ae33945784af787262cbc4588c7c91570c8c45587a5249a507434887911b0128b657b88d491af2d4446b8c910222179404f8a2d18e626242d096851292075c222860925ea4c3469e81931a9d28b60888a2d187311145acc4170f0a2294aa286d71b9528b6088809f03222d646498a2d18725c145494c938626110c6ca825b082e5b84a4f80e12f9202dcaae95fe945b17945168531186d2d660c885e5185230e45ac4c91ad92044263dc53118f9235e04f88d718f52d665ac9585152531ee61485e50be6168430b8b7baa1e235246bd461013e04445bd85a10826179463d88d7118205649098f6d0f6e389c36b87de91af235c647c3b7199d31ee5248110974f33945404b7b949226e257bc83d15ed2d465a8858f02212d465a885e5013e2e9c61485f30b42185c46a883d16f617942d085f30c2e235441e88d32392085c06880e703ce54aa5d3cc8f16a304442f28b51174e48bc5a4c5f30b42185c46a883d0ad22d225d3d329115246da5a8c09f16a12d26541958516912dee672897c91af17cc2d0861711ae213446a883d16f633944a24b7bab0a497c5bd4b5193724ca46144af799ca2f2a539cce5175d088e82a822308a656041818b0493bb098494f486b878e2f42111c407080a2bda0dac4412b7504460da8111013e17944358c850be61684111841f1815088e204822290d717944358c7f0be616844ee861693470ce421e81d72b66097420b8da3134521ae4358c7e9287339454848c38ad2261a435c5e50be61684a178616836b04444a181b5022229cc43585e50b42324446a883d2f021e3c4618aa199ae2bf252bc3fb07e20de2461c3390bca1684bc0878b08320f443c2955506ee4f543e5486b94e6044404f8a5710d6590c44c486b884a17d42f28aa1080e52f434182e7076e0f0466b884f107a471446a88c30fda324430c878b2d021bc42ce852910d63032550d3ed160129ce0da8111013e295c2f28a730b425e043c7898f0bca1684bc0878f19221b2446f889f084a526437896751542343c54f973516c92a862f285a12f021e3c64886c911a64714b968c0294e726e436485f514e6227444a8cab18f929ce2f28a730a62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ccb448b9f1752179c204945f0ec924265fc85e717864b3c61048f78722027c0c8811118c63e14325c16902ce2a5a2e3c6fd036d0e460db922f072115e60a58bc0872306dc2c78111013e179ca21857909c2234c46a91c9107a33941c8457998424ddc55f43919752596c48441b7822231840db8111072223dc3258111013e31745fa85a10bea10ac3c785790b8e245a325c111036e0e4447b864a91f3044460e48f78ffe4f0a325c67f0b420e44088864b087a23dc20c833907a2307c2f392d52dce5e0247bc1110bce138446a88df107a227ca3a90bd177d192e32584db028a179cb3a84e1276e2a92325c5e72cea2a943258a868723027c08881b711ee510c62e85e707221fec27088d3238a32845fb43918bce2fec0b4842b0f1e0e44a678bc491ef06dc088809f2886318c79981110b4217d447b85c711f215e454b48f9a5ca2fda47bd67509c22d5c54b46598a7a252a2bccca102d215e2309c6c9107d06de04f8111036e318c2d08c69079649b20dbc5e70cb2044447b867f0cb2044460f971d022231a42d0811111f209ac4278853110621340db8b9f0c2625fa0dbc14b277a06dc4c648f982b210542d0811111520f5440c826b10a621345e0814b036e28b44af48f7a99e307a46bc98d01562bea45ac261002919662f386590222307c11ac8a50f0a106436483db046a1dda32cc67f022219645528ac312122a1c427888328864ef454b4659822219fc2d0809f2cbe22d46128bc72886052c32c8bfc916b42b442d8879907a09aa33fc09f0222318a09dcb6500ae2c0a088c13b0cfe04444008c768cff19fc09d809f0dfa209471988790be6168438088b50df61a9436d85e511ae14a43b092dd05ce18cc57793f11741235e30a96f711aa20f4461d7512c6922d62d085e5116a335c427885323922134b2d8a99151205a40d948b595de298cb7a8ae090f320940ac86fd08922de472d83e11e2119fe088933d0275079e20384212f7d06ce1e381b2827704ec04f867f03ce14c42f28c290be61684a6286148cff04ec1a28111013e079c29887fb0cfd0e9643c8445019e230497a88b50e1e0e946d1467f986a1114b128c290be65bdc48d41e78276079c619413b813e04ec1a281e71926087c13fc0cf11821a343048415086e075c9178b591c4e21e4981825f1b465a1cad595e0843f33bc649413b8222079c1a2813b043e1fec63c421f882a533ca3893348277027c08881e70cfe0d142f28cef106617cc09d85310ff6185446a88d9107a20ec46188f9138504ee67788330be619fc21b81d70bca235c45789a307b61e1445293b904fe0a24ad9837b027605140ab80092fda087c47b85330c2a235441e81dc91ef25dc4c983c304263e4246bc5f3138214ccb7b8bd6879b02b408a4345868a079c04f83cd11ae250c47b8aac928730ac29885f70bca30a42d081670c2a4fbc46a8429107a59842c7943891af079c1a283cd1552079c2f2809f185614c42fb88d70b42059cb7b93ef083a246e5ac8bac91af17dcb1286152dee234c5d791c90b1e29b21e6c09f079a235c56788f78a62179456385f30b4236b430a48d7813e0f342f285f711ee16840b388d70a6218549f788d5085220f442c8aa091af17dc04f83cd10b24c0446b885a91ef027c1e6843910b21ddc47b4859882a526c6e7924d0b9a1e0c98394e2879b10e41e68acd159e14c45ac85a10be65bdc54543cd887217942fb891b0b42059c1e6853127de10a4ad28b592dee2e8a1e6c91b199e10e42f283cd16b2569442c43cd82ce16842fb861527de23542168429107a300c1e6946116a923de6038bd311ee5f0248dca49106521662f985312602216c41e85310bca33945e74345813e04440f3867f2cbe0d1464188590a6232242988acf215a216c29888d7907a574a42cc5e510b2185446a883d2462573420a9471254921662f2902502ce10c49f74345813e04440f3867f21760d121f4c14b07d119fe2d08c82868b597c2f2867f068a211e8128ad0868b17940b3861527de234c21884292392211c5f68345115e235a423d5a5186919feb2f88bb2b4a185446991c90a7e5f0456987fb15a914fe60687fb181d10fe2089470868b4fbc218867e83cf079c1a2843f11821e2c62c85e5013e48bc4128c2916da2eac29f8be688b31e0c423443fae3a28420f3c3451c66027c21f845918e616842f985e51f9a185446991c9154e079c4cc47158a66216222cc345087e027c63994b9199e1dec1db88250b4217cc22c891b0a661c544b8491b8b4217cc2f2891b0c2911662d085f30bca246cb168614887f0d14412809f087e0d142f296f1128638cc22c497582d2059c549494395562fac53985f727e914fe0b4909e887f0d1404f860b0a7e0ce421f87a51aca0f443c885c32bbd1c560b3842d176e52cc42d883d02961c5248dc8d5107a234c8e495a72bc637c2455c2e928ad14fe2f288ab0f4a1e446148459954e2eacb7a8b6c868b0d1422c8c27082a027ca6788192e3a032c2f2853f0b4217cc48d95d112ea14cc4a1497582b2484c4b39227130d246e20a881912ea056448d85332bb2484c442897b277a260a4bdc959281225ea4bac3d512e928b60fd83c91e4925d60ac85a1123614cc909860b12ea02cc7548e9d1d42170c12286a91d5525d62998962923717d42d085e50c2a5bdc46a883d0e2b) (q (ReplayFast.packedGroup 6 0x179c2d8840923764b4c44e889517a631ccbe38b330f0a0f74366944b16292f4e4168b32941b107c4f8c8010bce1024ab7492d99421e3c48e886d107a042cb1a45c3882e0f740eb843d06725bbc6d08da31a0d0bee2288897238a270c650899081e3170c4fc85c301e21c5c17d892d125e5f7449b893f0bca5cac61c8940925b0bec2e1892d088a2d64503492d8b8603c45048a4700aa4b5c2f186bf24190bee07887170892170c17d88011a511b9620388c68b87170c4b880f110020e443cc82f910021c5c65c45c38dca03c42e18b4e8dcb03c440083910f321084078830f1002170c37292af18e617cc2d08bc68dcb17d4463840715e1170e4008ad881e303c452285c30ffe17245088a0c8b93209436486cd114a27fc4f788e31479170e2e1892d125e1b2436688a512561b9449b86bf26a1170e2e189f105ee10842e48dc7140917263cc85c913bd170e36486cd1dfe2294af585e31c3a14cc8a240f181e2170c5e987ff245e2f845fdd063036d2f4e07885c307222f3c2f783d106721e14bee9556978f179c93745c3887a182c91781b30dc21b342f78dc10fba0fbca8e8c730b42170c575c7ff17a1170e81f87c50f6e1f042e183af075a152493a806723ae1d5a078c0f1137a06cc3668aeb0ffe4a0a078c0f1179e2d1e77f85ef03652b66831839081e32f1c07881b30b4a2d1c3cc841f0b922b62078c0f1178f1ffc2d28aeb836607f45ec45a58d9a06ca078c2f703661b3407888df113e46cca11879915d503c60d986cd0b4a5e3463988330c0e1b842f781591b823c8c1f682cb23a24c342a480f129a64ae49b746e585ee4f122d2c5a52f2914862a880c10dca14846e446f7806a00bc09446f58846351a0c6c1d7088a033c4608bf1031a4bd206ac5fd0faa10b412a840b19ae213c8e491c5111255449928331066e0cd40b083af0f161fbc37b86f5055a03522abc5572c792f0e2a8906c976b05d4acd4baf8666084c68b816f2a7109de13b8d8f03c12e9e73a8e8f093e399a5d2ce591cba12c472a47e596ae1f925cfc3ef24692dee0068009032d0b4608f8bf0831b0b440c64b5796ae398448d4b57895e12ec25e8e6496ab3c6478181a31bbd2d4e73e9165095239b23f2d6691cf51d7600580091a7d020e005907c80fb020c03e801482334de4189825b0dc6401cb76947b0f02174437f86bd0eb21d74a90868b02320b7a3c8c409118d0a7eb07829e8d8b544c9ed86b28c731e4434a82de83fb17bc37087dd0efa37041f686e70fca1e349e7864681ab0954205934d12f64c9436281fd01ae035431c4b49a8d643fa592c6cf0db6548c41185648cf30c6c2f786e10aa21b9c33c87dc91eb0f6c20a87770f0a23d256ac6bf00852a5e1eb8a96825f0c9c097470f9182033c3cd92590e1d2afe6d8955e95430514790470988861b9c38488cd07de2a846d482630c8d2a863be92608e1319043848e208ca31944a89488d9dfe1734b5247918fca1e44a7b85cd02bd222ebf2844e871f0ccc3ea888b111a1fa4443838e953b10f46d241b58626096c0da4a97830616e40e947f588361fd2424c2fd2bc906d6b9c81b4905301ec00a47f58b7220a482847a588861fd21d2c41b03ae0e9204ac087012905460a881530029114e1e2845285571e94221831304b65fd41d78da907de0cfc15547f590921734a7a87f50e0e389a546d49b0f4a49341eb85d50b9a1c24383879f0c8e1e0caee87dc8faf16e4998878507ba20a497446e98b9e1b5c37487d71c4e1dc2539d5e719ad0806100801494db24ec18189e8838717b40e14a6988420bc46e6451b884a213c41e851b1b5d1d963b2848e8bf30ccc2fc4a67884601b2524c2eb13d125fe206825503f625ee059940719ad079e21083b9066656e40f3454185d60ee4199854092ef0c4c8f8495f92be1ca4ad7495f9fe61cec82141c3a8ca070a4a1c2eb011124ce3258ec6853f507c14f491ba28e462425b8e7c8ecb5dac3b2491784b610ec7fa490f81224b2a47bc4f726b92166b1996312f451d96347922905bd19fe88c8ed709fa449217dc2fb13ea472c49642fb85f20bec499464b815a02cc49545c78b6618aa0d9c111072209ac0d988f91002319a293cc21100231aa0d9c26b036e044404f85270b8e2094460878b18b2179c38092f502c2192c2d081b31781192e6108bf917062f0c59282eb113506ce6728853109a0ef40d98be48a4f06dc088809f0b8e064462e864b104a05642bc8f0284d706dc3b286092fce178cb9788f710b2105421c8111013e48bc33f927304d61e1445283db2772243c3348d7d06f648dc0ab800b00125fb429386d284d716842f9826b107a235485986149213263429e8bfa8ecb06dc42c8ccf0872044404f85e707aa064448485f30b421ddc3b24909906626e455f8bf90196331c0b28eae91ef06dc47b845988b21bea47bc1b70222027c6398ccf076e20942d085e71576059c1f48bbe90b306dc088809f043e179cb78885918c617cc2d096c90ecb192c3b28579077a2a1c2148c8f296521669948858877b0ef41f44765973e13861e483e987d233921c8c8790eca044433f83911dfe178c27088df113e4fb460f4391872204445fb48798eca5b240db476582221d9404f85e702b223dc270887911a923de4dc883316f2331c0658eac8ecb0e440db8111013e23dc10f89090b42) (ReplayFast.packedGroup 6 0x29fe1c88a5094fb29f463949d78722275a53ec81701e229f48318c2b1592027c2dc83dd14fe20cc21082f115c929fe564809f07ba1e1440385b9084229fc56d8ae588122f7cb818451028a310c44b808723925b140e84adb85d62cca53fcced065603d40798eeb1fe616349d44a7d902e03c453e906314fe17dc04f83dd0f0a201c20484df118e14c463046598c3232ac32c4a7f94fe027c1ee82f908421e144038f8f214e592253fc531157529f640b9063281a027c1ee8785100e58bc9f0481b8a7a206a538c39114491ac620486b093fb2b442368790921b5e944a6481782762d3a0f6c08703d904ee4fe813b1f1623d209dc9fd01e2205c09d4871900a552240bc3dd0d921ba4438881716e61fec5ba487187ba1ba4bee85e70d9221c42fb8b6d084629f44868a7109b605145ef91b5109e20f48e491c511aa187465194db0c2e18642ba872b172d29c65388b6525ca2e5a53ec3dd0dd25f7436480ff121a2e34538c4090bee29c48688b6094e332ac5bf490d97362e1c3c6c53106165c0a374c7851dfe2d6445295450b9a0fd436b86e90f1a1f2c34287f090e35f742f386c914e229f453a84090a6221c453f88ad8616592a438c3dd0b1e57c480445578d52155a09dc0f113fa29dc438813b104a31945b7413b914a1afc20c87850fc217bc1ee88ad1002205c5738b850b1e201c66b813b2bce2e5a456c4190f0a1f842f783dd15ba2dcc5b587fb19ae2dd4427858f100e4724afd48718f0a10644569483105a20fc4129659121a2e54972887115b658445ae490d97062e6457287cf16c522b658a8b6c8f9f02cc45640ff8b721e1420c83dd06725ddc3d5890d2aaa0ddc07f87ce978305145ef4b71877e4a3258ad06315c62e4c3618b80900f16e44034ae9a5522dba0b5c5f72392553c30e81eb20d621440b58ae895d714c456a4ad9acfe06ca4fecb4f15d62b645a38b15046a27f258ac3db0ff6333c4ff4aeb95b22d1c4fa88010ffe17244fe4ae98042001256ccad913f12b560b7960c956f15dc00048f3a40e545a387c60903ae1c3a447c8f3111d292e2f3853d156e292a482c1d71a4e097c4824abf97a25cac5e74a69979e1fec5e849e78a7a2f3a078c0f11791264ea698d8a8ff33a5c9a98e3a8b6f16dc9af42fb90863b8c3fc40f185f603c241bc837147503c6078899313ce309a2e5c5cb0f65279e21b94de9347167c60b499381e2533c77f85ef036e28824c1c2ed181d25e6299950a92df168452749598f1e14c4436470f8bde1c3a078c0f1179121c648e8b7081e303c45c4481790021ffc5cd46c599ae27aa358c5f5118d03c607882fb9872209420c87850fbe033c9c2881681e303c443896150d6221c417d97dd12b21b14bee84210812320417c8451113a22546308c7f0be632aa4acc4210722027c51e8a5314aa179429885f308120be493842fb90e21ac417d84212fba0f7417884090bce17d45ef964b178e0514621859d2da10bee2fa8409118e5f744d18391013e286c17d8a5090e31b24358c4490d6225bc43888010ffe4b3477f88a5080e0bac12a85ef0d7e4d34638487192b210242f386c510e225e45a28b2b168214c42f988b892f35e64634487187ba1e1420c842100862cd435f82eb04aa508c5ef8899028a21c455f496f92de10646e087ff114a1afc59a805718c125be366896b965a25a6bcc8c5a8d63112435887ff12d22fec7804969883237040d985c88d6331e435889598bea10244638c768d631b341c886b092130efc60848e384ba4e82362c5b90d8a054c362817d01020732358c9e72f3228d2306d5091b7d158ead486d2867b0cac1778ff6845314f42998a3a83f317d459a40f181e220cc0fc833d12d21b24bee89a31872179c4b792fd12d655344bc822912790cf607881f913021b24bee89a31872179c204954d106617cc19e88b9118e465219ed54d1066264c4e282fb9942249444f8a6883f303c441981f9169e17cc36497dd134630e49aa85e72cd627c4b358b6517361e3c3ff88fc83f320cc2f9842113e207e45e787990e022bac2d88bc083f320cc36497dd134630e464484090bce0bdc3ff964b0b624b4ca4e890881e303c422482fb0e2e0bbc2b1897113060f742f3878508321084400840917be11440a2889711320dec1bc91c5107a21c40fc833d2e5a58d430680cf118222943d086b10cd2191a306c9672ba209544da8ad52abd158e17d80f10c1a2d3c29e84490e2e0bbc19588010c16158c2f384092c96238a2b1c78508320f742b148e38bce2ba48228db28ac7033c9c288a521ee4cdc6bb85628c1b108440085e713e236cc02a85f318e6519c59a42fb8c1a25cc30680f11302179c3c2841907ba108422482fb05de259412a8959270a229447189b292b31024aa689c5297a2f7c3ea8897028a341444442fb88121e141ee8449107e2094366882d2896229463986bf05f61ffcb36805713690bee210844905f60bacb11960112b240f449ec78f11f918360788b150c1a2d3a496c5e70ffe24f2306c60d18e62e4c3c283dd107e2094366944b2bda24b4632c7ff172924b6b3585f30812179c6d99271167a24b456d460d8bce20b4a33860d15ce2e6cb3597d4962b03c45e48b151dfe17bc06588a50d7e1ffc17b8449181e2cf4412832b165202b475a4c0f84aa4f2a5f0c05718e12f4e2f18efe962b))) (q (ReplayFast.packedGroup 6 0x4024128824f00021eec823436183de05e40b996a50bae5ce407384410102367c1b288b4857f3bd407c82a306de0d8465b8401285a04a40958ec7057e1f04263809720a6492467a902684a33c8c804905706f61d8c11b8cb71fca406490488130942409a0c9c34701c20f740c9825117e203ac074815106f631640678505114a1c1c91642518efe0942150c3710541064e1a380e10832064c19c817b079e4e5468e92b504c208640a887888327064c8318785068e03841ee85e70dca42ccab68fcd084a512c8048377077e262a372c785068e03841ee860b258e512c8e646dd984a32845f246c5abea26ba243d23118490dde2998db316410ae63a987de83270d1c070844129bd046605688d681c3015c0708b470452064c4578119090d064e070834700ae08a4189931f01c20d1c02b84c301c20d1c02b82290626096c3768377168e064c3d282b88893345c50a42b9813e179c15c86e50dba1b14224816f25ca58342988a548dcb0ae42f389d113b2276c4e789cd0a62109449e42b9813e597c4eb8a3914e2286453f8a53057232aa114c229168e03841a3805728c21b24243cdd11e0111263c68a1a86ef03841a3946100ad03861a3805706ee38cc0708377100e06cc04f8193068e015c243883f08921f3c37287ff147a27bc5398a1c8f9f294c3ff8a248893276c3ff89ce81c30ddc1a380571c66201c1bb81b32902027c0c9834700ae121c07089db1452294c424842304f605bc41f8a1c81c3064c1bb88070366027ca4080e1068e015c243860b186220fc04f89d50dba11244f587cf14310386403809f0326597c30b88d5107a234c8e281b3068e015c27a80e1086209ec65181610f16364436e8cd7127121264b78c84900f1b341bb4787868e121c02b4377868e015cab2837720c606cc52281b31002288236ec391013e1b744034377a0c60e441a380570326559445d83771476289c4f6842310910dde0c9834700ae5594831839111761e1c3c2841916b20ce41e88d73068e015c0c9956520c61e1c1c888bb16b20ce43c2841907a20ddc33488a496b30e4404f81911f0a05bc509878d141d22ee4e889cf13b21b0c4e346c596d62892325c85b107a192a27ac09f0d8a22ea070c9d119ae271a05cc26101c213d405c80a4872717cc1c9495b8d2a165a49bd23d05bd23ce944943b1fa51c2e30d870a911b4a4caed437d86160c044ad4193868e015c0c984c320c60d1c02b8193115e2e6c2208b5906f9216647992c483270d1c02b888d03250df60db8f008327418c04f834700ae216407580e9173606cc5fd837d1e0236ac0c9437d888210643c2883f0fc222942e686db03e65fb493e8d6904160df20c9c60b17f60d1c02b885920c606cc49b809f01d62e6c780856103252fee1a3956b00ad21661a3805708825bec8e846c7ac662164b1886c72d512f862fa95868f0f0e4404f88bb14a229c436189ea84a31e1c1284b9b868e015c4468228828313dc0a042519b52033a114d063068e015c11484c3013e31cc2f9839104a108a683183910c1608a46984b99894e45ba499c5a112652d3e3e0837a945f4c8c86090a52211287e52689f1127524fe0ce939a9273278465089ee9267167c5174251926e032c4998250916b22d4a9349379f9e24e2325c40f0bce077a114c93f045224da0c9c34700ae11040eb92f51fd6064c0658ebb0c965d1450f4797a38e1e5c38f872523391e5e8d28731233d1e2622081d70f2e54841bc47818aa20c6c20c86e129061e243c086ff04c65d843ad868b2a410bee03482fa937f320429e89be8eef0f6c5a7405780ae22943c283db08221ddc04983f52c8a55546b64b858c7e18ec3d945c9881e4d322d2d37b1271112622489d480af015c2d28b8517321ffc2e44b998b4a015c07f8b99104a1b2441f8448973316945c3c0f113a91b9636686c9107e287c4f195670dc92e162d28a2096d7283c9728a288b4b169402b46e5939e345c5074057947e015cbee81b280af03fc2f9881700ae2d1c5278a4d13d21b9451148379866488461a46dd94264b9451e4449942e4b945274057883203fc2f9856d102e03c483187850b1e06cc3ef81910d7e015c216844903d23e1442d883d106e200450f86dd13c511260b78a1313c21b7450d405793a2273c02b89c6868b06cc52040ff81e203fc3fa8b6b10660c741a283d901250d162248b8509f20d145204b85a0c622ea5b5c8f501fd259e98886dd12cd2d3e049831d11e926ce4d987fb13692b9e2fb8d9710b620f4a8b91eb00aa2caa3fac0ff0fea2b9a59fd4dd18ed2c56b3f809e95cf418c04f47f587b21e143fa88f495b750143234a7d810220a216ac2d515951f5ebb881d28da31a8436842d58de62b2207fc81701fe1f5c61482d508321e1436487df0d7e015c59b42d585aa1f5c62e48bb836628e2403c39114711f5e16a80ff105a027a293d79912c1111e35485c1010e58f43e8925b03a10b5636680ff902e03c453e8ae701fe22ec61b9063114a149c35f8057167e1ba41ee81b314a103fe831809f15b610b42dc83dd266210643c28eff114a1f5c07f88070fa6174c2f186bf2d3a111c966865d0c8e095435a840106620b543ff8be085ab308c61e80b30faa103c16a81e095b70f7456d951e95cf20046149063013e0f743fd88010f0a1f5c4038b130dba4f0a56dc785100d) (q (ReplayFast.packedGroup 6 0x34459687d52846225c44c887b07ae0ac2103c0e71042081c61380f118f20d841dc8bfe86c317d4a88841d07ea05f4a8985e710a250c40a2859d29d6121c0e6420781e2309c1038c85180e2cdc2a08b90840f31e45ff81ef994246f480b40e781625acc1b081ef01ce5ce45f0817902e6179c1038317179204c40948529014e18649038cf6840f2f8405882071792169c6038c63166e30bc44885d28b4f309c2f380b10d5a109435a8c8b0c321674294812b014e50942d3906a8d6b234c46a91c5107a3284b1a8aff01662fda356cb3d181631a431bc41f0ba70ee465342078bce2f84b0d812b025214a4173861911a6237c8e2889f0b1e1024b25820717b1163e61a815317d1081e80b82071815136e5d18ca117b1121e04086b288330f1422744079ae226445f880d128fe033c1738dab0de22f544b9437783f622aa19fc17b03a63694040833f0d590dc619f86b282a73284614413b8f964cdc3f840b197a60ddc47a837102a60d1c07083dd016203fc2f980f10276418c20386170b3a1062203c8d511be20f444f94232c390dde0a9834701c20f7405880ff01e21e141bb859f080e512c55a4407868e02c447a815301e204ec55489fd159d0dde1a388f506e2054c05880ff0be603c409d861711aa237c41e889f28462abc52e92ef154a1b34556437182a60d1c05880f114c9054e5e988f50f0a0d1c058813b01c20f7407f815306ee2094366883f289615b420397c70b1e0dc2203c8df2a6e101a1bbc347016203fc09d88f502a60ddc2ce80e107ba106424384db028a57f4427883d238a2264a11883688331e1420c90631dfe22943e985cd266e1fdc1fa96452aaa4f522c7d7991881121e0a98347016203fc09d88f506e2508c44b91c91a2e2ffa1b8c37117d10dde21685f304f6185c0b788d511be20f444f94232bfa051442b41538f0a0d1c07083dd016203fc1bb859f02a6512c58c4153868e02c407f88f50be604ec0a9858f161a2cec3c88b3c82a7418c1a380b101fe23d42b6815316761e345914377868e02c409d842d01c20f7407f827b02de121c4128377107e1e2cb398b04890f418c1a380b101fe17cc30b88d5107a234c8e4813b085a09ec0b788f50ba6163c26d8145236a2c4497784868ba715b457d8b030f1a18da2ccceff0ba6173483188a50f0a1f343e983ab266e499c2cc875114651666b4e86ef0c8a1ad42cc87b28d97334c690440791a623548e2883d19ae1b74610438783aa072c2ce962086e34b9461a415396222be45848aeb161d02c605886e502a620943bf4153868e03841c3878507ba054c2ce80b106e220b459e86cb2896101c58d4371868e03841c380b106e22cf45978407a5ca2bfa1b8c34701c20e1c2fb80b1080e2c2c1b8870515fa0a8c0a7889716e11e066558b208e0b2d148318cab16550dc6211834701c217dc46988d5239220f40f491b502c22a820a9c5f701620d1c070815307ba20b441f882506ee179c3c5861711a647248e28ca31682345c58241538bee02c40a9834701c2179c30b88d311aa237c8e4883d113e0f743c2877f070e1c1420483e50c3a46d41b880d102c2051417396db14ae0fd4a9782e105b62c14348923d1a2e07442dc8b408e0b0d1c07083870efe17dc2f3861711a602c43828aff07ba472468b8b41161e553c8fb9063019626e46638ed68e0b0d1c07083870efe17dc2f3861711a602c43828b1315f20d1c07085b907ba17dc30b918d11a51c162dc91f71dfe418c06585cf0b9a3b7c656816baba22caa058c70502a602c42f38419068e03840b587810b3a0f743c283770fbe1f4c34387430ea258e4a4b478182a60d1c07083dd105a1b3441283772cbe1e2c30b978111aa5844561416b868e03840b58aa88e0b054c058834701c21dfc1c3870525da418c3c08ac1060e57923c0c6c315751c1683180b102a61dfc2038aad2a0622c45524407868e558c07040b1816210641a380e1080e0f743c2882d107e1b3441283770fbe1e2c5c286cf0e0a16743e9977d292d1c1695485e70bee185c1f2978111a6235406891c9107a335c3828d1718d91c164ca878117f918e638286392cf9101e1a380e1016205ac4128c35105a20fc61792e517d10dde20c87850fc2173c3ef87cb1aea21a20b5c41906ed02c63c4877f05460d1c0708199070e02c4604816b19110e1e1ee841904a2136a0b5c7d5068e03841ee85e70846101c0a7884f112e599cafe953308a209a40a296db0662224c1f5892510c2328c1c3861c829f179c954842302d502c695485e7084617dc182968117be225c44c91c9107a18740f59667009a04dc05880a9029e036c41788408f1317dc1a380e10f1230cc8fb9063138225e463347898bee0d1c07088b1059a1e248fb8c268f13418c4d7477f88860d1c070860b07ba1e1477f8709114a17343fb93370fa61704383cc432c311b960a98a628c6f2bdc58743d98bea10945e3437787b255e21b8d2ed08a10dbeaa8800526490d9605680ab14c10afe0b78ce8844b4824112868b09dd0a86904895b0449094619c939502a2064e0ed89dc82a70d1c070819306c20f740f7817902e65a942eb97390882039c0eb825103aa054c0a888b504c202e4052831b0542049431b87cd24b64d9a128c34701c2064c1b083dd03de5ce422080e703ae06f470f82510f820afcb89904684a3) (ReplayFast.packedGroup 6 0x4aa44db40b98bce02c44868a89214e02e430c412fabee4194156963a81af14ac58b40a996fe231c63040219806108c1eb82fd15c900160028c26800f19ccaa84005804205fc0028b2d08460c1c12b80a901ae001c097806d170104be003814f08121c5c21185f701f2066409b8cd7109e47248e2861d03d604bc3f541378636108c5fb83d7078a222a06bc0d7026e25a437e8206826f31a4bcc8b9481af0c6c06b813729822ffa09bc42300da31a206bc381026e1ab2054c25704b209ec003c14f0812179c21185f728460bac28d889717be07848e491c5029a0524054861d03d61fac2ba80d7000e4d3a13dc259029e095c33c8b6104f6225cba0427b884617dc8e491c50c3a1fac2ba95831721053e2a0814e825f15d4097414fa02e053c44b425983fa31e212bc4090bce108c2fb80b1178e50c413d8617076e058446988d5107a077c0f0814506960d3413481d111124d4c6ad417187720afa097d1c5009a1f543f687eb0cf605c4444812f07120cdc425417184ae096441a412f8faa0e24444833502e10016596817f060e31dc20485e7084617dcb8a8305112e2264b818bdf239220f4294814d029218740f581e1014e04bc07c82a300090c1e0588bc883cf02c45e7417f818a2b1205fd4fd158d0086062859d0042179c05f8aa90bee185c0a9c8d5107a101a05fc021017e054c21185e70bee167420283c528ed054e2ce85e70bee185c46a883d0162230a05fc0bf0042179c2ce80c502fe02c452c8a8702a65e6440b831b026f5b841f88638817f00842f3859d017e17dc211861711be227c09b8405202e0c1c0f38b2316762bfc29888b9151a2b8a183c59d017e00842f385f7084604dc30b88d5107a10140ef8149029a078446f889f11a6472407c830706c22cec59e88b906dd0d8641e840503c2077c66b836118d104de2ce85e70c2e237c44f88d5107a02c41988bc706162bd205fc0210bce167406280bf026e185c2e282c5231502fe0588a8f14b21b0c54340b991aa237c44f80be8043309c05c859d00420f640fe84230bee13e42f39431178e0f9430b827b07722354026883d236a58d40a68149012e21c40f3c5f70bce185c46f889f2e2a079c6048a8d17250f6605c8021018a179c0bfca630b3a05fc46f889f2e8105fe30b85b9072504de46f889f2e822992010c59d07b2108c2fb84f90bce2f1c1f2861704f62354026883d236a58d409b8021012e21c42fb81e702fd0f6606281bd81622a220bfc709102d02e661380b90a5216740de817f018a2b441e2926c837b167406281530bee108c2f381bd178d0c1e294859d060e05fe2fb84230bce2f1c30b82e711aa20f40bf43078b3a03142f38419084a52641ec872b060d106656b85370b822ae20dec61705ce235441e97172c6905feb8b8cf681733b8405c41538162296454882fd07b102e605c9034817f20f467b967714ca0d8456840b98b72167405c85c511a6237c8e2889f017e054c5b78837185d054e0628955083102fe05888170bce2afa05cc5b90b3a02e40de80bf02a6114c0bf420f82ba07649ab41bd817216e42ce815307ae10ec229817f041e06f41d783b107de086446644538bde1edc3738e950fb9054e06280b108a6171446988df238a227c5e58c8508ce054c5f54453818a114c2e288d311be471444f858f08cf4bb420cc4050831114e05885c511a6471426d417f87ae05fc21d8bb50029083e2dc854b0b3a0314058800d0012020423393b3087611cc1f783ad0102002409482e70a96124426285c511be227c1078453182d083e040854b00121244058820e898b020409480090a9602c4262820f89d2083c9c192ca89d30104a239248898b02c45dd44738bde531c020957708c5119e2f787c50dce1f74104851100811076b308be4880f530c60e43d3898a18621b0c40b0faa109423393990d050d26ae889b4867f14f42f384091a3d079e21081e685635ce41584331ad02335c5e242b187ae0cfa0f3c2eb178d078e1dd834881cf17cc6028bef0b3e5b0c60140c583c603142f9946718e503160f181e7018a2b8c6b882272d1a2bfa062c0e703c6079c07882b10662111430480ab2a1a167461383df03e64744763809b018a5dc401681d48663258c4cd840b1ae226446a68333080d0ac60f380e7165a26dc2f391bb1711079e0f381e30c1e2c34a338c730be6039c0f189b718b20b3463b41e783c6519c63985f303c6039c6b88c5903ce0ac457f8a0d16750ac62f38db3059a107c60441e798b2258c4e086c30a0a26ba0f1c1e3195e079c63c82b1184d078e1b083d301e2079c1988c79165a1f542f380ab171210bc12a82ed07be078c804433181e210342f38c3516de2c34a8d87d5085e0954a8b946f109e0cc419991c517d21fac0bd843d07ae51221e9c36103ce309c5f08b2d059a337463b436183ce31e4158c92d1659079e4db80e79042039cb6e8c7301ce309cb8380f11ae2079c4b5820795c62d8431b8b8083cf17ccb8380f1081a179c5f880df25ea367c04096dd05f605846b881fd171210840f388b905f214a429b8bc7188e167423984e883cf10842f98c0916760ee417581e72862226c2b88d3a81cf039c07885e7081a081c8ea951502f610f42f882b107a60cfc2ce861711aa20f40ef81450396046c447433f887a0cfa158c20701ce31e46138b892a2a)))) (q (q (ReplayFast.packedGroup 6 0x25604a8ac5000a0c4c11280bf010e17040548bf125ea5b7416880df01c60e1417d95192c7a507c01e96d10f864b22054c2b1000a1024189832105ce179cb358bdf028a05f45f0964918ee14c405440bf800a0c8405bc60b0e0d02560028095036a2a9c002809504b61bb405b8095081200140da85e70f4a2aec5648acb058a22b205bc0950986001204ac095074a2b1204ac095154e0254236825d081229dc56588c715910256002809501820974112834703da02dc5f080bf16da30b40028225068e02dc2f38c151856083cb6140bf97c2001411280f50bce05ecb3580bf20a644ccba6859f01ce0ee4a1840bfacd62f8420685e7171607bc5b38b7d077202fa0f7c1ef16bd025612e8005012a0d1c1128aa708120b5204ac25d000a025417c840d154e0b5623685e714ee0b5456588c72c760b1456042f989a6205a04ac487184e17041588087000a0894206966b012a0d2c2fa8be1171e32040be82f91781025646a88df107a227c8da844f028a0edc04a4487800a02dc305855b1886309c002822502f6141205bc5b90ca2544c05b8567090d1416b3580f5205e44cc2f38be12e9a167ca1883b901ce2d820bdd51d17c205ea12ec0050e020974364800484bb0014290825c86e341dc5ba842717d9083e60a859f185102de2dc86512a22544c303817d0b9e176c2b383ed07ee038c10780b72b7d0d2e2f380050c32185c294859d026204cc06f80a7017a367cb02906a84bb146c1a58aa7000a51ec2e6825d000a5bb43be86e32a8a0c0c110825f0c8e1a84517434b800a0d2c1128a888697001437193df114651ec2e6834b06e20976040830307ee09743c9434b88da14141a543718bce3fdc82690191c3e0dc429384fb09660bc45bb45278c3217142fa84b7189d0dc62f388d511be20f444f9635202e140c5fb417b87ae179c158951502f6167430b88d5107a46d40a281cb01020dc454e451b800a1b8ca3d93df0b9a449c8ea83930a0a2a241a58aa68a0b2aec2958ab28697255420485e70c32592446988d511be20f444f91b5089e29e456882058696081227fc423078a0c1a274c213077642a2262c42d09f2131457244dba54e2db2269c225151e2a0c3588a9082fb05f40e643859b3e0e12262c2f9179d11ce29888fc854f04a414d80810419081621787d5054d05ce19086fb17e24bd407180df0dbe05cc6cf80b70409119e2fb80a8874b0e94002445387ba1ba20f1c33303c509461e78250823303e408c429fa8420a7a223c40f12f50e9638083a488334b444db440789f250da1f5c53509fd0f960cc8ad887b316745ab43d38a422f0a135c19904d504de2118136872315b43fa4389833221e21b7c1d9122d011e0eb804686c31e742b2435783322d1a02bc34700ad03861a380e081ff0d1c07f434d8176238a0dbc199036d0cde0cc8390822313e408841b3833206ca19ac0f9261d0cc621d88c8854b109c152430788125ef200dc3fb00350c0e20d95a0857f134c33e427b89a611ea139c8012add09a63cc8004844b06d407841e187be074a002c005165903162999508800b0014062841503c20894b3f8cd5158a17dca8b950b109e14cc8e497b9170107860f089b684b3105402286e708c61b5435185b684af59fc6cd8474844b001420a83df03c220e2103d44f26a607520f5c7d703a9079e60481fb07763ef4ae29353288e4eea0f0c00507be02c420a947129aa20648048fd10456090c900406380c608920a7ca93081607ec0a7417f8bea1094a3b414f87760d5a0a4d3a1105204aa09cc2d514ed04de218842d16e900160028c26821f074c06bc13902b900862f29280800b043c06b85f7000a034421181eb2392225c94692a9004202c41e28956821f035c2fb800501a2108c0f591c9112e323206bc0c514c600842f380c501ae226441e95051299035e0628021000a034405897410812179c4a280ab2a0a5cec1818d59021e21541f38875048609ca010c5e7000a03440bf85f7084657dc0f5885b239220f444b91b5251a05141db8137004205240a78529088e035c590414f8bee108c0f5885b2392225c0a488d30f022cca0a4c83d19ae508c5c040218bee034421181eb2392225c430885b0bce0f942ce80b100422bbc2fb842303d6472444b83c525190086211840908a24a342f3883d2c6a46d40588cd704d200845df834b07d61f547198c6880435c5421180b10662405c01041378bee034421181eb2392225c9468409026e0f1421191c9112e11441788816826f2cb421185f701a207ac8e4889710b620f443086790bce58d4211840908a209a4b8a928d236a079c1a583eb0faa1c2464040bf8b3e51da05cc53307a5001e48e885b11aa001c30b4005818a001405c8137017e02e4062800502924aa44d68527029e38cc4b8414fa55217dc2f390b30c3223540a6c83d0d890526065894d06ca3b1a05fc0b9018a001405f81379f9a52ec2f381530c3102e609b81fd017104de05c80c5000a02fca5d85e7154e26645858c2d2a1654142948539109e4714a6d86f10d521b843ab40bf818a001405f8a632552258205fc005026e031405f892d159502fe0628005129902e600280b916160314a5d8148817302e40028137018a298c48685e7129a46eca858a770be602fa05cc0c5000a02e4a5d8b0b029330ac16689988173001406280b9026f) (q (ReplayFast.packedGroup 6 0x7ec13a886f10ee21ec8dc80d90ad22862108c0df2fc6054c1a28173ad1e037e613880118ee037c1088c270ffe19e41128173013e20b45e842258422130c33c8c270ffe037c6308b3500db0bf403681fb07ce111a108c0df04221ffc5ca80df02a603fc10887ff17a2084421087ff044a037c178822684bf21cc44c42278bce18cc527421182a603fc0b98225013e1484108881715ba27d4acc814b02b250acb79421182a603fc5d5822502e6027c0a980ff0a422c2c0a980ff044a05cc04f852104be5664a1585e7054a59dc427887b02b23c343708f1d0f56000438b838105221fa42178255044e084413682b2844f08940b9825f013e3704acc815301fe1484a1583ed07de1eac1d687c5044d0a4631a8803124e241a12fcb6f02a603fc0b98225013e1484148825f14062a0c5ce8aed2f820a94325425f844a037c1b8815301fe05cc04f852104bd0a4606f837102a603fc0b98225013e1484078825f9b8256640ac84030ee650ac1f08c350faa097c5078af9029628b212fc5e706660a94b3b884f10a62224440825506b2278a112c0df267a05cc2dc815301fe089419096ed0dc651ecaa293df0efa173c2e6830304be191c41186a10b2a1d62112c15301fe2eac0a980ff02e608942dc83d3161a089e2a881fb2ef23f0a112c15301fe2eac5b78b0d01be05ccac1837104aa102c1628c2517ca0ba417d417382a6037c71e817281bf38cc0a980df03fa079c1a240df82a603fc06f81e71795037e0a980df0e0207f437e81e7185229ec5c58c5d165e207c60041e78e960b8c1fa83ed06c22c94ae1933882e7054c61440df82a6519c37d817303fa48bc4608bf125ea1a94113878b01be0e140b0808118522f8c0f38bf900da2c020f3ce071135054e0a99463056106ce2ea829082a706cc0f3805702a629a4158841528e206cc16a87fb05d6089460542eb83ce06cc61d82d585621054a3881e702a60b520d9c1b328860ac20d9c1e700ae0bac5d082eb01e2205c15881e700ae0be40d98799008a1e843f986f115de2a24be0885f10fa036217cc057140d0bae0f382eb05f20c1c4f98a6f0b42059c2f384e0860f08944fd42f98562079c02b8159082a0bac66782f9142e16840d9814b0bde35ac78c42f983ce08940f689d4844b179c11242eb8562079c2b6821e83cf0ac4a7282f903ce1fec15882eb0eee2f62175c2b105f2079c3fd8821172a1fec56881ed1815079e15894e50562054ca3f831d03ce1ddc5eb41e787be0d1c4108b93159e079c17542fb87760e3a17cd68f05610bae0f68b0285ab179c5268c09044b168411242b1984e20040a98c7685570fbcb3240d796f6035a0f6c3bb0555054e0a988fb0f0e054c47d83230be659fcb8e944d0366179c15887010dc607b49ef85291266185446991c908922752158c1530ef6054c19188fb2e3a5134472967f036628244ea82b113c2284c4f982c583f60ba412a844685630eec2fc89ff055710b45d7415382a64cf461342a78b3e315a152d445144509762f3908883db130c0f6415382a609740f280e10ada38cc38081fd0dfa06cc0bd819113f228540b78d171a26216c41e82a5140a335c4ef42a59a2e05bc202808907720ccc152425d82a609744128e330e0207f437e81b3170e0a9c4e692b7138e27444e4841f2f750a9e37e87011c6623043c592f502c228544fd8a49113509760a981fd02f508960b483bc841f0fc46ae4153904a38cc38086fd02a6309c5c48bff1792250c59641b582de2ffa0a9c1fd0dfa1c04719882502a6083c55e8a9b14ca2a2c0da8a78841f07f42f386fd0e0238cc41285f30ada1bec460818d01e2089c5f892f5041e1b6c352878b0806037c0b083850102155c11292dd04ba225c46986150a521d8417392b30899097644188d117fd08962cf91d9188201b458c415383fa1c042b68153010e155c554820f908623020a9c5e70be654b44d1815283df234c46a91c9107a345c20e415382a61852032c065025106d6175880e822306dc95889d902222b020bdc8f9144104be0ba8ee4825b029c51f40e783fa038e05380bf866e28fa05bc9d3014f00144228095984e0254002812f0f32001405b83131b0e029c2948c4301ce170405f40a7800a02dc6c3844304b60c4c2fb85e70c1657dc30c80d111a6235446f94b5239220f444f861d2c6a46d49468161014e05141db81b50ab604b403d82ab247d02de002870108a602dc07182e72e0631dc2988c5a81c717040438423060e0edc1e280e2825f0014097831304b61bb4002812f02f6021c04a85c10626108c18383b70bee179c0f78619098602fe2118ae5061602fa0f7c8d311aa472441e861d236a05840a281b482f704bc04a800504b60c4c2fb85e70c16106c261855b188657dc30c80d111aa085c41e9635236a029c0a28977052e04b403d80812a4e5e3ca47412f812a09a4002812f0a5207b4204812f02f631da0f6c41b06421b2437184572dda55143b092eb2ae21a8497941b5810e36d2097c5e70bee186446a883d2c6a029c46f889f251a5c0c17395f701a210240da83c5102e04bc26f8c80836b001436486e32a8a0a9a0bec25b06261bb20bdc53108cd039e21184090bee179c1db95ef212641aa071c817098a2efa05fcc43010e108c0028313060e13fc1df8c03263e2f3a04ac269012a309a054d2a71859) (ReplayFast.packedGroup 6 0x53e06a84c301120ac40a78173161505ae06c966d04361ffc0b5421b815a2c220a7c14f05625a8a0a7c0890562053c616806d18c1053e06a82b101121b8423195990dce0fbc1f683f10ee61df437f82630c8e1a843ac875705ce14a42a48153056e0abc2ce82bd0ffe268c63995172df2213c42980d123922204172927904360a84bd9814e857b30d4055951703f6215443f883b2a0e2fca157c089055e31e215bc3d71a150ace2f985f514a50ac63bd80d484d702ac7644221a11615d46fa8f8d04763e1a06ac089267a03520c0c9e30ffe27ba0b9c7ff16690356613834720e205ccb3f80d90196105406a834710320604abd97d715c10606bec8ade82e71054044967f036e03541a380d902e60c7c371883306060fdc22d83df115208844548181142a1e3c5274173811259fc06a8173036e0ac442a887504d627a4176897e855f17d442c426b881a09ac4f24173acfe179c06a882128860acc1b282f3081a33dc4278855107621d41578533110604544bf8a5b00ea05cc37c8a5e856759fc06a97b910b620f4158d7cf2a2e2c8a157c37714c109ae055837684b3595497d4253aa0a2cf206ac08904a603540f38089036e0364410893a84ab0f5c68387d081ab022406a81e682a702240f340d581b225340448253036e036449d80d912e2036412980d5137220ccac181530faa10b4206899112c64f34362415381b202244e140d581b2054c06c808904a6270c12a88a908660f7c06a896284ab03644d7425381b20224b3f8eda83cf036476d411381b226543ff89888113079c04480d90c16044c3d28709019642cc2b0822504a6200475d8227815a02ac594422581b24cba089c0d904b2033c37888c10f1648bc222860903ae0954129880101120d1c69382250d72089c0898b8c84b3095412981e7011203f640080d90c1603cc2c680fd0f3242ccad640fd9002163406c80f3065603f4775425581b2022498c825383ce309a113c41b2b665294af04225819e349c35b88c10f424c0ca33860903ae17bc38787dd26ba158a108c0d90c1630ac29e80f325420cd42b0879906560bbc775420781b226620f6c5710001079e0f3808901b209fc10341e783ce10e404480d90c16081c2098833267e0b9c188879904d642cc07985612b4a493c10881ed07be169477641ed83da29dc2748a9883db17cc5c483eb03da2fda108cb93159e33c463342078c16036420a8089068e081c38490b30ac220647e181fb1659079e108841301b25f8c99f8311129e56940f3421380b6063a108c0d901120d1c3058207082a1c24859856110323f0c0fd8962840f036404481fd882a0ca499f41498a7a14cc5604089811211640a441818bce0c7c2098a15084e0ccc20682f302e6084c4428d67107a20341298cf68293022406c84152cfe1bf4bf18e330e024cfc1738ac50726079c0a48cc712163134be5970b08522d8a0a4c18115c6545c42791c9029106066cb92950301079e0a989b8830310343ca86cb1645054e4b881ed131d0226613815318b2022406c897101b2054c38081fd18b21bf404492fd131e258440f89ac82a7022406c81e71c661c0437e8c7312e2263c4a6894312c102260fe86fd0e0238cc04488c1019e1e2c378811325ba2d7c5708b7f0772370a089cbff05ee0ee40a9889b1132058441e86d301a20adc6df8b208113079c63986fd0e0238cc0448a7716be1abc570408983ce31cc0fe86fd0e020bdc0448a9915fa044c5fa408981122b120b9c3bb1269054e202953e8293345c5af40ffa17242c425c8e3881bf17042ae40d981be036404980d901be05cc103809f0292054c18e831701fe03c420a80450bde096440c87e103021f04a21825483030c5ca21818081b3037c0b98207013e0f6c20a87990bde20643f08d6b0f86084406c9463231d08460a480df07b610540b98207013e17bc3f087c31ad61e6440c83d5062e205c8c78e05024e089c1098ba0840f0524108817301be054ca3f83df0b720c7418b80ff215e205c1038649123e0894043812702361b9c2cd82272d32237430882af069d03660b9809f042203642b78611213a152c62a87fb20b105de0a58a3e8293037c20a81730292027c2f787e10f321b9ca31817701261f0c3e2918f11e50a467e287751e3109d60eb942726e20af4ae3417781be510ca31841502e6052404f85ef0fc20d1c3cc86e7041201140bb845d04b210dc0c087c104ab4b2c695891e83031e9c90b87d10c921a242cb92db25c105de06f9463082a05cc0a4809f0bde1f841a387990dce08243e187c5231e381409382271ac618447e2822f206d052606f8415068e05cca3f83df19d616e4a1f9463063a0fdc103921704aa01143d387d10d124cb40bb81812c36192404081270236052212ac0df02e651fca318415287e16e490b83df063a0d1c10382110449089e7ed86111fb908963248087024e310c2cd421181be05cc47d8b1482e7036406f815302e6105411380e1044a08440db85ef16f21f842b4877310a622043cc8ec5081607ec1e4835a844f037c0a980d902e61054a3f83df287e1ddc18e88191d8a08940fd8fbd077614fa112cbdb0ff62f72108ca530ff629420b9c0d901be054cb3f81b711f6290206cc0df02a65f8c1088173082a1c2483180450f32118c3d086bf0fe61bc45e58b8b28862cdc1748255081a))) (q (ReplayFast.packedGroup 6 0x25604480bf012a034c0a780ae81a7022406980e7015d034e0698e33015d034e04a8817011203640798ef501a606f206cc701015d035620b83cf0326094419c816d272a0802057c0af011202fe058845301c102be05f808901aa02fc3848095179e02bc05f80950f4a022419b800513be24bc13c8a04815f02540578baa817f025404480d9014e015c0788a89017e044404493768223022406c80a700ae025450340d9815e022419e8799022102fe04a80af011202fc0538057175502fe04a80f1027502560448095066e1c2404a80890bce02fcace937708424b749178a76817f02540449689017e02bca338c28817f02542b4884f23920224b448095015e2a9c61497c10f5e2f9a04ac0bf011202540b580e71421035638480e2812b05c405f80af068e02240028095088a48bc20d87a511821e6c06c40bf811202fc073816a817f05ac0a68171017e35bc6c394c118e605bc06a417181121c04002416b811204b40b5416f8be610140448171255224c20b5c0af011204443cc8709067905360578c268223182c088413b815e03cc04493151331044ebe78be481d7022404f802b000902be05780eb062e239207ec31108bd02be05780890c161dbc38480eb811203f4078881701d6029c071805708aa18145038bcb151202242f3958481d702bc04480eb07121e640fe40eb815e182c07e80f101d60446044876e81fb0d1c20a80af2fc603f4410821f04fe063207ed7e3011203f4b448c7281fb0224096968f017d03ae0448799000a02fa06cc609120902fe04480be81ab022400289d2817f169445940af811202bcb3f80be81a7034c4c040af811252e4002408982220224b0a80d502224c84044c08901b2418c4528eff0f0a03842e6845307ba04ec3cd80af01e2033c5f893371b5203ac07487d30cd20544be240af81fa200408880af159d036607e8801022202bc04480d90c1605ac54780f10e121e944f381e681fb035407e81130f4a2c2a07ec14d01b2099c83180cb022203f40b7860b015656520a6c0fd022202bc06a80891766292c5414111829a06040bd811103de062c3ff8b3d01b205340c587ff03021b340b982290f0a0f74a2589ab105a31cc2f982a710b1062e0c0817b022207bc06a8b0d03021e143668173029a035406c822907ba20b4a258c732a36304c0c541efadda1b8c0238315270d04460a680af2c5604420bdc14d015e0224078962b022702240788111815e035455440fd81aa081a057c111015e585408880af01aa4c82057c11101b202bc07e8709216503f608880af022605bc0f280d501f905be29e80d5011245dc8318bb2822702bc08880d902d6418c85940af82220364305816f02f602bc11481131002114c0f3c0cb044e5652089c0af01b205ec114816f0222035430584530196158475d80ab043502be0448111015e20045e740af82220354044817b02de07941088ba90f4a2bb4057811282f7044406a822482df418c08881e501aa1c240b580fd042105ae06a808901b22614400897c82270364305811104ce5a4a088c0d501b205340b5811102f608a41ee86cd0f0a512c60987ff20bd04460a680d501b205bc36486cd0c2608a4089882d022231ca0b5c14d0bee035406c817303021b3411486c90c261e14452882d07ba032c2f38c732896079c0b58eb71d761d4c3a78eb50fa6112c2ce81ef0c29079e06a81e70ffe0a9c2fb885883cf17dc0c5c9a310b106060a6817b81aa02245e887ff175505ce0a680d503cd05be06a808901b225f43ff8986829b20940b7411181b2053206ac0d502de05cc0bd90630302533c088418182de3e2c47a816e82f705bc06a80d920c642cc06a816f20c603640bd8229030220441ed8173082210d422d82e7019631dc3fd8c61015a182c2b08ed3166a02b4a8b93bf10aa090c9d1418181b205bc0bd822902e603540448391102e3e2c77f85e320c60f6c2cc8ae70b3a1c520bdc16f02f60364aa0822882f703640b780d502e608a483189b30bee02241c888171f1608a41ed859912ce16742e0896504ba26a20b9d6c902df02245e440d5846a0354b3f81b7011228240b7808910422a220b7c23502dd053668b814d10b505be06a967f036e0224504907102de022420a8cd5102e2bbc66997b882df022406c898081ab20940b9808902f60354a5c8a5881ab05ec20a80d501121c0471997e30dfa4cfc40b8af305ce05ba0bdd67f01aa022414a81731c66205c54482ed01a65be20b7d7b901a6217c42e887d110e2bf40b782b482e702240a7cc5901e1035606c89b6811303543fd8801029e022461640d582e61ffc06a8089029e4c820b9c0d5011232020a7c089029e05cc0db879902f5053e0b9814b068e053c0ac8153882a054a0b9c14f01aa02246c24153868e099c0fd88191e19053eab1814f104205cc06a808908da054c0c097cf109e47246cb884683030354044940e82e71e640b9817b81aa0224aa94173882a118c35f814f1306054e06a80890315053e06c80891672035604480d50562053c0a9817b02e606da0bdc4c3030105ce0a9814f0562035404487990dc256640fc86e70efa1bfc13186470d421d5c2948549161a1ffcb2996f713dd054e0a987ff011231e20a9c14f056205ec15880892d5e053c06a86e12b321b9c3be86ff04c6191c35087570a521524b37885902a5) (q (ReplayFast.packedGroup 6 0x166138045000a179c04484252b3a04b2002c045000a02bc2f38089084a56742fa80b7127624b44f440b78042130c50f40af800a02240ac82a51e45001602280af0042022400284c318ee10942fa89f1136d02be044800513361e640b94045818a008404a8089008a029c071817d015e179c20680d90ad220f405b8899078e567480b92ed0cf21e8c58240af8112038c010817d0bce02bc0a78569107a226405b91fd2b6e19e405c972102d502e604483e2816f025461a40af8112029c04a896e808b02540448045081a02bcb448569106620f444c816f185902be02285e7012a022405780d3106628a44a0906f016d02be02285e7012a02240578a29128241bc05c80b79ab227ba057c0450bce00840448005098617cc04a80af030230d4644841f017d011604a8089008a5a24639951d15a2025404493771869011604a8045016e034c529951d13b502de04a85f3148e179c0108089000a130c078861911aa20f43cc840d012a02bc3ca8c68808b008404481e50bee044400284c3016e4aa43cc8044816f1e6405b4111812a022451492a91281031604480c5004202542f381110ad220f446a86170be25a94236411182e2031205cc08910665a243cc80b8818b03142fa81111066034c04485e70c2e235441e85692cee484ca8689e8822303142fa8113011204442128799000a5a245368bc6822303142fa811301120444b44893b144654344f4802104b60c44ad141118222044a062c0950112031409d817f01a620cc0a6883d1132405c0b68a1c82ff10142f380890be6060420f9134827703142f38095011204ec069883318e654740a6883d11aa185c2fb965d13b629ac1e38d58827704ec0bdc09501125a24527413b811202bc06281130042025400292a915a234041e2813a818b179c08980950112031441e88d50c2e17140bd967f137d05ee04a96ae818b044c062814d9066034c2f380950ad2094c4a040c5812a053406241138bce02240bd8113080a0f140bf41138bce02240bd85f50c2e235441e811301120cdc069883309e9044e2f3808902f617d430b88d5107a234c8e283371942062c08980fd1262134450940fd882a008421a808901fa0012089c1131335062e044817b066e062c51f808900425c7c002418b82e6266a0c0c095181505ee04a8089066e02e406980af0bce17cc30b88d5107a5f3c63041778882062410c91f518920ed20b7c089242205b61ab80950112088c4ca413b812a322494389c281e302544df40e79ad60ec202bc09501122a94b31925d08d1015604a8089184a2fb42998ad4808b0254044899f12a627148ca89b5080a179418590648043025402a805707ca03d40db85ef082a008421b80f1068e022402294e30fc205b43219443242a11740b7905280ab015c01080f101ce015412f90bc81a7022400280a71065015602a8b6c80af022409d8057000a1e64073805501a5039e02a80e682db00840a680f0827701544fd405780aa0224096897280ab015409d83e500aa015c01080f1011210bc2f3959d184d04ee04a80f500aa066402b802101e20d1c0ac814b1e3e1bcc63b405580ae00840788089027605dc0b685e709a2015451a967f148905de0b68171127505be3dc8d6b04ea5d320b6c021104204ee02b842f004203c4044816f0276288417b817717bd04ee6138089000a0084078813b113a225402b879902d905be0bd8a3f004203c402b81110112029c2f385f502de106430c417b94420224053899882e702242688c1e82df101421788d311aa237c41e889f2cee1144102844e82db02242348c5a829b0224b4440578112008402b819901e20d1c5a840b78112025407180b7133d015e04a8057018b04445274057804203c404480e30172001441980c50be6179c044809501c602bc7f18056818b008407880c50173179c044809501c603ac51e8941056602e2062c08901c600840788005106617cc06280b710420082062c0951042267a05bc089012a038cb138c250bce031467b405781121084235402182da29e405b814d02da022401080a700ae038c2f38a8b085e02242b4959d109e4714b968acf2cfe2aa205bc02102da022405b414d829a05b65c4802102da05bc0b883e501124ddc6134171811204b20b7c089014e015c51f8bc9011215a442791c5167d05b604a8c7882d7025463f414f8112029c06cc095148d00860108a7702d6015c01080d9029e10bc0b681712cfe05ba0b8c14f01b200840b58057085e05b40b885e701122a9c6d98a6282e310bc0b6879902df022419b89d109a2272a0b6c0890bce24a44a283e52b3a25220b5c089000a1e6406c8021011200140a7842f129e05b43648089000a41c40b58a870b622a0a0b6c08908d22af20b5c8df113e2aa417b95bc829f00840a640078bee0224003402181b20224010967f029e1e646e0840315d20224058800502b23c8c2fb8d890549053e01080890f3202c400292828043022419b816b029e24ec0108089066e205c26889f682d703644db8089000a4aa43649071184d00860448337004228da0a7c089066e025451e89ff0042250206cc0d91589053604a8ad08277101496940d981b22e22088c08904d1039e04a8b8e81b326dc06c80891aa231da06cc0d9012a320206cc9b70112179c40d40d39702205c04484d0817f101413940af9386) (ReplayFast.packedGroup 6 0x401497f93730f865a6c7c08001209e3c7c2ba819f004e21940a240eb80ae412481d8ff300de08fc124807901d63f2c80290150cc651e425b8655029e3c7a02bc68b207632fc0dd871700ae0434914862b1c324054bac81728097351402588bd0f8e3fcc802823d04923f2c9eb8e188097126426684e520463864078804b1fe503c62728e1909b2405424c87c70f821eec802904f0002090c3b18fcb1026150c78f4079835a068c80292ff1f01012e02582331fc1012e025823f04923f2c802816328224bfc7618f1f1f020064083819b2ac201e4000881d073e357c41782a326ea3bc2075cff30cc2386481d868b0d5604349c581bb1d864124083826f01d612ac914902281d703c4a4a855127d603aa078c95d01e20a6c2a69242821b3fcc70c903b205e12f408681710c5603c20b8ce191fe604ccb04817080af015cbfc901480af40ec81784af0c56015a0b9ce19003e40bc7f9810d01e2054c099904902c605c611f8fca82df34dc1258231047a09248088fd71f7e4f5c706416d896a480c450416ba06e15cc80f4005800a478a0a9c0050a89053e00285ae829b00146794149800a26c20a2c0050b5104ee00285ac825b00146434113800a2ec2088c005146104260028b2681fb001452140f1800a269a075c005163903a6074818881c73d4c070cf65093e3d6a06cc78f07863e9a069c3cb07862622068c2f505e22672063c5ed2edd031622194328187432c861849f218902e601080b18b7e330c2df80af11d218ac2aa80bf18f216fc315854f01722b143fe80b10d86317205cd4f1159253c462f94f114ce2f3a057c0af18fe53c463e87fd165e16fc2f6862b0aaa02fca7888a30186031c62840af8b7e53c405785ed0c56155405f80b9018a2cd42df85ed0c56155405f841b2ede228c3f180d104b60c4c05b96a718ad0346a7880f50aaa16fc62796a7024e04744af868b05522e52062c0c5189e2cf4063c41b1146096c18987e3016e38ba062c0c311462cd2061c0f5207e409c8298fdf203102e62df85ed0c56189c2aa85f111d21ff405c80b114c502fea208491275a572a05cc7fd0a52106c45187e30d7e1d045c4825b06261d9405880b71c5e2aca05bc1232b2502c681f90270ae615c49739550815f53c463b40a78bd6147a04cc6e12b323f1c33a8da6812b1f941ec8095123612cc8a64095897e4282044ce43218e04247674057800a312a02ac5bd2f5d011e30188e6808b512c2ae402b800a2f32010c00518e9006e0028b30800f26ec002c0890042001405880e1082e096c053800703ae11046a9801b1a060c5406180c68037006c0158425000a038406980890bce1024022804719421e3c48e892511fa20f444f963502161142023c01b0056011419f8005011202c407080070b86300a022c02b0036001404480e101a601146508925113e219a022c00501c2022405880a7000e170c4c7402b8056179c00d8005011202c40708021000e170c06985f310225f748bb8b5b0c3100ae2f3801b000a022405880e10042029c00385c301a620444ce89892fba10ac3c78473132d006e00d802b083e10242f3800501c2034c2f98089014e02c404a97dd008a09cc63884070c1901160028095011202c407097dd003600ac20f84090bce034c2f980a7138a465418592708057006c2f38005011202c407080a7000e170c06985f3012a265460897dd0a7a18345fe401b8bce001404480b101c2008412d80a7000e11042e180d30be6204420b8095133e30f402397dd0a7a365461296270c32235446c883d107607740a283dd0f0a364c1bd8d7b061a04540378075183617040e881792a520a1c6b6801b0ba24832003c089000a02c43648089000a02c400397dd000a038405785e700aa034c2f9802b084a01144f8814918061e3c43640458112001407080a7015e00ac02a80d3128e252c4ac89508057015400280e101a6022405380b10042204402b8948800f022400280b12fba022400280e100aa034c97280af1806001c00280e101a6022497280a7067e1e344c64007800a038406980550bce001c41e843101124b9405880211022029c057802b008a2f940ee917707ba051467e91e92db60e1c37880d106760b4c02e81970112001405880e10f0a364c05380212db60e1c0e782d300ba0262057c00501c20224058809f00410156044800501625f74044800501621b242f3800501c2034c2f98089014e02c40108811012a0154561895315ae2abc673865880ab179c00280e101a6022405380b10042204404a809f015e01544cf40af800a038404480a7012a4aa44e2878d1369027e1b780d4800b2f240108089000a10d420a809f014e038c0be83170bde59fc22d87e1103205643e180af02963cbc7a182411edd02be04489e906aa293204fc005082a03140108089015e02e44198819013e59fc1f2831901d6032c4f5826b01e1027e0028415018a02bc05c88331032510c0ac80bf013e17bc23187e10d7e1dcc05b85690296214c440835902a62bfa05bc08901b217d407880b713d103c60ac892b24264d6a06cc40d0bce02546448b3d128202ac13b40bf817220cc04a8849137217d405f814b02a62cda05fc08914a20b344f540b9811217cc2d0817b1276134451b87992cfe02242d089e9149a0b3449d40b7af52542a057c0fd000901164c492e51291))))) (q (q (q (ReplayFast.packedGroup 6 0x7e00c94f306420c4c00f93331b06089c0588127024a153c2aa9131004a029c61f801f0a9e155400c82d106260c846c19333024e44c40588227024a0094053804d063a0b9c123824f047602d47588cbb1d663adc078c27d050a0e54a5040b58aaa140455980b516d2108c3198e8b169502d62168c150c663a2c5dc404d86260c846c19131024a049c6eb8c3f0a06013470b40a78972494425a8c99271a1a3c70990790d6e191a012d1311c2a3afc05384b724a2009481b40a7a26230fc2819041009b0a2465a8e04804b4c4c2c29559043d007e00c8601064240bc09381250a9e155470c8ec3003e12e4821974b0fe1007e61f850320920a247e5822d048e3f8445e904280330304113832106260c7407a80fb0bae180c0f78025009a38640538c5f003240bc2aa861f04be40ec1298193035a30545bb8c450e222ac200cc0c101f6175c0268321014e317c0f78025062603d41138e1901f200647e5828901e2412200cc01f0032091c82140a783de0c4c19080f5014e40bc27d84fd20920a3c76140a7844e03ec2ff8603004a07bc2ec8313064203d405881250c3e3b0c12f82530a0606441cb90490736238203ec28d080101362a780a6804b07bc07d85d706260c8407a82670242046c1af820700fa04d408d8121024e03e48178ec31de2086c01284fd012e3e0405a804d1009081e06080fb0bae049c053812103de17fc189832101ea4eb48178ec3204613f424d8c3e83df0c4c19080f5018240520c9c1930f8652aa0c9c1ef0326131c74384b9233d03ee189832101ea030480a8d4501f6081c8028269205e049c1314269a00a351418982670436098e70c82371fc2533403383a3074e492c66592ca843703e4090811b00b63b0c778802509fa025c05a882710564a2c453891520863dc49258268840f03ec0608313064203d480a822701620c7413380f9040e40bc10d812102365dfc7618ef11fc2009427e8097016a209c415928b114e24548218f7104c5086e189832101ea0c740588227018203ec1039015205e3864259810104d63c7c0d4903b0b7616cc1374207876e03d4093811f0aaa386410d826d098e081c13585b31e3e09be24682ca84db40ec0d48f1f04d705641e892f884374d2421e81a59d160f8207dc0c106260c8407a9015044e099c7c081a5200a03ec10d811f2769069607c81a5033a068481d8f1f1c32049c090811b205e3b0c778802509fa025c05a882710564a2c4538915208642d47b882699fc2098e9f3902284370c4c19080f51f02030480a8227016203ec093855504be386431087c70436410c25c946502b20f4454a425d899e4eb2060c25d018218aa12fd03b1c32068c7c04253a07640140d68e18836f173c9e940c18b7609740608121006606dc23b40c184ba094c18980c108ee50843ae425d84ba153c31082be84bb153c2aa8127044e0974404820084bb153c2aa812704a6089c0588477007a4b6c0ca83a108ea495ca7d425384a6047c2a78555269207d41fb829e84a74af44514251a6c611f423a803d0b760652126c02308f508fe2c292e303cd08d6b4b91291f4a4472119d3c92586280a118d037046245fc2ba8fb0846315c42b98fb4845316ec948875d08f5089e0588a3e844b0fb46e24223a5b24b8a0f3c1e7211a4c9c833410799a2041a10fcf7f03363c6a10dcf8103363c7a108cfb31f62126c7d64207a4921f1cb69420587960f0c5f2420196aa08040cd81a91ef90806709819f1be502c6058802083ff17fc2c885cf28c907f691c940b002200240e981cd07ba05720fcc66b090507ae2f68e8b28ca02e2058c1eb083602c20f7c4b5096e3a3a058c5ed0fc2521c3c280b083d70c74613412b8b7e0082060c54f01825e6c0958083036d079e84681e70966126c73841e79cca129c89c41e5a36246bc39791988153136c0548b7483bb18ac0104043a95a11dc3898042837b174477c41b78bd65d946d385d7295d03260ba80c8835701ec0408123023a41cc53e41978bfe16d43294193974e064c25684a122b1064e8bd84b9227906360c696911c950636b5684b70956434a0c5c38d0316438c26090e4831712ac25690f8831310dc65e8603242a047c07d4181a8ba2e220bfc5bf0fa505f6745802082f72c7c8568b1a82f323043cd80cf0d1a38ac37d4117822e07aa0b9c53520b505c67d99121033a3d920a9cf6f1f6e0674897414fae8e37cc0d38f02828b48ac385410d82ce05a454f410799f232640cd8d1080f31984333876080af1cdc879872b0e7a46aa025c4e32a7500661168fe100f240ec00c804b09b2412480a805701e31ccc82940eb89ba4a3a013c1ab029900660138d4500961f04824904f003238649eb90b5268e54947e58f1f202a3b0c1a98271216d0066013931700964124345806f0f8e40141218fcb18a649549e08ec320ea1c5c817801900ae505c80a40578966054a013cff3004e015c82180eb1c3209243e3900481d7015c82180270f82413c02590491fe6351402e93d7216a4d1c7e58f1f202a09b411e835303fe401427d8503039240bcaea8ec280af009c7f9824d0482092c70c8fcb200a0724bf540279fe640ec0139043049a09041258e191f96401401897eb26e64f640cc80011f0215d40a29229118a408c94584a91981009e81d8ff31a8a015c82480eb1c324f5c7e5826d047a) (q (ReplayFast.packedGroup 6 0x10f430185ed0db61b3c683802900821d7c6ab957701f604443f0945101d1044602081d7000e1b6c3678d0700521df43ec9523066209840bb4041800e184c37194cb0042071c37080cb11d2056421e86030bda1b6c3678d0700521d4c31185bb1ad64bdcb07804101d20e7416181f681d30fc421e8b9f01d20b92084c0cb2bd20c947a18f3f1e823a7c3f4834881fb00840e380070dc21b8c474861303861b6c3678d070fa216ec2d98071ac1e1f2c3e88a3f02b2532c04880712426037c07e8077134903f66f082451bdd037e0658ea11bca3d347a280b58972064a038c091147e01140658a3f00e22404b6f8dd91226593c0c940458796006e1e48bac800f184c37e80290036001ca51954528f6174468d8d07008a0f5c0ac80b51e463c7c00087e902590116014801b000e5514111947b0ba2346c32386a10eae1e6468387d1294622a430980df02b202d4089401b836200a418d8021043e15649d387e30eae1f0c0bd4007844606c43098029003659fc3738dc103be0fbc1f683f10eae50142a685490c8e001c123915502b202d408880751bbd006e08487e30bda082402287830052006c3ab861301fa037c12a41098412088c02287830c8e00a400d87570362184c1f783ed082a1f6c12380fd064a097c10c8553004a519424840fd8196001c08480fc848f0adc19240458052006c3ab80cb0c264e9c003810901fa0f5c02240fd82b203f2104c02900361d5c0d8820905721f741f897aa8413087c01080290fc6006c3ab86130aa6082206ec1590196492416580dc841318f41f886bd0bae082431385bf0f8a243a06ec1931d35006e11181b10c2600a435287550d42191ca218325003603742f693a70d7a1f049d842238efa1e7c2e787dc8037511c00380cb003506c60d8802083bf1a8435280292b3237043be83f115b506c601487590d421a942f693a70fc61df43e083f10c8e1af40d4c5d70c4d05ee3e087b507de0fb4aef4113947e3c441e583c90225044604880072106044207ece9b016b02d407e402980520082070d2d925c100a60d4862b00521d0c3e093a6805316fc2dd859d0352171ca518e8b0bda00a4acc93a721021f8451f81590db61b3c20194cb271a0384165817b038e05c46208161032217a468381df0f96214c1db94b082f7064c06580911ba63aac1238e9c82e316fc51f85bb0b3a528c74581c7188217a40ef884f10a6472442681711e163c1412381b082e301b454a86fd02ce05ec60c8a67177901b65428aa300da297a070c5bb005256649d3960f0b7e06a42e381e70122071c11185bf0b7600a4acc93a72c1e06a40f38091038e3a2ca5194cb20f61d1c36786db02b228fc2e380e104a62de409ac21102ce093c68381710aee04d41a98a8881c30844b8c80e10f7e05c40718b79048215dc8b3425384a63d7c24d8f5684a71294129421184223ecc7d5849f1f5d093e127821084a712c47a8402983523a2c2e385bb0b7e1e0c134802904d617b43a387e319664e34a518325038e094c090862903ce026423a425384120c942df81590b764e343e287b70452079c83d823f210e2e7c51f825301c109ae2f6874704d61c4c23a8039210909ae2f6874725e20b2c0ac8f1d18823c5c27d8f12805306a43be87830f8a528c745802925361fe211fd2d9047d06a63a4826b0f0600842a685592946154c7688475032606a42d985bf271a024492441a98e8a00842a685592946154c76881930bda09ac3c18475196609a43a4874d035257a401541a9a8ca4e320c9c1a92a9500ae01596b5032509b6048804c84d71d1413142698f0619da131d3a70041097e35087a90e06086434c41e58f064e9a02bc1e521e6015c39c8733220500ae23f8193093a12a486c401b80360424758401b805607ec00d40f18aaa03c2030d2f500c22fc20a4c49524461c4a084c0f90211045e0518400821302b40a48108816b052c01540a78f821d5a026c117147d007e00f80a7009a02d473740e181c25c6a129c2530423084425884a51f51094e47f824f82ce05a454c423b83220b2c54a8f02844f1c9c39f87330e723fcc7f893431fdd045e0ac819481e316f40788087022e04c210fc5ed0041086e8198343031d052605580b3029106a613380ab0b0d068e0d181a9033e37520d1ce990346374a103c14b179d06060c08f511ebe12d47ae418183023da424e8f56830312a40c041ef88ea583c9f941e583ca464c38e8723235906b60d184c103523c2a0c9d0f92d62438a0c0c49f1ea905c60b881812322126c8ad4181894a127c8a44171a2d64504258917e826b45f48b484b1227d046e889911b09423962070c17101c23d4c0ce8faa81c3127c25880e1033a3eba07dd4cb215503c604385550265033e7db8e9303363dba060c6b70a4502d605384a51d0502c67e19651168638da053c01f009a12ec2518e70809b12fc25e8b98804b01a41da87ad28d9007e5a99165098212ac8b3401980420064378801f019e007c00c832118ee06043798c78803f0c4c19082270032007c09c831d015225541e58025018218ac0938555226617b420d80c70fc65a9c344828920fe3812012c59d0b7616cc899974d00ee059c98d8bb6803f0064378937f0f42031a00cc0190c9a03041908313003e40548068d83024e15548988e0d202234dc123824f04763efc7fc80f11fad) (ReplayFast.packedGroup 6 0x1de03b8c46803f13bc00f8c4680f301e423d40e7a492311a06fd45d0041037627581e7188d02ae3638c468133026439a872d1fdd02667fb8731208d01c665483e70b9100a62df800728fe0f7c659908129ca51f400c969d0f061aac1b1401d8bfe5382003c0210bda00742df8029000e1a843de87c3274e1f843a795230366188a036c48f0c861904038402b88ea583c0f24007803a00a41ef80dd0156001c01085ed0b7e53c447494a31d16519463980bf00564e9c3c187b908ea01b436381bf2d2e4df2036c0cb03263af40f68eb880570084a5180cb0c5655dc3a994cb0056064c75f8eb104823ad2015c1990d8e00aca7381bf2be60604036937c8053001c01085ed003a16fca518e8b11d6519431580990ece1f446a180290ea61fe2014c021003a0264a7894a3005232cc3ac8325000e00842f687e307e20fb400e85bf01321d9ca3288eb0fa2350c05594f111d23a2c01482e52b9e4a4c0ae8d988133008400e85bf0bda189c2eb862b00521a94350874f0bda026206ec0ab0a3a008204cd3a70fc61df41f886ea80db06d40368fad093a3ec2036c14d09523ea2012ce3f0aea37da00ec021257e1c5c00380210bda007406e90810f8a0094a51967f0f721f0c0e18e8b04ae5194048819100da026490486c681bb007400381a5004102ae95f8020814f02b40558b22813328fc0ac8099014e03740d68def096a379a06ecf691bda12e47aa40a7819628fc9098073014e03fc7448ddb1bfe0e2c08c40a7833e38046fc83991c0502660658a3f02b20b2c0c981a31d5101c6248800f00225f32022c201147d007602280210a9a17b4038801d014e026415f8e8b02b228fc2a980252946024404484c701b9029e00380210bda00a43a786a10eaa1f8c1f6820e813301140108e8b004a154c1364071808a008465987530125007603880211d16056400380210c06075c022854d147e154c01285ed28ca189c00e80891a7a353c1f687e30fc21b3c47b4089ae8e24fc0a7401d803a264c0f84071800e00840228a3f0aa6009474585ed28ca31cc0c8815901225d1c0a7897502d2059c1e38a80808b039c51f80250042528c74581dd0b76024403881c3013202240228159147e037c90982cb00e62e92044c025004201c4a5180e70196077404c85bb1d16056405380fb0bda05e40e18091147e00a435087c10f761d44a9187e106860fc49f495e901d2011404440a7804200a405393a681cf00a437081df0ead026601085bb0052039a038c02103ba16ec2f6802900e218a404c80e788ea583c9ff93a680e301c400380210b8e064401281dd0b760244a518e8b0bda18a40ac8099147e01b47d19747040a14bc0694071800e00840ee85bb0b8e0094a518e8b19664204b3f94cb0f82024403681e712262402036c159019628fc0c88a950596064c74c402580421564315800700423a2c2f680251ad610541f04025800e00842dd85590b8e071ca518e8b0bda00a401287e31b821f840f78a3f0f821d7c18d94cb00ce064411d80fd20fe4eb47144067804201067458158804b001c01085bb0ab2171c0e394a31d1600a401287570ebe1b84b0787d9063628fc3e59365299638a40ac819125be03f411d402580420fbc35087c10f764e9ca9187710baa040a009c3c31739001e00386db0d9e341c01085ed00820094a78807100261a843e087c72a461f841a083ed075a0ebc033821a8027001c01086e100e216ecb0780250ab253c42e3804101ce08fc01080250c26039ca7885590b8e010496c80710b76001c37192e302c200a43af831b0b3a532c3708a3f289a1b6c3678d070dfa310416585e900da04dc08483b70f96004c83f8e28821352cc1f485fd0bf62f72009c021004a15642e394f10082039c96c80290ebe0c6c00386db0d9e341c371877d0fb2548c34c821d074e22dc0c795350025039e01280210c2653c40ac8025000e1b8c30980210ab200a43af831b0db61b3c68385ed00e202d483f86e10b76583ca6594f1147e171ca2680e701fa0b2c0b8840f08122c1a07ec21101c6067424a40e7804a001c371861300421564014875f06361b6c3678d070bda01c405a907f0dc216ecb0794cb29e228fc2e380411ad61f1407381e720f64da40718b79026a465a071c25301c5039e2018025000e1b8c30980210ab201c42dd94cb0b8e53c4a2686e1059605c205acb9f01cd01c601294950041004e200801304c9009600386db0d9e008405a80fd0dc21b8c06580411a0e184c37e8029004a01c41ea832501d24afc07980911bb901c63e885bb0b66510c0384025800e1b6c3678021016a009407ec5bf04a9009621d80b5004217b400386db0d9e341c37186e10c2603f43a983190b8e4afc315862900e235ac2ea83ef0f3e548c12f8219004a124207ec0070dc202d437180210bda184c014875f257e5194abb80910eca037205ac0210bda001c3a786a12a461e7c2ea8628808300842f680070db61b3c68386e30dc2184c014860311d2071c21e815901960104354874f0d42336c92b86232a4603ec3e087c70686567cbfa87e11b020fc49f44041800e1b8401088e90c2605640e381c30dc600a4a6580412bd20c943af8d572aee024405a82cb2c8e41fc71140b581963cf474f8f37016a378a074c15924260422020c0fd0042071c00386e10dc6032c30988e902b2))) (q (ReplayFast.packedGroup 6 0x840e480b709c618aa05bc021037e07243de80b70c4e412c9d5823e816f17fcb3d823e815b08ec07581c9004218ac056811504764eb4019821d004206fc0e488bf2ebe07dc2af8efb18e6091c28985071f121804111824d049e043c05b424f8066096c17283ed241509361eb91fa844732dc11141f7815a08ec0fb9090848f02b410e80210392248c2af423b847604540df81c927561ef411fcf8918e508ee08a80ad03924eb410d4223865e4a2210dc21b203e40dc0b89010822b07240df8021015a0454a32421d815a00840df81c92fe6085e10b93ad18e63e243de816b2122086e10d8193038e402a10dd01d0302403a10bd487022b173c82594552d7902b601092bf00de07240108087042e086c10e8c73037e0edc11180550c5614a42658f890f1608ec62f80ad1b7e215441d8309022908ee204830f02e631843fe8b48844730ac10b8c73044608ec97283d717cd08ee111821b042e31cc0df83d71dd22fb2111c06f0392008404382170436087463985fb037e015431585290996138c7c4816b061a1e2c3908c2d08621fbc490883b079a307210ecc73076e08744cf83d707ba26242fc897c843b102421189bd076e0c2c22688972392345c1eb898e843700840e48cc2842f00840df81c9042317fc31592bb099636f2107c5ff0b26173c3134209970a1ee49d3969d0dde19143d941f9882e0a720d4c5d1035107de01081c929b107be86c90e502e243e20f6d0d70326434a068c04d01a225b20dbc1c5039206fc01081430c0607cc22094d32769050e30181f307ea4ed4040811d0d6606dc0a1416b82d63dfa0f3c4990d3d04ee24c813a83cb12dc62341df8d3a311a0e5c4b9188d071e25a8c4680eb01d462341c38a5e311a0e0c53b188d06d62598c46836712c462341b1897a311a0d6c5a3188d06962568c46834712ac62341938952311a0c6c4a7188d062e2528c46831312846234181893e311a0b8c49d188d05a624d8c4682ab120462341538982311a0a8c4bf188d04d625d8c4681b305a406c4111822204d2020d7b10081034617980d08207040c010414f8b161db2075c66101d505260c480208283190431d803b0ddd046e623818d24ae062a087c32700320cb2071cf9b0ae615c47cf40e18c42187ca0d40c79f2e3e6c2ba90ea816f17ac14d8db90a4502be35d85e08083010490285bb015e02dc061c4ed003e151c34040b7a4b60e0c3e840af87061f4a020c383015e10d46758040815f1a8c3548093018e0ca2039c073188d015e3ad80571379020e316824c80d71a5c03585ff092d0136184830d05e62dca01dc02101c6155401d804d29124eb2026c021015e16fc0718021007615540269559265501360108e8b0836087c01080e30a9e00ec05787e10f8228fc0268555021e04740418c47003205c405b8217018502de05781710042038c2a78a3f009a087c20d87e10aaa00ec0878083188e528c00c80b7296e030e2d981910186038408d8f13093e3c5208dd445033a3dcc2258f848187054c0708fef1e36112ca2240b781ea311c08d8141016e030a0a0c0f5208603d405483c7208e257c5e7411b81ea038408d80a9078e2f3c4af87251fed046e78f905312be081a070c149188d013610f841b01c6008405787e30dae187c2a7803b0032048cb38811d269207c421e81c12912013205bcf4d225a44bc3948206809b013469e8140815f02dc01d80e10042038c661811d0246020c13381790bae0d7c08d807b02a202ba08dc021008202da070c021043e53b205bc02129120084071803b1986106c041821f04ce1f8c3f086270baa038408d81bf016e0a0c9ee80af815e309a05bc03b01c6008410f841b0fc6006474580b6823701ec04081cf1456053a070c0e10042038c2a78a3f0076087c20d87e10aaa043c62392c10f863a2c08d40e18042038c01d821f0c4e180c2aa80e0823706045bc85a326f9043e0198108809b016c9299361031d00ee0aa811b0042106c0c98603033e00ec745810f0099067e0ea8195147d064e10f80210c4e05560bd811b0042038c2a7821f0032106c30f87e30fc21afc36b801702aa178493f857f0ad604f40e58187811228fa0bdd4890041046e010817b295500ee00c803b02361bda0bdc21f0042038c2aa841b0a9e07bc0b8817b0bfe311c74587c30d8e1244a2080bf008b5564022417b843e00840b8862682f3194c0104177839a01120b8c21f083635aa0aac50f09ee028409440838042038c2aa854f043e006420d9081012648541fb8ca5029e020c05e947f242a10cc84081c3188e28fc6b586270bfe0644100836b02aa004424896a68107106c071802121020064049921507ee053ca3181c3052e04a41b4808327c5053e00c812308c20a5a09cd02f2c7e3faa09bc00d0022023a09ad12d22421cac86540e981d2311a096c13902ce5d3208dc019017a49140414119ad420082071c0210836087c0718d6b0c55025604a84f1188d038e0108e8b297e1e6451f85c72956551406394a301c61f0431540e38032024c12880e326b21a4c3e885bb275a38ea071c19902b2038c62385bb030d044e2968c468223044c08890c682271cf4392912281c7038c2bc8207288a14b4b86971908965c6a088c723219904269c881f908f103fe62392a3203103f60a58af081f74f1c14d40e9823653e472a84a72221) (q (ReplayFast.packedGroup 6 0xcc09942b3a75a3fea158c1691bf50abe0a990e481434824702409b8142026c90c42479f321ce47ce411382260a1c4de41f783ee091a099c03902650a9e00c811d126d0a8e70587c71c250a86876818121bd093e2ac8020822f006404940e381c6112c13540e3849e038cb5b81891c11038e86296b921d902be08b80ae817f457405f8e92818f038c063427f8e6a09fa009c3cb00250a7e7228e470302393214ed0c51c86069486540d181a20c2c4de42978346064c0b88e091fde32c47f342958bd64dba133c02104ce138c3a4828f8d0a1aaca1483ab04d1099ebf48267051b15540104267a02641040c09020811f4d2c31d93ad00be00c4a1d820d011e4f6c2da81a90355094e146825304ce064c89d428da29e46740c09170851316ec3e942878382070c62f426d84da4032137c26f21a9091e123914a850b1c7c8d4918702e2458a13fc71f20a509f686f90ed02e2440213cd1a5230605c48af4277a1b6439c0b890fa84eb07247099019031240720e4c1c903ca068c8054273a1d243740b890fc84e31fa4818423b8476438a137ce4903124382136ce110312406a134d37f018a360a111ce0d031a402a10ccaab02ca2faa00cc17b003231ca0fdd0391c2e054c0f281a32082404c91d9020833f38340d98e14824f37bc0c58de882133c5c78d81511bbd040e0848103036a06cc72e4109a22639640e59120820739540a89114817f06248c040779f6606d47d6402980ee077c73e4019800e05f400c401b8f8e2d3a00cc127005202fc00d812700522eb401085ed003253a40938029017e5114084810308621f9c0b385fb033230cc58694b303f606b411185551f85040e093856d004217b405f810902ce06640818029033e086464d819102b25114783848b294d086609380291859067e0938029185a02fc0cc80290042326c0094127821202fc173965b0812472437a889707820f1cb0b8bcf0ffa21ac0108c9b1745047e0c48fae8213040c56240bf804202fc2df8a3e817f0084a6c8021147e02fc0d7821903ba15540938559023e2a5c0cf8029021e00846618109122600ac0554109887609b4055847904d20422136d46d271a51048fa419f80121244055803d07ae067a10cc0210c56008401485550ab2047cba5810f0876326c1eb94292b120b9410c86ab0cbe3382104cf8d1c0208b47ca41f783ee05a40c68e6a83ef39e40da9142835f04ac51f4119a2a244f40d18e66817f008451f85bf0042522405f40d784da035c0c981a51d09035e739815322e102fe08c80210056008400c8a3f01ae04640ee81270ab202fc66185ed041209bc0d7827104e607dc0a981cb226d07de0fb8e6e84e7064c0d281811cc509c613882731d0605c47324273800a06248a64271a27245bc0f28e7084df1f0cbf786ab02821f720d7c1af22fe39dc0e59140817f0f7405f426d9d1a46740d1917884d7387c80c8189204d045e08b85e081af05ec06b8a3e84d30fc448c82e481af00842df810302fa52fc09381d301ae067a133c25322ad040e01086030206037c014810e84cb044c60e42619c26064c70741e39c2a078c709425fa03240d40b4902684af50848488132849b093412b901102d2407a12bc1b30316402a12ad1212226060488d4253838e05c48bc425181223552127d0df21da0624729424da03640340c0902a848f3a040c4916c847f0244073423b9c96062486b41ef834605c472241ed83de07b40c081c721c508a61f6931c84470a940ac8f2f0e661c9c39c8f2b1e5a4d0c794421d8f7a3e22092c0070249085e63981ad1c25004e11992c3002507de72f81c71ce1078e0e38e0c824b0c2409241c99c1e05c470641c5808e00b46cc41bf9cd205a473b4121a29245ac0c48e7e813b027409041b7a056072c80641af835e064c0b8915a835f46840c0915282bb0db40ae4149843600f4671414386120bfc5854125861a30aa090c50b09ed03c6004847a81b303c4b1440b3a75a5dac0984055a00a38640d08f80805300840be94892886015400c8021292600a45ff8c7917921bccae081e3166d0156010908128865224a498323291a1edc6018c810c6231f2014c323062e2e4c0109493062e2e540a18149062e008405980552f6205f4a44944301b2153c5a68b5d14ea00a40d78a3e81b342043c19443291210542f694bf0c5606f40c882291ad61edc9078b8316ba036451f405580425ec418b80190242049431585ed082a4204659817d288635ac3e0942b23ba015471440b380425ec4191801909f2044c05981b7024204942e3942119665a7465f848f01b906de0a480212f620c8c18b801902e65a742f6841521021df40be9489288600a438687b302b228fc0c88ec1024e08046b5808882e732cc0104143862e006457040ad8b7652b2054c0731be5015683f94591a560372023c3df004206fc0e480472fe64afc10b4047804206fc0e481c5008e01549da8143036e367202ac047004206fc0e483d700aa00cc23b847b0bd618fc31d88eb2696083c3d9823e80ab02b40108055015102de82594868153522456640558392011c05b821b07ba15b405f4047815a00840df81c900de0214043804700aa23a44a78acf157a10241878172808f0f740238949155a2a0c186840d02e65ebc55240478c064bd4023927b021e03440548ff2822b076c0ec977a816f) (ReplayFast.packedGroup 6 0x6040d28e6a802f178400b86bf02de00642f08017049e033405e80371a9634cc696873511e1033610180190bc20fcc1ff81db053e033414c81d90256055c141820d0f8e0fcc1fe912a840700642f083f307fe076c14f80cd053207643318203284a04ac141c28d0bc209dc091810701cd09de14f828d284109ce70a90370346407a130ce9303124572129cf7b1ef205a47bb42399eae05446f34185a08240b40c59020820f041c51f402f998a1454017843d030a202a108d0d521b2062c86940d981b23d920ffcdfd1bf206cc70041eba1c2060486a41e7a1f2392c0d290e283cb3a248d081a522e9060e96c92848277078c81b81e5202104c607590370ae2407a075c26102a6069480e40d99eb606047a940d780324eac2428130811b036400c81dd0abe025c075868b0d0a1a1c320863b0c86043c19781ff059e31cc7c4808d02760722046c0d7008e473c04682d31a1905d60c48e86829305d48b940eb8292036417c83df0d161a1400c804b064e479c3cc80ea811b016c5bd808c829305240e441758232079473a414981b20f7c0a48ce102db504c0ea4149803200cc0238d992826338209dc25b27161a2c3429577274a505c0058009044a35fa075c019065220e421a91ee81b31d540ee408385a2025c0b7405f812e0c82028c2cb00be01440ee405f85960b4402d805f065a173c0b740518106011c165819900a2021401780d901d63d1c7a28f4b1ee2071c7a640eb8ada03ac7fc816d1ffd03ae8008f711ff503660238051010a449c01880d924123dc448f40d980623f04042912701b2282c1158fd881b3011c04282cb0291014616882cb00a2023426584e301b2407c041900b033215b41658047010606e4075818305a20144046901d0c9e05b409d88cb11da08e4798923d29de19c47b181e70e32092c1228f611e7235b479340eba222447488f816d1e8d036616882cb00a202341658210810700cc06c866f05f6020a06cc2d1059601446b08fc101b20b4416580511ac2011c7fd40d981d60b4416580511ac2091480f40bb996e507c05d829481af002c007808c8173431472382372135029604b81db23d9026e2049616810f0064197408181ae1e5c398871f22f6068c747402b80f600ac055407b83ba020404d804700a25a2c127829f00f6021c1688491003230ac05c80d90435020614f824f0136011c028968b0102021cbaf82d1057a175c14781ab0d561a2c34380a51856006416f82b3055200044848b970f1e2d9204dc047013605d40d5c65f07561f320bac019010e01ec02882d109220a7c040809b2532093c14782b90192011cb45975f0d561a2c00c82df007607ac18082f515b902960918081010e5d7c0239389076202940ba8a7c819309cc13b871b04f9026e02380512d16048c04080872ebe093c14f807b055a0af42ec85d70baa026c0a0922b04a60a9c94b833128765644149828303560d7c06496028663006474b42a7849e0a7c0a08019054e10ecb4f97330ddd094e023866502fd026e02380510102021c14f807b05a2124400c809b03da11e4335817e81370144043829f00f60b44248909104a61cd43989181234605c48ae40218136008214ac29500410a3e147802084d309a4010417f82fe0082144c289004100ae0158020815b02b4010421184220082107c20f004102de05b8020865b5af401043278cb6008206cc0d9004101ae03580208083010401040c381860082070c0e100410c8ea548020835306a401041ff83fe008200ec01d00410406080802083d707ac0104197832e0082041c083004106f60de80208643521c010431faf860082062c0c500410c76312802086374d040104319a6fe0082167c2cf00410c5e2458020862b16ac010404980920082011c02300410c4e7dc802086235934010430f99360082186ce4100410c268e98020860f5ebc0104303acf2008217fce3500410bf6840802085f736e401042f9a97e008217bcc9700410bcea55802085e3519401042eda8e60082175d48b00410ba69da802085cf18b401041f583ea0082172d2ab00410b8e95e802085ab49ac01042d18bfe0082166c61f00410b2e2da8020858b16cc01042bf8b7a008215ec60100410ab63018020853f153c01042978a9a0082132c5470041095e314802082df189c01040f98c46008206dc6210041025e2f58020811f0994615405180424e3c02380870102023c0288ffb053e3ffa028c021011e4e3c02380870102006414b901d00a240a412b8169201d014601080190ab25d7c091805119625a52028c0211d7a3bbc04b901d00a200647f680f9043605bc147903b055a036c41888ef11b640e415cc141197d0a5e010808f271e021c0408019052e3fa415c821b00764f5411e8fc085733fa4658824b203d0a5e0438019052e05c4848816e811f3dc401080870c56008400c9229011e4a22159cfff05660a7e0c981711ff24a6480042878d360a7c0d281cb21a5030601086910bd655a4060864684930084a798145804217ac3428144846716ec0104013802608ca121cfff1eea15cc7fd4113850e044c4d640ab89da02aa11dc68f00cb124c00c805f00c907be11d82b903de434a0e4c1c91c2640740c4900e842b08547dd824321310856712824904290ae611d81ef03ca391a121c22b048638c215bc0191fed0ad69d281338032)))) (q (q (ReplayFast.packedGroup 6 0x3e8c0cd81a7031a3e82062c03b02923e8c0ce8e01031637ea056c2c5015900ee062803b1ebe06347b240ad8256036405681470f8a098a0a3c0d926d6505c965411b947e044c08d8e10815b02b428b8146829f17849ae814f0f9500ee062803b02a23d6a0bac32f05ae043a0afc30f058a05d40de815e82eb036404b847702565fb20afc15f01b204acbf6975682bf036401c942108f618fc2bf82c502ea1464156815e82eb075c0afc12b032103662c2824c8193032406c407783fe01dc0e581511f55055e1588df88293396472b818b1cb9051e96c8141855a095a093c12704a904760078019023a09ba09dc00f00323fac7f481691fcd023e00780190276023a09ec22302d206d4707413b842205a40d990e4824f049c0b481b3223d04e67fc81691ff504a61bc837b082e50f2093d11503164442091cfc70243025c12b411d823a05a40da8e46823b39140c690d282373c5c0d38ffc81fb0a94103830501f903fe00d921281cb039470b80ff023503b606d82cd101200f4283827b0bc218fc076813d059615aa08dd021034a410207fc0ff02331f0413140ffa072385c0d180e5204103c606d82cd08ee11d4005863f0c7a15fca2940ed807a5902072c0e501da385c0e5904081db59ec16880ed01e205bc04b81fa81e30b14b3d40edacf60b140ee40e5a452404c07280ed202502de09581d30f7a02da076c66101e248e2072d41701d9037e248848f0c7603c2066c0db059a141c2f0857b01790326064818b03663d42064cf5f02d23d5a062c1271bd502fe01a80908167006497b40af815e39dc0c98e90815f068c0a9917e814704d40d88e90813304840df81b5031a4502032cc77001e006401a82c50166019409982b5015a02640c2408f801e00640f590f080cb00d4162800f003202cc12f8065015e1cfc04780a31fcd02be007824d00320a3c09c4065801e006401a82c50166093412480650271028e01a800f003211940b4825f049a5ae43e38ffa80cb003c00c8035058a02cc04b831b044e097a01dc1a5031637aa01bc00f05f100d600781dc805704640f3400f849e0a34015828f001e093c14f828d057200aa00bc03504e9003e015828d053e003c23a82eb0032005c01b803b00ca44343e380932006309a032c03b05d60064032871b1fe5019615b803b85d609fc17590490e52413201bc0c9006e00ec3948278807746148b08171234d00de39a8284802f00ac00b80191ee24fec094402b85d6006401580370076048c05180af220500ee01b802b051a0a7c007847505d6006401d80a300ca02fc7469157031245e2051c0af235a1ca48d54065851a0a7c0078475006e0bac00c809904cd00ee01580191fdd00de00c800f006e0bac4af904700570a3414f800f08ea0bac127801900561afc0a0803701ca01941508725018900de14f803b29fd00ae175828d003200ac051826702460a1c39d803681470bac14680190e5a1cc409182a080570bac00c80af05d6006401591b10e4a4432015c73b0e42442a007c01905d6093c0078919014602bc015863b051a033407280df2085039639d8721221655dc86e81cb0302393c9a590e881bf1ca488387e918f10336051904700320bac127800f1232028c057863b051a0334392910d2aee019415040cd80320bac127800f1232028c057863b051a46c4abb8065018b458c0c09186815f02bc06287190e62443a062c0af235e1c7c88440af8e361cd439691048147197432f826281030564044402b849e003c48c863d0c7e0bac00b829f051a006405180812aee11dc015800d01be0332040c3ab0146093c00789190101028e31d8064801f18f431d824f057a003c13487f707da087c0af408185d60a3400c895f01fd00ae92b90910102046a007c00f01b6048c015400f80320a341278d830146039414f800f24c609a40088443057a18fc00b80c5005604a49ce83fb07e20ffc05780df8afa15aa062d229271a0b6c1ff858881470a3498980170032051c1278d830886037c31e863f053e00ac134830f0f7e04ac1bf80c5023a04ec27b80a32a4d04ee31f80170032051c14693130056093c13487bf1b06037c095837f018a0b1406d82bd0bc204dc2b540c5825628fc1628017053e00640948089237e0382015c02b049e360c14680c50756086a015c24f1b06037c15e8017053e0a3400c92572122202423b800b0012498c0a393130276178413480db00560dfc0bb413b851a0a7c23b800d0c7e05ec2b54123802e0a3411d41198232068c15741199c8e064c726402b802e0a7c146801900560b2c23a84770c7e18f4006856b0199019600b828d00c9033616680db0016002427b81470bc101160c482a2802f0a340918277002e0b4416680452cf6072201ac7290069011600b82cd04ee048c146809c802f09dc091828d002e036c0e48045013b078c09d81cb02a6403a022d239281607f40224017851a005c04e864103520334162848e819b005c04e86410c7a048c13b824f051a1aac0734037806e46048a181cb1cf100d60a4811902e205d200bc2f1019a005c13b8123049e0a34b3d81c9006a4e5c2bf4035819a0a3413b81232cf60724095828d04ee048c066967b0392005c51f87c7011200d4b2040cd802e177413b8123051a05bc0738581017902fe39a8731017d02f624784910c8600442b5403784c2) (q (ReplayFast.packedGroup 6 0x44045818680870b3400780970bc202940eb83f903b20ffc08b91e52a86063a01cc2330036004c14b828e802706bc00d8097058a004c09580390282064201cc0070072010c34582330016006c65f8122808700e43dd87c10036010c1d683ef2991010e01c87c100360fb4a644013808608cc09580910036002c00981bd2e11004e00d803900860b14119967b0f761f0404b800b00aa04ac016936904ae01941d885d51f8e1b446ba801302723ff2021c2c5046600e4b3d800b00a603a408f81a1033a3e8c6f481691bcd00e60058233007203742c2807700c206ba01cc00b04660b1412e824c8037002c11982c5025628fc00d80450086015c06d803904ba018608181a1033e384202bc045008608cc162801b025628fc02b81d7055a01b202cc10d181a0594569405798e6059c562404985e64cdc13140458466161400d403984660b1400d89130f760ec448893ab025628fc02a80db2ab2035cba380391f45010e1628043046659ec00d40438036002c11982c5008601dc16680db1a2201b2021c01b058a097200dc2330086006c0058253008a04ac51f82c5009231cc3dd800b00a60162024c0570086006c0958a3f04660b1403c8049063e10f464a80611ff501261628079008a1eec3e0801b025628fc024938080f304ac51f816700f22b14022823300aa002c0958a3f00861eec02b808101d207dc04c81a1089615dc08e80391cd90206022812b0f761f0400d8055046604dc18f949100020fd42bb812900263fea03cc0450f761f0400d804880b301642bb9111033a3d4202cd117033a3d6202bc043020201143dd87c1003604ac51f805500ae01244ba4057808a1eec3e0801b025628fc02a82c5043201261558322808b010c00582330499010e00782330077001c2af401b80a600ec0958233001628fc00d802f01ce1f0402a82c518e602a40d38e1b1c1e38340aa80430eaa038c61340438f7600043b18351268a240c920846f0cae04ac51f87c104660f2c0248c3301ca1b043bc403b8466002c00d802f01ce16747fc80451ff500be007811a803704ac11980430122010c162801b198a0ab4017401b8032010c0958a3f00160154119803b024e4f9402b801b00b20a942bc8ffb0cfe5adc030c1691ff901667a48f4502d23d1a01dc019008601647f5800b00aa08cc095824d1e2e4f9412f801b00750166021800b00aa08cc095824d02764f9412f801b08960a9478a81691e25015e119802d25c5014e09580668093197435582f32d39010e119800b027a08cc005826c8077112c1524039840a070c069400b808608cc162812b007255dc076800b0076014c08c804880a728fc8488088809300e406d82cd00860b1428385e1009200342b594d10ed21f2a024c233020900ee06d82cd25b211ec23b863f0a0e014a005c03901b60b340218233058a002c21e81f3007603c4283814e8077036c166823324ae198414b85070bc24e4c2bf400b80720b340078233058a04ac00580572749002e09582330072003c166803b1f9255dc040941700aa0b14024805900160024bf6948480b300e406d8233058a04ac23d871308ee1f2c2838b8523c24bd403095d68093474417481f506060fd411297ed0cda57a41928013053900ee0198058807308cc01c82ad01fe00ec0af92f4807704ac162803900760ab403c804900af5fb40f881f30882534a024c12b058a08cc0218039024200ec15680ff00f20204a0b805508f61c4ca56847706f60124099891901b24c3446782250656094402b40d98116004c06c4133812e18fc156850d0a3235e42bf856b088256a40f84121855a505c01e9413101211eca56863f0242506428c4121812e4dbc184964502b100ee01c82ad01fe08cc01d40ff8466048492b403b855a10f405681f2807304ac03c80810466505c1628133007200cc01e92d92b9e41d401d80ff1e2a377c0c68f16807708cc095803b147d04ce119847b0dce11da03cc05504660064099807900c9010e021812b19f608cca0b82c503ae06441f983fd06ea344467c8d2d140234d208bcc731a222adc69c404387e6075c11982c50256045c96c8042822f0fcc1fc83fd075e1edc1914081858a08cc06f405584660b140a480df030a045c08d808100aa08cc0ab8076830b052416282332cf5055e0a481170236020402a812b058a28fc11982fd02fa1f04081819d0342055c7d1815b9bce06cc6f7415782b612420a4c117023601540a4818501b9047e0ab8fab023e37f20abc157031a06d47d44149829206163e082fc829308cca0b81170236020402a812b147e00eca098159253a1044847411b825608cc0484093840e07049094081825608cc040809300320242040c12b00aa08cc16280070126020400c81590236025c12b82ad025b510c0c84055882a0152054cf131e2a06246ef405580aa0b14095845d28e210dc0c84081858a04aca67843f032101560958a3f04660154007843508ba0244208808080ab003c11980070abe036c0958a3f01520154b6482d50f42535c0ac93031b0656c42098089252209642924055858a08cc17f8007001e04ac02a8a3e81530bfc003800f02560b1451f8233061a015604880f500aa04b405493a8828f3d9c7b2873b1e7503166ff8df9038e380201dc0c5007503660a480d92236054488f40d9834a063489040c5818a) (ReplayFast.packedGroup 6 0x1c14782df05ba11048f3402d8026000c004801100160994016808d037500b613280390012025c016831123cd00b60038265051e006c043803900de00240ba81c5044900ae72385711ca1004e009800a804f00e400d80070286009a009c0030022099400481c9000e0994ba580090cc21aac34580130b2e31cc697802b06ba08d41b385750ae208ac7c9402b8a221f0c131401384ca002404b801307ae0c841888b7b2749004e13280070cc21aac3458009011a0852001c0090022004c001801f0a2602aa001c0130072002400d8007012e00b402f804700de00dc02d81c504ca045417295310006551c006810f010e0a2c3d8813f2466247a009c0110056011c48f80130022099400484e708e200ac0238039000e030401d800d286a012c028823d212a013c76640518072001c76a8111009f042c4de404b8072001c125873d048226f40858eca8077004c00882650012139c238802b022a01fc984801b000e017c6398047021e021c15d82c105861ec400e80030d2a012c122803b0469012e02f8c73001208c401dc13f00fa0c4a009c011005601bc02380090026086a015c01b000e002400f82650156144401580870072106c684402b801202ac01c801b000e00ac14d804f004f0df44de4025937a0c2c4cc401d812e191c36c8fd4802b025c279861b02c65c22008c011002900663238d230415005601c8019003a0054b0580528033007400a9229001201149d6946d288231cc00c908b009615d40e381531cd10076022967a802b0054b3d82d1004d005601d9229002a007463780cd21160144a36944118e6012c0a98025045e08847164051a45200ec63780cd0105007617d8015a82e00ec914809700a20054a20858500390146a368583003b0b4407c401581620024845801d002a31ca026c04d01a1009e0138ccc807700e46b0402780120bda008c26500150036004800d002201bc004802700ca011c004801100de009c0cc806d2191009e01384d71fd5009e01380091fda004402f93ad00c1009e023801100de0024028803b21de43c40138193006611e4870863b07650146008800900a2424423f81ec802300e4003807718e6017c0088feb09c6157a008c00700be00e4008407780ee011c0378009002600247f680770ada4eac0238009003601e413e96b7184d01e603b856d275605c47f4407789c6002a013d0ef21aa43c486380271e7501be0dc803680db430c865814d1e69012e84582090aea3a4485f822d212d010601b80070012074c0e6804b0082077c07b806d18e601bc3de8ccd1f1101be702891302d501b601b800903a60f5c05b80a1041d012e0bd80370012074c1eb83dd039a31ccae4800b04ca012c0368e0506e6507c3e4921f015501b698292091f11012e00484c90439010601b800903a60f740e6809d039202dcae48910806f00dc020800b0996138c02382bf18e605ac121806d05120dcc12293ae806f002401b804702fa539c0e7403b806e00ea020c2cb00a20c8423f89a08037002417c947f003601ec023800729ca05cc20a8cc908ba10d441c8d2b0f32012c48f401b87be01bc0208197003501be1ef806e808301dc00383df28fe06ac0ea81d300820234355407780ee132417c40778d12065cb2b81e080df075402081d280db05dc02381ce80cb3fb47878fef004e3f9a030cfe903263fba02cc0eb04e5015ebdb903e80ab001c007855e80a7002404e404f809a03ec0a14045812e0bc201cc009006900be33582e727c6205468c8523009d00a605781e480371f443e9946d02da02aa00cd08b018a054c10440158362028c09a85751c01004e01a81d500663662008c1130a520b8a006c52903b9002e0ee8009800e002400587c50f8e08cc0d7817d04c6014c00686672522004c10380110051004e33392910211004600587c500a60bcc0be82fd00121f1c119812b040e024c07e8015003205440cd8011048e033a006c00b0f8a014c179817d05fa06bc00487c704660b14095800d00260974064809301fa023a009c01302b60056103809301fa0064aad401380de06d40a88239012603f400c90d8801b002c00487c7046606dc00581af00121f1c11982c500260034126401380161f1402982f3062e05f417e80090f8e08cc09580130166040400d8147002a03f4878401b8022002c029817d043e00243df87c704660b1410380c91e12244c05a8058802b1cec39081eb26da43d2009cdeb054a081c3fe814b17b10046004800b0f8e08cc056400da06a411c0d9815120324ff470f400980161f14131812b058a08cc16680db001a002c12e801309220024247863b08f602f43e3850900221782009c491001201b40ed81d9020e556400a400d801e08cc095809100161f143e3823301ce55dc131400b846604ac0058013001e003411f82c5046604ac12e8585092255640c340119a8234dc0c081cb1a72097464c400d805e00e416282332cf6002c0069023202a062470c400d80261eec0178045001a00e418c8233003601540078297025628fc9d4801100e61ca47048799065500be0178012808b0b1411980132cf6003c005812b012209aa021c0f31dd609c47f9400d8466006c0098297272e1eec01c82c50466006c009967b0f8204ac00680430a12098a008d3d10001003616282330026003c09585db0bba15fc2b580e1001a))) (q (ReplayFast.packedGroup 5 0x4e01c8007272e002c001855e8023011402a400f808e0242006c01b147d001600480350abe025c0b782bd000a0034639800f006600f492381d516f60e840988028801f0024002871308f605fc3e483d7170900360048c73000a55dc51f800d006600f496c8200801b06b401a9037207e40e4075872d1592022c0b3805b1ef90016004821a800700241838009006a26dc0018a3f00ea00240028045042d0016001800b001e0994048400380220024001801304ca001427380150d4d0016004801304ca000c008866f007e55fc65b8027069a001400e800d003e011c037807f022a35a4b0980170032122434682df005e175c18a4019996e55fc20b801723b6006c01c8007004a0b249198698802f00e400d8007021e0082006c0030cde32dc009800504ca1a8c00e400580260c7400280090026099400880030cde346401c801b000e0134006801f007e03d400c4005800632dc140866f1a32009cabf80970012004c13280390036001c008809f000a549c9ce952905c236a400b8022800b000c3378d190012004c13280390036001c0088005004a007a002c44307f2000cabf8cb7013e009c1a6803f012e002400982650072006c00381990022137400b802327f23e0c16f8c7323f60f743b580b90056001486782372145008e0118c730b96031a013c013000632dcabf803f0cde025c004826505ca00e4008929301e6035412d8027003e018c01680bb01de47940188c53006e0b6400cc6a3003100de00483dd03a205741d48c9d0c5e327a018c25b0012025c29181f90bbe0b1c1b68d252bf100b6009800904ca000c65b80270022007c35186d8804f00e404b80090026099417280030036001c03f953110c6148c40a8025801a005e09280248027000c01c801100264184a0b80390012006c00380ab0cc60a3c355802703de005c09289bc804f002404680aa8043013400640138006505c0018009000e00440098027004202ac33192550d56023416f40218072002401040278022000c01c8009000e0a3c05580218062011c0378d98802700e4004801b000e043c026800d03dd000e00480070022000c009805f008e01bc639802d0d160084355953d0756009c1488bc8804f006c00085711792309c1e28ffa8043004c001802d14160bb401c805d1dce1a2c037801b000e09940428021004e021c36c87b11a2a04ba013c0390026000c0168a0b05da01747738021010a09943459297087601bc006802704b61b641a687b105c2345477b402d8026000c01c80090036001c04b802d001a0134013825b006e099408a84dd05ca008416f822905b605141fa91f2804300848e740378072) (q (ReplayFast.packedGroup 4 0x64400582cd001a0564100400180020ab45624001857a31e401c80031332001c4de87fd0002225c185809a800300e40018001000e26f421885f10011000e21880010be2000c0028c2723be225c004d1c903d205840204005800e31da001c00718ee1ff4613400182fa000451f800905a2056400182ad000a0004035800905a24b640349441092e1a8c0ee84cb27c63812002c001147e00241688159000a01a492d9441092e1a8c3e4400580120b44001c20125824eb4265800e800300e451f800905a231cc15680010016001c7c4817d000a0bcc0ac92c100061ef41328ac5002e032c0b38eae800b0b4463980010012002c7c487b5147e1ee49608007055a001400c80c2800300240ee803905a20ab496c927d003a001c4468191147e002463982bd04ca004c008819501560e841ce87c30002015c1798049010e0b7c177804280230b441568010802700241328013255a1f241d087d2803b00e416882ad25b200240c181c900124e9402c4019807205f476c40178072098c35f832308360bf40538289137a258c4d6899b06fa0edc038401389aa495a008c0392ae6084a007c2e30007003c001801300120162007c039001d000e00880170072001c247855f0c86000a00bc0110026005c00480df0129005e9d680118022002a00ac00902f1) (ReplayFast.packedGroup 2 0x2a0b446398039136e002c1668001001a006c00181ad00e602fc70940038002000c168801b055a04b4000800b059a003400d80672581000e00582cd05a2000400d82ad07aa0f6c0c8800309963e243dc82fc80070ab4000801b05a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40245 : (runProg 6 (evenMask 217) (s40245,get4 s40245 0) p40245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h42 h62 h80 h84 h103 h106 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u17 := (R (R (R (R Z4621 u39 39) u42 42) u103 103) u106 106)
  have u81 := (R (R (R (R Z4622 u39 39) u42 42) u103 103) u106 106)
  have u33 := (R (R (R (R Z4623 u39 39) u42 42) u103 103) u106 106)
  have u97 := (R (R (R (R Z4624 u39 39) u42 42) u103 103) u106 106)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3284,(R (R Z7438 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z926,Z4979,Z926,Z926⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5681 u39 39) u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2411 109),Z6773,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z178,Z3566,(R Z7530 u128 128),Z178⟩,⟨Z1127,Z5235,Z1127,Z1127⟩,⟨Z1773,(R (R Z5834 u39 39) u103 103),Z1773,Z1773⟩,⟨(R u49 Z2590 49),(R Z6862 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z359,Z3847,(R Z7672 u128 128),Z359⟩,⟨(R u20 Z1214 20),Z5448,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1942,Z6190,Z1942,Z1942⟩,⟨Z2818,(R Z7157 u128 128),Z2818,Z2818⟩⟩,⟨⟨Z547,(R (R Z4830 u39 39) u103 103),(R Z7786 u128 128),Z547⟩,⟨Z1360,(R (R Z5552 u42 42) u106 106),Z1360,Z1360⟩,⟨Z2220,Z6462,Z2220,Z2220⟩,⟨(R u126 Z2979 126),(R (R Z7303 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R (R Z7456 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5004 u39 39) u103 103),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u29 Z1555 29),Z5719,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2472,Z6793,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z233 65),Z3620,Z7572,(R u65 Z233 65)⟩,⟨Z1147,Z5257,Z1147,Z1147⟩,⟨Z1822,Z5986,Z1822,Z1822⟩,⟨(R u124 Z2659 124),Z6906,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z391,Z3884,Z7706,Z391⟩,⟨Z1243,(R (R Z5473 u39 39) u103 103),Z1243,Z1243⟩,⟨Z1973,Z6266,Z1973,Z1973⟩,⟨Z2845,(R (R Z7200 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z573,Z4859,Z7821,Z573⟩,⟨Z1396,(R (R Z5590 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2249,Z6538,Z2249,Z2249⟩,⟨(R u124 Z3030 124),Z7344,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨Z87,Z3412,(R (R Z7474 u16 16) u80 80),Z87⟩,⟨(R u20 Z1002 20),(R (R Z5030 u39 39) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u93 Z1593 93),(R (R Z5754 u42 42) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),(R Z6817 u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z289,Z3691,(R Z7622 u128 128),Z289⟩,⟨Z1179,Z5281,Z1179,Z1179⟩,⟨Z1838,Z6054,Z1838,Z1838⟩,⟨Z2737,(R (R Z6941 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z447 65),Z4750,Z7739,(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z5498,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2053 u39 39),(R (R Z6326 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2864,Z7236,Z2864,Z2864⟩⟩,⟨⟨Z600,(R (R Z4885 u42 42) u106 106),Z600,Z600⟩,⟨Z1419,(R (R Z5618 u42 42) u106 106),Z1419,Z1419⟩,⟨(R u124 Z2288 124),Z6638,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u124 Z3092 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,Z7495,(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),Z5213,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5795 u39 39) u103 103),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2551 113),Z6840,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z329,Z3767,Z7652,Z329⟩,⟨Z1198,(R (R Z5423 u39 39) u103 103),Z1198,Z1198⟩,⟨Z1862,Z6122,Z1862,Z1862⟩,⟨(R u126 Z2774 126),(R Z7030 u128 128),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z512,(R (R Z4805 u39 39) u103 103),(R Z7762 u128 128),Z512⟩,⟨Z1342,(R (R Z5525 u42 42) u106 106),Z1342,Z1342⟩,⟨(R Z2080 u103 103),Z6394,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2892 u128 128),Z7260,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4954,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1460 u84 84),Z5649,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6750,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7419 u16 16) u80 80),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,(R (R (R Z7443 u16 16) u80 80) u128 128),(R u65 Z19 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z4984 u42 42) u106 106),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5689 u42 42) u106 106),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2424 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3589,(R Z7538 u128 128),(R Z188 u84 84)⟩,⟨Z1134,(R (R Z5239 u39 39) u103 103),Z1134,Z1134⟩,⟨(R Z1789 u33 33),(R (R Z5849 u42 42) u106 106),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2604 113),Z6867,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,Z3854,(R Z7677 u128 128),Z366⟩,⟨(R u20 Z1218 20),Z5455,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1953,Z6210,Z1953,Z1953⟩,⟨Z2831,Z7180,Z2831,Z2831⟩⟩,⟨⟨Z555,Z4838,Z7797,Z555⟩,⟨Z1376,(R (R (R (R Z5559 u39 39) u42 42) u103 103) u106 106),Z1376,Z1376⟩,⟨Z2229,Z6482,Z2229,Z2229⟩,⟨(R u126 Z2990 126),Z7311,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,(R (R Z7461 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u20 Z990 20),Z5011,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u29 Z1565 29),(R (R Z5726 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6800,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u14 Z255 14),Z3637,Z7580,(R u14 Z255 14)⟩,⟨Z1154,(R (R Z5261 u42 42) u106 106),Z1154,Z1154⟩,⟨Z1826,Z6002,Z1826,Z1826⟩,⟨(R u124 Z2671 124),Z6910,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4734,Z7716,(R Z400 u80 80)⟩,⟨(R Z1250 u84 84),Z5477,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2030,Z6286,Z2030,Z2030⟩,⟨Z2849,Z7209,Z2849,Z2849⟩⟩,⟨⟨Z580,Z4864,(R Z7829 u128 128),Z580⟩,⟨Z1406,Z5599,Z1406,Z1406⟩,⟨(R (R Z2265 u42 42) u60 60),Z6562,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u124 Z3034 124),Z7353,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3427,(R (R Z7479 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u20 Z1006 20),(R (R Z5036 u42 42) u106 106),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1606,(R (R Z5762 u39 39) u103 103),Z1606,Z1606⟩,⟨Z2522,Z6821,Z2522,Z2522⟩⟩,⟨⟨Z296,Z3729,Z7636,Z296⟩,⟨Z1183,(R (R Z5288 u39 39) u103 103),Z1183,Z1183⟩,⟨Z1850,Z6070,Z1850,Z1850⟩,⟨(R Z2758 u62 62),Z6947,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u14 Z465 14),Z4773,Z7746,(R u14 Z465 14)⟩,⟨Z1309,Z5510,Z1309,Z1309⟩,⟨Z2068,(R (R Z6342 u16 16) u80 80),Z2068,Z2068⟩,⟨Z2872,Z7240,Z2872,Z2872⟩⟩,⟨⟨Z611,Z4923,Z611,Z611⟩,⟨(R u20 Z1427 20),(R (R (R (R Z5625 u39 39) u42 42) u103 103) u106 106),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2303 45),Z6666,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7406 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,Z7505,(R u65 Z129 65)⟩,⟨Z1098,Z5218,Z1098,Z1098⟩,⟨(R (R Z1734 u33 33) u42 42),(R (R Z5801 u42 42) u106 106),(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u113 Z2555 113),Z6846,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z3794,Z7656,Z340⟩,⟨(R u20 Z1202 20),Z5430,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1866,Z6138,Z1866,Z1866⟩,⟨(R u126 Z2778 126),(R (R Z7069 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z522,Z4813,Z7773,Z522⟩,⟨Z1348,Z5532,Z1348,Z1348⟩,⟨(R u109 Z2128 109),Z6406,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),Z7272,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4959 u42 42) u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z5656 u42 42) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6755,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3216,(R (R Z7425 u16 16) u80 80),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R (R Z7447 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z936,Z4992,Z936,Z936⟩,⟨(R u93 Z1527 93),Z5704,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2452,(R (R Z6785 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨(R Z192 u84 84),Z3595,(R Z7551 u128 128),(R Z192 u84 84)⟩,⟨Z1138,Z5246,Z1138,Z1138⟩,⟨(R (R Z1813 u97 97) u103 103),Z5954,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),Z6872,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3861,Z7688,(R Z375 u16 16)⟩,⟨Z1229,Z5460,Z1229,Z1229⟩,⟨Z1962,(R (R Z6234 u16 16) u80 80),Z1962,Z1962⟩,⟨(R Z2837 u103 103),(R (R Z7191 u16 16) u80 80),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z561,(R (R Z4842 u42 42) u106 106),Z7806,Z561⟩,⟨Z1383,(R (R Z5566 u42 42) u106 106),Z1383,Z1383⟩,⟨Z2236,Z6498,Z2236,Z2236⟩,⟨(R Z3020 u60 60),Z7321,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R (R Z7465 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u20 Z994 20),Z5016,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u29 Z1569 29),(R (R Z5733 u42 42) u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2491 49),Z6806,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3644,Z7590,(R u14 Z264 14)⟩,⟨Z1169,Z5268,Z1169,Z1169⟩,⟨Z1830,Z6022,Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4739,(R Z7726 u128 128),(R Z404 u80 80)⟩,⟨Z1254,(R (R Z5483 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2044,(R (R Z6298 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2853,Z7218,Z2853,Z2853⟩⟩,⟨⟨(R Z587 u16 16),Z4871,(R Z7845 u128 128),(R Z587 u16 16)⟩,⟨Z1410,Z5603,Z1410,Z1410⟩,⟨Z2273,Z6578,Z2273,Z2273⟩,⟨Z3045,Z7364,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,(R (R Z7484 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u20 Z1015 20),Z5043,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R Z1630 u16 16),(R (R Z5768 u42 42) u106 106),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2526 49),Z6827,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3756,(R Z7642 u128 128),Z300⟩,⟨Z1190,(R (R Z5297 u42 42) u106 106),Z1190,Z1190⟩,⟨Z1854,Z6090,Z1854,Z1854⟩,⟨Z2763,Z6976,Z2763,Z2763⟩⟩,⟨⟨Z488,Z4780,Z7750,Z488⟩,⟨Z1323,(R (R Z5514 u42 42) u106 106),Z1323,Z1323⟩,⟨Z2072,Z6354,Z2072,Z2072⟩,⟨Z2879,Z7248,Z2879,Z2879⟩⟩,⟨⟨Z615,Z4928,Z615,Z615⟩,⟨(R u124 Z1443 124),(R (R Z5631 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2315 109),(R Z6710 u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R (R Z7410 u16 16) u80 80) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3528,Z7513,(R u20 Z158 20)⟩,⟨Z1114,Z5224,Z1114,Z1114⟩,⟨Z1750,Z5813,Z1750,Z1750⟩,⟨Z2575,Z6850,Z2575,Z2575⟩⟩,⟨⟨(R Z349 u103 103),Z3813,Z7661,(R Z349 u103 103)⟩,⟨(R u20 Z1206 20),(R (R Z5436 u42 42) u106 106),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1870,Z6158,Z1870,Z1870⟩,⟨Z2787,(R (R Z7078 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z536,(R (R Z4818 u39 39) u103 103),Z7777,Z536⟩,⟨Z1352,Z5536,Z1352,Z1352⟩,⟨Z2197,Z6422,Z2197,Z2197⟩,⟨(R Z2942 u125 125),(R (R Z7293 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z772 u80 80),Z4966,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1486 93),Z5666,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R Z6763 u128 128),Z2382,Z2382⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7429 u16 16) u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3337,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u1 Z36 1)⟩,⟨Z980,Z4996,Z980,Z980⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5711,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2459 u16 16),(R (R Z6789 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u1 Z207 1),Z3615,Z7567,(R u1 Z207 1)⟩,⟨Z1143,(R (R Z5250 u39 39) u103 103),Z1143,Z1143⟩,⟨Z1818,(R (R Z5970 u16 16) u80 80),Z1818,Z1818⟩,⟨Z2626,Z6901,Z2626,Z2626⟩⟩,⟨⟨Z383,Z3880,(R Z7696 u128 128),Z383⟩,⟨Z1236,(R (R Z5466 u42 42) u106 106),Z1236,Z1236⟩,⟨Z1968,Z6246,Z1968,Z1968⟩,⟨Z2841,(R (R Z7195 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z565,(R (R Z4851 u39 39) u103 103),(R Z7814 u128 128),Z565⟩,⟨Z1391,Z5576,Z1391,Z1391⟩,⟨Z2240,Z6518,Z2240,Z2240⟩,⟨Z3025,Z7335,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3394,(R (R Z7469 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u20 Z998 20),Z5023,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u93 Z1583 93),Z5742,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6811,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z277,Z3651,Z7612,Z277⟩,⟨Z1173,Z5276,Z1173,Z1173⟩,⟨Z1834,Z6038,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4743 u39 39) u103 103),Z7735,(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),(R (R Z5489 u42 42) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,(R (R Z6314 u16 16) u80 80),Z2048,Z2048⟩,⟨Z2857,Z7229,Z2857,Z2857⟩⟩,⟨⟨Z593,(R (R Z4877 u39 39) u103 103),Z593,Z593⟩,⟨Z1414,(R (R Z5609 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u124 Z2278 124),Z6602,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3082 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u65 Z115 65)⟩,⟨(R u29 Z1051 29),Z5209,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1653 u80 80),Z5774,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2531 49),Z6831,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3761,Z7646,(R Z322 u39 39)⟩,⟨Z1194,Z5418,Z1194,Z1194⟩,⟨Z1858,Z6106,Z1858,Z1858⟩,⟨Z2770,Z7012,Z2770,Z2770⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4801,Z7755,(R (R Z508 u78 78) u106 106)⟩,⟨Z1330,Z5521,Z1330,Z1330⟩,⟨Z2076,Z6374,Z2076,Z2076⟩,⟨(R Z2888 u128 128),Z7255,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4933,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1451,(R (R Z5637 u42 42) u106 106),Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z6720,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 Z3202 126),(R (R Z7414 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨Z163,Z3534,(R Z7521 u128 128),Z163⟩,⟨Z1119,(R (R Z5228 u42 42) u106 106),Z1119,Z1119⟩,⟨(R Z1761 u97 97),(R (R (R (R Z5822 u39 39) u42 42) u103 103) u106 106),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2579 49),(R Z6855 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z353,Z3823,Z7667,Z353⟩,⟨Z1210,Z5443,Z1210,Z1210⟩,⟨Z1924,(R (R Z6174 u16 16) u80 80),Z1924,Z1924⟩,⟨(R Z2810 u39 39),Z7085,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z543,Z4825,Z7782,Z543⟩,⟨Z1356,(R (R Z5543 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2212,(R Z6446 u128 128),Z2212,Z2212⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z7298 u16 16) u80 80),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z883,(R (R Z4971 u39 39) u103 103),Z883,Z883⟩,⟨(R u93 Z1491 93),Z5674,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2394 45),Z6769,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3263 u125 125),(R (R Z7434 u16 16) u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3286 u60 60) u62 62),(R (R Z7439 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z927,Z4980,Z927,Z927⟩,⟨Z1500,(R (R Z5683 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2412 109),Z6777,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z180,Z3572,Z7532,Z180⟩,⟨Z1128,Z5236,Z1128,Z1128⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z5839 u42 42) u106 106),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2591 49),Z6863,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z360,Z3848,Z7673,Z360⟩,⟨Z1215,Z5450,Z1215,Z1215⟩,⟨Z1943,Z6194,Z1943,Z1943⟩,⟨Z2820,(R (R Z7173 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z548,(R (R Z4831 u42 42) u106 106),Z7787,Z548⟩,⟨Z1368,Z5553,Z1368,Z1368⟩,⟨Z2223,Z6466,Z2223,Z2223⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7305 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,(R (R Z7457 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5005 u42 42) u106 106),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u29 Z1556 29),Z5721,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2482 u128 128),Z6794,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,Z7576,(R u65 Z239 65)⟩,⟨Z1148,Z5258,Z1148,Z1148⟩,⟨Z1823,Z5990,Z1823,Z1823⟩,⟨(R u124 Z2662 124),Z6907,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z392,Z3885,Z7708,Z392⟩,⟨Z1247,(R (R Z5474 u42 42) u106 106),Z1247,Z1247⟩,⟨Z1974,Z6270,Z1974,Z1974⟩,⟨Z2846,(R (R (R Z7201 u16 16) u80 80) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z574,(R (R Z4860 u39 39) u103 103),(R Z7822 u128 128),Z574⟩,⟨Z1400,(R (R Z5591 u42 42) u106 106),Z1400,Z1400⟩,⟨Z2251,Z6542,Z2251,Z2251⟩,⟨(R u124 Z3031 124),Z7345,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z88,Z3413,(R (R Z7475 u16 16) u80 80),Z88⟩,⟨(R u20 Z1003 20),(R (R Z5031 u39 39) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u93 Z1594 93),Z5757,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),Z6818,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z292,Z3722,Z7633,Z292⟩,⟨Z1180,Z5284,Z1180,Z1180⟩,⟨Z1847,Z6058,Z1847,Z1847⟩,⟨Z2750,(R (R Z6942 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z455,Z4769,(R Z7740 u128 128),Z455⟩,⟨(R u93 Z1299 93),Z5499,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2055 u39 39),(R (R Z6330 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2867,(R Z7237 u128 128),Z2867,Z2867⟩⟩,⟨⟨Z601,(R (R Z4888 u42 42) u106 106),Z601,Z601⟩,⟨(R u20 Z1421 20),Z5619,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2290 u106 106),Z6642,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3093 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,Z7496,(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5796 u42 42) u106 106),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2552 113),Z6841,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z331,Z3771,Z7653,Z331⟩,⟨Z1199,(R (R Z5424 u42 42) u106 106),Z1199,Z1199⟩,⟨Z1863,Z6126,Z1863,Z1863⟩,⟨(R u126 Z2775 126),Z7039,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z513,(R (R Z4806 u42 42) u106 106),(R Z7765 u128 128),Z513⟩,⟨Z1343,Z5526,Z1343,Z1343⟩,⟨Z2082,(R Z6398 u128 128),Z2082,Z2082⟩,⟨(R u49 Z2895 49),Z7261,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4955,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1468 29),Z5653,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6752,Z2329,Z2329⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7421 u16 16) u80 80),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,(R (R Z7444 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z932 u81 81) u84 84),Z4985,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u29 Z1505 29),(R (R Z5692 u42 42) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R (R Z6782 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z189,Z3591,Z7546,Z189⟩,⟨Z1135,(R (R Z5240 u42 42) u106 106),Z1135,Z1135⟩,⟨(R (R Z1791 u33 33) u39 39),Z5853,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2605 113),(R Z6868 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z369,Z3855,Z7678,Z369⟩,⟨(R u20 Z1219 20),(R (R Z5456 u39 39) u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1954,Z6218,Z1954,Z1954⟩,⟨(R Z2834 u103 103),Z7182,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z557,Z4839,(R Z7802 u128 128),Z557⟩,⟨Z1380,(R (R Z5560 u39 39) u103 103),Z1380,Z1380⟩,⟨Z2231,Z6486,Z2231,Z2231⟩,⟨Z2999,Z7313,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,(R (R Z7462 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u20 Z991 20),Z5012,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u29 Z1566 29),(R (R Z5728 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6801,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u14 Z261 14),Z3639,Z7581,(R u14 Z261 14)⟩,⟨Z1155,Z5262,Z1155,Z1155⟩,⟨Z1827,Z6006,Z1827,Z1827⟩,⟨(R Z2677 u84 84),Z6911,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z401 u80 80),Z4736,(R Z7717 u128 128),(R Z401 u80 80)⟩,⟨Z1251,Z5480,Z1251,Z1251⟩,⟨Z2041,(R Z6290 u128 128),Z2041,Z2041⟩,⟨Z2850,Z7210,Z2850,Z2850⟩⟩,⟨⟨Z581,Z4867,Z7833,Z581⟩,⟨Z1407,(R (R Z5600 u39 39) u103 103),Z1407,Z1407⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6566 u128 128),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 Z3035 124),Z7354,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3430,(R (R Z7481 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u20 Z1007 20),(R (R Z5037 u42 42) u106 106),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1624,(R (R Z5763 u39 39) u103 103),Z1624,Z1624⟩,⟨(R u49 Z2523 49),Z6822,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3730,Z7637,(R Z297 u78 78)⟩,⟨Z1184,(R (R Z5291 u39 39) u103 103),Z1184,Z1184⟩,⟨Z1851,Z6074,Z1851,Z1851⟩,⟨(R Z2759 u62 62),Z6948,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u14 Z471 14),Z4775,(R Z7747 u128 128),(R u14 Z471 14)⟩,⟨Z1310,Z5511,Z1310,Z1310⟩,⟨Z2069,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2069,Z2069⟩,⟨Z2873,Z7241,Z2873,Z2873⟩⟩,⟨⟨(R Z612 u80 80),Z4924,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u20 Z1430 20),(R (R Z5626 u39 39) u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6690,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7407 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,Z7506,(R u65 Z130 65)⟩,⟨Z1107,Z5221,Z1107,Z1107⟩,⟨(R Z1735 u33 33),Z5803,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2556 113),(R Z6847 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z3795,Z7658,Z343⟩,⟨Z1203,Z5431,Z1203,Z1203⟩,⟨Z1867,Z6142,Z1867,Z1867⟩,⟨Z2779,(R (R Z7070 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z524,Z4814,Z7774,Z524⟩,⟨Z1349,Z5533,Z1349,Z1349⟩,⟨(R (R Z2133 u97 97) u106 106),Z6410,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u113 Z2928 113),Z7273,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4960,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5657,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2357 109),Z6756,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3234,(R (R Z7426 u16 16) u80 80),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3326,(R (R Z7448 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u20 Z941 20),Z4993,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1528 93),Z5708,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2456,(R (R Z6786 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨(R Z193 u84 84),Z3596,Z7552,(R Z193 u84 84)⟩,⟨Z1139,Z5247,Z1139,Z1139⟩,⟨(R (R Z1814 u97 97) u103 103),Z5958,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2615 113),(R Z6873 u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3866,Z7689,(R Z377 u16 16)⟩,⟨Z1230,Z5463,Z1230,Z1230⟩,⟨Z1963,(R (R Z6235 u16 16) u80 80),Z1963,Z1963⟩,⟨(R Z2838 u103 103),(R (R Z7192 u16 16) u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z562,Z4845,(R Z7807 u128 128),Z562⟩,⟨Z1386,(R (R Z5568 u42 42) u106 106),Z1386,Z1386⟩,⟨Z2237,Z6502,Z2237,Z2237⟩,⟨(R Z3022 u60 60),Z7323,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,(R (R Z7466 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u20 Z995 20),Z5020,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u93 Z1580 93),(R (R Z5734 u42 42) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z6807,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3645,(R Z7596 u128 128),(R u14 Z267 14)⟩,⟨Z1170,(R (R Z5269 u39 39) u103 103),Z1170,Z1170⟩,⟨Z1831,(R Z6026 u128 128),Z1831,Z1831⟩,⟨(R u113 Z2713 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4740,(R Z7731 u128 128),(R Z405 u80 80)⟩,⟨(R u29 Z1255 29),(R (R Z5484 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,(R (R Z6302 u16 16) u80 80),Z2045,Z2045⟩,⟨Z2854,(R Z7226 u128 128),Z2854,Z2854⟩⟩,⟨⟨(R Z588 u16 16),Z4872,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1411,Z5604,Z1411,Z1411⟩,⟨(R u124 Z2274 124),Z6586,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3051,Z7371,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3454,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u1 Z102 1)⟩,⟨Z1042,Z5046,Z1042,Z1042⟩,⟨(R Z1631 u16 16),(R (R Z5769 u42 42) u106 106),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2527 49),(R Z6828 u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z308,Z3758,Z7643,Z308⟩,⟨Z1191,Z5299,Z1191,Z1191⟩,⟨Z1855,Z6094,Z1855,Z1855⟩,⟨Z2764,Z6984,Z2764,Z2764⟩⟩,⟨⟨Z499,Z4783,Z7752,Z499⟩,⟨Z1327,Z5515,Z1327,Z1327⟩,⟨Z2073,Z6358,Z2073,Z2073⟩,⟨Z2882,Z7249,Z2882,Z2882⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4929 u39 39) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1445,(R (R Z5632 u42 42) u106 106),Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z6714,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7411 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3530,Z7515,Z159⟩,⟨Z1116,Z5225,Z1116,Z1116⟩,⟨Z1751,(R (R (R (R Z5817 u39 39) u42 42) u103 103) u106 106),Z1751,Z1751⟩,⟨(R u49 Z2576 49),Z6851,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3816,Z7662,(R Z350 u103 103)⟩,⟨(R u20 Z1207 20),Z5437,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 Z1905 109),Z6162,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2796,(R (R Z7080 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z539,(R (R Z4819 u42 42) u106 106),Z7778,Z539⟩,⟨Z1353,Z5538,Z1353,Z1353⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,⟨Z2946,(R (R Z7295 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z773 u80 80),Z4967,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1487 93),Z5671,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7430 u16 16) u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3339,(R (R Z7453 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z981,Z4998,Z981,Z981⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5716,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2460 u16 16),(R (R Z6790 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,Z7569,(R u65 Z221 65)⟩,⟨Z1144,(R (R Z5251 u42 42) u106 106),Z1144,Z1144⟩,⟨Z1819,Z5974,Z1819,Z1819⟩,⟨Z2628,(R (R Z6902 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z385,Z3881,Z7697,Z385⟩,⟨Z1237,Z5467,Z1237,Z1237⟩,⟨Z1969,Z6250,Z1969,Z1969⟩,⟨Z2842,(R (R Z7196 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z567,(R (R Z4852 u42 42) u106 106),(R Z7816 u128 128),Z567⟩,⟨Z1392,Z5583,Z1392,Z1392⟩,⟨Z2241,Z6526,Z2241,Z2241⟩,⟨(R u124 Z3026 124),Z7336,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,(R (R Z7470 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u20 Z999 20),Z5025,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1590 93),Z5743,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6812,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z283,Z3679,(R Z7617 u128 128),Z283⟩,⟨Z1175,(R (R Z5277 u39 39) u103 103),Z1175,Z1175⟩,⟨Z1835,(R (R Z6042 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2726 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4744 u42 42) u106 106),Z7736,(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),(R (R Z5490 u42 42) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,(R (R Z6315 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2858,Z7230,Z2858,Z2858⟩⟩,⟨⟨Z594,(R (R Z4878 u39 39) u103 103),Z594,Z594⟩,⟨(R u20 Z1415 20),(R (R Z5610 u42 42) u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u124 Z2285 124),Z6606,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3086 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,Z7489,(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z5210,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1654 u128 128),(R (R (R (R Z5789 u39 39) u42 42) u103 103) u106 106),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2532 49),Z6832,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3762,Z7647,(R Z323 u39 39)⟩,⟨Z1195,Z5419,Z1195,Z1195⟩,⟨Z1859,(R (R Z6110 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u126 Z2771 126),Z7014,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z509 u106 106),Z4802,Z7757,(R Z509 u106 106)⟩,⟨Z1333,Z5522,Z1333,Z1333⟩,⟨(R Z2077 u103 103),Z6375,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2889,Z7257,Z2889,Z2889⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4936,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1452 124),Z5639,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),Z6724,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3203 126),(R (R Z7415 u16 16) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨Z172,Z3536,Z7522,Z172⟩,⟨Z1121,Z5229,Z1121,Z1121⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z5823 u39 39) u103 103),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2586 49),Z6856,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z354,Z3825,Z7668,Z354⟩,⟨Z1211,Z5445,Z1211,Z1211⟩,⟨Z1936,Z6178,Z1936,Z1936⟩,⟨(R Z2813 u39 39),Z7086,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z544,Z4826,Z7783,Z544⟩,⟨Z1357,(R (R Z5544 u42 42) u106 106),Z1357,Z1357⟩,⟨Z2217,Z6450,Z2217,Z2217⟩,⟨(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R Z7299 u16 16) u80 80),(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R (R Z2972 u42 42) u60 60) u62 62)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4972 u42 42) u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1493 93),Z5676,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6770,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3272,(R (R Z7435 u16 16) u80 80),Z3272,Z3272⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,(R (R Z7440 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z928,Z4982,Z928,Z928⟩,⟨(R u29 Z1501 29),(R (R Z5686 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z182,Z3574,Z7533,Z182⟩,⟨Z1132,Z5237,Z1132,Z1132⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z5842 u42 42) u106 106),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2602 113),Z6864,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z363,Z3852,Z7674,Z363⟩,⟨Z1216,Z5453,Z1216,Z1216⟩,⟨Z1948,Z6198,Z1948,Z1948⟩,⟨Z2822,Z7174,Z2822,Z2822⟩⟩,⟨⟨Z550,Z4834,(R Z7790 u128 128),Z550⟩,⟨Z1369,Z5555,Z1369,Z1369⟩,⟨Z2224,Z6470,Z2224,Z2224⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R (R Z7459 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z5006,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u29 Z1557 29),Z5724,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2483 u80 80),Z6795,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z244,Z3633,(R Z7577 u128 128),Z244⟩,⟨Z1149,Z5259,Z1149,Z1149⟩,⟨Z1824,Z5994,Z1824,Z1824⟩,⟨(R u124 Z2665 124),Z6908,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z395,Z3886,(R Z7711 u128 128),Z395⟩,⟨(R Z1248 u84 84),Z5475,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1975,Z6278,Z1975,Z1975⟩,⟨Z2847,Z7204,Z2847,Z2847⟩⟩,⟨⟨Z575,(R (R Z4861 u42 42) u106 106),Z7823,Z575⟩,⟨Z1402,Z5592,Z1402,Z1402⟩,⟨Z2260,Z6546,Z2260,Z2260⟩,⟨(R u124 Z3032 124),Z7346,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3417,(R (R Z7477 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u20 Z1004 20),(R (R Z5032 u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u93 Z1595 93),Z5760,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),Z6819,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3725,Z7634,(R Z294 u78 78)⟩,⟨Z1181,(R (R (R (R Z5285 u39 39) u42 42) u103 103) u106 106),Z1181,Z1181⟩,⟨Z1848,Z6062,Z1848,Z1848⟩,⟨Z2753,(R (R Z6944 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z459,Z4771,Z7741,Z459⟩,⟨(R Z1304 u81 81),Z5505,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2056,(R (R Z6334 u16 16) u80 80),Z2056,Z2056⟩,⟨Z2869,Z7238,Z2869,Z2869⟩⟩,⟨⟨Z605,Z4900,Z605,Z605⟩,⟨(R u20 Z1424 20),Z5621,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2297 45),Z6646,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3094 124),(R (R Z7404 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R Z7500 u128 128),(R u65 Z127 65)⟩,⟨(R Z1091 u81 81),(R (R Z5215 u42 42) u106 106),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1712,(R (R Z5797 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6842,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z332,Z3773,Z7654,Z332⟩,⟨Z1200,Z5425,Z1200,Z1200⟩,⟨Z1864,Z6130,Z1864,Z1864⟩,⟨Z2776,Z7054,Z2776,Z2776⟩⟩,⟨⟨Z518,Z4809,Z7769,Z518⟩,⟨Z1344,Z5528,Z1344,Z1344⟩,⟨(R u109 Z2121 109),Z6402,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2907 49),Z7266,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z724,Z4957,Z724,Z724⟩,⟨(R u29 Z1470 29),Z5654,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z6753,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R (R Z7445 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z4990,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5694,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2440,(R (R Z6783 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨(R Z190 u84 84),Z3593,Z7548,(R Z190 u84 84)⟩,⟨Z1136,Z5241,Z1136,Z1136⟩,⟨Z1799,Z5856,Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z6869,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z372,Z3856,(R Z7681 u128 128),Z372⟩,⟨(R u20 Z1220 20),(R (R Z5457 u42 42) u106 106),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1957,Z6222,Z1957,Z1957⟩,⟨Z2835,(R (R Z7188 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z559,Z4840,Z7803,Z559⟩,⟨Z1381,(R (R Z5562 u39 39) u103 103),Z1381,Z1381⟩,⟨Z2232,(R Z6490 u128 128),Z2232,Z2232⟩,⟨Z3012,Z7314,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,(R (R Z7463 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u20 Z992 20),(R (R Z5013 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u29 Z1567 29),(R (R Z5731 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6804,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u14 Z262 14),Z3641,Z7582,(R u14 Z262 14)⟩,⟨Z1158,Z5264,Z1158,Z1158⟩,⟨Z1828,Z6014,Z1828,Z1828⟩,⟨Z2681,(R Z6916 u128 128),Z2681,Z2681⟩⟩,⟨⟨Z402,Z4737,Z7719,Z402⟩,⟨(R Z1252 u84 84),(R (R (R (R Z5481 u39 39) u42 42) u103 103) u106 106),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2042,(R (R Z6294 u16 16) u80 80),Z2042,Z2042⟩,⟨Z2851,Z7211,Z2851,Z2851⟩⟩,⟨⟨Z585,(R (R Z4868 u39 39) u103 103),(R Z7836 u128 128),Z585⟩,⟨Z1408,(R (R Z5601 u42 42) u106 106),Z1408,Z1408⟩,⟨(R Z2267 u60 60),Z6570,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3041,Z7356,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3434,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u1 Z99 1)⟩,⟨(R u20 Z1008 20),(R (R Z5038 u42 42) u106 106),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1627 u16 16),(R (R Z5764 u39 39) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2524 49),Z6823,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3733,Z7639,(R Z298 u78 78)⟩,⟨Z1186,(R (R Z5292 u42 42) u106 106),Z1186,Z1186⟩,⟨Z1852,Z6078,Z1852,Z1852⟩,⟨(R Z2760 u62 62),Z6953,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4776 u39 39) u103 103),Z7748,(R u14 Z476 14)⟩,⟨Z1321,Z5512,Z1321,Z1321⟩,⟨Z2070,(R (R (R Z6347 u16 16) u80 80) u128 128),Z2070,Z2070⟩,⟨Z2876,Z7242,Z2876,Z2876⟩⟩,⟨⟨(R Z613 u80 80),Z4925,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1440,(R (R Z5627 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z6694,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7408 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3510,(R Z7511 u128 128),Z139⟩,⟨Z1108,Z5222,Z1108,Z1108⟩,⟨(R (R Z1736 u33 33) u42 42),Z5806,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u113 Z2557 113),Z6848,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z347,Z3799,(R Z7659 u128 128),Z347⟩,⟨Z1204,Z5432,Z1204,Z1204⟩,⟨Z1868,Z6146,Z1868,Z1868⟩,⟨(R u126 Z2780 126),(R (R Z7074 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z525,Z4815,(R Z7775 u128 128),Z525⟩,⟨Z1350,(R (R Z5534 u39 39) u103 103),Z1350,Z1350⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R Z7277 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z767,Z4962,Z767,Z767⟩,⟨(R u93 Z1484 93),Z5662,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6757,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3235,(R (R Z7427 u16 16) u80 80),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3327,(R (R Z7449 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z962 u17 17),(R (R Z4994 u39 39) u103 103),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5709 u39 39) u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2457 u16 16),(R (R Z6787 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z194,Z3613,Z7553,Z194⟩,⟨Z1140,Z5248,Z1140,Z1140⟩,⟨(R Z1815 u97 97),Z5962,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2616 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3868,Z7691,(R Z379 u16 16)⟩,⟨Z1231,Z5464,Z1231,Z1231⟩,⟨Z1966,Z6238,Z1966,Z1966⟩,⟨(R Z2839 u103 103),(R (R Z7193 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z563,Z4848,Z7808,Z563⟩,⟨Z1388,(R (R Z5571 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2238,Z6506,Z2238,Z2238⟩,⟨(R Z3023 u60 60),Z7326,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3390,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u65 Z66 65)⟩,⟨(R u20 Z996 20),(R (R Z5021 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1581 93),(R (R Z5737 u42 42) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z6808,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z270,Z3647,(R Z7604 u128 128),Z270⟩,⟨Z1171,(R (R Z5270 u42 42) u106 106),Z1171,Z1171⟩,⟨Z1832,Z6030,Z1832,Z1832⟩,⟨(R u113 Z2714 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,Z4741,Z7733,Z406⟩,⟨(R u29 Z1260 29),(R (R Z5487 u39 39) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2046,(R (R Z6306 u16 16) u80 80),Z2046,Z2046⟩,⟨Z2855,Z7227,Z2855,Z2855⟩⟩,⟨⟨(R Z590 u16 16),Z4875,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1412,Z5607,Z1412,Z1412⟩,⟨Z2275,Z6594,Z2275,Z2275⟩,⟨(R u124 Z3080 124),Z7386,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3455,(R (R Z7486 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),Z5053,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1632 u16 16),(R (R Z5770 u42 42) u106 106),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2528 49),Z6829,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z314,Z3759,Z7644,Z314⟩,⟨Z1192,Z5302,Z1192,Z1192⟩,⟨Z1856,(R Z6098 u128 128),Z1856,Z1856⟩,⟨(R u126 Z2768 126),Z6986,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z506 u78 78),Z4799,(R Z7753 u128 128),(R Z506 u78 78)⟩,⟨Z1328,Z5517,Z1328,Z1328⟩,⟨Z2074,Z6362,Z2074,Z2074⟩,⟨Z2885,Z7250,Z2885,Z2885⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4930 u42 42) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 Z1446 124),(R (R Z5633 u42 42) u106 106),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2318 109),Z6715,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7412 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3531,Z7516,(R u20 Z160 20)⟩,⟨Z1117,Z5226,Z1117,Z1117⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R (R (R Z5818 u39 39) u42 42) u103 103) u106 106),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2577 49),Z6852,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3818,Z7663,(R Z351 u103 103)⟩,⟨(R u20 Z1208 20),Z5439,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z1906 109),(R Z6166 u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2802,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2802,Z2802⟩⟩,⟨⟨Z541,Z4821,Z7780,Z541⟩,⟨Z1354,Z5541,Z1354,Z1354⟩,⟨Z2199,Z6434,Z2199,Z2199⟩,⟨(R (R (R Z2967 u42 42) u60 60) u62 62),(R (R Z7296 u16 16) u80 80),(R (R (R Z2967 u42 42) u60 60) u62 62),(R (R (R Z2967 u42 42) u60 60) u62 62)⟩⟩,⟨⟨(R Z774 u80 80),Z4968,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5672 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z6765,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7432 u16 16) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3351,(R (R Z7454 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z982,Z5001,Z982,Z982⟩,⟨Z1553,(R (R Z5717 u39 39) u103 103),Z1553,Z1553⟩,⟨(R Z2461 u16 16),(R (R Z6791 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3618,Z7570,(R u65 Z227 65)⟩,⟨Z1145,Z5252,Z1145,Z1145⟩,⟨Z1820,Z5978,Z1820,Z1820⟩,⟨(R u20 Z2647 20),Z6903,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z386,Z3882,Z7698,Z386⟩,⟨Z1241,Z5468,Z1241,Z1241⟩,⟨Z1971,Z6254,Z1971,Z1971⟩,⟨Z2843,(R (R Z7197 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z568,Z4855,Z7818,Z568⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨Z2242,(R Z6530 u128 128),Z2242,Z2242⟩,⟨(R u124 Z3028 124),Z7337,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3397,(R (R Z7472 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u20 Z1000 20),Z5028,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u93 Z1591 93),Z5749,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6813,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z285,Z3689,Z7618,Z285⟩,⟨Z1177,(R (R Z5278 u42 42) u106 106),Z1177,Z1177⟩,⟨Z1836,Z6046,Z1836,Z1836⟩,⟨(R Z2731 u125 125),(R (R Z6939 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z441 65),Z4745,Z7737,(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R (R Z5493 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,(R (R Z6318 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2859,Z7232,Z2859,Z2859⟩⟩,⟨⟨Z595,(R (R Z4879 u39 39) u103 103),Z595,Z595⟩,⟨Z1416,Z5611,Z1416,Z1416⟩,⟨Z2286,Z6614,Z2286,Z2286⟩,⟨(R u124 Z3087 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,Z7490,(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z5211,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5790 u39 39) u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2549 113),Z6833,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3763,Z7648,(R Z325 u39 39)⟩,⟨Z1196,Z5420,Z1196,Z1196⟩,⟨Z1860,Z6114,Z1860,Z1860⟩,⟨Z2772,(R Z7015 u128 128),Z2772,Z2772⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4803,(R Z7758 u128 128),(R (R Z510 u78 78) u106 106)⟩,⟨Z1335,Z5523,Z1335,Z1335⟩,⟨(R Z2078 u103 103),Z6378,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2890 u128 128),Z7258,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4952,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u124 Z1455 124),Z5642,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2324 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7416 u16 16) u80 80),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨Z174,Z3540,Z7524,Z174⟩,⟨Z1122,Z5231,Z1122,Z1122⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z5824 u39 39) u103 103),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u49 Z2587 49),Z6857,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z356,Z3826,Z7669,Z356⟩,⟨(R u20 Z1212 20),(R (R Z5446 u39 39) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,⟨Z2815,Z7089,Z2815,Z2815⟩⟩,⟨⟨Z545,Z4827,Z7784,Z545⟩,⟨Z1358,Z5550,Z1358,Z1358⟩,⟨Z2218,Z6454,Z2218,Z2218⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7300 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z900,Z4975,Z900,Z900⟩,⟨(R u93 Z1494 93),Z5679,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),Z6771,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3273,(R (R Z7436 u16 16) u80 80),Z3273,Z3273⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3319,(R (R Z7442 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z4983 u39 39) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u29 Z1502 29),(R (R Z5687 u42 42) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z185,Z3575,Z7537,Z185⟩,⟨Z1133,Z5238,Z1133,Z1133⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5846 u42 42) u106 106),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2603 113),Z6865,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z365,Z3853,Z7676,Z365⟩,⟨Z1217,Z5454,Z1217,Z1217⟩,⟨Z1951,Z6206,Z1951,Z1951⟩,⟨Z2828,Z7177,Z2828,Z2828⟩⟩,⟨⟨Z551,Z4837,(R Z7793 u128 128),Z551⟩,⟨Z1370,Z5558,Z1370,Z1370⟩,⟨Z2225,Z6478,Z2225,Z2225⟩,⟨(R u124 Z2987 124),Z7307,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u1 Z43 1)⟩,⟨(R Z988 u81 81),Z5008,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u29 Z1564 29),(R (R (R (R Z5725 u39 39) u42 42) u103 103) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6799,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z247,Z3635,Z7578,Z247⟩,⟨Z1152,(R (R Z5260 u39 39) u103 103),Z1152,Z1152⟩,⟨Z1825,Z5998,Z1825,Z1825⟩,⟨(R u124 Z2668 124),Z6909,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z398,Z3889,Z7714,Z398⟩,⟨(R Z1249 u84 84),Z5476,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1976,Z6282,Z1976,Z1976⟩,⟨Z2848,Z7206,Z2848,Z2848⟩⟩,⟨⟨Z579,Z4863,(R Z7826 u128 128),Z579⟩,⟨Z1403,Z5597,Z1403,Z1403⟩,⟨(R (R Z2263 u42 42) u60 60),Z6554,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 Z3033 124),Z7351,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3422,(R (R (R Z7478 u16 16) u80 80) u128 128),(R u1 Z90 1)⟩,⟨(R u20 Z1005 20),(R (R Z5035 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1604,(R (R (R (R Z5761 u39 39) u42 42) u103 103) u106 106),Z1604,Z1604⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6820,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3726,Z7635,(R Z295 u78 78)⟩,⟨Z1182,(R (R Z5286 u39 39) u103 103),Z1182,Z1182⟩,⟨Z1849,Z6066,Z1849,Z1849⟩,⟨Z2757,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u14 Z460 14),Z4772,Z7742,(R u14 Z460 14)⟩,⟨Z1307,Z5509,Z1307,Z1307⟩,⟨Z2067,(R (R Z6338 u16 16) u80 80),Z2067,Z2067⟩,⟨Z2870,Z7239,Z2870,Z2870⟩⟩,⟨⟨Z606,Z4922,Z606,Z606⟩,⟨Z1425,Z5624,Z1425,Z1425⟩,⟨(R u45 Z2298 45),Z6658,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3098 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,Z7501,(R u65 Z128 65)⟩,⟨Z1095,Z5216,Z1095,Z1095⟩,⟨(R (R Z1733 u33 33) u42 42),(R (R Z5798 u42 42) u106 106),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u113 Z2554 113),Z6844,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z334,Z3793,Z7655,Z334⟩,⟨Z1201,Z5427,Z1201,Z1201⟩,⟨Z1865,Z6134,Z1865,Z1865⟩,⟨(R u126 Z2777 126),(R (R Z7068 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z519,Z4812,Z7770,Z519⟩,⟨Z1347,Z5531,Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z6403,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R Z7271 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4958 u39 39) u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6754,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3211,(R (R Z7424 u16 16) u80 80),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,(R (R Z7446 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z934 u81 81),Z4991,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5697,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2446,(R (R Z6784 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R Z191 u84 84),Z3594,Z7550,(R Z191 u84 84)⟩,⟨Z1137,Z5243,Z1137,Z1137⟩,⟨(R (R Z1812 u97 97) u103 103),Z5859,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z6870,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3857,(R Z7684 u128 128),(R Z374 u16 16)⟩,⟨Z1221,Z5458,Z1221,Z1221⟩,⟨Z1960,Z6226,Z1960,Z1960⟩,⟨(R Z2836 u103 103),(R (R Z7190 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z560,(R (R Z4841 u39 39) u103 103),Z7804,Z560⟩,⟨Z1382,(R (R Z5565 u39 39) u103 103),Z1382,Z1382⟩,⟨Z2235,Z6494,Z2235,Z2235⟩,⟨Z3018,Z7318,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,(R (R Z7464 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u20 Z993 20),(R (R Z5014 u42 42) u106 106),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u29 Z1568 29),(R (R Z5732 u42 42) u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R Z6805 u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z263,Z3642,(R Z7587 u128 128),Z263⟩,⟨Z1167,Z5267,Z1167,Z1167⟩,⟨Z1829,Z6018,Z1829,Z1829⟩,⟨(R u49 Z2682 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4738,(R Z7722 u128 128),(R Z403 u80 80)⟩,⟨(R Z1253 u84 84),(R (R Z5482 u39 39) u103 103),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2043,(R (R Z6295 u16 16) u80 80),Z2043,Z2043⟩,⟨Z2852,(R Z7214 u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4869 u42 42) u106 106),(R Z7839 u128 128),(R Z586 u16 16)⟩,⟨Z1409,Z5602,Z1409,Z1409⟩,⟨(R (R Z2268 u42 42) u60 60),Z6574,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3044,Z7362,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,(R (R Z7483 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u20 Z1009 20),(R (R Z5041 u42 42) u106 106),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1629 u16 16),(R (R Z5767 u39 39) u103 103),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2525 49),Z6825,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3735,Z7641,(R Z299 u78 78)⟩,⟨Z1187,(R (R Z5294 u42 42) u106 106),Z1187,Z1187⟩,⟨Z1853,Z6086,Z1853,Z1853⟩,⟨(R u126 Z2762 126),Z6971,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4777 u42 42) u106 106),Z7749,(R Z483 u42 42)⟩,⟨Z1322,(R (R Z5513 u39 39) u103 103),Z1322,Z1322⟩,⟨Z2071,Z6350,Z2071,Z2071⟩,⟨Z2878,(R Z7247 u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z614 u80 80),Z4926,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1442,(R (R Z5628 u39 39) u103 103),Z1442,Z1442⟩,⟨(R u109 Z2314 109),(R Z6706 u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3102 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z141,Z3527,Z7512,Z141⟩,⟨Z1111,Z5223,Z1111,Z1111⟩,⟨(R (R Z1737 u33 33) u42 42),Z5807,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u113 Z2558 113),Z6849,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3811,Z7660,(R Z348 u103 103)⟩,⟨Z1205,(R (R Z5435 u39 39) u103 103),Z1205,Z1205⟩,⟨Z1869,Z6154,Z1869,Z1869⟩,⟨Z2783,(R (R Z7075 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z531,Z4817,Z7776,Z531⟩,⟨Z1351,(R (R Z5535 u42 42) u106 106),Z1351,Z1351⟩,⟨Z2193,Z6418,Z2193,Z2193⟩,⟨(R u113 Z2934 113),(R Z7282 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z771 u80 80),Z4965,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6758,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3237,(R (R Z7428 u16 16) u80 80),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3335,(R (R Z7451 u16 16) u80 80),Z35⟩,⟨Z979,(R (R Z4995 u42 42) u106 106),Z979,Z979⟩,⟨(R u93 Z1531 93),(R (R Z5710 u42 42) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2458 u16 16),(R (R Z6788 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,Z7555,(R u1 Z195 1)⟩,⟨Z1142,Z5249,Z1142,Z1142⟩,⟨(R (R Z1817 u97 97) u103 103),Z5966,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),Z6887,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,Z3875,Z7695,Z380⟩,⟨Z1235,(R (R Z5465 u39 39) u103 103),Z1235,Z1235⟩,⟨Z1967,Z6242,Z1967,Z1967⟩,⟨Z2840,(R (R Z7194 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z564,Z4850,(R Z7811 u128 128),Z564⟩,⟨Z1389,Z5573,Z1389,Z1389⟩,⟨Z2239,Z6510,Z2239,Z2239⟩,⟨(R Z3024 u60 60),Z7334,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3393,(R (R Z7468 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u20 Z997 20),(R (R Z5022 u42 42) u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1582 93),Z5739,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2499 49),Z6810,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z276,Z3649,Z7606,Z276⟩,⟨Z1172,Z5271,Z1172,Z1172⟩,⟨Z1833,Z6034,Z1833,Z1833⟩,⟨(R u113 Z2719 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4742,Z7734,(R u1 Z408 1)⟩,⟨(R u29 Z1261 29),(R (R Z5488 u42 42) u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2047,(R (R Z6310 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2856,Z7228,Z2856,Z2856⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R (R Z4876 u39 39) u42 42) u103 103) u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1413,Z5608,Z1413,Z1413⟩,⟨(R u124 Z2276 124),(R Z6598 u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3081 124),(R Z7387 u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u1 Z104 1)⟩,⟨(R u29 Z1050 29),Z5208,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1637,(R (R Z5773 u42 42) u106 106),Z1637,Z1637⟩,⟨(R u49 Z2530 49),Z6830,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z317,Z3760,Z7645,Z317⟩,⟨Z1193,Z5309,Z1193,Z1193⟩,⟨Z1857,Z6102,Z1857,Z1857⟩,⟨(R u126 Z2769 126),(R Z6991 u128 128),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4800,Z7754,(R (R Z507 u78 78) u106 106)⟩,⟨Z1329,Z5520,Z1329,Z1329⟩,⟨Z2075,Z6366,Z2075,Z2075⟩,⟨(R Z2887 u128 128),Z7251,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4931,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1449 124),(R (R Z5634 u42 42) u106 106),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2319 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3201 126),(R (R Z7413 u16 16) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3533,Z7517,(R u20 Z161 20)⟩,⟨Z1118,(R (R Z5227 u39 39) u103 103),Z1118,Z1118⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R (R (R Z5819 u39 39) u42 42) u103 103) u106 106),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2578 49),Z6854,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3821,(R Z7666 u128 128),(R Z352 u103 103)⟩,⟨Z1209,Z5442,Z1209,Z1209⟩,⟨(R (R Z1920 u97 97) u103 103),Z6170,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2805,Z7084,Z2805,Z2805⟩⟩,⟨⟨Z542,Z4822,(R Z7781 u128 128),Z542⟩,⟨Z1355,Z5542,Z1355,Z1355⟩,⟨Z2209,Z6442,Z2209,Z2209⟩,⟨(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R Z7297 u16 16) u80 80),(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R (R Z2969 u42 42) u60 60) u62 62)⟩⟩,⟨⟨Z776,Z4970,Z776,Z776⟩,⟨(R u93 Z1490 93),(R (R Z5673 u42 42) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z6766,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R (R Z7433 u16 16) u80 80) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3352,(R (R Z7455 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z5003,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u29 Z1554 29),(R (R Z5718 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2466,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z232 65),Z3619,Z7571,(R u65 Z232 65)⟩,⟨Z1146,Z5254,Z1146,Z1146⟩,⟨Z1821,Z5982,Z1821,Z1821⟩,⟨(R Z2649 u60 60),Z6905,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z389,Z3883,Z7699,Z389⟩,⟨Z1242,Z5472,Z1242,Z1242⟩,⟨Z1972,Z6258,Z1972,Z1972⟩,⟨Z2844,(R (R Z7198 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z569,Z4858,Z7819,Z569⟩,⟨Z1395,Z5589,Z1395,Z1395⟩,⟨Z2247,Z6534,Z2247,Z2247⟩,⟨(R u124 Z3029 124),Z7341,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,(R (R (R Z7473 u16 16) u80 80) u128 128),(R u65 Z71 65)⟩,⟨(R u20 Z1001 20),(R (R (R (R Z5029 u39 39) u42 42) u103 103) u106 106),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u93 Z1592 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z6816,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z286,Z3690,Z7621,Z286⟩,⟨Z1178,Z5279,Z1178,Z1178⟩,⟨Z1837,Z6050,Z1837,Z1837⟩,⟨Z2734,(R (R Z6940 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z4747,Z7738,(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z5495,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2052 u39 39),(R (R Z6322 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2860,Z7234,Z2860,Z2860⟩⟩,⟨⟨Z599,(R (R Z4882 u39 39) u103 103),Z599,Z599⟩,⟨(R u20 Z1418 20),(R (R Z5617 u39 39) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u124 Z2287 124),Z6630,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3088 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,Z7494,(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z5212,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5792 u39 39) u103 103),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2550 113),Z6839,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z328,Z3764,(R Z7651 u128 128),Z328⟩,⟨Z1197,Z5422,Z1197,Z1197⟩,⟨Z1861,Z6118,Z1861,Z1861⟩,⟨Z2773,(R Z7021 u128 128),Z2773,Z2773⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4804,Z7759,(R (R Z511 u78 78) u106 106)⟩,⟨Z1341,(R (R Z5524 u39 39) u103 103),Z1341,Z1341⟩,⟨(R Z2079 u103 103),Z6386,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2891 u128 128),Z7259,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4953,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u124 Z1458 124),Z5643,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2326 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7417 u16 16) u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨Z176,Z3564,Z7525,Z176⟩,⟨Z1125,Z5234,Z1125,Z1125⟩,⟨Z1765,(R (R Z5827 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6861,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z357,Z3830,Z7671,Z357⟩,⟨(R u20 Z1213 20),(R (R Z5447 u42 42) u106 106),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1940,Z6186,Z1940,Z1940⟩,⟨Z2817,Z7092,Z2817,Z2817⟩⟩,⟨⟨Z546,Z4829,Z7785,Z546⟩,⟨Z1359,(R (R Z5551 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2219,Z6458,Z2219,Z2219⟩,⟨(R u124 Z2976 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z908 u17 17),Z4978,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5680 u39 39) u42 42) u103 103) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),Z6772,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3274,(R (R Z7437 u16 16) u80 80),Z3274,Z3274⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40245 ok40245)
