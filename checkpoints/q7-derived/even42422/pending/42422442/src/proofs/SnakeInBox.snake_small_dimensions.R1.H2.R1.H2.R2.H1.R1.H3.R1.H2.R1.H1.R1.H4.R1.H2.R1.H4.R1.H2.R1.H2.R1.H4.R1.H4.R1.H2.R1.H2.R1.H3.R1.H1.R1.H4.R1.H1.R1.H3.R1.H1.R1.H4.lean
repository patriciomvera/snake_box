import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s30604 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297596391964716) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 117659287601196) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 891802896575283236) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905775440087) (lf 1107986673470193686) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 13490266249) (lf 1117004865827602499) (lf 13490266249) (lf 13490266249)) (node (lf 9002857884217955877012) (lf 123157516910646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 130852286480452) (lf 2056403) (lf 2056403)) (node (lf 141304358887647) (lf 1062958370958917680) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (node (lf 12684992669) (lf 136354475212896) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 1130538762373087342) (lf 16443613413) (lf 16443613413)) (lf 3391789)) (node (node (lf 1843393) (lf 117658348077086) (lf 1843393) (lf 1843393)) (node (lf 57729796874311) (lf 1130537656284774412) (lf 57729796874311) (lf 57729796874311)) (node (lf 1135037413527748780) (lf 101164465553420) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3244399))) (node (node (node (lf 1597579) (lf 107214463942708) (lf 1597579) (lf 1597579)) (node (lf 61026184060943) (lf 112161863598126) (lf 61026184060943) (lf 61026184060943)) (node (lf 14497235092) (lf 16845832240) (lf 14497235092) (lf 14497235092)) (node (lf 2039929) (lf 1044925280483147812) (lf 2039929) (lf 2039929))) (node (node (lf 9887797121271134789636) (lf 1135024766928781398) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 106115288719541) (lf 9150548936441364922432) (lf 106115288719541) (lf 106115288719541)) (node (lf 1144037465621446814) (lf 1071965573368102982) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141303956119745) (lf 1044943977549987910) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 47830836371475) (lf 123155772080156) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819292335) (lf 138001058430984) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 101164196954120) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 125906229436549) (lf 95668786282536) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035271) (lf 1062934733740933134) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986913395) (lf 1153003977508569102) (lf 7986913395) (lf 7986913395)) (lf 3539321))) (node (node (node (lf 11074084997) (lf 900827140743299136) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 8265060178308352278580) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 138005219033136) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956283625) (lf 140748494766116) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1171471) (lf 8264852999531353325596) (lf 1171471) (lf 1171471)) (node (lf 516147) (lf 9150593976835685220424) (lf 516147) (lf 516147)) (node (lf 827427) (lf 1130538760359821392) (lf 827427) (lf 827427)) (node (lf 3547567) (lf 972891874627551300) (lf 3547567) (lf 3547567))) (node (node (lf 1543675913) (lf 7379481342685233922078) (lf 1543675913) (lf 1543675913)) (node (lf 1597507) (lf 1130537656016338952) (lf 1597507) (lf 1597507)) (node (lf 136904835899561) (lf 7674737322161552801800) (lf 136904835899561) (lf 136904835899561)) (lf 3260743)) (node (node (lf 126456052433064) (lf 963862685006020648) (lf 126456052433064) (lf 126456052433064)) (node (lf 13758980235) (lf 1044920335634071572) (lf 13758980235) (lf 13758980235)) (node (lf 139104664576181) (lf 1153040261392826382) (lf 139104664576181) (lf 139104664576181)) (lf 900827138327379996))) (node (node (node (lf 10134610055) (lf 963880277192015939) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740197) (lf 864791189248278582) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901705) (lf 138004682702958) (lf 8120901705) (lf 8120901705)) (node (lf 2056435) (lf 8560262117887677497380) (lf 2056435) (lf 2056435))) (node (node (lf 1171593) (lf 7527082315773431414812) (lf 1171593) (lf 1171593)) (node (lf 2056363) (lf 136353133035596) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 1071984265065775208) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 8560262142076933308496) (lf 3424537) (lf 3424537))) (node (node (lf 846763051944411276) (lf 100066161770526) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 138001058463756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792478797) (lf 6051198665889813790732) (lf 68726792478797) (lf 68726792478797)) (lf 3440993)) (node (node (lf 101716168319113) (lf 98967589650476) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028331806791) (lf 1130522263792844822) (lf 61028331806791) (lf 61028331806791)) (node (lf 69827109511223) (lf 7674737328758622568468) (lf 69827109511223) (lf 69827109511223)) (lf 1008893184392585246)))) (node (node (node (node (lf 90119) (lf 918828887084204067) (lf 90119) (lf 90119)) (node (lf 90673421238059478307651620) (lf 7527082325669036064814) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123159329734856) (lf 972867689868099620) (lf 123159329734856) (lf 123159329734856)) (node (lf 140204310421687) (lf 1153030366324899862) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 9597722763) (lf 1144026463994478659) (lf 9597722763) (lf 9597722763)) (node (lf 11437512784544503578646) (lf 139650191573046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126021966727823514) (lf 135250333057092) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 9445881521099733975230) (lf 1062968266563715120) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12147925139) (lf 7896125283639350624284) (lf 12147925139) (lf 12147925139)) (node (lf 4362592311) (lf 139654889193596) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 1152999579059339272) (lf 1892455) (lf 1892455)) (lf 3506479)) (node (node (lf 29140078370853) (lf 138549069316126) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 738675560569667598) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584176538450182222) (lf 972854491232108556) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3482023))) (node (node (node (lf 872488965) (lf 1116999922052169780) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 117659421818926) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 138001997414448) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 101166076166180) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 112710479093899) (lf 1144037459110920259) (lf 112710479093899) (lf 112710479093899)) (node (lf 136901614297257) (lf 138551351017536) (lf 136901614297257) (lf 136901614297257)) (node (lf 141302345490641) (lf 140750777180230) (lf 141302345490641) (lf 141302345490641)) (node (lf 1157564759124213952) (lf 1062963873617641552) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 118208171532435) (lf 138548935098396) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325167) (lf 1130512367248523272) (lf 17114325167) (lf 17114325167)) (node (lf 1892551) (lf 140746615554056) (lf 1892551) (lf 1892551)) (lf 3506497)) (node (node (lf 1026919682362613892) (lf 900812289685913640) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128106595147913) (lf 1130537656418992142) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880275) (lf 7674584203072756809742) (lf 16577880275) (lf 16577880275)) (lf 3416479))) (node (node (node (lf 738671712145571973) (lf 12885450816) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12148170899) (lf 9371864822732938641460) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 16845832260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238713) (lf 8707755005684329529380) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9961593105863866925062) (lf 7527028272577902870556) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1548467) (lf 139651399532616) (lf 1548467) (lf 1548467)) (node (lf 876579) (lf 1130531064315183192) (lf 876579) (lf 876579)) (node (lf 3227913) (lf 1062968266563715140) (lf 3227913) (lf 3227913))) (node (node (lf 153933104447496) (lf 95668115193886) (lf 153933104447496) (lf 153933104447496)) (node (lf 1663171) (lf 140754333794312) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425576) (lf 1153030365385375752) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178833)) (node (node (lf 1384489) (lf 1144006672785195048) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 140754333892628) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104933028021) (lf 1153003977911222292) (lf 139104933028021) (lf 139104933028021)) (lf 10469531676))) (node (node (node (lf 13355901063) (lf 13423370312) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447589) (lf 7896107283534492270646) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711885015) (lf 17181376667) (lf 16711885015) (lf 16711885015)) (node (lf 141304224719085) (lf 1153040262869221412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14026907785) (lf 7896026204447548293148) (lf 14026907785) (lf 14026907785)) (node (lf 4362575925) (lf 14362001486) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 1108013062084804712) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 9076861048134287851600) (lf 3391773) (lf 3391773))) (node (node (lf 157234323775502) (lf 105563719991326) (lf 157234323775502) (lf 157234323775502)) (node (lf 127008023044231) (lf 1130512367516958732) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429720636300764741676) (lf 828752500785184780) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3162467)) (node (node (lf 1044936279962452104) (lf 7527172396562072010796) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1504262754050629702) (lf 1071941933532561430) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 69826975162423) (lf 9076861015148939018260) (lf 69826975162423) (lf 69826975162423)) (lf 1144001175226966046)))) (node (node (node (node (lf 1106053) (lf 13087637548) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 7896026214343152943150) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 1130533259848810532) (lf 16309215443) (lf 16309215443)) (node (lf 140204310192311) (lf 9076861016248450646038) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 13624270987) (lf 639043) (lf 13624270987) (lf 13624270987)) (node (lf 12819308727) (lf 109964048269376) (lf 12819308727) (lf 12819308727)) (node (lf 1024077) (lf 936857584546742342) (lf 1024077) (lf 1024077)) (node (lf 141304359002337) (lf 108863999754308) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12147925125) (lf 9371864809538799108124) (lf 12147925125) (lf 12147925125)) (node (lf 4228309023) (lf 698139315229851656) (lf 4228309023) (lf 4228309023)) (node (lf 7986864231) (lf 7674512142180183867400) (lf 7986864231) (lf 7986864231)) (lf 3375413)) (node (node (lf 88255274414894044026257412) (lf 7379472340983537303592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745221) (lf 85221681168398) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773452463) (lf 8707800028486463782924) (lf 140203773452463) (lf 140203773452463)) (lf 3309941))) (node (node (node (lf 1409392645) (lf 1144021519816441908) (lf 1409392645) (lf 1409392645)) (node (lf 26941189365801) (lf 139649654702126) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426780905495) (lf 138003205521456) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554793) (lf 1044936279626416164) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11611119757) (lf 16912449603) (lf 11611119757) (lf 11611119757)) (node (lf 136902151184553) (lf 112163608428616) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101272273) (lf 1044949473161969744) (lf 15101272273) (lf 15101272273)) (node (lf 3187075) (lf 140753059119208) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 9372080982320913285148) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702576) (lf 1130522262853320712) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13282196222757368004648) (lf 1044936277747367944) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195205)) (node (node (lf 15503581353) (lf 9150485872852442087464) (lf 15503581353) (lf 15503581353)) (node (lf 128107668906121) (lf 101165472841748) (lf 128107668906121) (lf 128107668906121)) (node (lf 2007157) (lf 9002749776382260445198) (lf 2007157) (lf 2007157)) (lf 3506559))) (node (node (node (lf 4764803079) (lf 1144021520621748288) (lf 4764803079) (lf 4764803079)) (node (lf 16308920467) (lf 117659824472116) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 138002669437008) (lf 1777753) (lf 1777753)) (node (lf 141303956054201) (lf 1153030367264423972) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11745222795) (lf 9297915703657241051164) (lf 11745222795) (lf 11745222795)) (node (lf 1564851) (lf 1008918473160114252) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 1130534362850115672) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 7969930297422576746566) (lf 3195149) (lf 3195149))) (node (node (lf 1286299) (lf 7527082316872943042590) (lf 1286299) (lf 1286299)) (node (lf 97926681079912863791333380) (lf 1130484879725854732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020815994978472) (lf 8560262102494514708488) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3359063)) (node (node (lf 57727649128457) (lf 9298167911833444024360) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 101165472858134) (lf 130306155323595) (lf 130306155323595)) (node (lf 16980549861) (lf 7305649324896429572116) (lf 16980549861) (lf 16980549861)) (lf 878296495940796446))) (node (node (node (lf 4899282953) (lf 1144024264971190339) (lf 4899282953) (lf 4899282953)) (node (lf 134702591025317) (lf 112162400469046) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711885001) (lf 114359611818052) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345131196) (lf 9076861023945032040484) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1204243) (lf 9371765730346996776988) (lf 1204243) (lf 1204243)) (node (lf 4094074925) (lf 16912449614) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 1071986464089030764) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 9076861052532334362712) (lf 3473695) (lf 3473695))) (node (node (lf 8191210140077751713934) (lf 7896125284738862252062) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466154191170060422) (lf 1130522263121756172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127590605) (lf 7969732107153134878732) (lf 139104127590605) (lf 139104127590605)) (lf 3228009)) (node (node (lf 11611234443) (lf 918828887218683948) (lf 11611234443) (lf 11611234443)) (node (lf 44535523156041) (lf 140747891458070) (lf 44535523156041) (lf 44535523156041)) (node (lf 113039213253971785714155574) (lf 7674584207470803320854) (lf 113039213253971785714155574) (lf 113039213253971785714155574)) (lf 819747494782369827)))) (node (node (node (node (lf 1138823) (lf 878301994975412276) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674252) (lf 7896071250339426730030) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14564352149) (lf 1130538757407031332) (lf 14564352149) (lf 14564352149)) (node (lf 9372063017957968232630) (lf 90164517273636) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 42333143932933) (lf 14362001475) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282388631) (lf 9298077853035035983936) (lf 12282388631) (lf 12282388631)) (node (lf 17114603743) (lf 1044943975603830854) (lf 17114603743) (lf 17114603743)) (node (lf 141304358772929) (lf 129754720993348) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 5838659603) (lf 8265105201110486532124) (lf 5838659603) (lf 5838659603)) (node (lf 8523341855) (lf 1130493675550572552) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 828752500516749320) (lf 16577798375) (lf 16577798375)) (lf 3424567)) (node (node (lf 99517145063557) (lf 94569274638376) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933703852041) (lf 936833944174329870) (lf 48933703852041) (lf 48933703852041)) (node (lf 139654017663150) (lf 1153049057351761932) (lf 139654017663150) (lf 139654017663150)) (lf 3277175))) (node (node (node (lf 4630683653) (lf 12214362166) (lf 4630683653) (lf 4630683653)) (node (lf 11215908654132681343016) (lf 105565196386356) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 119311441748119) (lf 138004547862576) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956299961) (lf 1044925280483311652) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 112710479093893) (lf 1144052852273938499) (lf 112710479093893) (lf 112710479093893)) (node (lf 1116998273120780456) (lf 117661166649416) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 843877) (lf 1071971070926241872) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 972886377069330500) (lf 3326211) (lf 3326211))) (node (node (lf 963870386419851410) (lf 9297915704756752678942) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 175926223011888) (lf 1130533257969762312) (lf 175926223011888) (lf 175926223011888)) (node (lf 13282196222757233557544) (lf 972852292208853000) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3342661)) (node (node (lf 12282355847) (lf 8265060171711282511912) (lf 12282355847) (lf 12282355847)) (node (lf 1044953874296258696) (lf 891797948303196180) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104933028083) (lf 1071957875914293262) (lf 139104933028083) (lf 139104933028083)) (lf 878296495806578716))) (node (node (node (lf 9597689991) (lf 109956397858851) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 136351522422836) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 138004280049768) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 8781587017975575740452) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 783713206178758790) (lf 7527055294175667142684) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466539) (lf 117661435084876) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 140751985139800) (lf 1990887) (lf 1990887)) (node (lf 3244303) (lf 1153040265150922822) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 7379517371482252951582) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 1130493675819008012) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 9076861008551869251592) (lf 15906726059) (lf 15906726059)) (lf 3277145)) (node (node (lf 15637749925) (lf 7527055302971760164908) (lf 15637749925) (lf 15637749925)) (node (lf 114362968260748) (lf 891797948437413910) (lf 114362968260748) (lf 114362968260748)) (node (lf 9298276040563618513076) (lf 972878684514615316) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 918821190502998046))) (node (node (node (lf 110512261111943) (lf 963882476215304259) (lf 110512261111943) (lf 110512261111943)) (node (lf 6936804533563976614036) (lf 12214452278) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 127553751547972) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 17181376560) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 9298023790048298139676) (lf 14161191059) (lf 14161191059)) (node (lf 16980123837) (lf 136353804124246) (lf 16980123837) (lf 16980123837)) (node (lf 6778560549) (lf 1108015261108060268) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 9076870070726705397868) (lf 3227941) (lf 3227941))) (node (node (lf 1843359) (lf 9298077834343338311710) (lf 1843359) (lf 1843359)) (node (lf 48933166964805) (lf 1130533258238197772) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135037413930598572) (lf 9076536751577721241612) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195245)) (node (node (lf 1053937981860438154) (lf 9298077842039919706156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12396644407632502292552) (lf 101166076878884) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 136905775538359) (lf 140747555078166) (lf 136905775538359) (lf 136905775538359)) (lf 92364211552291))))) (node (node (node (node (node (lf 90117) (lf 878300894926897196) (lf 90117) (lf 90117)) (node (lf 59926672416805) (lf 123156845821996) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027432137) (lf 1130512369127571492) (lf 14027432137) (lf 14027432137)) (node (lf 136905775440055) (lf 140749837615126) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 900812293645844612) (lf 1117004870861127756) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424645268) (lf 9371954895824997842998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728667) (lf 138004682096708) (lf 1728667) (lf 1728667)) (node (lf 140204310388959) (lf 140750776483888) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1946329107) (lf 9150485866255372320796) (lf 1946329107) (lf 1946329107)) (node (lf 16980091053) (lf 138553498501216) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 140754334629998) (lf 15906676901) (lf 15906676901)) (lf 3457325)) (node (node (lf 123158188507292) (lf 123155906297886) (lf 123158188507292) (lf 123158188507292)) (node (lf 44535120453641) (lf 1107970729880502284) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 936849886958714892) (lf 1957999) (lf 1957999)) (lf 3285391))) (node (node (node (lf 1597587) (lf 963869282075697204) (lf 1597587) (lf 1597587)) (node (lf 11142112670088899674126) (lf 9150503890549486485550) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 134154915823764) (lf 10402431024) (lf 134154915823764) (lf 134154915823764)) (node (lf 66528440393833) (lf 1098968476816900132) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537246859) (lf 1144031961552699459) (lf 10537246859) (lf 10537246859)) (node (lf 101717107974313) (lf 9371909865326282195008) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843297) (lf 1130534361642156102) (lf 1843297) (lf 1843297)) (node (lf 1157564759124410592) (lf 140750777417798) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 47832447049751) (lf 9150593952646429409308) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 85221278515208) (lf 12819292319) (lf 12819292319)) (node (lf 1958119) (lf 74771354484744) (lf 1958119) (lf 1958119)) (lf 3408193)) (node (node (lf 810742502202318980) (lf 7379517376979811090472) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912455614601) (lf 1130533258372415502) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577896691) (lf 828752500919402510) (lf 16577896691) (lf 16577896691)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 918839882200670272) (lf 10000375941) (lf 10000375941)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 17181138992) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283609) (lf 7674737337554715590692) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 43433863667727) (lf 86871887822876) (lf 43433863667727) (lf 43433863667727)) (node (lf 417835) (lf 9298167929425630068808) (lf 417835) (lf 417835)) (node (lf 876647) (lf 140751448268880) (lf 876647) (lf 876647)) (node (lf 3383707) (lf 1044949469739221060) (lf 3383707) (lf 3383707))) (node (node (lf 5972877333) (lf 783713201815928862) (lf 5972877333) (lf 5972877333)) (node (lf 565315) (lf 1107970729612066824) (lf 565315) (lf 565315)) (node (lf 128108474212521) (lf 7969885227341442498568) (lf 128108474212521) (lf 128108474212521)) (lf 3293511)) (node (node (lf 126455515512966) (lf 1008898681950814248) (lf 126455515512966) (lf 126455515512966)) (node (lf 15772246155) (lf 1062934734143586324) (lf 15772246155) (lf 15772246155)) (node (lf 16443662517) (lf 1153049057485979662) (lf 16443662517) (lf 16443662517)) (lf 918841536836894748))) (node (node (node (lf 1171591) (lf 963880284506996808) (lf 1171591) (lf 1171591)) (node (lf 101716973740181) (lf 7896071254737473241142) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900407449987498056) (lf 138005085356148) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056427) (lf 8707836070477622345764) (lf 2056427) (lf 2056427))) (node (node (lf 14026924169) (lf 7896017197248293535772) (lf 14026924169) (lf 14026924169)) (node (lf 2056347) (lf 138552156323916) (lf 2056347) (lf 2056347)) (node (lf 1089999768121016514) (lf 1130534363923857512) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3490073) (lf 8707836094666878156880) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 9297978755151535980574) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 85221546950668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792233005) (lf 6051207673089068548108) (lf 68726792233005) (lf 68726792233005)) (lf 3490145)) (node (node (lf 128105521160357) (lf 7527091331768779194412) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523106831) (lf 1044920335768289302) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528440148023) (lf 1153030366190682132) (lf 66528440148023) (lf 66528440148023)) (lf 10603749406)))) (node (node (node (node (lf 286727) (lf 918841537910636588) (lf 286727) (lf 286727)) (node (lf 90673421238059478307651596) (lf 8264952088618760306734) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1761491) (lf 1044925283906158628) (lf 1761491) (lf 1761491)) (node (lf 135805995245751) (lf 1153035863883120662) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11476770955) (lf 1144026468625399884) (lf 11476770955) (lf 11476770955)) (node (lf 1396180759362289686) (lf 9298276005921082507318) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 794701) (lf 138005219033156) (lf 794701) (lf 794701)) (node (lf 9445881521099197104318) (lf 140751984590896) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516339626117) (lf 112160655638556) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592303) (lf 698134917183275016) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 828743704423596040) (lf 7449944167) (lf 7449944167)) (lf 3211569)) (node (node (lf 88255274414894044227608610) (lf 139648580960286) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933703852101) (lf 1130493675953225742) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584176538450182190) (lf 8707754992490189996044) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3195253))) (node (node (node (lf 1409359877) (lf 1135006070465912884) (lf 1409359877) (lf 1409359877)) (node (lf 16040583343) (lf 123156980039726) (lf 16040583343) (lf 16040583343)) (node (lf 65426915254343) (lf 114359611818032) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693419988264484952) (lf 891813892295540772) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10537246853) (lf 16643981347) (lf 10537246853) (lf 10537246853)) (node (lf 106115288703145) (lf 139650862661696) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321425) (lf 140754334302278) (lf 15101321425) (lf 15101321425)) (node (lf 1157564758855778496) (lf 140751448506448) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 118209782145171) (lf 139648446742556) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325151) (lf 936833943771676680) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 891813890416492552) (lf 1908841) (lf 1908841)) (lf 3522881)) (node (node (lf 1026919682631049348) (lf 7896107275837910876200) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107668971721) (lf 1107970730014720014) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577880243) (lf 7969732108252646506510) (lf 16577880243) (lf 16577880243)) (lf 3359103))) (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 1008905279020580916) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 108864000450630) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641107641) (lf 8781541981979301953572) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9961593105864873598986) (lf 7895963154052764991516) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1548459) (lf 9298276015816687157320) (lf 1548459) (lf 1548459)) (node (lf 942115) (lf 1062968269717995608) (lf 942115) (lf 942115)) (node (lf 3293449) (lf 140751984590916) (lf 3293449) (lf 3293449))) (node (node (lf 153937533648916) (lf 9150368773764572102686) (lf 153937533648916) (lf 153937533648916)) (node (lf 1728707) (lf 698136016963354636) (lf 1728707) (lf 1728707)) (node (lf 1049465172316979368) (lf 7969930263337716285448) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211601)) (node (node (lf 26940786647049) (lf 8265105207707556298792) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 738675561106538518) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712114405) (lf 738671705970737172) (lf 16712114405) (lf 16712114405)) (lf 13087506460))) (node (node (node (lf 1630343) (lf 1117002671837872200) (lf 1630343) (lf 1630343)) (node (lf 103916265447573) (lf 109963377180726) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509769) (lf 17181925560) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224653501) (lf 8781695104366632828964) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1712269) (lf 8264961085922410414108) (lf 1712269) (lf 1712269)) (node (lf 4362575917) (lf 1117010363385823310) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 1130538761970434152) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 1153051260938453072) (lf 3359007) (lf 3359007))) (node (node (lf 10671546511) (lf 9298023791147809767454) (lf 10671546511) (lf 10671546511)) (node (lf 1035945575462789314) (lf 936833944040112140) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127639757) (lf 738667309266403340) (lf 139104127639757) (lf 139104127639757)) (lf 3195235)) (node (node (lf 1400875) (lf 900814488709169196) (lf 1400875) (lf 1400875)) (node (lf 1504246261309030414) (lf 1130534358420930582) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 69826975031351) (lf 828752501456273430) (lf 69826975031351) (lf 69826975031351)) (lf 1144021518340046878)))) (node (node (node (node (lf 1138821) (lf 1135001672419401772) (lf 1138821) (lf 1138821)) (node (lf 846771849111306380) (lf 8264961095818015064110) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 1071946881670430756) (lf 14430134419) (lf 14430134419)) (node (lf 135805189939383) (lf 1153051257046138902) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7453250302387237781643) (lf 1597518) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416639127) (lf 7896125303430559924288) (lf 12416639127) (lf 12416639127)) (node (lf 630813) (lf 1130517868967493702) (lf 630813) (lf 630813)) (node (lf 141304359002305) (lf 114361557975108) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 810733704834072708) (lf 1008892084881047580) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523341879) (lf 1130484879457419272) (lf 8523341879) (lf 8523341879)) (node (lf 7449927751) (lf 1153002877594271752) (lf 7449927751) (lf 7449927751)) (lf 3391797)) (node (node (lf 99517413531813) (lf 7527046293573482151976) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166948361) (lf 137998239301646) (lf 48933166948361) (lf 48933166948361)) (node (lf 139654017663206) (lf 1153035863212032012) (lf 139654017663206) (lf 139654017663206)) (lf 3162487))) (node (node (node (lf 2483134469) (lf 878307492667850806) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622125) (lf 7527091336166825705524) (lf 35737416622125) (lf 35737416622125)) (node (lf 1540279456911376406) (lf 127553751547952) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 136905775554745) (lf 891802890871013412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13758603405) (lf 16913031292) (lf 13758603405) (lf 13758603405)) (node (lf 864792845495992488) (lf 963880277192065096) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17248821465) (lf 1130531063778312272) (lf 17248821465) (lf 17248821465)) (node (lf 3195139) (lf 1108015263054217324) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145159) (lf 6346436652957855711262) (lf 118209782145159) (lf 118209782145159)) (node (lf 175926223028284) (lf 1044920334828765192) (lf 175926223028284) (lf 175926223028284)) (node (lf 13282128667113555558440) (lf 140749837500424) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227973)) (node (node (lf 12282306695) (lf 9298059825442386935848) (lf 12282306695) (lf 12282306695)) (node (lf 1044953874766045382) (lf 138001058529300) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 68727597867061) (lf 9076536752677232869390) (lf 68727597867061) (lf 68727597867061)) (lf 3539327))) (node (node (node (lf 1543626759) (lf 918844280247222307) (lf 1543626759) (lf 1543626759)) (node (lf 1089971177462849682) (lf 123157382692916) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 66526963769431) (lf 118759605100632) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 7969930278730879074340) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671480967) (lf 7527046286976412385308) (lf 10671480967) (lf 10671480967)) (node (lf 1564843) (lf 13690847308) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 1130537661385048152) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 8560226107782356140102) (lf 3244301) (lf 3244301))) (node (node (lf 1302683) (lf 8264952079822667284510) (lf 1302683) (lf 1302683)) (node (lf 11953940559313576148996) (lf 698140415009931276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449976939) (lf 8707836055084459556872) (lf 7449976939) (lf 7449976939)) (lf 3424599)) (node (node (lf 1333091880732491784) (lf 9371954888128416448552) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130305886871693) (lf 138001058545686) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664461493) (lf 7674584206371291693076) (lf 139104664461493) (lf 139104664461493)) (lf 878300893987373086))) (node (node (node (lf 9740205152082650513412) (lf 1144024269602144328) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702591025301) (lf 9150503894947532996662) (lf 134702591025301) (lf 134702591025301)) (node (lf 136904298930377) (lf 138002668585028) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153060609606975676) (lf 9076870031144286797860) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1543675923) (lf 7527136358968959959068) (lf 1543675923) (lf 1543675923)) (node (lf 4094074909) (lf 17046683726) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 1130534364192292972) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 1153051261475323992) (lf 3490079) (lf 3490079))) (node (node (lf 1302685) (lf 8265060166213724373022) (lf 1302685) (lf 1302685)) (node (lf 1035945575395639430) (lf 1044920335097200652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590573) (lf 8560027917512914272268) (lf 139104127590573) (lf 139104127590573)) (lf 3309929)) (node (node (lf 15772000427) (lf 7896125292435443646508) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412365) (lf 140754333909014) (lf 53331750412365) (lf 53331750412365)) (node (lf 113039213249465437307715638) (lf 8560027923010472411158) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 900812289282998307)))) (node (node (node (node (lf 1204359) (lf 900827139937992756) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 105564793733166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443400341) (lf 140748495478820) (lf 16443400341) (lf 16443400341)) (node (lf 9150697582724241866934) (lf 891802890870849572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 42334217805837) (lf 14362894422) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819292311) (lf 963875879145553984) (lf 12819292311) (lf 12819292311)) (node (lf 17114587351) (lf 1130531063107223622) (lf 17114587351) (lf 17114587351)) (node (lf 141304224751841) (lf 17181376580) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 3691241495) (lf 117658213859356) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 85221278351368) (lf 12953575607) (lf 12953575607)) (node (lf 15638257863) (lf 738665110243147784) (lf 15638257863) (lf 15638257863)) (lf 3359035)) (node (node (lf 125906229469349) (lf 7379481348182792060968) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874249) (lf 1130517865209397262) (lf 57729796874249) (lf 57729796874249)) (node (lf 139654017630382) (lf 9076861010750892507148) (lf 139654017630382) (lf 139654017630382)) (lf 3309943))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (node (lf 1369121227842879528) (lf 7527172400960118521908) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 122610110881943) (lf 130852286480432) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775456473) (lf 1071946878650187812) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 112711552835717) (lf 1144052856904466556) (lf 112711552835717) (lf 112711552835717)) (node (lf 1116998273120764072) (lf 9150548940839411433544) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 876645) (lf 1130534362313244752) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 1044943972181000260) (lf 3350935) (lf 3350935))) (node (node (lf 963870385950048390) (lf 7527046288075924013086) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559225) (lf 1071941932593037320) (lf 12953559225) (lf 12953559225)) (node (lf 136904835915977) (lf 1044909887320522760) (lf 136904835915977) (lf 136904835915977)) (lf 3162439)) (node (node (lf 15503646895) (lf 112161460944936) (lf 15503646895) (lf 15503646895)) (node (lf 8560262142083443769480) (lf 936833944576983060) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712114419) (lf 140749837549582) (lf 16712114419) (lf 16712114419)) (lf 819740898585133084))) (node (node (node (lf 10134560903) (lf 109956397858883) (lf 10134560903) (lf 10134560903)) (node (lf 11363464594523139899412) (lf 138550545711156) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8120901719) (lf 129754721378412) (lf 8120901719) (lf 8120901719)) (node (lf 9187586568371679461560) (lf 9002947946860493013028) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9597722761) (lf 7895990175650529263644) (lf 9597722761) (lf 9597722761)) (node (lf 1466523) (lf 123158993305676) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 140754334449752) (lf 1892547) (lf 1892547)) (node (lf 3277079) (lf 1153049061244076102) (lf 3277079) (lf 3277079))) (node (node (lf 1279055281468375052) (lf 7527091324072197799966) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 98531217821735768226848834) (lf 85221546786828) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943819) (lf 1153051256106614792) (lf 16040943819) (lf 16040943819)) (lf 3318163)) (node (node (lf 12416524425) (lf 783720898397323308) (lf 12416524425) (lf 12416524425)) (node (lf 1062963875027697804) (lf 936833944711200790) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 1071957876316946452) (lf 2023543) (lf 2023543)) (lf 918841536971112478))) (node (node (node (lf 11342520453) (lf 13690830883) (lf 11342520453) (lf 11342520453)) (node (lf 9002857885867424759972) (lf 8265105215404137693238) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 138004279394372) (lf 2056415) (lf 2056415)) (node (lf 210015244697662) (lf 108856349327408) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 12013723795) (lf 7527172387765978988572) (lf 12013723795) (lf 12013723795)) (node (lf 12685058221) (lf 138552827412566) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 1130538762238869612) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 9076897092324469669996) (lf 3309861) (lf 3309861))) (node (node (lf 1581213) (lf 9371864810638310735902) (lf 1581213) (lf 1581213)) (node (lf 57729259987013) (lf 1071941932861472780) (lf 57729259987013) (lf 57729259987013)) (node (lf 1067481769849749676) (lf 891789696731316236) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3244397)) (node (node (lf 1417261) (lf 9371864818334892130348) (lf 1417261) (lf 1417261)) (node (lf 1513254010252525640) (lf 138001058660388) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 140204444672231) (lf 891813891356016662) (lf 140204444672231) (lf 140204444672231)) (lf 107213658636328))))) (node (node (node (node (node (lf 155653) (lf 864785690951942188) (lf 155653) (lf 155653)) (node (lf 59926672416781) (lf 136350985551916) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206733) (lf 936838892849070116) (lf 15101206733) (lf 15101206733)) (node (lf 136905775308983) (lf 140747555242006) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1138699) (lf 1135019264605519939) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 136351656640566) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 134150821412932) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 1062963868517138480) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3557007381) (lf 9298059818845317169180) (lf 3557007381) (lf 3557007381)) (node (lf 16980091037) (lf 139653010145376) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 140754334679156) (lf 16443547813) (lf 16443547813)) (lf 3359023)) (node (node (lf 303139) (lf 9150593953745941037086) (lf 303139) (lf 303139)) (node (lf 57730333745223) (lf 1130538755796418572) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438324303) (lf 1062950676525318156) (lf 69826438324303) (lf 69826438324303)) (lf 3309935))) (node (node (node (lf 873778601320824964) (lf 12080144436) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 11142328850567662002218) (lf 9298077843139431333934) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 16376283284) (lf 16844881968) (lf 16376283284) (lf 16376283284)) (node (lf 66528440393817) (lf 1107975676205858852) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11610988683) (lf 15033172035) (lf 11610988683) (lf 11610988683)) (node (lf 136901614297269) (lf 123158187999296) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556769360) (lf 1098987171132375110) (lf 193520556769360) (lf 193520556769360)) (node (lf 1157564759124410560) (lf 972891881070067792) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 84023517546408279781031942) (lf 9371954881531346681884) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325175) (lf 137997836648456) (lf 17114325175) (lf 17114325175)) (node (lf 16577781959) (lf 891787497708060680) (lf 16577781959) (lf 16577781959)) (lf 3440961)) (node (node (lf 1026919682631073957) (lf 8264961092519480180776) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128107668906183) (lf 1071941932995690510) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443662547) (lf 738668408778031118) (lf 16443662547) (lf 16443662547)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 963875879145463872) (lf 11074117765) (lf 11074117765)) (node (lf 7717953587) (lf 9150503893848021368884) (lf 7717953587) (lf 7717953587)) (node (lf 9076798002144061571270) (lf 17181925424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283577) (lf 7969885242734605287460) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9961448981879698046982) (lf 9297870667660967264284) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1414164371881738282) (lf 136352864600136) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 942183) (lf 140754334384208) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 140751447654468) (lf 3178761) (lf 3178761))) (node (node (lf 5972877321) (lf 7895990176750040891422) (lf 5972877321) (lf 5972877321)) (node (lf 581699) (lf 1130538755527983112) (lf 581699) (lf 581699)) (node (lf 136904835670185) (lf 8560181037701221892104) (lf 136904835670185) (lf 136904835670185)) (lf 3342663)) (node (node (lf 126456052383878) (lf 11274928168) (lf 126456052383878) (lf 126456052383878)) (node (lf 1053954476615417994) (lf 1130533258775068692) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104933028069) (lf 9076861011850404134926) (lf 139104933028069) (lf 139104933028069)) (lf 963856087936163868))) (node (node (node (lf 13355835527) (lf 13422362659) (lf 13355835527) (lf 13355835527)) (node (lf 99517816152213) (lf 105565330604086) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 135252279517302) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 8781623046772594769956) (lf 2072701) (lf 2072701))) (node (node (lf 1712271) (lf 98966515908636) (lf 1712271) (lf 1712271)) (node (lf 9224227824150015983770) (lf 139651667968076) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 1099005862830047336) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 1153040265822011472) (lf 3522841) (lf 3522841))) (node (node (lf 157232243326990) (lf 7527136360068471586846) (lf 157232243326990) (lf 157232243326990)) (node (lf 127008023060679) (lf 137998105083916) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788191944845590604) (lf 1153003977374351372) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3514795)) (node (node (lf 128104447385737) (lf 7896026213243641315372) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806735) (lf 1130531059885998102) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826975260759) (lf 1153035863748902932) (lf 69826975260759) (lf 69826975260759)) (lf 13087522846)))) (node (node (node (node (lf 548871) (lf 107213927071788) (lf 548871) (lf 548871)) (node (lf 130303739125925) (lf 98967723868206) (lf 130303739125925) (lf 130303739125925)) (node (lf 1990867) (lf 1130531060825522212) (lf 1990867) (lf 1990867)) (node (lf 140204310323415) (lf 1153040261929697302) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 13624254603) (lf 117653516173379) (lf 13624254603) (lf 13624254603)) (node (lf 1396180759832092694) (lf 900825483825446976) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1024097) (lf 17181139012) (lf 1024097) (lf 1024097)) (node (lf 9408965512754617893054) (lf 140753058463792) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10537312389) (lf 9150503880653881835548) (lf 10537312389) (lf 10537312389)) (node (lf 4362592287) (lf 1130480481410842632) (lf 4362592287) (lf 4362592287)) (node (lf 7986815079) (lf 666607516205088776) (lf 7986815079) (lf 7986815079)) (lf 3244337)) (node (node (lf 88255274378863047984037892) (lf 9298275992726942973982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 85221681004558) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503516619794991923246) (lf 1153030365653811212) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3228021))) (node (node (node (lf 2483101701) (lf 1135014320561684532) (lf 2483101701) (lf 2483101701)) (node (lf 16040452239) (lf 9371954891426951331886) (lf 16040452239) (lf 16040452239)) (node (lf 48934106488855) (lf 138002668585008) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988130267224) (lf 936849888569327652) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11610988677) (lf 16643981379) (lf 11610988677) (lf 11610988677)) (node (lf 136902151184565) (lf 9298276011418640646208) (lf 136902151184565) (lf 136902151184565)) (node (lf 17248821471) (lf 972891879123910736) (lf 17248821471) (lf 17248821471)) (node (lf 1157563659344150720) (lf 1071975470918910040) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 100615985488007) (lf 9298275991627431346204) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581121) (lf 1130517864806744072) (lf 1581121) (lf 1581121)) (node (lf 66527500509225) (lf 936849886690279432) (lf 66527500509225) (lf 66527500509225)) (lf 3547567)) (node (node (lf 12282355881) (lf 8265042157312772997160) (lf 12282355881) (lf 12282355881)) (node (lf 119311039013001) (lf 140754333843470) (lf 119311039013001) (lf 119311039013001)) (node (lf 16309182643) (lf 8560027918612425900046) (lf 16309182643) (lf 16309182643)) (lf 3383707))) (node (node (node (lf 1006706695) (lf 1135012667535679552) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 12080234548) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 138001998348358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185305) (lf 9002902910864219226148) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9961593105864873598982) (lf 8264898035527627112476) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1548443) (lf 9372062992111659581512) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 1130533263338471512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 140753058463812) (lf 3326217) (lf 3326217))) (node (node (lf 153937533648904) (lf 9297942726354516951070) (lf 153937533648904) (lf 153937533648904)) (node (lf 11953940561512800755778) (lf 1130481581190922252) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 9150634525732254580904) (lf 8560226073697495678984) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244369)) (node (node (lf 57727649128485) (lf 123156577386536) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162573) (lf 85222217875478) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905641205941) (lf 828752501322055700) (lf 136905641205941) (lf 136905641205941)) (lf 1135014318951071772))) (node (node (node (lf 1122313) (lf 1135017065582231619) (lf 1122313) (lf 1122313)) (node (lf 134702859493557) (lf 7896125297933001785398) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101272265) (lf 108862053597252) (lf 15101272265) (lf 15101272265)) (node (lf 139104664527037) (lf 9076843009546522525732) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1712265) (lf 100066027552796) (lf 1712265) (lf 1712265)) (node (lf 4362575901) (lf 15033172046) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 140753058881640) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 1153052360450097232) (lf 3408159) (lf 3408159))) (node (node (lf 12819095703) (lf 109961766567966) (lf 12819095703) (lf 12819095703)) (node (lf 963880284776317062) (lf 1130517865075179532) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127639725) (lf 7305649320498383061004) (lf 139104127639725) (lf 139104127639725)) (lf 3178857)) (node (node (lf 3154485291) (lf 7896107278036934131756) (lf 3154485291) (lf 3154485291)) (node (lf 1504262754050629646) (lf 1130537656955863062) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 113039213253971786519461942) (lf 738672806824542230) (lf 113039213253971786519461942) (lf 113039213253971786519461942)) (lf 878296496611885096)))) (node (node (node (node (lf 1204357) (lf 1135014320024813612) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674276) (lf 100067235512366) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309182611) (lf 1130534359360454692) (lf 16309182611) (lf 16309182611)) (node (lf 9372063017957968363734) (lf 1153052356557783062) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1155085) (lf 139651063988302) (lf 1155085) (lf 1155085)) (node (lf 16577405111) (lf 112163071557696) (lf 16577405111) (lf 16577405111)) (node (lf 1024029) (lf 972886381565771846) (lf 1024029) (lf 1024029)) (node (lf 141304358969569) (lf 118759604551748) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1237015) (lf 10469621788) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 698140414741495816) (lf 4228243487) (lf 4228243487)) (node (lf 7986798663) (lf 828744803935240200) (lf 7986798663) (lf 7986798663)) (lf 3506485)) (node (node (lf 95119098552453) (lf 774711500119310376) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 891797947900542990) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144045712696983726) (lf 8707836057283482812428) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3211639))) (node (node (node (lf 4630618117) (lf 963877534855512118) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622121) (lf 8264961099116549947444) (lf 35737416622121) (lf 35737416622121)) (node (lf 1540295949653041174) (lf 138004279394352) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 141303956300009) (lf 936838887815807012) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 13758734477) (lf 17046683715) (lf 13758734477) (lf 13758734477)) (node (lf 1116998273120780468) (lf 13422411848) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17248821457) (lf 1062963871671484496) (lf 17248821457) (lf 17248821457)) (node (lf 3219847) (lf 140753327554668) (lf 3219847) (lf 3219847))) (node (node (lf 819742003734659206) (lf 7379454321087469649950) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702576) (lf 1130531058946473992) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 108807751456828358694338600) (lf 891787497708224520) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260741)) (node (node (lf 15503646889) (lf 9371846801737359360040) (lf 15503646889) (lf 15503646889)) (node (lf 972891882211819656) (lf 85222083821588) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13724936103172250681444) (lf 1153011674090078222) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 117660831105059))) (node (node (node (lf 4764852231) (lf 918844280247222339) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 9150593965840568942644) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 138003206307928) (lf 6510288983) (lf 6510288983)) (node (lf 9445854497302812360920) (lf 8560226089090658467876) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11745222791) (lf 94568469331996) (lf 11745222791) (lf 11745222791)) (node (lf 1564827) (lf 1135019264605536332) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 1108004265991782488) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 1153035867104346182) (lf 3162383) (lf 3162383))) (node (node (lf 1269907) (lf 98966650126366) (lf 1269907) (lf 1269907)) (node (lf 11953940561512599404548) (lf 1130485979237498892) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040960235) (lf 1153040260990173192) (lf 16040960235) (lf 16040960235)) (lf 3490135)) (node (node (lf 12416524453) (lf 136350717116456) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 85222218039318) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980549813) (lf 8560027921910960783380) (lf 16980549813) (lf 16980549813)) (lf 900806791725080606))) (node (node (node (lf 11342520455) (lf 112155421147203) (lf 11342520455) (lf 11342520455)) (node (lf 103915996881045) (lf 9371864823832450269238) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570696) (lf 118757658394692) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1153060609606910140) (lf 12348588080) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (node (lf 4094009373) (lf 123159664394326) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 1099008061853302892) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 1153056759033544792) (lf 3178789) (lf 3178789))) (node (node (lf 15100797085) (lf 112160789856286) (lf 15100797085) (lf 15100797085)) (node (lf 1646665) (lf 1130531059214909452) (lf 1646665) (lf 1646665)) (node (lf 139104127393965) (lf 8781388846397831544844) (lf 139104127393965) (lf 139104127393965)) (lf 3342697)) (node (node (lf 11745452171) (lf 112161729380396) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412361) (lf 90170355744804) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204444672243) (lf 8781388851895389683734) (lf 140204444672243) (lf 140204444672243)) (lf 900827139132686376)))) (node (node (node (node (lf 1597575) (lf 918833285130903604) (lf 1597575) (lf 1597575)) (node (lf 1062952877763625100) (lf 109962840309806) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443449493) (lf 140754334023716) (lf 16443449493) (lf 16443449493)) (node (lf 9372063017957162926262) (lf 936838887815643172) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 9887797112474035109892) (lf 1117010368419266646) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16577388695) (lf 12885540928) (lf 16577388695) (lf 16577388695)) (node (lf 14967038111) (lf 1062958374113345606) (lf 14967038111) (lf 14967038111)) (node (lf 141304224751809) (lf 936857586492899398) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 5838725143) (lf 9298122869240100470812) (lf 5838725143) (lf 5838725143)) (node (lf 12953575599) (lf 137997836484616) (lf 12953575599) (lf 12953575599)) (node (lf 1908967) (lf 7674584199774221926408) (lf 1908967) (lf 1908967)) (lf 3391803)) (node (node (lf 99517413499013) (lf 7527055300772736909352) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 972862741193359374) (lf 57730333745161) (lf 57730333745161)) (node (lf 1144045712696983726) (lf 6051198666989325418510) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 1135007169977540662) (lf 9463472261) (lf 9463472261)) (node (lf 1369129474381430824) (lf 109963242962996) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 135804250415303) (lf 138004682096688) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456441) (lf 1098968476817063972) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 112711552966797) (lf 7526983236581629083676) (lf 112711552966797) (lf 112711552966797)) (node (lf 516157) (lf 9371909869724328706120) (lf 516157) (lf 516157)) (node (lf 942181) (lf 1130537660848177232) (lf 942181) (lf 942181)) (node (lf 3449251) (lf 1062958370958917700) (lf 3449251) (lf 3449251))) (node (node (lf 963870386419851398) (lf 7895981169550786134046) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17248559289) (lf 1130534357481406472) (lf 17248559289) (lf 17248559289)) (node (lf 128108608430249) (lf 1062924286098440200) (lf 128108608430249) (lf 128108608430249)) (lf 3211591)) (node (node (lf 15503581319) (lf 9150503887250951602216) (lf 15503581319) (lf 15503581319)) (node (lf 1044953874766045320) (lf 1130517865612050452) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136905641320629) (lf 140747018371086) (lf 136905641320629) (lf 136905641320629)) (lf 864776894858919964))) (node (node (node (lf 1122439) (lf 109964249645128) (lf 1122439) (lf 1122439)) (node (lf 11363716799950764785684) (lf 139650057355316) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510288969) (lf 138004548485228) (lf 6510288969) (lf 6510288969)) (node (lf 2072827) (lf 9076734923155465437220) (lf 2072827) (lf 2072827))) (node (node (lf 1171597) (lf 8264925057125391384604) (lf 1171597) (lf 1171597)) (node (lf 2056371) (lf 9150593979034708475980) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1062977065811017832) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 9076861042636729712710) (lf 3375385) (lf 3375385))) (node (node (lf 10537312397) (lf 7896026205547059920926) (lf 10537312397) (lf 10537312397)) (node (lf 98530627489893313900199942) (lf 137998104920076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234301610) (lf 6051171644292049518604) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457)) (node (node (lf 15637881001) (lf 95669054717996) (lf 15637881001) (lf 15637881001)) (node (lf 129756131049612) (lf 1130517865746268182) (lf 129756131049612) (lf 129756131049612)) (node (lf 69827109511271) (lf 891794094777991188) (lf 69827109511271) (lf 69827109511271)) (lf 963857187447791646))) (node (node (node (lf 13490004101) (lf 13690830915) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759956) (lf 117659958689846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 129752774836292) (lf 1826971) (lf 1826971)) (node (lf 210015244632126) (lf 127550328700976) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14161207443) (lf 900805692616146972) (lf 14161207443) (lf 14161207443)) (node (lf 12685058205) (lf 139652339056726) (lf 12685058205) (lf 12685058205)) (node (lf 16443580645) (lf 1099009161364930670) (lf 16443580645) (lf 16443580645)) (lf 3326245)) (node (node (lf 1843357) (lf 10603839518) (lf 1843357) (lf 1843357)) (node (lf 40136939708425) (lf 1130534357749841932) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413930401964) (lf 936825693676109836) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3309933)) (node (node (lf 26941055131661) (lf 963864884029276204) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513262256791076936) (lf 90170355908644) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140204444672215) (lf 936849887629803542) (lf 140204444672215) (lf 140204444672215)) (lf 11274616867))))) (node (node (node (node (node (lf 286725) (lf 900827139401121836) (lf 286725) (lf 286725)) (node (lf 59926403915789) (lf 139649520484396) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206729) (lf 1130517866685792292) (lf 15101206729) (lf 15101206729)) (node (lf 140204310421719) (lf 7969885235038023893014) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1006739467) (lf 1135019269370642508) (lf 1006739467) (lf 1006739467)) (node (lf 1396149973036711958) (lf 138550679928886) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1663131) (lf 138005084799044) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106302) (lf 140751447654448) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10537312403) (lf 918820091125661724) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 138555109113976) (lf 1564735) (lf 1564735)) (node (lf 1099008067021611172) (lf 140754334695542) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3457327)) (node (node (lf 1351717) (lf 136350046027806) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 698140415144149006) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438094895) (lf 140749837533196) (lf 69826438094895) (lf 69826438094895)) (lf 3342703))) (node (node (node (lf 1089541) (lf 13087703092) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 11677581358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16376332436) (lf 108862053597232) (lf 16376332436) (lf 16376332436)) (node (lf 66528440295513) (lf 140748494602276) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13758472331) (lf 15033983072) (lf 13758472331) (lf 13758472331)) (node (lf 106115288719529) (lf 136352327729216) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321433) (lf 1107994370387132486) (lf 15101321433) (lf 15101321433)) (node (lf 9482770506747171569856) (lf 1044949475108126800) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 100615985488019) (lf 136349911810076) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226783) (lf 891797947497889800) (lf 12819226783) (lf 12819226783)) (node (lf 2023655) (lf 1044909887320358920) (lf 2023655) (lf 2023655)) (lf 3473729)) (node (node (lf 1026915284316102788) (lf 7527172394363048755240) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 119310502125705) (lf 1130534357884059662) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443662515) (lf 7305649321597894688782) (lf 16443662515) (lf 16443662515)) (lf 3391869))) (node (node (node (lf 11074183301) (lf 1008911876090257472) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 9298077846437966217268) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 12349300804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641238745) (lf 8560181053094384680996) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9961593097067773902854) (lf 7379454319987958022172) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564861) (lf 138551887888456) (lf 1564861) (lf 1564861)) (node (lf 843811) (lf 1044953871208480856) (lf 843811) (lf 843811)) (node (lf 3211529) (lf 1044953867785797700) (lf 3211529) (lf 3211529))) (node (node (lf 5972860937) (lf 8264925058224903012382) (lf 5972860937) (lf 5972860937)) (node (lf 1630403) (lf 140747891343368) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425608) (lf 8707754990291166740488) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457359)) (node (node (lf 126456052433030) (lf 1116985074618318888) (lf 126456052433030) (lf 126456052433030)) (node (lf 1679437) (lf 1071941933398343700) (lf 1679437) (lf 1679437)) (node (lf 16980582645) (lf 828744804740546580) (lf 16980582645) (lf 16980582645)) (lf 1008892084880957468))) (node (node (node (lf 1237127) (lf 13422362691) (lf 1237127) (lf 1237127)) (node (lf 134702322573477) (lf 9150449851752004452406) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384969) (lf 138005219573878) (lf 14564384969) (lf 14564384969)) (node (lf 1711436585663037500) (lf 9076770951952484466724) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1155209) (lf 7527091322972686172188) (lf 1155209) (lf 1155209)) (node (lf 1548349) (lf 9298276018015710412876) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 1130537662458789992) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 1153049061915164752) (lf 3375389) (lf 3375389))) (node (node (lf 157234323775510) (lf 7896071241543333707806) (lf 157234323775510) (lf 157234323775510)) (node (lf 118210990497927) (lf 891797947766325260) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788191944845590572) (lf 738667307924226060) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539297)) (node (node (lf 128105521160329) (lf 7896071249239915102252) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197523471) (lf 1062934734277804054) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826975260727) (lf 1153040261795479572) (lf 69826975260727) (lf 69826975260727)) (lf 1134993975838007326)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877534184423468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 7527091332868290822190) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728659) (lf 1062939682415673380) (lf 1728659) (lf 1728659)) (node (lf 140204310323383) (lf 1153049058022850582) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11476787339) (lf 117660831105102) (lf 11476787339) (lf 11476787339)) (node (lf 12416639155) (lf 7896107289032050409536) (lf 12416639155) (lf 12416639155)) (node (lf 794653) (lf 17181925444) (lf 794653) (lf 794653)) (node (lf 141304359002361) (lf 1108015258624950320) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12147990677) (lf 9298077833243826683932) (lf 12147990677) (lf 12147990677)) (node (lf 8523358271) (lf 698136016694919176) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 7305577260705321746440) (lf 7047274567) (lf 7047274567)) (lf 3309873)) (node (node (lf 88255274414891845003001860) (lf 6420241649148895789096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 101165472792590) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485231) (lf 7969930265536739541004) (lf 140203773485231) (lf 140203773485231)) (lf 3277173))) (node (node (node (lf 4630585349) (lf 1144013269854871604) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 136351119769646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254295) (lf 118757658394672) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303956300021) (lf 972878685588357156) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 13758472325) (lf 16644595832) (lf 13758472325) (lf 13758472325)) (node (lf 136901614280873) (lf 918844280381472840) (lf 136901614280873) (lf 136901614280873)) (node (lf 141302345441489) (lf 1130522267685158992) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162371) (lf 140751985377368) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532423) (lf 9372062967922403770396) (lf 118208171532423) (lf 118208171532423)) (node (lf 1441187619047702576) (lf 972862740790706184) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13282196222757368004680) (lf 972878683709308936) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178821)) (node (node (lf 11745435783) (lf 109962437656616) (lf 11745435783) (lf 11745435783)) (node (lf 128107132035209) (lf 85222083657748) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224480056519836713138) (lf 8781388847497343172622) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441023))) (node (node (node (lf 1543577607) (lf 1144019866924638272) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 8265105214304626065460) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 114361558589520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 9076689887159191650340) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10671480971) (lf 92369446043676) (lf 10671480971) (lf 10671480971)) (node (lf 2056381) (lf 963882476215320652) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 1071975468972752984) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 1108015258624950340) (lf 3178765) (lf 3178765))) (node (node (lf 153937533632520) (lf 9371729702649489375262) (lf 153937533632520) (lf 153937533632520)) (node (lf 11953832472922519257092) (lf 698139315498287116) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117020816129196200) (lf 1153035862943596552) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342673)) (node (node (lf 57727112224777) (lf 9150593959243499175976) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 137998776008726) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712114357) (lf 738671707312914452) (lf 16712114357) (lf 16712114357)) (lf 1144000075715338268))) (node (node (node (lf 2751537159) (lf 1135017070347386952) (lf 2751537159) (lf 2751537159)) (node (lf 101716973625493) (lf 8265060179407863906358) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950553) (lf 138001997414468) (lf 16711950553) (lf 16711950553)) (node (lf 1153060609606975724) (lf 1153049058962374692) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 114358739894408) (lf 9297978754052024352796) (lf 114358739894408) (lf 114358739894408)) (node (lf 8389140541) (lf 16643981390) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 140754334580840) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 1153049062452035672) (lf 3440927) (lf 3440927))) (node (node (lf 14966579351) (lf 918821190637289502) (lf 14966579351) (lf 14966579351)) (node (lf 1035937878814244998) (lf 972862741059141644) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307900154029) (lf 7674584201973245181964) (lf 130307900154029) (lf 130307900154029)) (lf 3211625)) (node (node (lf 11745468587) (lf 109962706092076) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 1130538756467507222) (lf 1712209) (lf 1712209)) (node (lf 113038991888536552793096246) (lf 7305649325995941199894) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 783718697226534947)))) (node (node (node (node (lf 1597573) (lf 878300895061114926) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 864786791201767470) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443449555) (lf 1107975678689460260) (lf 16443449555) (lf 16443449555)) (node (lf 9372063017957968363702) (lf 101166076002340) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 24740957888523) (lf 1008923970718318659) (lf 24740957888523) (lf 24740957888523)) (node (lf 135802102669463) (lf 9150503900445091135552) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321431) (lf 1130522267014070342) (lf 15101321431) (lf 15101321431)) (node (lf 141304358969537) (lf 127555697705028) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 2080563219) (lf 1134992876326469660) (lf 2080563219) (lf 2080563219)) (node (lf 8523341871) (lf 738675560167014408) (lf 8523341871) (lf 8523341871)) (node (lf 16040927463) (lf 1153003977105915912) (lf 16040927463) (lf 16040927463)) (lf 3359031)) (node (node (lf 125905692598437) (lf 7895981175048344272936) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333810761) (lf 1130512367651176462) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407344877742) (lf 1153040261258608652) (lf 131407344877742) (lf 131407344877742)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 1008906378532118582) (lf 2483200005) (lf 2483200005)) (node (lf 35737416605737) (lf 100067638165556) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104419557713690646) (lf 129752774836272) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141303956299993) (lf 972867685371641892) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 95118293049477) (lf 17047249022) (lf 95118293049477) (lf 95118293049477)) (node (lf 1116994424628740264) (lf 8265105225299742343240) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1153045214564909264) (lf 1130533262801600592) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3318163) (lf 936857579513495620) (lf 3318163) (lf 3318163))) (node (node (lf 963857191810515078) (lf 92369580261406) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 175926223028272) (lf 1062934733338279944) (lf 175926223028272) (lf 175926223028272)) (node (lf 13282196222757367775272) (lf 936823494653018120) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3293509)) (node (node (lf 15503532167) (lf 7896125290236420390952) (lf 15503532167) (lf 15503532167)) (node (lf 1044949476249747592) (lf 137998641954836) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13724918087124272316468) (lf 140747018207246) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 1597475))) (node (node (node (lf 4764917767) (lf 918844288233209928) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412517) (lf 9371954894725486215220) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426882121) (lf 127555698122856) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302812360888) (lf 8707800041680603316260) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11745353871) (lf 9297933718055750565916) (lf 11745353871) (lf 11745353871)) (node (lf 2056383) (lf 8265105227498765598796) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 1130538760896692312) (lf 1925351) (lf 1925351)) (node (lf 3211535) (lf 8560262136579375169606) (lf 3211535) (lf 3211535))) (node (node (lf 1269899) (lf 7084369466302363254814) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 738675560435449868) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1153049057083326472) (lf 15906726091) (lf 15906726091)) (lf 3539287)) (node (node (lf 11342749833) (lf 138549740404776) (lf 11342749833) (lf 11342749833)) (node (lf 129756332400842) (lf 137998776172566) (lf 129756332400842) (lf 129756332400842)) (node (lf 16443547829) (lf 936849887495585812) (lf 16443547829) (lf 16443547829)) (lf 900827138461597726))) (node (node (node (lf 13490004103) (lf 112163272900684) (lf 13490004103) (lf 13490004103)) (node (lf 134702322458773) (lf 1008906378532208694) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 138003205521476) (lf 1827027) (lf 1827027)) (node (lf 1139548161054703804) (lf 127555697705008) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013707411) (lf 9150449837458353291292) (lf 12013707411) (lf 12013707411)) (node (lf 12953559221) (lf 9150593984532266614870) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 1130537662727225452) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 9076861061328427384936) (lf 3195173) (lf 3195173))) (node (node (lf 1581215) (lf 9150503881753393463326) (lf 1581215) (lf 1581215)) (node (lf 44535120453701) (lf 1062934733606715404) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135037413930598604) (lf 9002749775282748817420) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3178861)) (node (node (lf 15772016811) (lf 9150503889449974857772) (lf 15772016811) (lf 15772016811)) (node (lf 53331750395977) (lf 137999715532836) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775538391) (lf 1153011674626949142) (lf 136905775538391) (lf 136905775538391)) (lf 918841537642201128)))) (node (node (node (node (lf 1204363) (lf 918841538447507508) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 8265060175009817395246) (lf 1433647) (lf 1433647)) (node (lf 16376332498) (lf 12349300784) (lf 16376332498) (lf 16376332498)) (node (lf 9372058511608756486326) (lf 972867685371478052) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9887797121270128132100) (lf 1135024762163740739) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651925142) (lf 117660629778496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587295) (lf 1130533262130511942) (lf 17114587295) (lf 17114587295)) (node (lf 141304224555201) (lf 972886383511928902) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5838921751) (lf 9371909845535072895004) (lf 5838921751) (lf 5838921751)) (node (lf 17114341567) (lf 101165472743432) (lf 17114341567) (lf 17114341567)) (node (lf 16577847527) (lf 1153011673687425032) (lf 16577847527) (lf 16577847527)) (lf 3350935)) (node (node (lf 125906229502117) (lf 8264925063722461151272) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311039013063) (lf 1044920335231418382) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990771) (lf 6051207674188580175886) (lf 1990771) (lf 1990771)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 1144014369366499382) (lf 10000343173) (lf 10000343173)) (node (lf 1369129474381414440) (lf 7896125296833490157620) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 119311441649815) (lf 135250333057072) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 1107975676206022692) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7527046286980775231620) (lf 7895918118056491204636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 499763) (lf 123158724870216) (lf 499763) (lf 499763)) (node (lf 827459) (lf 1107999867945271376) (lf 827459) (lf 827459)) (node (lf 3482023) (lf 140750776483908) (lf 3482023) (lf 3482023))) (node (node (lf 7896026205551422750854) (lf 94568603549726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1153027620231151800) (lf 1098963530357309448) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835899593) (lf 140746615717896) (lf 136904835899593) (lf 136904835899593)) (lf 3227975)) (node (node (lf 100067236446342) (lf 9371864816135868874792) (lf 100067236446342) (lf 100067236446342)) (node (lf 15772262603) (lf 1130522263658627092) (lf 15772262603) (lf 15772262603)) (node (lf 16980549875) (lf 1153035863346249742) (lf 16980549875) (lf 16980549875)) (lf 900805692213452828))) (node (node (node (lf 13355786375) (lf 963880277192015907) (lf 13355786375) (lf 13355786375)) (node (lf 11363716799950764670996) (lf 7527136373262611120182) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8120967257) (lf 130854233006190) (lf 8120967257) (lf 8120967257)) (node (lf 2089211) (lf 1153035864822644772) (lf 2089211) (lf 2089211))) (node (node (lf 14026924173) (lf 95667980976156) (lf 14026924173) (lf 14026924173)) (node (lf 1400987) (lf 9371954907919625748556) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 1130533264412213352) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 1153052359779008582) (lf 3408153) (lf 3408153))) (node (node (lf 12684861589) (lf 8264961087021922041886) (lf 12684861589) (lf 12684861589)) (node (lf 98531217785703672605851654) (lf 101165472776204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 1152999579327774732) (lf 1941613) (lf 1941613)) (lf 3408225)) (node (node (lf 15637749897) (lf 7527082324569524437036) (lf 15637749897) (lf 15637749897)) (node (lf 129756332400780) (lf 972862741730230294) (lf 129756332400780) (lf 129756332400780)) (node (lf 69827109511255) (lf 936830091722784788) (lf 69827109511255) (lf 69827109511255)) (lf 963877533244899358))) (node (node (node (lf 110512261111941) (lf 13691805772) (lf 110512261111941) (lf 110512261111941)) (node (lf 9002839869819446395028) (lf 9298122883533751631926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 138004547862596) (lf 1728715) (lf 1728715)) (node (lf 141304358953199) (lf 1044943972181000240) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7748434236364146507923) (lf 8265042150715703230492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 9298276023513268551766) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 1108016360619688046) (lf 15638241445) (lf 15638241445)) (lf 3457321)) (node (node (lf 15101075613) (lf 8265105202209998159902) (lf 15101075613) (lf 15101075613)) (node (lf 48933703852103) (lf 1098963530625744908) (lf 48933703852103) (lf 48933703852103)) (node (lf 9298226494919463764140) (lf 972854491231944716) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162479)) (node (node (lf 24741897609229) (lf 11543363628) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513262256791060552) (lf 137999715696676) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140204444672183) (lf 972878684648833046) (lf 140204444672183) (lf 140204444672183)) (lf 13087604776))))))
set_option maxRecDepth 524288 in
private def p30604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1112814c0e11b51395e20e8e56a04b0a5c15c501f8aa615a27eac51b068e0e947ea501b89b600923b5c7a50e620d4a25fce550ed6404c25f81c909ca403628e8548897f404c25f4f738bea138a3cdc0511ffd12fe3cd901b097d169e2d382e4897f1474721901f1cba014425f900700e61b3438f87451f7a40346f84e579cb613d471a479b9cae13c471a478780e605140a380271fc638b46f88dd302ba09cc2c0476b9caa3dcc3c344cd8f4a1dac26647378a2a0d147de84310e8617cc3ad879a8d6f1adc39b50038f461e4a7b9cf73200640147b9ce43039238b402883450a3a3dcc0e28df1052a39747de873d0f4a1cc48125027828a394a812c345200e3f0a811c01f017d404e8098e2ca037146c80d50218aaa15ea80fce2d03ba407614a81c4a00315542cb47879caa14743c38e2d0ca63dcc8008e528f0f395428e8787203713ec716901983ba152280ac4411ec51e1e72a90150f0d405e1a1802f06a5405680290039ca6146c80150138c9e397a7d8c1f705c917c67d887308bdb17c426285eca02300bc22650058a360d1c1d2836e8f0f395c72a8e430f0e4012807c51d1ee51e1e028900700e61b3438f8745068a1e1c72e8fbd1be21474806cf731c593f0e1a98e348f0f014480380730d9a1c7c3c387450c763f0c14a8e2c9f8714740e3821f1cbe3f0c80685131cb219fc790500d868a0d8421486190cf219fc72c858b8aa6162a805c1ad0b313f0e1a2861b1f8610a472c851306c1402610f80d8a00f00bc71a50059ca61474801ce2d1ee640060a28df09fff0d1428a842b06c13ff625984749fe33fc423a4ffb828e374a7fcc3531fef3cac39e4ff58ca2397a7f9c47907ad3fc62598e5e887310ec21c84889fdf14d47f6cf9d0ed911361a184f506a5112e225847708993fae0358f489fd3102c2244fe786ea14d47f2c4eb1c693f8e01680291add3ef628a843106c1022e021801f01163ef41724fe18eb61b2a7efc05b01053f7627e86470a993f6e27e86490a993f660298087001d3f5e3cb86d89fab10fc1b84fd3802a004409a4fd1802204da794c5a30c66186a1b5c34706d51b6e3c186da850701941b7427f85060b2413f413d80d63ca209cc13d003604e27e7c0450345160607a81128afb1604268857c8e071e243814fcd8a1e14d27e5c1ed044d2b3e07a813692df2b3c08e896e9f931c7c3ba418d830a00cc103818c9f8f168c7e146a7821e09f230ec65f0cba1a9a30cc61909b218727e2c527038d1ebe18e8f3c8f3f0a243d787198f3e1c627e1c51f0cfe185a7e0c6170c2a0a742234fbf881a16ba3c5c7a50f153ef613181129f5701447d5435f868a0d7a3c7c7830f1d3eee12382e49f730b3416f82129f6f148c2714fb583b6148c02e81c29f6701cc37bc6f71f631e943634faf8ee21c363cb870c9f5b3e743a44fab868a0d7c7d4c0730e761e8c3624fa787360e045944fa589c619842d484889f47145c2a44fa1830a3c9c0c8433186160cc23cec2ed06651af635e879c86a30d0c1a84f9f868a0d6a7cec7a30e753e6e24383d89f3306140c64f97868613ac1c683509f2b13ac1c885349f2717543394f91893e0cac3454f8f8cbe126c30886889f1b0c4408d81669f170c5406181689ed30c2c7b44f898ba216fc2714f878ec61d943944f858cba171c33b4f83863e1a2a7c0c4351eff1d4c37746758cba19cc33a85a30a02138a7bec0410a0a09c40f081a88d6b003c35a86b286e701a41b94f7b8cbe17d434484770b5d3de63d5875c8dc31e7c3704373868e110c29283729eef0ca43464f7589fe07642a54f73852607740e24f7189da06327aac3471ea93dbe19286869edb13f42a44f6b849e0b927b4c2ef06693d9e21f83729ecb007c09b4f6381ea04ea346c65f0d191e4620584888eff1e8c3bf46b78d6e1e427b0cba7174a12227afc75b0e6d3d763d286f69eb7095415a4f5987423d5e28d8f529eab10fc1cf83708dfb03dc17246bb8d761bf2049c15701251d663c1875886db0d1c1b64f53868e0dba7a4c3471e913d060e2851d0a520ee2375cf410dd53d462c1822e87d70fac7a7c6bf0de13d362aa85929e97197c0e385230a4e1a327a4c52906dd3d1e29381c49e8b03ec09a4f4381ea04d27a0c7ad0eb93cfe086810700493cf60f7822e9e770d1c1b94f39868e14a41b94f378a52071a79ac40107b13cce20584249e631ccc369c7970da53cbe56d869115c51dee3cb877a9e5b197433a4f2b8f4a1cc2794c52903890036006800109e215a41a887518ef61e5c39947478f5a1d4235fc6bf0e8d1c063d487008eab1d943aa47538d7a1d4a793c7370eb61bea343c65f0d0d3c9639887a50edd3c8e2aa85788aa314642a3454f8a9e133c2a84f2189b213742c94f1f899e13442c94f1d8222109a78dc1ef04313c6632e83030aea19da2cdc3090b353c5e39186e98f521ba278ac19305f6084a789c7230e271ea43894f1186920d2c24447a7848e1da60f782fb05c91cae3d387228d871b0c3a884348b37090c14445998b32135c2cd46c18d821caa358c6b10ed21332383c7890e0d1c163d687049e1f102c21147a78f521e9a786c7211e171eb43754f098f621bce3b286f28f571eb43d54f0785f60852782c33506731eac3d68720866f0ce415e83369e070c340b34f01877e0f5a77fc309066d3bf62ae82df0911) (ReplayFast.packedGroup 6 0x38d609c80d7037d38b6116859886b7143c1a28fef06b537c62058444843b022c10e82631c59374e36a872e9b533ff46d44d6f819e0092602c4bb0b19098e0ed8e56843b098c7164217842e0b2c10e4263811601741318e53180a1e4c1364c058116098c729805d1be2015c72187938a520e9c7a94263811637c413180532051098e04581db00ba37c40a18dd3204e0dd4131476b89d614ca359c39106a5098e1318e3509d60d0c136808b1c5a076c09e8285180a394c6f890391cba10bc313850d01ce35bc07080351b52021c3b581170a5e1dbc3b687a50f461acc3c9800f099617ba3b5c08b04da017c71681db01ce35bc0708da9010e00d413184eb068614a40e1821f018a1dac36b4e59810e032270ec03906a530160458c0504d9301e2908f52980b0e9c02f8f4884db098c7219007208e022c1318e2d04da394c31390391cb91e162aa857684db09b48238e2d202a374c71a80391fca390c1a28ff91fe109b61318e43200e09b470e44c99fee0d7a136cdf120a6374c71680f3208e18841318e430a1e0d140458c07180a3fc481c81db0e7a1d0c72e87a50eb6188c35987851cbe396c19e82bb1c6a09b401c822b1cb203840738da91ade3f641f3822109921632829d0471c5a188404581db2072415c72e47a786421e9a823c2631c86411c803c37b1c6908ae0ed805d1f6a148c114822b200d409607a9024a08f098c721850f1c5a3fc43a1875b0ee6098c7f2852e9fe3022c81c8e5d03b601741318e430a1e0d141b08fbd085237c414981c5037e148c7f88e589fcb3f94131503980ba076c7b350158116098c02d841d1cb6188c72e82972029409614e813aa00f0714147c28f05c93ff6070808a82db147c0b64ff1843e04e40b180d71b5240d41f3873f1fae03327f3c49b1eed3d1e14e8f469fc73fb42994f29877a3d4a68ec21f0272058c0664787852a149c0e0473b8ca23ff21a9c34309d60d4a21dc3450875110e29382951e51022e0458e1c88730d0c1a9416d8cfe18520b5c067053a3f12045ce2d1a3a10e47f384290e76390c1a38263073a07446038c0500d605146f88443052639742868627028e374c07a8f4302da05ac6d4804d0f0e01cc0138fe3004a0574045826b0b011e1e13186cd0e3e1dd47f8473b84c60e740e883450a1e01441b087430e761d6c3d187730d8a3fd43c38e5a9ff705740894ff589d218a47e64ff19f2a38d27f3cd1d087238b47fd81451be2019c829443b885a0d8221cce5308723fd471644399a3a098c21c83951c6910e621d8e531a3a3f9c6e98439087e40e221ccd1d1ca610e421d8fe71ba638b4803802b04c607440a08df11fe2409472e8073208e1b32812c0690a4a409414b833b056e04ec79480fb0501411e38f8775208d412e14a813c9fcf10ec72984391a3a098c0e88e2d20aa10f421f8e5d1be2143402790571362412c7f3505784c6188c72d8e5f04e60cf415d5055a09a10ea829c0f5052604ea823c26303a2411a825d0531c69401e0278df11caf0a4c09e46cb89d6142c299443b9ca6347413181d11c860e248038e2d0c7e192c72e8e5b203a1dcc3ad86cb0876188402882630712074472b8e3520a63f3280ec4e90c463f32803ce431a3a01448034f678a4e4072398c5550cfe164a21cc2630a5607a47fa84388877415c6e94439a09637c40338439068e14a47b3443984c614ac0f4904b1be2347472183b700a2098c1c4850f068a0a4c033905508520d8439d87a30d8a415c6e980f5087601446038c0508723c4439880271fc60234012505780a2098c1c481d1005601ca82ac47502f204e2825c2631a3a0744027904b00d614a47a983751c6a13ac826843d1cba14342999053805e098c0e890518ee6413e3ad86cb00e541360358f38a0973474027900784c614ac1db8ff1200e098c721850f068a0e2421483610e761e8c362904983a201ca398c2630a1e0d141c48ff108521cc41b0504784c638d427583750a1a14ca81fc6690aed3f263668fc90a6540f67e486cc9fab01a47ea44198832122272ac51b06df0d1c1b742639caa40f428d834704c60dd481f436f86ea0dba81fc06b06dd1de63d28778a07b390c1318e55207a38b4329903ea08b077c041504389ea16da81ece43207a38b281fce5306f238d236ac7a30da91e063cb8780a07b395481e81e7207d410610284f1079e407a81fc26306ea153c72a503d9a3a098c1be8e34a077087c11d5039828237c2813c03f01051c6e0b58136897f1eb438d82c484c712fc03584bf00ba395413184be9f87168c30a42639a3a019c6f8902700c636a40338df11c5a077428e8e430096401c32981411ba6098c1a282951cba1cc47de4263868a301c60282b705720704131826b063a0b941148e59206a1cc639e87a50e623f0a81bc4fb20413f0e72b8fc2a06b144c1f3835e8db313742cb44bf897e347472a86d920270d1c28d83a906dd1b6672a90130db140ce302844a8db3390c25f8d1d1caa38b436c900f1be11b660f390330762394c71a81431ba6039c6b7803501c236a40438057068a301c602851d038a070c14a8291051e087c72e8fbd0e7a1cfc3d287970e621b6422680c91cb60f9c1398e59057608a419d82e4a067015c0f383450106009c71a851d038a153414a84e51cba3fe47de503186be40be064902d9fae1cfa815c47f08f2)) (q (ReplayFast.packedGroup 6 0x6fa839c0551eaa0d742168df48a733e7429c507184421632730c4d70aed391e02e8f389c8b398472383b11c8939861d383a91cc141be3138e1720723892836cf250a5d41ae0738d5ca0d3173c20f5067822e1ad2832c3fb20c71ea47c750619e560d3282ec4f1010e00d41028f31813e3cc41a84ff78daa41727e0c08707963e4e06486d50e920fea7c8c1631eeb128c0c14f219e3e3e8a717c5171b9f13ec2a440319e5601541a28dcf1ad603cc04380310d6938a61e48f969c4738dc1d38e329c3313f428c86310a9137ae19282e480633e3c0188dce9bab3c8430f4dd189ce14ba6e6c05b159d372e2908f3a9b6309cc20f48598102132229cc76d0ed5132610e88590a7201741b684c91b3e369c02b8dcb0106009c01e803f1b4a35741e58dd11b5a14746e68fdd1b4636c481c84f51b660d547fb87629ba3015c82a84311b663d9c6d14dcb83b6368a264c05d06da14e442c821d0992077c28e80830386009c01e803f043e1fcc6e583e31ba2050c7c88e449b97087442c853900ba0db426481df0106009c01e851d0386087c3f9803f1352372c6e68dd50ca6153423a84fb0302085c4f5823715193756029821f043a38a46b48ffd010e374e0648dd3069d373628e81df1b9a3f6c2134dcd9b9a050c7174dcb80a638646b38dcb010e0f2c7ee80c91c461b5c27a8f2b06a91fce6f78ded1ac60f8c02a808707961cee7c980c8899301741b6853910b208746f580531eea020c013803d007e1fcc1f184c91baa1cec737850f06be1cfc7ce86d10eda0ff425184750c42192c29784e909d638f26eacfc120c239840a18dd4a0c3143c1af873d20b73cac1a94fc19b9e050c71b44c99c6235a42648e2890bf388470c84c91acd1fce0298e471c6635b46e883431f1e0f2c04380f30e5e1ccc36a800f0da6217c3f9809f023a03141188e1a9eeb087442c85391bd6014c02e836d0392076c71583e301ce3f04718850f1eea0d7c310905a9f8338c4717850f06be3dd439f845f1f81417e08480fe9f1f00d47c74deb80ba0db46f58083007a37ca6f5c1db1bd5417608b80c492b3047c08e8958a0b711d439f84a31f81372e70f81431b9541664d5811d126914e629c821d00ba0db482d81df20b2194c2a7505b80ba0db47c1cf83043914e629c821c86c704741b150599c560ddc7144fc38a3218c47e1505789720d4282ac0350a1e3e3c829cff706c1411e210903588fe0f62264c0351f1e143c2644df39ac637cc6f78ded0a1e0f8c02a803509923e3a7fcc42d085e393a3d4c6d10e6514e63d4805f0f4a3fe471b838d1cc114de29c84b90a6d40966b1842d1ae140563b6852ea01f0f941f18e4a9f7f127c0b848fd8782024a42dcc011806122242cc21d00b63efc00a8027007a216442d813702c6405447e900f204940a6795834ea04b394c6d1500f87c6015472d851d0386087c06686d71fae3cac39f835f0972145471f8d791fcb0f2c1a84f938dae3f5c795873f1c830d4425c835e91fb40547df805b10b621643d2803d004e08746d38d6d1c66021c1e58e1b0a3a0d3c39986d3013e081472484fb0a95216e02d88590f4a08743d48f93043a39441bb8e4090b33efc00a805b043a403c09d88590526368c1f18e2a90b308747df803d1fca009c42c8dad1aba36941e58f8f0e661b441fd485980b63efc00a813b026e403c10e803d1fca00fc013885910b605cc47e82931c5635a47148dcd1c6201540438f8f0206003c3974fe580b63f9280ac07b1f7d403e02d836ca00f3c943b54ffd9c520f2c6b44fe586da3e0e7c18fe49ff30e5c1c58e389f7f016c822805b0106016c1b6821d03923efc07381db1b4638c471580550a1e0f8c7ba835f1566188439f845b0da238bc1fe84a308e93fd63b584eb00723fc63b78fef9e5610e27dfc05b06da08740ed8fbe9fcb391c1c68e329fb3143c1af4fc18da20ff21b8c52106e13efe71883811c553ef6287835f1f5a0ff27c9c4b30c9a11d27c8cf9108ea19347284f91896639427c7c3cb1f2d3e0e1c083771c713dd628785370eda1dc47ce86d106be0fec02a8d5d079636927b8c5410c76191c2d784e29c3b387470f40a38146009277ecf2102d938d628b8f4c9b5f0f8c1f08dae9c3b10ac71247ad8a46070a3d4c7a91c8a0ddc71b47a987160dfc71947a58a360dc23d1c5271f811e660338e348f2f01647a9473780ae1cda3c4c6631df91e0e03390248ecb0e147fa4763868a3ef23adc1851ee11d3632e8f92831706140c54191830a06420c7c185031d0d361a1834c869f0d0c1a7435586860d521b0c34506c10d761a2835c86c70d141b1472d87223872372c72d0dc91c7e3b287628dc71d9437146b98e3e1ae2366c71f0d991d0e3ad87428dff1e2437f42c58f520b1238bc7ad0e2d1c763c187988da31e5c3a646af8f4a1b42007c7a3001d0b1638e82c4801f1abc00746b98d72003a7aac05520691e6e1c3879a85070d1c1414f478cc23efa0c6c4f303193cde32f8f829cbf01a47aa4e5d8a3a3dd207fc15501fd16be33085ae8d0b197c34246898cbe1a22345c65f0d150f161a483c482c305440b0455d8cc61572339c65d0ce519c632e86708cdf19743374371868e0dc20b8c15302e119de32e86769cb7019c7a34e5380ce403a721c3251f1d36a632f8f9084db01ac79b421d843a390c13680551b51) (ReplayFast.packedGroup 6 0x35646ba8e7103963a3a6bbc1e11ab20df47674d759d6607240f08d591d1e074477b84ff1ca606a4708826f0eb305046f441e181ce35d40f0473b870214ca0f0c7591b361cec7088ecf068600d41e581e101c23714043805300ba1cec7088d9b1d1e409c0418de9008203cc73881850402003c367809e83c307841ba83a71dba015c72083e107c6017477c81251b891cee6cd8eb303c2016c767873b06ea0e9c1d683b11dba3ba477b83cb1f1e1ccc36883fb07c20f8c1498ef90676371239dcd9b1aea3b3c7478fdf008239c410b873b04021d641f783cb07be264a6bac1db1d6535ce7f1835e95d700cc1008f988f5b0ec402081e51fbd132628281a884c7091c190829e83c33acc5758ef10f5a39c40f0826f04c613226b7c23b1f5e14da0f0caeb00be1eb473881e1008206a42678f3b0a0a35ae205841e9ad301040414d6785f63c6a6b1c0b507bd07863d68e7103c23aca6b0c05d0105357628b854a95d73b7477880e101da039c6e28ee91b3601541bf83e315d5347627f81a695d73ff4767485f9eba21663b785328fe70f8c7de47ad9d9e00ec27c8ef11d1e038407680e71b8a3ba46cd838b04020f2c0438f308f2b1ce435d818e8eb303b4774473b839a3bdc36dce531d6519ae27c8f991e4e10e2264c4c91c2117b628e84ff0a2307140e181a90f4e069a264c1431bd112f602f9012897700ec21c44638cfe3bf221dc039069d0cee1168523038d057e07a8d6f159d049611687ac818f401c7c7409d80ae10ea018c5b909c5000e00184c906ea08747238da70062367c02b8081013a36ac21680c7207236cc3b187410db61d640928daf01ce35747fe8da4824b2e2c5c4805d0a4608ac0e282850286367401f826b0676057c15d81130c42118c07884a3024a058c0c140c78006368a04ec21d0992000c7238da70062367c02b8375076236b46d28da3207236cc218905520d500c600188591cb636cc7238da7043a13240188dab0856017404e8daf15d100c602e8375076236b46d280311b5e027629181c50526368a018c0e71aba0f2c83240038062077c02e80e70a3a070c10f84c907520ec41ba821d018e0f8c02a8511097602740018d71010e0f2c01a873a800701740ef851d0386087c07383e3013a015425e90251ac62d5c5ac835d0e7a1cfc7958fd70192050c0018d61089a35dc6b4864904e608ac19d82ba897b01541f18087006a03243f98fd7085a1cfc1ae409d80aa027472c902d06b912ee28880c700aa08741f1803103be0174073851d0386087c26483b106ea12ec1f184bd00aa41cc39e873f1e563f5c36880c90006021c22690251aee35a43248aeb08be0ff2288c0c700aa08741f1803103be0174073851d0386087c26483b106ea394c72d85111ae2399c0438515206114461f185111ad201541f18fc08a2301546b58e3f010e40bc7ff44bb9cca12ec6b844bd80aa38ec6b584bb9eaa021c81740c78062077c02e80e70a3a071414281c309920ea42958375043a39147198d6d010e0f2c01a80c7201e08a470d905d1c92155471785930c4219e42ff8e4f097637bc7fc85ed20521e5225dc4fb03be01740738d6d1806300428e81c3038a0c8425d40c7875238cc0ef805d01ce35b401a821d0796021c28e81c3043e0dd406382291c3641747248555097a37bc0298dd2897b13ec0ef805d01ce0ea46b68e331806300428e81c3038a0c841ba821d09770a64172803507960d3c3998e510da619ac04f81fb0af1031e0ef805d01ce35b410e83cb010e14740e1821f1c96031c6f780531f25031e0ef80e71ada00d41e58e5b1c9e144470d83fb0e961d24795877f1c9a0d4204ece37085a37b2018c4c906ea087404e83e300aa38ac81c80e7006239b46b98515010e0d7c39f8fd70192087c7da8e6b04423882018c21d013a0f8c02a84c906ea143c1af873f1fae1cf47958e2b00ba076c07383571a3a031c6f9885f006212ec7da821f1cb20324001843889770f8c02a850f06be1cf479584bb1ad635d421c80031c4512ee1f180550a1e0d7c39e8f2b010e3e3c7118e3a8063039c26084e909d638f420e8030818f08741f1805506ea143c1af873f1fae076c07390391ace031c25e80871c46032425d821f1f6912f66b886271af112ee73986271cc9031e02a850f06be3e743b687410e3a1cfc3c08fd72072076c02e852f097612f483880c70a463ed40e2821f050a03240438d79204a17ba063c05506be1d0438e873f1fae39cc6ba8e651bea10ac04385ef0236031a6b3c0550a1e0d7c7ce876d0e821c7439f8fd700ba387c8378e1d1c4a359c2978087097a03242f7821f050a06fa6e9c0871ba538ae10e84c906ea02747158e3900aa0f8c7fe80e71ae541e618d833e9ffb00d41e58e4187f61d2c3a48f2b1f3a39026e9c3cb1ba538ae02a83e30a1e0d7c39f86d11c560fea726c4bb20e138ae0738ffc9c4701547aa8221205d19b629381c2813b01742648375043a41e422883a71c4639146008c0309d638ac81c80e71c9e35b428680871f1e00d41e587331e561b4c368876f013a027c70d905d07f614bc2998e49201e188c11b822b1c9a125419d866d155138ae2649079074e38aa83cc4c91c8e0eca83bc24f1e8d39666f68d6b00a63962792c1f709c5033679285368197033400480caa01f3ce480750758ede14ba68ec2931a3a))) (q (q (ReplayFast.packedGroup 6 0x1ca860d0c1217d43160e6885f0eb5430e02881e0a183080c40850bf89aa42fc1028810a17f2d5c0d381d516bd20060aa81571002009285ec20316ad413e0aa8157209e07240e88b0b008242ee01284d5034d413e0ab815516c6142c85c8025068e13545b381a706f6075c2998b0b0ee600bc028904ea1732d8c020804716162d3c1ca8ff4a16f04740b2474d85fe1d3285ac271034942ce280841ea1630c241438333215f1c6439250ad8cc6156c24450ab825204bc01250a98816119c210509184ee4242853c1f5045d42962e085d309c5428e1de83b50a363cea850c6eb0949427e05c8160a13b11fc23c8448a1373b0c6a6837d1da5426634d90978b8e424a84ac5570789424e182867284170bac119820aa12314140d5508f8bfa126c344420b83da082a846c3290d15422e20980fea1130be47965087863219f2842c2f10312097a841c503034d420634f8f2ca0ff09cc2ec4f518526019c7a1470981823d42113c709044d41f628181a4a0f717fc34447098de61c22839c1a520e314142818676a0df0c14796506b8d3641962e48672a0ab1404810502f8abe19da816c30f0cf51d563aa84349fdf0c0c24c8691064a3cb4344868b0ada3fba052c0ad0149409628e8546814b02940125013848e09f2807c5c706061a6c33950078e321bba7ffc52303813fe6031822e9fdf147c33a47a18d821e827f2c5df0cf53f8e0c9827a9f83102c2234fb580c600927a7c0b504310fb67a783ec9bab147c6ea445388a612927d7cf0902d13e4e292836a9e63161c33e4efd8202108220bc41709113bee1ac84369df317ac33d4ef7823e0a22778c3130bc219ea76ec0d7045d357678f8d5c8eab1d543d84ecf8a0a0692739c3c5091103e602380f89ce3011c0d14e4d822a176c14f4a0793ba161c50349ff89fe069204dc9ff15a6026c48a4dd3938a030c4d04d7780d20db26acc4f915d533ee27f86db8082069a2f6c4fd1d9d021604286c71e5635dc7398cfa810b35dc2f680851ba507867d98aea810b02140f086db1ab103de07b82529b37018c19d471b80c21c6a042c08519f739c467d8e4c81f303e40894d75805a3ecc727408583c235640428edd00a23bdc6ba8e40810b1d6404280dd1b353a3e19d822d02620362708c04f00e5021677b80850a421d64032836f03c2356401681871c9a35d47478e4f03d21bec19d8fe1052601cc0278e109dd313b42994ecf8a2e19042a44eb389321a226bbc759010a0dd47358d771db939ae0328c069c9b021409287589c7700bc1a9412580c6049236cc4d90db138e601583930871371621f8f3a8eb307846ac8e4d1dee3acc7298e110eb2393477b8eb31d1e07846ac8e371ce2072c6e28ece9c6f011c71b4dc59c9a3bdc75981dd1c7207846ac8dc5009a38ec37d8fe100e60dd41c9854f0ca63bc271dc0851c9a3bdc7598e6b1df613dc71c81e11ab23714747804d15d6366c71d8dee9ce73b3c736c4f9097539ae27e81dd0c923e8a733c1d903513996033829303893966023850504ee06a2726c1e11ab23b3c01780850a46393476e806b06de13ac6e2804d1d1e07446f74e4d9d9e07846ac83891d1e07446e2804d1c99393e2768aea9c9b00bc725c4eb1bdd391e7f786c69c8b1c3411d4e418a1e0e2401684ed1c5538fe276850b10be2baa6f4c0291ae7013403940859ae602126d2c1d51cad02166f48da51b363be40428ef70a1635d40f08d591c7e01346e280e51dd2031c7674e3f9bd207846ac8da51b3600a46ba80729c7b09c40d44d739fc21dcc6f48ef9010a3bdc2858d751ae538ae7e480729bd3021477b81e11bd235626d2c0851dee07846ac8da51bd30e547674dd39aea07840398d589b4b17b46ba81e11ab203746e2804d00e63be40428ef70a1635d47f087731ae71dac7674cfb83aa3aca2f6c1e10bda356237ac26f02250a4628583e11ae5021604281e11ab20a4476e8cfb07061bd267dcecf1df20a4476e851303c235640428d75005e3eac1f086f581ca3ba2148c1e11ab20a4436dc04f0db63842148cda5010a36b477481e11ab2374c14885ed805e3b3a148c0851b5a3ba40328d7503c2356403986c71e5617b41488d9a8bdb17b40238e711bea3b3a2f6ccfb19f23b3c6fa8e7103b217b2148c0dd010b3a3c6ba8ef903c235646e2804d04423acc71c86f51f3a1b5428e81dd1c7a032404280871b3638ac76e806b027a070c148822f03de37a40ae8043017e0f1c0758ee91ba601cc1fd86d10d9137a675981e11bd2356271ec3e507ce3ba476e806b1eb11bd67598e3903c23564747804d1aea1b1437a80731c7a37a66f481411ca6384271ece3b1b360dd40f08d591d9e0df41c98edd1de2107477d84f515d63d5c73880111c6d38ee76781e11ab20e3c0758ee89c7307846ac8027005a00ac7388de91c6f078c27f8e3384de06a2715cd771ea9389627e86410a8d38860348f569c3b13e41a84dad8a3636b26fac4f91fc9367628980291b3915761df855c9be7091c14f4def887237b639c86cd00e5374e0f08d59071e3b3a6d2cda51bd136ce2898d9d87c23eaa6bacd751b3a3bdc0f08d591d1e072c7598e711ca6011c3ac8e109b5f194c1d5854e9b5b0e841414da78a36194c1d2854c9b4b07846ac8141028e38447ea8ef09b3f194c2a44d9d83c235640e88e8e9af314a40e14d7583c2) (ReplayFast.packedGroup 6 0x234a860c483084937b66f68350a0bb055c0a98789845a036211fc23f03b2437a11fc00d0a2e0b3416f8219024a071411f84ff13fe152472e82a506ea2e3c6238777879e417211fc12500da2fe47298bcb01de36bc0a28c0881370b6c2418f672185003604c8017059a0b7c10c848708fa0b6c2418789001a072411f81cb03a2430404d8c1319c21ddc62f50c185b6120c5ab8b7316be1dde27f851d1ece438204dc487013211f4241878905be0b5404d800d039208fc0e581d107ba08bc0138017059a0864102877721c643041e7880d1b5a31b2860c47d090643045fe8c4718da13fc6d28f671e72369c22450e398f2413e1e789f48eef1ddc63c84f120820f3c1be88098efa3d7c1a847778a260d1410285530a3a413c5fc8c4709fe13c482083cf09c61ddc404859f0d61413e28e82db0906394c7b3904f09fe438627190c3a16a16ba827c47d06ae120c2278bfd1796305c1e7843113e508fe8278b0b05be026416a809b045e08fc01390c31645413e16f82d50136202e070822e847f038459d400d85be026c10f8099059a08640068027047e413c585804116c642f45ab84f1101543567ae870aa09f081411d870b0ef23d74820818d1c8b2c8c0208bfc847f121c5bd8b3b040a0f7486a8c80801b026c10f8099004e003485e823f09e6202e7cc85679c8a1be2006c2df05aa026c1178099059a086424383dd008e087c0138153001a159c827880b040a08ec38587792082434e5da814117aa311c866c2931fa5202e5b1837d1015413e03986c70d923cac386823b040a2d8c5a784f11c7211341a88b6f16fe20348278b7303b21474503c3ab1fb9159e5bd8c81040a0f3c4c981d518bd00362b3804f00a205540a98a07001a04d486690cf8526312a866c04f001a3694866400d8aa62d4c0068bd4a19b154c5af8c47001b08141e7800c940f013c0288ca117d2369462f456780a20dd4405856705063282405c37505062d9a2b3c20504761c2c3bc904118da0a0e2948282847f42f45ab8c1304761c2c3bc904117f9026e40590cf013608fc58b82cd05be086404c90cd217a009c2b38a07038e434c86fc1dd17f1434e0138b17140e07a460582931796013c8698073072a2ff2869c50b09ce121c23e84830d923f84386877321ba14cc5c4837507120a0c42d4a078a1214a428e8c011816014427383891c55159e0ab8153131e088406c8b88847f2c5c0e481d103861474605409ba19e026c0e481cb039a070c28e8b328137434c16682df0432026440590cd0aa642f4279818d0df21dec2b483cd0e1a43742b3823f078e42f40ab8153013603645cc409b859a0b7c10c832d0cca054423e82d50136281c3468f4b0d1617fc25a86aca1a7433c16682df0432026440590cd217a2d5c58581cb21a62d5c279802703963e647ae876f21be2dcc0ee8b5ea1bf142c299839516c5436e5a7814116a5434e16682df0432055c0a990d3131d433e16682df0432026440590cd217a433c5ab90db0392073485c8b72a1b713cc2a980271f321be43bd870d0ad2203407190dd1695433e243809907ba0b3416f8219101643342a990bd219e436c279818d0df21dec38690410ad2203486e80e317214376110823aa1b72ff486ac3cf00f6264a867c1c9219e43545fe50cf8392073486783cf217231e2867c1c9219d433685e848716f6304c86d83dd19020f3c4c981cd2199436e2798b7b0392063437d8f5f16f6009c64090d7879e0d52405c099059a0b7c10c848702a2010402383dd101632045bd8b3b178e0f3c10288d321ae066486cc10513bd435e4c981d1219b338485cc51d0385202e24383dd0132010416682df0432202c8668b0b0386142428e8b7303a242e2866c205219a43561e790cf93b211f416a81c30a4e1a344fd858713e143361028b230386147463c81d11331202e013880b2186431e0ea8c46a1870f3c860c4f120821df485fcf5f06a9202e0e481d916e6142c85c4099859a0b7c10c815502ae430404c81872176431c01290bf068e2ddc6788c7d193a144c01a81c903ae076459b8cdd06fa201e028880180e640f43b547d181ca08ba04cd0c1059a0b7c10c815505aa055c86790d5217a202c3e8822f004a433485e81510f722ddc6078c7d01320f2c4038cb519ba038c86181cb166d1f4685e815502ae435c3e88c0f0066009426d8807038633740e490c28fa320040ab815301b205540ab87d10049435e400815702a62dec869c22101b22d2a85ed0d3217a2dda86ac48707b9434e1008205181d43460ab815301b1433e16682df0432121c61b90cf16b5430616682df0432121c8608c3716b6431c867c3dd17ea081c40583cf1845431e5ad8c37059a0b7c10c848702aa055c85d802507ba308c0e48347079e13c401a8c27219e215c1a880810e722c6c36690c6a19f0dec1be8c3303ca2c6a85dc15502ae42ea866c0e5101943261868332901705540ab880b0049203640683cd07922d8a406cb6b079e31c23e8c153101a202c3e880c317220f3c5a550c1859a0b7c10c848702aa055c01284d507ba43045bb90c9181e069c865c1d518b5432663e803509aa148c100880b079632d44038cdd218607240e5854b075e2cda861cc7d09f2080401a8347193a1fb40ef8b3706fa430a403c347193a31f41bd81cd0eb6201c3f686fb01023f8459b90c780a2)) (q (ReplayFast.packedGroup 6 0x340c6c51d1846009c0388b5b05be0b340c6803f008e2c6c1098bf510a630ec4698c2b15d706944f548d3871e36746fa8c270e723f543668e111799214e27d84870aaa214c2bd83ab07b10636611802700e22d6c0c6885306ea0e941d583b1184e30ac58d8051079601cc81486c6831b2ebc611807116b630ec4698041163606944f58c2b071e36740c68c2693d713ec1d5854691a701c427d8049076206942a34853802e13ec16d84830aaa151c7b8854a8f2f19343394071801201c461141a58c9a310a0c6cfd5013305045e6407180122d6c61b8099059a0b7c10c848709e20f3c1ee8071040e2fd4020804716362ebc0c68147185d06360238483031a1e5c0d2850508491e5e0ea8c1e831b010458d8047059a0b6c0cc81a1031a0e541be8c33184e146c6d3879704f906360cc8047175e010458d8343004e05441a8872f031a214c4d388fb00de025c575418d808e2ebc0208b1b02aa05440a98141179a307c7e98137054211ac0c14071890e0f740048b5b186e0f3c04c82cd05be08640388047031a307a3cbc37507263f74617418da1822ebc13890c313bd01c624383dd00122d6c61b83cf09e2026401382cd05be08645fa87971636012460f83cf02a624ec27883550e721aec0c6807113d23d445e6811d028a27cc2338c2e8f2f2fd40a888d3004e00fc5d781050323064485f86fa8c8f0dd48618fa106a1002604c82cd05be0864243800916ee0f7463e8647166e010485e879700fa32744f58ba101c632d41e5837713d127ae0768c9d196a0ddc1f189ea8f2f002404c8647166e1e5c03e8c068f2f002404c8647166e010460790bd18fa2ddc0138cf10f2e356467a86f90e1a38ac66e838d196a43740718ba09c57002404c8647166e01046078c7d16ee1e5c0138e5519e91e5e16f82d50392073466e851d03860ea43cb822e99eb356437d8f5f1bea1c3e0768cb48c8f002416682df0432026463e8b77004e191c607804717861c3c66e81d1072a33d482e8cf11b5b142c7fa4cf580120b3416f8219013231f40138b770c8e303c023870f19ba0e540e884eb1742391c6f44a07873e301a387cc7d0c8e303c3878a0706ea0df47ab8c9c8e1f13fc0e481a518b6147438781c4940f31f43238c0f09fe2f0c50386c71e56113467a81d9216a316a503c147028201cc6658be700a23f5464e46478396356437d8fe1140e33743238c9d00a20df40394a078396356437d8fe1072a37a471f8ba120ba33c2323c1cb1ab21bec7af8fe11caa37a46fa8ba11b5a32d211fc1471995002604c864700120036241803f0841002604c800d001208fc50383cf1645281e004800d01320b3416f8219047e191c5038c07164e2cbc1028e2b164538e6043809e9c57121c1bc83dd13d1281e1ba8099001a002411f8a0701ca2c3c3bb8b22940f081416682df0432121c7154647859a0b7c10c8099001a002411f8205090e191c5038e2b87b62cac5bfc3cd13e9281e00482cd05be086404c800d0c8e08fc1028027140e13c41e780e5161e021c04f86d30e660d52503c2cd05be086404c800d0012191c591480d8392073458f8daf1665191e11f848707ba281c72280ed007e2ed4102880d00f6264c0e6807d0c8e31e2503c48707ba081482746b380f601f432389e9008200fc860815111a6009c4c9810513be0d542e7873913ee1aec29681911815191e01f90c10a2e3f740a888d3007e010416682db03ce09e486c423f804e2c2c020803f16c642f45ab823f16e6145c860864707623f740f38b5e8c8f120c21044f389fa191c2a3423f89e207343ad86fb1eba3d7c3b78e290d662dac5b783ad180e2d9c1bd850f0a6500260068099004e00245038b670a4208fc5b981d109e642f45ab8f5306ea19ac5b144f383a214840138047169e13cc2908f53073e051c5b744f396c60e542738b6b1c523cac3b78533028e143479d8b6f087a2e0a11fc00d0012281c5b3852101323d6411f80471ea642a479d423f801201b404c8027217a2d5c27981cb21ce08fa503c009001a02640138e2b16e6145c8638a0706fa2d8a503c0271c562dcc02880730d8e3cac7ae8b7f03b2281a5bfcb5709e608fa503c027008e2d8c5a784f106a238e4226880d16de281c5bf50c796e60b3416f82190392072c5ab8b5f038a13fc0d2870f854a152211fd0bd1f322d5a004c00d0132009c16682df0432002411f870f218e38ac875d05d173d43a61be8c789c57014427381d10712143c71550c79f9231e41be87769f93139c0e883890a1e3f246f4470f804e1c3c102848707ba413c636470f890e14847a9837507ba1c3c07290e88e1f08143bb90c718f2087c0e8823b1bd23f8438750e9840a413c5c850c78eee013463c84e703a2070c0f090c717f908fe406823ea1cf1be438690e38476087c86880ee847f121c1ed82cd05be086410289f48013003404c8027047e13cc0e590e3001201440f0837d21af0e0c6384aeb8206003a004c06d004e00241ba80ef1cd6435a004c1cb09e62bac37c86d3040a0784004880d013d438e11f81cb09e62bac37d8fe1001a0264013815702a63d6487181e11bd201443c48b94a1c70dd486b837d070e438c63a50e58c9e314a871c48707ba32342578408a1af072c2798aeb0df63d7c01390d6a1c3193465450d7a1ae31b286fcc95072631b2861c151020a) (ReplayFast.packedGroup 6 0x30ac2958db11faa31d41de83cb15613f5600685f31faa39026d8ccad1b6231c2720c00d0be630ac80e833b207e39047ee503f801a17cc0e8821d207e304c28580c717f940fe006821d185630242f9901d067607447a886c71e563e3c5fe50299cd603ba80ec02903a2055c0a9850f00a23eac6ba821d1b3a0f8c609878917110cee0e8852b090e11f4241885b1aea38fc026804f19422e545ec812506760a4c0f4501b98da1d045fe501980520744295848702ae054c1ec83b7203231b4638850f1f5636741f18c810f122e4280cc02920323244403c50f100d40660aa815102ae0f2c0638857134e23ec28780250332011c51d810517713f760e88d751c7e0134667905d17393f561a3815502ae00940238db11f432ed409f8f9582822f526d8c34703a236c43b78f2b1f2a3e3c0a0813f17b536c6365876b0a1214346d88cfe9f2b05540ab8025008e2eec7c78bb49ea300a46f48073009e04fc82e8b869c8307441008e4f1aea1be4026804f0e1a08ec10f813f21a22e1a400c8011c7a2d5c0168b530d8e3cac5b18b57005a13b421c4b5380e6013c5a94e3d83a220041a3815502ae00940238b4f02822d4e09f8b5290032d9c287805116c600bc4004e2396ae2d9c3a0c0511c8117ce71185f31676142c0068b2318562cbc585847d05aa38f459580c7168e07242598741163d38f61cf80e516760b7c16a8b0f045e088450e4e23801a17cc59d8b0b0a562c9c38e8b0f01ca2c9c59d8b231616121c59583d9076e0f2c1f08aae8e833d9c328868d067a1aaa38ec08707ce388a2f9cc2b165e0034038847d0906155471e81c9039a2c5c58f85030a4607140928f671cca0a145878b43162a143402980ef140e2c9c22784310ec61d042c9871d0cf217cc2cf889b09c538f60388b47164630ac5978b0b001a3d445958e3d018d3d462aa815702a6281c593850f1d1e2d0c7a88fa101b22c3c02a8f949f433e5402a822d161d3e560aa81530ec60d8458a8f71885204da7a8c03509d61cf43a18f2b1eba1dcc1a88c69203a0f1c58b8b3f0a0640fa747c51f0e61395634485929c7b1424286850f16862c9c6d8c43d1e7531a60e68e4e888710f42214c2b98562c8c00681d118d22d8c6d8853680ff0554241815700fe38ee0128047084136c601481d10ede1dcc7ae8fe11c9e01cc5fe814500a2311c5ea8da518d931a622880710c4218a43138c6899eb0a5c09a4c698906311c6428c8d19ea3222615c451001a01c461586210c52189c6d881d118d136c62418b1f167e2d1c5a18cf58a02168c334907f084131a6038800d1856189c314862108a233d471d872f1e563e743b786cb1c7a31a46d8845b185d36c66d88ca49c8b148c2938cfe98d331a4290852519fd38f60068071185633d471d8f2b0ede1b2c313862108a2120c284850f083e31a46d8c47d090632846538ca90cfe168c3d14cf5805e13ac7234c2f80a20d82615cc2f03a233d43638fe11e561dcc6158f9499eb30bc0e884eb1c763cac3b786cb1f2a02647e68509187e31a45b38ca1194e37a414a8d9b172931a6228847d0906055c79d8c69089233fc5c18e8f1bd22eaa634c37318d21cc40a28be898d305145f84c3f98be31943988c68985f13ac5858b1f006a30bc0e481cd162e30fc396844d1622396459f4c3f9ece2d0c286906c985f30bc2868b431ece075458b8e4f0df63d7c6154c2f806a13ac7f8853498571434285850909d6405c59d8b5b96861cc45a347978aaa3eda006c00d183d1e4e07683b280ff0d1c1dc400d82aa054c0068293026900360068bcd00fe11443c9815502a2120c6d8811280ff00345e6807f007e1e4e0a18bae80ff01fc5e640998a1a189c29a407f828a2c6a006c00d18662d6c0a9879700fe1e4c613850f01322c6c611837b01da307c61590391f1e433461f872f179a3e7402b843106c102660e78bf5183e011c5d78153219a02623c9c07f0f2e003461987931636073c67a8bf5008e2eba3c9c793185d33d60e78bf5183e369404c407f801a30cc03f8cf516360e546114e2b89ae15ea67acc23071a03b4615413f82aa054c21f813680ff003461987971c22009c5ad848702a204fc020803f01da308c5fa8baf18560f647c783cb0e721aec0c78105119201fc47d413f801a30cc3cb8e11004e30bc58d813f19ea01ca708c4eb184533d63638f2b004e10e46114cf1833a084a09fc15502a601440278c27179a10fc09f8293183d1e5e0aa8157004a13540ab8155004a0d1c6138797001a30cc611837b01da2c6c02884eb16b600d424184390e721b3403981c9039e2bac60f8bf51c7a1092575c1c9039e307c7198bf48f2f05540ab8025185600346198b5b090e0d1c61183d9184e0e341e58857076e3e3c39986d107960e3407083fb07c62e32006c48702aa055c00680250f2e30ac1ec8b5b1846234e1e5887e8f2f2d6c0ab8155001a00946118035068e309c26f81a500e213ec16f82cd15d630bc1bc879704262fd42bd84f9078e0d443978f9d01da2c6c3cd8c3f183e18f480c479791a61e5c2a448d3983e120c324841e8f2f078c60f44f389e61e5a0d2c15502ae406a006c1a5001a0724038851d09f6120c2a48c4310a7190420f41a5801a0724038851d09f606942a4418d89ae15fa006c18d185e003458d885302a6051460f8f511799214e0a38bae801b)))) (q (q (q (ReplayFast.packedGroup 6 0x18f42d741c79e4e37d204dc07f001a071c5b98b3301362f7c1a3815502ae14a4012804718f2302c0e58d590df63f843e8836f1bd12f7e03f81c71666026c7a48bc1073e051c663409b80fe071c04d8c9896a743345f1409b80fe071c599809b19c22dcc0068c7906fa1c743e8c0e5173d071e28e80e505be026c16a822f03860b7c16681c703b2084a3cdc029005e2d8a0e3c09b05be0b543e88bdf0f3601c420184fb1eb20554166847d05aa0b6c24181530a3a070c0ee81c70a8e0cfc31a864d16a52f7e3cd815102a610140c1479b8f36120c5ef83ab083d2f7e3cd807109f615ec2be84d70906151c279841e8f3703943cd49ff90022d7c6258c4717f2014427c81e09003072c5fc479b85be026c16a822f00e213ec2bd84d703860b543cd80710afa19a4166815102a6101c0ee833f03051e6e038857d09f615ec26b85c70a8d10ee0ee8b1e822f0b3416d851d03b215244ff90bb038a172402382a504f9026e0388555022e10ec04d46f9a1be0e1c1be8c7489e70b342794631805a00a45ab44cb8b261a3c83d443b89f640842bc8517059a11f416a85930806151c34786730c621a2209fc1cb1ab1026e038811700fe00345b98b3318f200a404d813f1816356437d8fe1087637a4875443b86ea0df46038c98827f2ccc281813f08760134875443b8a0640841e3809b18f201cc3638f2b06a213d467284cb08762f02265c0472121026e2aa81c90396302c62b85230a0642ec04d801709c5045e038807f001a0b7c16681fb0426140c09f86f910022dcc08b8cc70996072462b85231cca05145f144cb83f6140c09f81170052132c28f873119d9132e66385030aaa11f416a82db090633a42658c99068e148460384e30b2616bc3448669080615da265c0511f521e6a08bcc790a46281c64c8051068600a42aa8bdf19d230240e48c57024a070c0e28e65173e087c1428be3010e1d8c39e873f1fae164c0628679022e1cdc26586b498131454028815502a601cc3628f9d0ec630bc7b88be297bf281c64c8bdf19aa30241968ced0cfe12bc3554cd583923d9c62b4c0980a200a403990010d92087c386823897bf18fc62b48018df201fc03882cd05be084c281813f0a2e30245ef88010c7627aa5efcf590a2e01c4281855508fa0b54615868917be19344f54bdf8a2e2dbc64a8cd5005201446d880730d8a3e743b18bdf1ca6314a6d8c1c921ca1522615c5170b25302628b80710aaa0b3416f821308fa0b54228880118123954241845110a5302623e85170a0615540a882d502a6151c20185770b261a2434886930305200628b8071059a0b7c109850310022f560ec85489003120c318841e8beb17d42c946f980fe01c416682df0426055c0aa848316661be471d8f5910012d4e22289a1826e0a7a400c6f9165e2c9c28b850308fa120c400854913422d0c222842b1135268631e8b1e9003078c58f46f98a2e17cc4f5413f86ea301c09f8b2716462ccc1bc85170a8e2cbc2f9c64d168d04fe1ba813f06fa0e4c64c8c950a2e43842a3413f86ea31b463c83870a2e151c63a864d191901fe03f813f0be60dd4603833b073a0e541c48bd48be704fc03f83750be62cac1c09029164d17ce03f813f06ea0e6c1c4902919210a0e1418b2b071a2c8a141c395073631c209fc07f06ea003409f85f3072a0e245b18c6d19020a0c0e88bfd1722080472790d521b917ce09f807f06ea00345858b3b162e08040e68e4f0df21c3486e8b0f05060cee593837b164504fe03f8375001a0b7c16a833b16762c8c1bd8b2705062c3c1178221027e07246bc413f82ae05541a38025008e2c440a8813e8677055c0aa8375001a07441ca838918da0d1c0128283008e2ed464082df02a20b541178b91044204fe4d088df03320414506407f801a30ac2f981d110020cec5a9802900fe04fc604805100e61b1c3628fe11e563e743b980e50eea329e1a98c808eeb1b2c7aa8b90827f01fc2f9800d1856200419d8b5303a2390465287750d9a039409f4ca5999e1b2c63a413f805237a40398b9d009e04fc5c34c09805205540e88153194231b436587731fc201cc403c04f17b2433c09a407f9856200419d880717aa17cc0068b5300e2140c0e88c0900fe281c29184eb0aaa00a42cb8731194e14346d886c71fc23cac3b983510a6a0f1c31185770cd232926d8cde9045a2e5203fcc2b0676201c2958c9500fe301a604c5550a0611f416a8c09192a0d1c29084e31e76164c30386889813281c6544bd598ea281c636480780e215542f9800d1856200419d8b530052140c0e8850f00a201cc36386c50d923f843578f9d0e1a1dcc6178429100e31d45ea84e9190a32340ab8153095e190c33485790aee1ab40fd83c7065a38e411c900917212f56287815502a614d43108c8d08c632243b1813717a9201e2f9800d18560cec5a981d10052201a5a9cb6f1c7a003219dc801001a17cc0e88c2b16a600a46d8833b1c823f746044e41873e3d226d8c50f00a21d040398fe10ee61dac5fe4b53801a07445b78b5709da00b4711800d03a2281c5bd850b0a6640f45a94801801a17cc0e88c2b1b6220045b74db1801a17cc7209019090e055c0aa8e4107b201c428185f3001a07441a380251b6215542bd81fb032a3f547a886c90e1a438c0064fd58a560ef44d74db1890e39041ec800d0be6) (ReplayFast.packedGroup 6 0xf6423e82d5034a07143a58b73099713ec71784cb0aed1d2e006809b034a04945a58523038a01fc5b1807102aa05440ab8153071a1d2c2818041035200941a38b6707c601547de84a303060a845af474b96c60e345a5815502ae2d5c0e6874b004a0d1c5b383e30ff51d2e5ab81cd16c600fc5a78b5f1ece2e0c2868ff4834b01fc0ed8b5e8137121c03f83d901360b3416f81d7042601c403d8bda8137268403f800d02aa055c5dc81a516d632c404d83471af2009410f8041043a07342b3c56718d1026e4d081a5196232e403f8c7116d60034648837b0e3a026a0d2c07f05be0b543a58041034a265a3a5c00d00fe26845dc848707b201c416f82cd04262f6c3a5852913e301f47a9474b890e0f643a589f1132a2f7c1e58b57039a2dca5efcc79039a2ff23a5c74b17be0f2c03e89e906ee0e3464c4bdf98da0f846404bdb82aa055c01284d509be15ea5dcc1fb17b62ee447d4bdb808242ea5dcc64917720e345b9820118152ee6324815508fa120c0ab8bb90fda0d1c2948025007e2f6c1008bf91cae3d9c79d8f53074e11225edcb5716e62dec5a781cd1b592ee6324815502ae0d5c5dc8b5716e61d2c0e687fb13522eee03e8024977308041e58c0b1826418c5ef49a180fe0b7c16a81df0a3a265e40581c291f72dac100821c8c9319245b147ed890e11f42418b670402216a3c4c68f0ce51d2603d80248e8b0ddc63c464984022ff2116c3e3172102860208024813703845cc409782aa055c3f6802480ff026c04b8b2b0c9200345b5807f0f120b7c16680a1042608b40ee8c4e845b08741008c91045a11f42418c4f1ca63d9c2278bdb197e10c44cb40a1801a026c03f86490f12025c5958c910f3608b428e80a11972144c028807109f6076463881c506fa01cc3628f9d185e10a43a287491cb62f6c04e8cad0c7615223a4c15505aa0b6c0a989a08e8b394c7b38bdb0ec632fa116c1cb043a313c71b8e53177605045ed40a180e21554006807f013619243c485170b2e08b407740978e8a1e6c04b800d00fe026c324878900e21d2440783cb16ce02843a5480f98da0f841f18c811722155428b822d0b2d1d2e47d8b668e931d14324874916ce0e0c006809b00fe1e243a5851316f64174077474b9f56072c5ab8b5f1c6e394c86d47498e8a025c1e3800d00fe026c324878900e20f2c63683830e9240dc6408d9d03961d2c5fe4749812e0f2c3a4474b988e38dc7298cd48e930b3416f821302aa05440ab891511260094023819d176a04145264745812e2c2c1e58b22812f01c4006807f013619243c48487012e2c2c3a28b1707b22c8c3a490370a2e05540ab887f004a06541b78b1e8e932c9c1bb803502ae054c59d83e10a261c745ef8b0f0e961d2406c8f2b0efe087c60283508e8b003404b8b0b0c922c9c03f809b0f1201c416f82cd08fa120c0c3820104261d140e48b1f0a3a394c7b38b15089e2d0c218880f06de27f41f08b3a8e8b025c16682df030e084c585800d04021924593807f01361e243a28b3b07c210ec4ca4745859a0b7c0c38213001a01c403f809b0c921d143c440978c92025c1c1838f18d921ee2798546812f003404d807100fe19243c484fb012e2d9c43d81c903962d5c5dc8b5e91f70f845bd487b80a21e6c5b180730d8e1b2479586d106a22f7c25c8b7b1f5602861f1905d1695025e006807f013619243c48071090e0b7c1668029012e061c0e581c704260f6463690371b3a320204bc097001a026c03f86490f1201c424382df059a11f424180a10426216c43d81c91002394c7b38bcb089e305c2188f9b13e521ee6ce8c130e8b3e6c81b40a1801a026c03f86490f1221ec04b802900a223ec39e873f0e8a3cac35786d10d9a38e40508073039230241f0834f19cb32040928b909813123c1fc48fb8136025c006807f0c921e2403881d9181223ea66acf951769302627d8bb98a3a39742a48653076923ee0288029188e23ec3a58bb90e661b4c71c8b8f024a317c5efc3e107f52ee61a78c4691f73cac35783511c7212e45c7835f024a0f8462f4097801a026c03f86490f12025c028804f17b2394c6254097801a080404d807f0c921e2404b8c0110f7312c7298e3717b205045dc4097868a21ec1fd87491f3a0d7c289809690f70d141f08097801a08040fd807f013619243c48071090e0f6481b8c81012e040e6098c5f1c6e2f1a04bc02902a2242c04b8103069e1cbc43d800e8f13121c0aa815702a62dcc5998cb119320e0c5ef87890402302c1ec83b710ae00940238bc102822d4c62b478996e62ccc6588c9917be0e0c243815502a2055c3c48c0b07b20edc47d89e910ae0094023819d1782041451d478997be01441c1802902ae054c0e58d9d00e6338436386af1c721e245cf4bdf879631e2324c00d00fe026c3248cb116662dcc0ab8155068e00940138c79038e302c0238bc110a6055c0aa8347004a009c5b98cb1038e302c6d28c5690a705045f141c7871e071c09f47d18b7216ba3d2c1dd06dd192603884fb013611f4241864903ba395c6d38f670892428c3d2464981363d5c1d282cd05aa192419f847d096e05440a981828c932d7c04d8c4f01363d5c1d2848707b214a462383cb090619244298ae08c9301c427d800d05be0b34310854903b2084c4fa820117f10dbe27d82db0906155471784e30c92)) (q (ReplayFast.packedGroup 6 0x31f249ec1d1186d1c3e49e8c3700ba019c59b8be70e1e07440e58cdd132e303a387c93d00ba2cdc0178c3700d63274387804b00220b7c166815102ae01cc3638f2b1eba268425c850f06a233741e38e5d181e08547cc80bf2179268649e806b193a1c3c02e8b37005e012c03986c51f3a019c5f380a1196a121c04e8ccb096210244cac0eb07b91c3e3878b3706fa327449e801d0022217a387c0a10e1d24f60508cb5111f03ac03f485f82aa055c0358024814326545d080a1181e24f45bb83ef090e0b7c166815102ae31f41eb803b10be32741f18377042a30dc05f888f00222cdc0e58c5b1f56143c28a8cdd19f207747b3485f8142303c63e84f900760fbc24383d7132a2e8449e8b77111e2cdc1c7804d10be37ba447c2df059a05440ab803d042a02fa42fc1c90142303c0e78cdd10be316a406c4f900761d667d98f9881431d644068b3700ba02841a38c7d06ee3272406c80d0eb31d64031805d00d6019c5d08be7219630dc4478b37132f316c71b81411785223e59b8cdd03a232741f183ef076e26a23acc93d16ee01141f7815502ae00941a38c9d132a2e841f1885d0eb2075c0ec83b68eb3055c0aa893d16ee0114012834707de32745d083e301ce316c7b38759111e394c1db488f868e327423e8483089e2f9c218888e932b24f406e8b76927b025449e8ba11287018c03f40a182aa055c050493d927a2cdc04a805d00e124f606083ef012a23ee03680ee91a705145f3485f9ca6147423e848300d63d9c7a98f3b074a1122406c38f18f91fce3d483508e970bb43a4cf8b0e6f3c34199470398660e2461346f5872a0e7463a46d18cd60f941f18ca08d9f01ac6bc46b38e061c9a335c48708fa120c5cc8f6107c22e52323c3810fe5167e7788f091f1916567118b72899712c40c1436f870636721b1c7310ce9069628c863d0a91032600e851706dd001603f800500c62c3a019c20516fd001603f800500d62c9a002c0c9163600141108b3b0a46087c1ab8b0b00660764599835716460cec0d2403396162c6c58b820100662c7c0e481dd16660cec3358b2281932c6c00284cb165e2c2c16f82cd02a603241098b1704020d8c40684c19266030c4ca40c9963600141108b3b043e3ffc0648b33050a148c03f8067162a0d5c585801d16460cec3bb8b370aaa140c2ca8fb70cf2167c30487371685032603f80670022007416f82cd1a3a191c10c400596162c8c01a807f16362c2c2658b2f00ce2c5406482df01820b541178363009606f426084030009130659184b108120dd41d5877716662cdc27584c10e5e1aca260cf9d0ec62d6a002cb2300fe2c6c585835709962cbc0338b15019206bc1b1804b000a0d140438011090e0f1c1ee87490da238e4367800f098206141a886f5162d1b460fd86d08e931cbc399800f0da6061404f8b1703f6420a002c4b1010e012c00280f3162210745918b3f09ea1acc7fb872e8deb397419d8b3286c7030407740c980fe019c58a8b0b010e012c0a986f501923f5c39f87491676144c1b189428e93148c8008b1b16160b7c1668219166e08144ed46f587ce2cec2918b0b16360b7c166900104322cdc10289dc8d672c8c21c835506ea0f1c20444cb80fe019c58a842d08a211f42418357088e2c2c58d82df059a054c265821f04422cec3598219166e081449e80c313f91ace29190008c8f155429182d505b613ec3d28e2f1f6e17e414f44cb80fe019c58a845108fa120c1ab8447099606e4323842d16162c6c16f82cd02a6086459b820513ca046c49e464785be030416a822f00fe06bc0338b0b1636012c00886b30c8e1b461009083162d191e5918379162a10b4228847d09060d5c22389ed0c8e40dc1dc46b385be030416a822f0aaa01fc0de81af00ce2c542168b0b0096004400e82cd05b6120c0fd82130a063edc0d486470aee42942d787310ce5191e1e38b23006a0de471c86cf0da63e74399905706c1132e03f8067162a10b4228847d09060d5c2238a2887f717f422241a5a0021ddc59b409b82aa054401586310dea2d3a04bc4b50ce501fe00680ed00fd003603f8071090e0f6404d8523034a003465881df09960712006c07f034a01c424183fb001a140c02081a9189e3df41378424801b0694006809b07f601fc0388555090e0f6416f82cd0906084c47d821d039a025c01f857b0a0210921fdc07f034a076c62741a580fe00340aa8157034a0fec0e481df03ae191c1a387488c8f191c63c8c0b19320f2c01a820109f23e641bb8f2706a1191e243847d090619243238f8f018e1ce428786bb18d2216a323cc6d17fa143c63484ed10bd0fee32386b307f619261c0838d18d90fee35986470136148c0e1821f034a160c1fd8c6d19ca143c02a808707c640c21fdc15702aa0fec01281a5090e0f6446943fb8d6600343238071090e01fc1ec809b0a4607142658125034a0b7c1668041042619241e58f8f0e661ce436886bb07f631a45c483e318011ace03f809b0a4605540ab834713e20092324c0410c922f7c03e89908c8f01c4243807f07b2026c29181c50996049400681a505be0554166815718f20f2c01a874b068e0094020803f0426302c5e0820109f2191c35989e90716331a3a5cb9f18f205540ab8c9906ee0f8c43b8bbb155d132e291855508fa0b5426541a58136148c0388555090e) (ReplayFast.packedGroup 6 0x4841168027005e00ac80d8bb50a0608440d5826f188d08b61168731019201c437b805100e61b1c79587f1078e1c0c2ca47f18192014403986c71eba3cac038815102ae02fc0fd82110eb60d4c5fe46f7819201c40a8815719220f5406f80bf172a07ec108804d180201cc37b875a845b032411686c700e601443f6c04d01ba2e52116cf2b06a60324636850f1f560374116473180e2155405680af008a010c06481530e621b1c0398051009e2f648668c4a8e6303240388f5d20b62ed45fe84ed031e15ec12c85011909048600780c902aa054c0908731194231b436587731fc201cc02588068e630324028850f1f5601cc3638fe11e561dcc3988ca68eeb07ec05f4731819201c41f383e10d961d04398804520351cc62ca815102ae2e4405f80df042208722cac3d518e10486064807102a2055c0008027005e00ac6408c6d20362ed41089091017e32141ea84e9052231c204dc211017d003e03f80631002003c04d81211931118e23e82d505b6120c2d786690d1104865ca8c2701922d9c03885951bd21b1c3578029010e140c03f8011003a0b6c24181210aaa148c7db85970b2606bc0d481a703f6027c1e385770e6232a2090cb67172a32842ca822100e2140c0648de90d921c3411d81fb034e0754625409b801e01fc0258011019204841c4850f013600a40398fab0d8e1b147f08f2b0d5e3e743b987ed08c61dd45d2446380ce2e1c2c184628fdb01fc03380710a06004400e82db0906021c1f3846317d215542918fb70b2e164c0d781a9034e07ec04f83c70aee2fc4398d0a50cfe16ba231c50f00960d84214876308c639140388c8119121cc464644639c8a01c42818011003a032416d848309d60d447e683c70c4230fc0ea81a904e2118c2d7879719fd118e00e82cd0f0e118c2aa86750aed026e1c480c91696026c3638f2b0f360d4c5b1409b81362d7a381c4eb06a1048603f812100ce2f8a090cc33173e2dcc03f800f00e200444cb871d19c2148c2aa804b0a06007409081fb034e13060d78596824301c42aa80870052032416680730d8e1b143578f9d013e1d8c1e38ce906c615da007c80100fe012c06481531f7218c438180730d8e1b147ae8f9d0fda0d14260821f0372019c0d7800f1866302c5b98b9f17c606140f08201010e1ad425c893302420d82007c34500fe012c064863100e61b1436a8f9d0a1e0d844298b8916ae2f2c04380c50242048c3f8800e90a703243a047ed9932309c3f6875b1801130603f84c1036e012c064863110021c0c03986c51f3a214c4c78741126d263e800807090a701fc02580c90c62200438180730d8e3d746198c0b16e6356463c4703932e32642cac39518d913063188fb9100203240a988530e0616544cb87ed172a13044c74997871243a22cac0c9100218c4429848708fa01b4077807f0096120c03986c51f3a265c2ca893710b5265e4cd84070806267c245899c8b2b18c43818fb900fe012c0a985951aea08042608b9e926f2e247aa8c128e071c0c6138b8d186630ec28588d387ce3eaa429c8010c623ee403f804b019201c42aa88530e0630cc611807309d61b1c79583510b2e0f1c267902090a720040648fb902a616544cc89370402374c5c4480180d601fa04dc0731bd2026a0e0c5210b2d032603881c90192200446985030e5e01fc00881a5035209bc03381c103a2214c5e041c1819220040e488d30e5e01fc03381c091a7234c61981cf17e9234e0e881cb1815200606480a10392001458d8b330e5e073458b41c1819207245e68c33039e2fd4281872f00fe00445758141175d069662b81d1183d03260e488010e5e028400281a5019214640e084fb0a9218ec46941a58192072427d81a4819303240e0c1c910021cbc033807e8193147440081c90e5e01fc00884fb0352265c0648549054a0b7c16a8063045e07024cbc1c909f62004397807f002206a400e82df05aa0b6c241829f132e018c0e0822f0aaa138c2de85ae932f07246e7472f808a1cba400c0a1039214744008b1f13b62d1a400c1c9132e2fd4400851d1836276e27d893c932f147427d81c90396307c621893d8c9e15223c3c2df05aa1e1c7fc8f6691a72f440a28c528e8b051c62946b78d6e410a1d7c3af19611cbe2818211034d1c3e03b800c875f1d1464c43a182aa055c26f802481430174006c0ed01ce003204cc51f0b2d01c60508cb50e1e234c6078071166e0ebc66e8099039a30da04cc70f014232d40388b37074632741d78cdd0a1e0eb46658c7d11a6303c27c837502aa054c1d0872f1e563e743b7809d01322f9c67c805b19ea316a1d0c70f18fa234c60784f9007608fe1ba843880e331f44698c0f09f200ec38783751c8e01c464e805118fa234c607803b0e1e0dd403981cb186d01c663e88d3181e00ec3878375014232d41d08cdd039e01c403988d3181e1c3c63e84f900760dd47234071847e2f0c1a3804b10be010c038423f814232d4387839f047d234e4698041166e011c5e181530282316c8668be691a7234c66e893d1c6e316a49ec70f11a633740508cb50756332c1d78997166d234e38780a1196a120c4698b37075a107c4698b371efa316a469c70f014232d40aa8157127a32741a3839f004a332c03488d2927b24f4387805118fa00bc1ba8e4a934301440178dee932f051c5e1470f8e1e))) (q (q (ReplayFast.packedGroup 6 0x45e7958e6c8207146431d854c81e7016c7b140a188c2117c22d8ab6813705540ab822c811714842c9404b895e1a8a015c259031d009e2f284cc801f171c3394005800a003c050804b004e2c9c1a3885f08862c7a013c04b0142003c0158b2b004e2c3c00280c907c62cbc595837f06ae0ed421d89a880970284007802b1656009c5878005165e0324599839700962c9c1f180550a1e0d7c29c8b2280970014050802b068e217c00883bd1e9100ae0508102804f003c050808a801b003464a8c91071631b2006c00d18ea0dfc638400d86f20ddc6564005800a00ac02f800c800b003c064804b06ea00ac59183a516660d1c42f800500862c440138dad1675009e007800500560d1c064804b10be02bc0aa806b014a01c41ba8b23074a2ccc275802700862c440228b1701e6415459f404b801e00ac04d800f000a012c07582828097003c015804b01372ccc11e85948097003c591802b068e032442f84eb0022026c3b786cb0a662cec2868371087a2d0a015c00f0142001407580a1001e045c015833b164613ac593850f01922cac39d876f0eda3e74025809b9e5613ac01384388097003c002813f0096026c1af413f827e026e1f1809a827f05540ab885d004904863248c9106f631c2015c02b001e028459941178e1e00ac1db8103801e03ac00240f3889a09643ca409b81ba2c3a045c0dd000900ae007802b076201c427d8b1f009b14740ee8d9e805701c427d800f0a3a152c2a381df0be5003e038812100561bdc00786f90a3a0dd427d806d059a0b542a5854710f60774326833f0116018c04d804d01dd026e1ba86f507aa1d12045c07f074215dc1ea86f4809b05440a984ca805704842ca8121011600ac636804d00fe018c23e802b090e120c038800f0242022c636804d16ce118c04d80c900fe012c03986c71eba04fc42d86c50daa0d0c16f82d5172a040c0438ca1045e088406281d900ce1fbc8338bd8809b0324038815102ae0f5406f80bf172a084402680f31801022e37b802b00e2003c0458117180204840648c6d0fda03ce01680730d8e3cac0a88157101a13cc70e408b80fe01b43c3402b801e022c014802b01e618c45a78e3716bd03ce045802d005e2ff40388117001d026e016802f02a2055c3cd8bfd07aa026a045c05102420324038815102ae03cc045816d07aa037c05f81fb042201cc3628f9d126e20345c88f55190105b604580f300a20d5c090800f019201c408b80dd00e61b147ce893702da19ac3688f55197105b602880c900e61b1c795815102ae3eac398851303f602fc1e38e1d1901045e0ec872e811703cc038800f09f615540458577016a15e2045c00f0a2e01c42aa80f300a2048427d806d019205440ab81e106c601cc3638f2b0b2e087c06e8fb7047602fc08b83c707aa05b470e83511712022c25c835282db014406480730d8a3e74038835718e2203c7d5835d10ba1fec28a84290a8a32240b68c8c8477014406480730d921c3423181fb04750d8e00e84e283c3145c2aa84e106c503ce038800f024203cc081c07f09f6145c00e855509c60b6c24181031c5e07842d785bd0b72399c7dc857883c313ec28b801d0aaa17d427141038a2e1554260807e81e71dd402880c900e61b1c03f834508c6003c243847d0906250c03387a50972131c2898b7b1ec22fa40f080870d6a03cc08147a580a201cc3628f9d090e11f42418fab06c21e947b08be907c610b465c83ab199d1e961f083e717322e1c1d5842d17391e1e03180ee8eeb01c4007846309f6147472e83570a9607744ff47458962102237bc3470242217a279c3c70ee9118e0078071183e14740ee89db188504860088027001e032403882df05aa048428e846309e61bdc11781c303ba312c62f8b8f0a26234a398c6c70d8a3d747ce835f0972144c7cc8c128def00442bec0dd00fd13ce28e801100fe0dd437c86f513d60f5427980ad0af9118e007851d002201fc00b807109f615542318fb68d9b11f416a86910d15118e3668555002e0d8e166859306c6118a37ac6f506fa0e3c64846f5a1ae31b2366c577017615e2090c00f02421b343a284438906004428d801700e211f422146cd801e004403f80710086048428d801708fa120c5d8844383ba394c3d2878708923ce211ec0111ead04860089004801f003c090823d07120e5437a8c6d0b2a00440218fa0847b04840078c79071e03ac658422d808a0092090c121001e054c11e834710be08b462b804f16a508b6090800f18f208f41a3885f008a302c27c822c847b31e401780c900e205440ab8c9900a208f46058211008a02fc1e383d500e632c43638f2b06a2037425c8b9f06a70f8c7d5423d98f213e4028822d805e03246f741218242003c064822d0dee004402180450e620d4c82e86cd09d63fc4365876b0a6e304c5e3850d0c4233fc62f82951f8a087c22187330e721c3435d823d031e0cb47ad44438d9611343968cfd08863292366c15321a50d4e0228043068e0324038835317fa2ed45c884ed009a01cc3638fe11eba1dcc0c7853304b214342858c8519121fc4640435381920d4c0a987391e561b343b780730ed60134027850d170e2eac14e8fd28fe315542d185011f6d1cc6007822d0192308c70880dd171a01346f746f7824216561a3885e845b04841a3802710bd048600780c900e2) (ReplayFast.packedGroup 6 0x3a6f7c2e904b937a62928fa49ba71d1c2194bd99f1a178438cc6ef0e3217a2162c1ed05e20b122f4c2430bd1095e18c8bd91fc9082638082c504ae082212cc30304b105b65bb90af02d936c618185b90ce536b618182e49b4f140c2bb4d9f81220f1267fc5fd19fd367608084249623116c5884d9b8b5a104c1294d79994a19c2466c495119935d618c89328f370c3c3cd4415882a16ba6acc2432161348678587ab0e11344e2a2847107792e561748cfc85632e5458241958d3a0ac205dc1950176085a5cacb9514551c5608f871499ff11a47f44cfd861e0cca67dc7210f563f9267cc11d029533d62d1861699db157c84442b185620cfa674c5710b8a19ba5b7c32516dd00c679686730ad615c401842a786360a9c19f4ce58a36138a670c5c70cdd2e0e3478b8297870c8c5e142878e2e0a1a38ac3130bd61e7c32446e38dc61c5266ec24d05c9335612785bb1e8d110e78587ab08860b643844ccf8a92332e27e8426998f13fc10b45cb8b9616ec3fd4cbf8e462dda384c3190e1132e600d81128513048c144900702cd32d627e85d899630c7419f4ca78b96138a652c219042a328602284c8993b07340e58d3099330d2c20f4c95808a010c13c4c9185d608223fdc58f0ff53226096822c990b148c2c94c8185fe2f7c33b4c7d84fa011c13d4c798632059a63ac2ff0baa19da636c31902d1317e088842098b70f7462bc47f0849314e1ba863a989f13642a44c4b88ee05c2623c1f5015223f2621c3e31d0530fe08f811b12fd30ee2058420986f14042bc410b821606860d0827e8f371e6c33e4c3389361a32613d08706323eba611c1cf1a41307e13c8bf1034d2e1e5c38f8c8b9b140c2bc45bd8b9a16f437b4c1b8cc63ec260bc40b08ce107a609c4fb0a92135c2bc4c0f825a049c0124c0b80ce30124a1c66112853026021804504fd301611785230389300617f87898b921e225fec5c90d1e424a58acf2d0ad62c525a1c2fd16852fe62f18ef6866b0bac19a46a78baa1a9a5fac6ef0dc2052a5f4c5cf17d1110e18c8f0b0f56110a5f8c2790a0a09f23bac2470ee91bd608786a704fe092c37a4be9821e2f2a5f3c76f0a612f7e13d850313fd2f6e0fc82e497b31ec4379833a97a3042413e4bcb88d23c3a5e3c49d02e11cae2ff829e8ccf1cac3334b7f848e2dfa5e1c49d026205c25e0c48108412eee24f8f109733145c5cc4bb99e2e0cca5dac77b0ee1099e16c826704292c5632e828b1b52127c28f8b149763136c26f8592975f10442fb85bd155d2eae6d488070c721ab25adc31916b6421a5d2cd57039a347a58fc1a5163d2e861bd8d40973f0d9c7e04b9d8286344a5ccc5190d192e562c38aec972309941724b8f80b604ea5c6c22f0a462e2602e81c4970f3c2484349dd865227725c1c5ff05152dfe098829e8bd3046c14445e78bce17a45bdc6b120292dde184833296cf04045b34b7383e608520b5c49f065605aa5b7c6110d192dae817800496cf02540ad421b85f6086c13c4b638326085a4eec5910b1e277258acf110ce905ae0b58b15100d2d7e334827e8f371e6c3d94b5b9e12059a221c4431c9a059a5abc47f07b91c26843870902d12d4e1e78e92969f198c0f982e496970bec0cf85cd04f52d1e0aa82490ed12d0e085909e8d6f168431186b68ea3019c0e145698ea215a259fc30d0e6e0cea353c2fd0d4d2cee7868168966f155410a4b3385f60b64132821282d705ac7a5806304592c6e3908b179e163e2c5764b159b363d2c03381709623047c0a54b0f85b20b2c16f899c96170b64165827a95d729ec08e895e955f092c2d746b78d6e17ca4ffc27b04fa27f602381a693e3229c27149ed8bfa3f9a4f5c249004927962e6865693bb1da412584e293b71d1420f42279f160c54113499f8e5e0a023f8c60f0fe1265e4cb822e83f30efc1e081f8933b3c941724999861a0c244af498f8616263a4cbc0630389263e1848a129287092c172493789a6133c30d49338e6e3e32469cf0d065d21ee00f813a90bf16a42714853877a0ecc02f8f3a901f01740df408f811e07e2406c26105c9201e24f832b0d19200608781608ff7164427147f18c12138a3f7c40d083d1fb60f9855c8f4b11c4213479b8d820cca3cac30d02d11e1e2c7855c8eeb0c8c17247638d820cda3a2c47f07ad1d0617d810f0e7702f40b0473188e2043c213470f833607a237bc1bb09c51bd60cd84e284370b6410d46038bf2180c27146d5832607a2368c1ef04291b261bb8ffc83c30dec0f0413f873a04fa148c381052113de287873a818f0e3406343af8a163742015c4f70055048609083ae838f00b40e346c585f63f8a35ac1cd1c7d19ae0e787408c930c4c77c463b80763872318c505216917d61c990108be700e4226459580ae1d8a2c6c3e70a2608842a9858c8a730be484041e583ca33ea279c06b06d9132e18c8f0b0f56110c0b385db022a1122260c72f0a0606a4231c10d02c1110e18c867a88771264192868887db046c78143a196e22dbc24443539f02059a19dc11d02cd0a3622a84a48517127c195868885070b6416481930429022611780891f6909662ba8f2c847b1a2434283070b060fb40b4423b8bf63dca116c32b1f7d0786287802f09d607847e6845b20a610e20f0c02f1fe105b614682c1051505961f58164827f13ac808862920d9)) (q (ReplayFast.packedGroup 6 0x786027848507b21cbc1eb40cd83c2033481884c5009e0dd42a7864d207d131626281e1019a401a2d9d0430b662ca22dbcfa7165a0e2464944c583c213141c485b386f62c92262c0cd03c2410459441e180ba0dd40f044b98972131464b8377195d13161c58379192512e66378c7306fe31da0d1c04f05c20b3c0d181a90a060862226c6210c4631248358c8683c3013c6b441d9809e020a0eac4ff19c903361ba8fea809f013c1ba8feb0bb9013e0f081d5189a130c2828529098a12e482a81d503b207240668c51009e07647ff404f80d6318c5e9804f20da14dc365862918c2281c62a40cd98a2397c62c802f18c6315431480cd089913160ea8c48897307840ea84b90a0a131225cd05503aa07640eb81c9097216cc2ee84c309ca1cd451d85330ede3cac2db8c48947731ec5f2802f0792013c6f6473580d614a46e287348f1f31646248ff517651cd61f7852900d63ca22eec1e103aa31322dbc02f1c5116ce0ea85b30a0631722d9c1e103aa131662684c38cc619841a38e7e897307640ea90550a12075c25c83ef0cc6198462e850309c60d1c1db8868897312141f7855f07ae14240e486630cc231241e484b90e1e138c1a383b710ad12e624283ef0abe0f5c25c84c3005e0f241a887330e6a3cac3bd878f0ede159462c853718c616cc26284b90cbe12042db8a49147618842ee841f08ce1854633505583aa075c59041e183aa075c0f08b208883198c32e85cd0aee08441e38b0d006a1c0a14ec441053915862b08007099907860ec81e11fff075462c41e1871201440ea81c9189213ac0f0906d1ffe13dc310905d18d50a76330865f0a4e0a7430f46158cc2197c30a44e989d23f3431090548c2b149c30a507d8cc2197c31f907ca1231dbc795907aa103120420f507f86f617ca835c6610cba41aa83ec525087a185283dc4eb072a405a42fc6610cba09c4325885ea0db00bc828506b84e2217a831c65f0b31187619e861ca0bf177c683505d8cba197c81a86a320b712d46574ce58cc619841a38ce4a0af198c24282e308f6322c63783471bd1415662a903518d5414e1e78350a09f198c32f808aa0870e24820c39518dd40fe655903d991e0df45a450358cba197c25986a2a06340c45988c9706fa31da818d031164a0e1c637503186f20e4c594502fa05e31dc1c68caea037406c626502f87220e5c63950298c4e319a810c0ed203b40741c0838d18dd4076649837b18e5406e1c28c54a0332afc55a83f3156140563138c54a02313bc1e4834ca01333cc3658c7ea00f326c63d837d1669401627584e9190d1fce1e484f10fe60ffa6b8c2031ae13ffe275837b1f9903de13280f69ffb40d42124287861a0ba4121832f050e1c824eec65f13b92036190880c9ff30bfc8354ff782362fd47c64fe7805e13c421c419189f20642650c27119413f8e17d8769169e165a7eec05b204d3f567ea8fdd1a913f167e28ed51d7e0e2c76c4fdd9d7e0e4c76c4fd59faa35541be8eca9fab0de41c38d3e9f8b3f1476583771dc93f161ab837f1f893f3e05983de90130f3c01a880920813f1e74e83791d253f1676283791da93efe24a89009c3b38745294995932a0f5a7dec47f083d3ee620f8fb588ee12da7d9c0b5042d3ec62028ff3096d3ebe12187149f571a748444fa98b923e027d2c45f094939161998e450e5137d634e8df48d0f0ca43434fa18a360daa7bccf79094915762b5855c9e6315c42e886769cfb0ba41994e7b8d26390a3c3ce7d072a0e2473d41e180a20782398c5cf0e61191e02a86468b8b0c0c2e244158c5e3f1a18bc1f70f0d00de18b8f30805700dc015425184a210527cdc2df000a157c166821882bf01840af4f999a720e346a84f958032004405f4f87861a0cea7a5c067159d1e76186879c9cff14a42714acd88be11745664e759e9607441ca8e749cfb39f41be8e7e9e973a5c1be8ea09a4f3d2469c8f4b1aa134966938d2306f634927c0c2ff0ced3dce16882c704f53dc62528f87066d3d861258f46877711c41dd4f579eae30827adc0150492042460f480185fa200278bc40f1e2d3bde1258ef69eb30e54760477582a61dd27abcb2103a231627a4cf491d8e0df476b4f519e9234e47a5c37b1a853d261c483951d713d162af80049b23080c1008d909e7313f427f827a954317842f58aa09e4f3c3419a426785f6099a792c2ff214a19da057c0af00493c5e124905e8db7140c36d418d899e0632787c27108493be62eb827a921f1234247848b121d3bde2e18f469d9f117c22a845d15753a0e2108277083d2f462e18bd09cdb0b1c3464b5396a63aa2733c2ed05d60bbc46b4b3b861a2cea406c7f10d1909a6134880c9bd7197c1238dea9cab117c22e89b092f312342458978953312342458a989c3f27ac1724d7f9afe081c70f4e4f8e6e05a2722c71f094921ee00c887a8e131eac78581ef06421c22143c315050d329e2dd8ca699db047422d83151c89032667680c89c9b3e243394e4b88b6391e08e8e4597ea0cea720c40b099538fe2f18a4e95d730fc5754e3d86221c6258ac4fb1e45217e28285d88e773c4442f84888b8b15cc2e286708b57054c58a42538b56094a144c3110511118e180873a816f0c0405b84629c77019c7a24e23893a3fa2221c321088538764e6818914053846767907d1f9e39c462d4df585f2) (ReplayFast.packedGroup 6 0xd8c63980cd17260f8c063873f00b23092063c0550cc6197c1af8f550a12164c64140598cc6197c3c0858d1856320a013c36318e60004066850f004e2e4c27487430ee63094066804f03a231245928f7d00ba3d9c8028c8b089a14ba013c0270a1e0004066804f184a07446248b2500b23df47b3900519161134297876d1f3a3e7c2ca842917ae0a4c3cc402786c631cc02783e107c6320c0928b9280030d8c066804f000231cc0138bb71cb2031c63d850f200a10e45b285330eda3e7427480dd172513a602a83e31fb110e604a8001004e2edc02381a304de31221a6c57718fd009e1b1800103c2198c32e80271b4e31fa013c0cd009e26bc00080c718f6143c066836306ae0edc013834d1916040481c878e869b000426780c718f6139c28780cd0a661db47ce8101009e16545eb8e650f1d009e0638363000231ec066804f0cc619841a68c8b089a009c3ff8fb6804f139c2878c730a661db43bf876f068a320c1f085530b120d6c3fc8026869b198c330834d0a4e138a1a6c04f0ffd031e0008363019a013c27f80c718e6198c33087f509c6145c64183e11351031e27f804f0cc61984063804f09fe188480640c78ffe17744ea400186c6078402780c7069a000408083630f160d3e5e0885f18a10d361e489ba818f0d8c0f086630cba031c081cda7196d031e000810117820004080836303c203340278481084a031c1a68103069e269c23889bc869f013c066834d020610e41f9834e887310e44d8846f135910e6238846d139d0d3e4e3847113510d3623389ae82070334027865f02060d341a789ab08da272c1f989c0869f197c2ef89b508da274c1f989c8869b26fc2ef89b682071414331865d0aee197c66f8fc30109031e2878ff480030d8c0f080cd009e197c240858b1cb2107c4578001006a0f2c4d387f7137e0d3c23884671e5626f44db876f0bbe0d3421c81030a1e031a21cc6630cc2197427f84e30a3215dc042434d819a10e445b81038c2a33aa000c8af009e162c72c8481083e0d8c0f080cd0cba197c08184f500020f244d3834d08e211b4795876f08721a8c67744398a1e1daa000c04f1cb2040c27a80cd0cc6197c27486b104de133c2818e7119be07ec61c84f70ede1dc4795870d087200041488cf320761672274c04f1cb2196c08184510c6e3174066804f0e5e2c342748b748cb7013c67b872f170113d627584f519cd040e0278e5906ae22dc081865b13421cbc27a8cf6820738dc27f80cd009e11ec16b865f05ba12041d887ad136a409c081844f00b20a7c4d58171134625642f58bee93430334027865b0e5e268459c48b789fe033402786630cc2197432f83c9134e1fdc4df847108ce11b427189bd136e14642ef86a31a0d22be2c58363115e32cc71b8c50915f162c1b181e110ca32dc287804f1cb232f427a80cd0a661dbc7959017115622bc59644e9a12213a2457c0e716d922ae01a905290cb198c32e8da68cb713fc331865d0aee2de231bc0e716c1162e24084251782217c5d9436386c611440278a3b06c6114484044af9672074461c43638b16315432d858b06c612bc3fe863718cd1ff632e865f0d45196e635858b8b160d8c32d804b1a0d1876328861c8cb7196c2c5478b8902367230bc6610cbe149c14a86168cb7217c24084250c7e013c1378295056d162e1b1848119ae107c319906a8ac3120421243ad89d61684311852f0ede3cac3c5907b08720d342da856116710d8e1d683628097194402543a18cba197c19e84b50d510d8e1b186630cbe3214681436386c6133c1d083ad19b6162c28a8bc5019a013c32d90050a5e1dbc6358f2b0d623414647907f17911ac60238e328b17217c63543ad8742176c1ab8515019a11ec24083ad18ee1114275858b0bca14bc3b7876d1e563e742ca8be100ce0a4c7b18bbf0be6334c322906a8bcb188c5248cd28b1731541d6cbc500961944066804f075a3d5c23889ae875b01041d68d6087432f146648cef0bca012a1b1c6630cc20e842c584e306c6217c0278bc5019a1ac41d6886886c7013c330866309c6005c0d48363178a1ff445588650d6122ae0668bc50cb621a445783ad0ca22d223fecbc50cb6013c3fe88af054a07123fec04f178a1ff2432c3ad01051ff603686b19eae1ffa2c5cbc50742141432d850309ca1454066858b19be14bc3b68f9d1eaa03945d1458b978a0e84282865b09ca14541a280cd009e154c2c58c7b190e14bc2d0876f0eda13347ce88650ffa16541d68bd71cca3d5a2c5cbc50742141432d80cd0b1611a42338ac48cb718840258cef0c463412025c65d0cbe012a2c5c50509ca0e845e280cd009e197432f858b19de12bc35185e58ca231622c5c5530a2a0d14297876d1f3a1dfc2ca8f550cb61ac42d08bed1752018445585e50b16087c0e148ab957230bc1d68b408cb71454297876f1e56001e0038438874314542ed8bc506ae0d14066804f08f612046648c77088a13ac1d085030a0a333466985530b42188c297876f0eda13347ce88ab0b2a196c7328be0874313ac066804f0cc61214330847b0cba197c24084e316f63334397857707420f1c01a8351116e226c79585df20e92dee2a987b7116e226c2ef85e516f52f1672e83ab210229260278a3b9cb22f02503cbc51cb233da39acab50b0e2b222eec53b09c51316331865d0aed))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198c33084ff0066327c27883c906a21ccc3bd803903f6407c651851709c6215c7d18cab0c9a0ed201cc4ff009e198c3308d1d002e13a2013c00707de078400082e1059e009c27f81d518de2ca40f28033193e08641e4803919462b4c06d80588073198c330851710fe138a013c001004e00e4594405987ca2e5a01cc001009e03346378c9b0066327c614803900a7039c5b4403989d620243bb8ca3024a2e5a019c00707de07844324027800e0fbc0f080270066219459c4027804e00ce020804f0066130c28290808067017c1d38082804f009c1a3800707de0784066804f0cc6198459a8b3d164a139c29083c909c614145a0803300723744025d0610edd00e659a850d168a01ac7b38f57137500ce3118629168a2cc483e8b20804f001c0198b2507920d0c59a850b0abe0fbc0f080cd009e26ec0458f5700ca3d9c0138b45075a2d02019c00707de0784066804f0096139c02980330792202455883a70116036c01c8b710a0a01645c0408b8b060b8416b80e28067160c17082d70066036c07140338abe0b84167821900662d92029c0cd000e0fbc0f084c30a0a014a02cc0df2021014e2408c2507922ac41d3841e8073010402781a703f6139c0038001019a00e482b8b65089a0f341d78bb5203d00e6020804f034e07ec23d83470cc612141718de90a16139c02f8007019a0f2480f877d0ef23d7c3b78f8f1c5237445c280390c4e17945a883a7204d012e0038c7b0792001c1f781e1019a120455883a70986141420f4007809600040278007193613fc09f851d127a32aa003c1d50096316407480068097000402c804b18de413c641404b80b2001c02586630cbe014c081808b1679014e00080ed1651012e003800100a604fc0139081009632aa09fc0011899014e02c800700a6413c1d08d0280a7001c029839f1fd5014e1a38059000e198c33080530a12138c282815f1e5604fc62a415f8a5601b47ab80cd0ede14dc62a862918c5014e295806d1eae014c27380cd02be3cac42c415f8cc6197c09f808b19a104fe2fa815e80b3001c02c813f1841057e0278c4918aa318c3968e59176504fe074813e804f013c72c8026827f000461440df9e5618a43b783ae80b3001c02c80df0207010402f83a303b1037e003805901be3124074c04f08f61204294813d00d6369414a8f531e760e7c22440df800e016402984e70abe0334027880901d2037c5868ca116820d0c28580cd009e0eb48258b4481bf033427388090b06157c02781d10d961dbc79580df019a013c17082cf043218c45c085f316a209bc73840e9819a14ac7ab86cb0ede3cac00380590a16014c02784811fce3fd45898e591fd60e7c20f40df85c20b5c06f80e3845e1b3a02cc05309ce00040668c6f10122da402c86cb0ede3cac0748fe7165101660008053019a139c637880916d207440748b2880a700040298c6f193e013c0818b290db607ec3978b69006a016464d80cd10ca0f1c38187330da638e40718b968207016464d8c29019a198c32f81d102061b2c6428ca2820713ac027872f16d200d40668ff080b3140c26284031cb9014e0ea805300b2337a029c6630cbe022c02984c30a063fac1d184ae80a7014c02c8c7e80a7033402980592011014e0298cf300b3140c26140538ede3cac27580cd009e142c4d7839f0746014c281886508820f1c017835080a7013c6668b390e5a04fc50340078cc619740f0810318a2000464981d51966016465e800b18e613ac066804f027a01ac6d28285052a2f7466085a10a1a001c65d8125185a2e6c029852f0eda1dcc8018fe10bde10a42178371195e0e9c596802f2091001e28685a109d60d0c2a983af0ede3cac00384cc80b3013c72c834e804f217c5e0400b8c4618a46608c5120fa32ba000c3630002009c02c84391966149c65e815f0016013c2b08e7104de31420afc0cd009e1cbc2818c2d03a22cb4628804120721ac40d18cc1069a2ef2005c1fb004e0d8c02c8439196613ac0668cb70b1232ec2a9800b16da0f3c2b488aa801701641b18cb7087232cc2c48cbb0aa600040138527197a13ac2878345019a011461681d1165a314481c8cc10b42188c1d7876f0eda3cac2668f9d0be6002c3db83610b2a3d545de842917ba057c5cd458980b20d8c0008027087232cc2938cbd09d6143c066804f185a07445968c512072148c6608e650c462f742978fed0b29149e61681d1165a3df4628443986c6078427f84c509fe198c33084e9009e005c68e805906c60b8416784810432314471b843880b3016427ac6630cbe3212063c05507c61b2202cc05906c6009c0f086630cc2219467983c9018e338c27f887f09d3147427140c7804e01641b181e110ca33cc1e48357019a013c2958ad315620f8c1db8ba70082031c26781a705c20b3c06d8218818f14ac1b18357019a078455883b7009e11ec2408c611cca40e42278beb1a0210c456c405986c607841f08ad306c607840138357018e0f84066805910ca2ad41db83cb16f213a4267804f05c20b5c02e81c301b608ba274c02707960d8c0f0886516f2013c2408c5d0d6210e66508424869b095435b40c787c2031a02cc3c915a5009e1b181e10cc619740138c7b09fe0d341b18c7300b2320c1f0843880b3016402781248873009c63d80c789fe147433186611126138a02cc02718f6) (ReplayFast.packedGroup 6 0x1a4c2bc8f1100e20d84226c88f07ad0d8622688b2868301345d8865f00460d841a08f4521110d8607b84df09aa15e407b804d1762197c788817b003a0d2444783d706c101365d8868102f603dc026836189be13542bd908906c1013626f8bb10932229c0ec8023093611d418f80f709aa0d1c1a4840307b20f5c0738579076e0134396442f9e22126c23a40f7885e2ec418081510cbe137c26d84e10b2e0ca40f782e50162058440082131e3603dc0d684c0899b1a4c12c442f885e1cbc453442f885e008a1b0c5370ac10d2e17f906486830d241a58419082e1092011c3b9114e123c3e584df09b6164c0bd83b90046229c0ec86810b121ab2011c3b9114e07641b083470696039407680eb02e6008c171849b0bbe1112011c65f068e370476c8d551b2e015404385691d9600bc1a38ed903aa0d04011801d09361a0c09b8ef51c1a1654218873d0f6a419c3ef43618772229c26d84d5068e2ec40ec836109991cb617c8693067d0d861da83610765177e1dc88a703b20d1c011801d06960b8c223861102690766358801d0046076409a87770e861cb434785df0e591dce1748b768bbf128c84b818283b307643a183250bbe423c3f2884b104e187444d47719e1a43222efc68f0eb107663a18023003a1dc434787730046007415285df026e11a40ec4773826a1ddc39647718ee60a9400e8023026a1ddc3b847738e86008c00e8773064a04d43bb874d0e591dde1a3834b093617f422747738046007484781370bbe1dc63a184a30e5a2ff40c1472d8fca1dc4786872c8ee3212c41d855311651cb67c6872d061a20ca3acc48d11651d0e0bd872f891e1f2a156c697063e0bdc156472d9f1a0cec41a472b871234da386c68f04b11c0e196818287d30d641f446b182a61ac237cc32b211d0ab6156833e8d9304140a546b78eba3e92288c0010a211ac632f8bba8cb7062411b8e16829f053c3708725066518de7c3811d17e9089e0f680c3044d18c605983d88c5302cc40046238166058230ec2e9167d168618785a08beb0c140b045f3854241e22f7c2ef167d179605888008ac70bdc2b145df848e0c9439545dd8696175421245a185d233ec67e459d8486178c144458d869215d405a83dc8b170d2c21045898cba15a60a88f108ac7091c150827c8ac31f0c24887cc8aa70bbc5bb4537892a124c443452f855e064c13f44c3801a11b42614527822a176c22544e7893212da1dcc4e7069a0ee426d84d5068e151c2a484070a4d14b624c8691096d149e04083b489ef05440f244e7916612540be87ca87730d1c2668793077113360ea8868898b125c22244c390de12543e0444d90fe158c4084439892e111a1aace811c36081c6bd41e1878e0d520eac1e103aa0dd41a384c30872139c1bf84c5089a13347e344e7898a10e426181e103aa0dd41a3844d1d22133626d84d5099910e60f081d506ea007400b83790716131421c8082899b079c327854c898713141a38fc4889b0d1c2268ebb072e3ada226c38506fe3b0a0f0c44d098a130c0ea81e103ce3a541bb8ea4889b0d1c75c84c303aa1314768838d0899131607681d4898707541ba801d002e020a25cc0e7042d12be1008d9483c30784760837b1dc107861c083771d8d075625781d503c20d1c74f837d1d2912be1a381e107f60dd426a84db0a8e193c7ea43fb9e920e1c1ce83931d750e7e24d8488869f0de41c28d3a869b171c64c4191807606420f0c37509b60d1c64c81e11ea20d346a841e1993207841a3837509b60de41c88d45069b38947ea41e19a7207560ea845d069d076624d839e83ab0d1c81881e103aa0d341bc8387164607621d7c3911a890d360f081d5068e40c41a68b2703b10d360f081d5068e40c437c81d883c30d1c81881e103b20d1c1a68d391a860ddc6a5434d868e0d341c1838f1d710d361a38ec106fa3b420f0c3470df22cba006c1e1068e0d241a5800d085e12cc2538377195232ac244400d83c20d1c1d7834d001a0fbc25a83fb06f232a21d7c1e1068e12e41f784b5075e0de4655434d868e0d241a5834d1f8a12ac24441e1868e0d241a581e107de12bc7e284ad0972003424444af8966129c6478c8d1e2110e60ea83471d6e0e4476981e71d3907560ea83470871113676b81e71d3d11061ca8ba0887310e469a837f1a6d10e61c583791a8107561c981d4885f12c425984a71986331478843fb995a12d466c43afa0b6336a1d6c40307b10e7e1a3834b07f50dc620183de83c30dc425a81e086e33b146398c7106990d8e2598ec486c302042a4434f89be136c26a84e113e10d362568f1085c7117c22a889c850b224c1f9887e83cb197c24c8f1083c3323464781d989563c420eac34707320e1c75b41a38aaa1564117415f899e38aa09fc05d204d040e028802d0eb103a67a083212171038e3c38d2481bf085c4f740cd87ee0fd4569408b89da073427b4059960227342968abe809f240c24a8aca807340548148cd6806730a4620842b1861009e0ac8182800f12cc30e4001800201ac29481d5004e01b400383ef1fd63cec23383bc8003009c036800707de078400080cd009e31bc0198c9b076e00e464f872f16d230a41e581d1134d00e60008c6f0066326c00383ef004e01b41db81e1019a013c1e489a703a230a2019c027000231bc017806d000e0fbc0f080cd009e)) (q (ReplayFast.packedGroup 6 0x143426184f7079227a41018617183113de30b8cc089870e3480e902f20fa330225dc01700020b841678215005630346598203079227a41adc38b000e3322025c48507ae000417082cf042a012c1c6901d072a087459681cd00be0d6c1e7808396da00f40ed808286b70d240ed8992809713c400082a9043a0f244f4820516b2012c0e880e71631012e0258532855313c401d8203218902160008cb71822337c27c81cd071a0d6c32282a90a1a185c042435b8012337c00086630cc2141c1ad842b8a12138a1adc001182213e4154c76b052f12ec3b742959fd631ba149c20516b1061649a89b5133607544d4402b8056005a04ecae91452161c57e405b8e6a2872019c48108f611146188033185a30f41bf83e1156500ae32e865f0c9e0cf43524017802e33bc635802b09860724240851d09ed00ae00b8cef18d63fac655802b191e40f41bb837903ce33146d78cda8057005c6778feb195631ac32f802b0852016c0ee8615136a417c4d8405b8c7a194c683842b19b500ae00b8cef1fd631ac015847b0902394c227805b088d00ae00b8cef18d607744d540179fd632ac1a28c6b000230740c2847b0cbe1204276801719b60e141498d030056341c222842b0c4e2af455d852713560d6c15485850bce29a2015cc6b0002307401581cf20722d22015c2931a063fac655801719b631ac30b83850a1e000460e84ed0c4218cc29a8d050ede1db47ae8f9d005602747aa8bc917e62eb407a829700c204ec2149039185e2d22149cfeb1956005c66d83850a1e31ac0008c1d0cc211ec32f84810a460a4c3d18295207218cc30f8b491a0a10a40e78c2f1fda1d92149c0090cc63fac655801719b6148c1c2852b08f6120468384450856189c55d8ca70ca9005e635801700b718fc30b4017802e2d242938feb19560e242878001183a3ba41c48001183a01440169050802f149c63582e105ae158402d81db05263f7c40780171fa515866838feb195611ec2408bf3089e10c47f58cab18d6076c4d5837b191d149e0008c1d039a311227bcfdb084912ee79584ba822f045c3b744c3988a07240008c1d039604fc5a4444d8816119420f442f80120c8412387a7168e055c7cd8c95037200921fbc31f186502be0e682010acd02ae00480a7015d028e00480ab01450ee66958d31070234b21a3c0090a061e5a171c009013601fa142c0151fa103360668ab083cb0fdc1f98ab483b307640f28d8f079236220f2c3cd079e3b020eccee31b2a0f2c76441d5806e3c247c540f78d82008e1768b76803b1aac3a64009801205e445381730e5d003606b83271e7900262b0884b0fca008c00484f7114e076432f81511e22126c171800d0b2a0a14252875d1e163e1c44d400d8046002427b88a703b2158400687d7108200744354009804615840c183b90012130a00ec65f02a213dc78888a70936117c00e8863094a1bac7c3400d8046197c2b081d5001a229c0c181d902a210ba011c561109607941a38465114e11a42b0845108ce060c00e84a50ece1b04226830f0046123419982e905d6149c3e9402388a2007425287670d82432417782e905d6008c293881a803b0fbc00e80f680470bbc17482eb0a4e2084416882910060fd42cf858d094a2064011875d0b0e1c2440b45279002043c05885dd102911360f283470ac21194453818308ce114442888950fd621cc18683f5094a1d9c360833305de0ba445d8831021e17721a3c56103aa0ee44538183068e21cc2ca848b11150d1e22685610772060c0f285690632162c08783b9114e07541a385270e42162473e881a8b1316542458b95103d149e78587ab1e06149c816444d8ac20ee40c188a703aa1f5c2ca848b0fb50796318844d03ca229c236800d0fad11362b0867d0c621a0c453818309421624226468388da0034431467d8c620794453846f08da0034435825710e507962b084a303c918c62b083b9114e07960c184a10b121d62004c0090d9a07922f9c3271db9177e24c86848b2b100c00e457b85da33f22b4c84b0ac306043a188a68a6f0c6419d84552141135618d84d489c30c7c39644df8162084a26dc6931e6d13561508df289830cf473b419585f20652226c48d11410d8610382011d090d3606e822e8693000410e820318590d061c0839b1a690b3606b8bc280470c3c33e87b10e3e1294228845f069a008a07bc0f710ee0fdc42e40f787e60fd442b407191a63e1a026c2f70be5008e2458882804334fc2708d48802f035c6024009869200241f78017114e00841ec80b30e5d008600b88a7050a002200ec3490c61005e0118bb100120fbc236886909b613541a3846f0a8e04840f240098012130407b8bb1002e0d24010801d09ee01341a080bf080a0f5a026c1e5059a3cb200ec4c1009a0d244ca801c809b0024260906f0eb2229a004c4c1009a03dc5d880230d02002200ec7cb092621fa004c65f08a2007400b80210d623c440a88071089a02fc1b080090d22229c25287670d82212c3f2830d091e0cd43dc444d803a0d2422644c19762197c2af84df0d02130226fc0f709be13542bc857b004614dc1829093083a188a29bc55f176214dc453800503c914de5d886b1009a3dd2270c37b1aad13060028f108683197c24c84df09aa15e41a48f1107ba0d84038404d976203dc32f84df09aa00741a4804d0682) (ReplayFast.packedGroup 6 0xcfc10881fb04aa087c07180e70da9038e1968b89027a0edc26080e304721c2c7ae818b1f0626ba071c0e3135d130629384c11846385a293cc9d1c62074468c451f93661254463450f863a0b742af800503de0bdc4a18043168e03fc04442dd85ee0b74000827b063a0cfc32e865f0302173c351450d8e6e059a285c1f70ab905d60be8a8102ea0c142468a8682eb05ec532850b100228dc174817d150229e40b0817312c20c3459f90c914fa1c843948f0b0e3e3e2c0b3816902ea285408a80c107de0fcc1fa8a7114d6311c1ec8467010a11e45cf450b82fa2a0424580b314e114267868f8a866308cc1984025804a1a220bac1750949141e2098129089113de3068607002d13d60bc8a8102e6123c4764339861e3f9419c857a89e30c14086909e82eb123c476848d150e0c1422f8455150a29f46fa800f02ea29921a3c1ef068d13b60f78f3d068f3c6c1a3821282eb102c2288175150e13a62e3841e82eb05d424a88ec82eb05d42748a888387070c20f417588d205d2274c695091a2a020bac40b05de19941968679061e1aa419984970e42132c0ba896089c70c34261cbf502cd083e24c8689004a1a2a106c20d041e0b9225dc4990b3111ee102809e8857175479940f589ae136426780f487431b6c1ef436f860636c42e28f2d06b715b400b40258a3e3cb42aa8024869317fc21d42d780ca0db2167c5550a42005a154c4971be102362ab808d07890026004880c853b00247924295801227aa149c0091c3d0a460048e4c8477002465341e18012303a018c0090061076e00485bc839b00243fd41c38012172a0dfc0090de9063e00489dc831b00244ce418580122c3a09fc0090fe102260048088822f002411d409b8012026a07fc0090f2d03d600486f681bf002430140a5801242aa045c009214902160048f3e80a70024052404b80123fba01ec0091f1100960048674802f0024271400b80120092003c00b0a56001c000801703d2021401e87510a4603fc32f8f57136a266c7f589a90b0e328c60a866b167900f6005852b000e000400b81e91eae03fc042847b05ae197c16e80f500c605c40c2401780ba03fc04280070016005c7f582d705ba00f407a81c90096039c076800100a62fdc61e8c29185a045c5e740538002037c6518c1516fa32ec029808a81bf000406f821d0d6a2db206fc001090a11ec24080df10b62d6438e80e11715037e27686b516d2037c5aa411789da037e02b829080970214831403da0c60a747f5803d0392038408b8c2100963182029c76f1eba31a2025c00101be1dbc0258f5d180631a402940df80023ba45fd404b80021dbc3b68f5d1f3a3d545c58c6901ce2d3201ec05d03863f7c01e80ed05c20b3c0008213090a19741ec818d0096037a07fc0ff00163fac81040ff80163fac2d9408589ea04fc00082cf000e002c7f5852b05c20b5c11780e11eae039406e85b704262644610808501fd04fe003800b0a56000417082d703d2202c00486610cc606c4271865f1e3d045e286850b1a0103d6336829f037d00e607a8ffa802f04fc00580071fd6005c6248039189a045c0e68c20822f13b408b8fcc8073198423d865f090218843d18038827f001c0058feb203500ce3608b76802f00045fd400b8016005c0198017000e1974330818f027e42020c7c0090cc6198416782dd1e7213a209fc6411969020e27d8578809700040258bf716ba081c61c40338c9a40d2015c51d03be2e22005cc59000f001c1d08016800f13d400b802b001604fc0008c35185a2fdc61e808318520f840c789a9039e2c7481c80070065063e0008bf709da07240ed829100a22c72041cc3d186a142c09f80830392076c58e8c2500022fdc8488ee8810701ac279847b0902395c7b38082827f3fac61a8c2d070230a2081c1db1ac103fe000821d181a2c646018b59182a07441b7408584022dd4586866b16d1020e00384488097000402582931821012e101820116f1002e0158001001630346598c7b09f2012c0fd8083166a0e3c0e581031fd6326a041c2e1059e00040738212809700ac0058c7b1966005c1ad802b0016005c0258007000230340e58b35039204fc5e0404b8056002c63d8001181a13e401d804b002e198c330865d0902001c041857f078e18ec39c86bb031e095420f86450bb1020e24090b28017012c0008085043a31cc27c81cd09ea32ec14a8001043a073427a8cbb01fe142c639901d072a2cb402f800b18d2020a005c001043a13e401d86630cba1bec7ae8f5f0ede14c40058cbd0a0207842bf40ff800208740e68c7300760b8416781fb04261d6c7ae876f0d960e5407f8b2c810b005c042838d0cba2b1c00b865f067a1254354829782fa240214ac2970d9502160008bff010a08045b2829501ce2c9214ac001052a2ffa042c00117fe021459282958cd60a52042c2e1059e0004042821301ff002401e82dd0902076c09f805d1fbe03fc0524085855227ba025c02b002e012c63d80850553001c817408580022ffc63f820305c20b3c10a89ee809712141eb802b002e000404284f10096141c21584bb0986087465e834900760734154875b203a3d740058be6898712ec1e4838d156112ee00082e1059e08546068cb304060f244fa442b8012198c330842a8097005c0158085090a0f5c00082e1059e085432284bb0096))) (q (q (ReplayFast.packedGroup 6 0x21c2331c1790fc619ac2ec84610cc61a1420284150966125c176830d066614343908115023620e420586150996184445a4615892e1852342c17f10f917662ec88ac8cdb175478c45d98bb21a5c342817d0d32105434d866d0f911a6630988988d2f05f434b84950f911a5e34284510d2e125c25b869b11611a5e0ae886708b22262342c17f080a21f2336c495116119ae0be87c88ccf11442328663913205e430987e28cab157c2d885ca8c27198c7bf8f8682bb05742ecc1790fc5057630985d902ba11b4203852d0cd9184e0ae846d0c26101c2964613861a101c2ec815d08da05f43e7865502ce3e3419d8115107e228c24b84b71fd2184c2498889182e19a4780803c8cab17640be87cf05da1dc22ecc15d0bb21a7c424815d0bb21a6c23688ad095a05f43e486750af6112c44c45d9880e11b425b8497063217643738f0b067622622ecc17d02fe21f43e4846d02ba12dc0c082590bb20bb417a880482ff05f424987c882bb101c458866b08da057425b847708f2126424a84910ca90576342815d023a22c424a866682bb22c424a87c90cd611b463c868511620c6424a8491096e11dc23c86990de61ec47f2817f02ba1a5c42146998f8a057443c46978c3a2204398881c8d0b1054335c66b116119d67c3845b0dde1d4c331466b830219ac24a867502fa1f3c177846d095a2cfc3e2840b09961a0e39084c08cfb02046894679821e209233ac49502fa1ef2335c4950cf219d40be866a8ceb1264236817d061a0bbc59f850d0f8a045408d8fe90c221eea336c181109d19ae3de86990f9d048e2f1831102460d4a333c17d0f89198e1a2811d08651956444815d0f9d193e2e180168c9b117c7b8464598ea17544cf463f8c7e3b341be8eda8c7f0e541c48ebe84433c2c3d582208c7b0ba40828bb902b518ee2b5801686c336441b045df8d2a177a31ac5190c6a151a020c1d7008118ce0f281a68b4f169c33942278b0e089a318c5fd100d18ae1758d748c4f14247b4461785f637aa273c32909cd185620584650891180e1938530832f065c36845ff847617a60428bca85370a6c14c82e48bcf093484545dd85de199a2ecc47908ee0f645b384208b970c1433b4015802a004409d4041808235822dec15500a63e6a2dbc7210af513b619081ef0372197418184ed00a6055466e44ed8606197419081ef1f363dac276456f893617f434783290d11118e6ec81411a5d0d861b08d7c817b02f4231820d8aea3c6472c821683cb000410640cd83ca03321a7c387069d11061c68440855311941544507893a141a01cc04300710616169818487a705d447643498d2a0d22046c3d301190bc62b787ec84130bc4104428f86420a3a2d9c2e91ab116be1888bd88b2b092c5e84269800209a2170c3110bd1061617081848b1b126c7bb850b09ed162e24d84f70d1116261fa84a48aff126c012c2f9063e009226dc24f0b5d0096349802509b515a6347800e8acf0c7c34b908e857f0afc5bb4561831615763568e428a9b12344eb4535881e1082107c691041d14ce18185751e9d14c632e8dac8a4f0ca417244df8602137a110cc6d0442421a28fc2431bdd143e13982b489cf126434544e58d2a139a260c2ef2191112e7208720885f355470681411bcd105624b8465096d0eee22d8636877311a420f42dd8e420cd216dc3330f4218aa141c3130e323e320aec42102ba0f6213cc46f096d09de13b82791bc20e3c6ee427986fa0e0c6ef42779a1e34341bb8d1084cb100425b4211818636e20d2c5c71795062e24d8cfe82af18d42a4412196760cda071c13f1edd026e0aa81570015018e16e831d05ee0cfc10f81fb03de2d1c071806302a6120c16d847d02a23e6c64a827904fa02240c9809b085e17b402e806b082a2c7c6328181016a03ac033844f024206940c589b9134a2bac4e183f10bc62f346b78be28317122c24788c8824326dc4e089cb07e60692031c063016a0b7418e81ef03163c1c0cf8063168e0114044818f0b0604843d38177042209941f9897515ca2e1c538426595e629e45c3897c84230b74031831d168e038c07380eb00a6019c0d2cdfd1bae0504696418b80c60c740f782f71286038c108827f0a02037407fc0ff045d048603180e3063a0bdc19f8121031608445af418b98ea0486031831d05ba1da412087a705ee2d1c0f7833f02423c1c141819f008a02242c1818f0316403435086350c9a05dc029806b00ce112c5828aeb16b625fc38a895e831707bc0908f07033e018c16e831d168e0114044818f05ee0cfc0c581810d46039c075805300d60eea0c5c06301ba0c740f782dd0f4e1da4031812105060604602805d00d605ec07581a5031623344e841a59586125447f418b9cea0ee2090c063016a038c031821104fe140418e857701ba068a031c2dd0f4e0c743b481ef05ee3c54109819d00c60a540688c0480c70bdc0f7831d12860d1c03187ae81c707bc16e82f7063a038c5998f9b05c9038e05a831d03de038c78382f705ba0994172809b00ba064c13b8b6b090610bc0cf8043168e02240ae818101d6148c09e841f0316119c234854d02422c7c28f418b827a062c23a900d076d062e18e82f7067e11c432681210316069480c8b2a81c703ac0714239869e34d20c5c9b3091a26b2071c31d05ee143c27d84cf09ca0b742af80050f4e) (ReplayFast.packedGroup 6 0x2b920d5c0c315e5062e2f380a282cb0b1c3b282c70f32126c24581ab0bfa1234205818b08d204542228ad506ae030c0b241ab8f161e64163848b061a123448781ab15ce08cc37c89f905d202c44008a46858f122c24086b7058e288a35bc48b09021e2c3cc830d08be1be425282eb05d20bb43ae89d91412236478583ed0f02283a240c2c709161e2c35b89f50466120235bc78b0f32122c35b830d09360c0c538848115c22dbc11a86f913760ba43bc8a428d6f3e3478586b715c11e6607b8797891625d2163c68f211e0b1c2b44793891a26223c0c151064a126c5b7865f0f011de60c981b50ef103de07b878f82e6243a37cc45f1c8903de0b980f709161be424788d88df3123c4838911006e1ec438f84a508be0ee448640f7891605cc37c878b15c21a8422f84a5121629c407b87668f17122c54a4781848e148c7f1433185d60cc2240c64d15c106ae246848b0c9a2b9a022c1ab008e01142fa439f89020e7a3bfc4671fd1073e0e78e268ef31de42cb473d802e0d6c39e477d83a2072c73745a78cba41bc2d3835a8ef307cc59b4777893619fc227426984d2084a1cfc65f073d1dc627d8cc68c174004305476f89362dba305c73d0b2d136e20884da8bcf04ac2f344db8c16136a3b6c4cf1cc1120e24184808dfb055437e476b83262c2c78a47698432140c10944818902366c1724765891a122c512475b8486041412e439d873a0e4469b423d818608f20c7c49b0ada15cc0c784f71eed0bc633f82f08eb3175c20f4751881611140348fe885e30bc427b4743839a163239ac48d091e23e221ec43d0e69180e0f786028df31a3c37c47419e161a0a39ec1f30431149e32f81ef0a4d1cd64038e6b04591a2e0c780888ab7156c6cf409981321a2a099c1330256002a317c235066d1806300862f06dd1a362e48f188c87190c328827c800300045c843c3812642741e1868c8e57426c220872b1d6d14ee29d853f002d18be2fb862f0e691cde7578e03028a34ca31fc41108911326264841e804318fc010473586b6172a398c01f082639ca397c6ab21251cb61b383b48bc317843cf8ef08e3b064c78a82170cd22c2a38cc40108da0ed2343c303001d045e08b86868bf70bb417488e2849b093400545c58d1e17141b78db1039a17ec34346cb881e1b2a38ac48f091624221adc57306b51bae200846d13b519863308f6a8d730c34375406d80da1ae2385c30d06162512384c4b11aa91bee25a84b11d9504ee5a387a702751bde247891a8deb123c48e46eb86122572373cf4b09a91b96181820e8da338f47c646b585fe157c33486b481f703ec36846db8b0e1e6a36ac30f05d600dc1198f048da3019c09d46cd861a08cc7938f8a8d97041c21046b58502061c64845258156411a1b9c52506e51a86308813102fd159e30884d480db159c247806c8cdf00f433746998b9e158a1b9cf3b06e601941164697849e1f42346c6010bee005a33cc15f200119d6339866f059215c42b5813f01c63d1c0e6466b864a1824346461388222aba0bfc8070816127c11686a10891057624e80a502e102e60f981f11ce501b60ae806d114902a605480b9001501b60bf848d00da22c422a845d08a2171c3098c171131184e6b588608bb3100c1a1cfbd07b105fe456845f00db159c246806d0ace1f240bf8343113e0c1434c87dd0632122c43c817b0c462114087882305d239f43cd87210e523c2c38f8c6d094a0f9444643438f9205ec458806d0ace1f242ec88490cd619d41f783430c26305c44883f510cd19d625287670d822e5433c466b861e19ac24584a50ece138c3608e7d103919ae18781010916138c40e82e91cfa1e6c39087251e161eac370902d0296176c08a887507ca0fd463688550fb2119c71145d98f920c143118567091621f2036c06d0acf057445244e3821e10aa036c48b10fa1a5c20587c90ace05fc2ec867502f60c1432e81511e6201b424d8489077e13dc335884907820c143118085020202cc20584e3022a1124227841d00be01942e583d101dd1ac624d840b0656029440381711c461a8622784671cd5198e2ba8f1a80db1f2433187c90ace05fc2ec86970cea05ec4278305061a02cc3118801020220bc1748e7d029e1c84394806d1e161c7c0b484a501820fbc0774675891622e4442817b109a057433a855d107919d618486751cfa0ccc41582eb0e82204a33ac7211e163e3433a469982e61f2234bc17f113117662ec815d091a225a2ecc48d0bb11a16195861116fd17660ae88a90bb205740bd884705de1994186850d0236157441b45678f9205fc0ae86850d2e1a64350848d112e159c42346a1913e159c426469991620574246889702ba05cc3f08699022a062a34cc30d05de143234bc7c90d0a22e40ae848d11511a1684b868f11690ee620585c70771033e06980cf001505fe3e4817302fe04743f14613883a3f3c3348eca868b15d46b1417f82fe0d14219848d09161f2430987570dca19d40a581010d0a05cc3ec4685860a188a33ac1730fcd19ae0b987e28ccf127c01246138c261f240bd884882ff05743e3815d0bb20574309817e8c97192c32886728cc705cc3f445d982e61f820bfc17b108d05760ae8181109105762ec817f02ba198c42a866702f205f420287d50f7e0c3433a82ed06662184390849708161254265886d0a5a)) (q (ReplayFast.packedGroup 6 0x2f7a330c9830c6f28ac0ea8aec8c67124c490457d860613b406e80d50afa3c6c33081bb06b518162ce874d14a517ae86483330616251a2f4c2a304f5179e17f820e87d30fc41f444119e26097a168c2d10821099e1338ca48aef0c0c2b984fd0ced122e7618ee1072635321f9c2bb0aee0ae211ccd2707f608e21a9c3bd0a360ed2066c5fd0bbd00ce29880cd0f3e0fcc3c083530916028c2f3845517fa05cc2f485eb0c0a200405887a10bc60c4421a893b0eae0bac019460588aa25941888a968bd7297c4ad8b3f0c6e0bac080876313c5179e5368a9302e60c244b8893305d6200405889f28adf178c08f84551dfe1b0c39040cd86a614c424580a30bce03340b9856f0d1e05dc14585db0e2a18cc24788e711e6047c3b990af0b3515be2f38531019a05cc24f83530916028c2b785eb0c661a0c121860506121dcc24787210d4e2432302c48f11e503362f383530a62122c0518139019a0c140bd86970d1e181422a85e91c1a192c701469789160d4c051860508aa17a434b8a3312a20c4452246978d2e1e8c30e8e7d12b625dc3aac72104861a9e38b8bf88d2f259452f859d152d18165368971147e2a4c08d82e90a1903361a980a30916128c06685eb08aa1de431986051fee1a0e24788e68c67123c4704605820a239c2ce890c8bd7123c48445e78f1e179a2f4c11f023a256a2f3c3f30916028c0bd8ad9091a25e454c861d148d15be012853189162b941a9848b01462b6453881a588aa06921a9c79f0f020fcc1a9817309162a54271848b12ea1874521450f8baa32021a9c48b01462b62188c3110bc60d4a0d2c649023e069227ac1f500150bf618182fc82170cac0a9865f02150bf61238b4f05f9138e123810f10021a9c151863289ab0c142b4448386ea35ca1f6c2af0ed50f0e17d87888217035c085822c873f1a4c3a6430183e20c0217ec24705460bf2180c2470baa0c04140419f8326067a180c11102120784067822c833f197c17d877503e20c941238153169e067c0ce813f03c2201c092822c85fb1b140da808a858713d473e412b848e0c8c0a9853103e20bec5a7812a8537123c4954263846e06b4467424d854a32020edc1731319070e174823703123244161825a834b17ac3aa418f89aa0a140338acf183d04ee22a8cf882570a942e48b4b18fa037c0f08df28217019c09d40f78946007207ac07701dd03366fa81828147033407b80a313da102c23481c281470c0407b83f302e603343cb848b014603d44fd82eb021503d624583f30f2e033418080f517d2063a07ac48b07e61e5c07b81730602033412680a381ea0c1432e8151081611a42e381a51f0a1a5c083815f2166061408681b9053617a405183c281eb2b940b9897501ea0e7c3cc8b948217042c4bd893314e9042e187830d12f503d6302832102a20bf415280f5048e2ebc13181b91836005c09581db17e2042c005827b03ea00021cfc173148e25440b08682860303dc1f98173019a0e7c2b789ed0b1e0c021cfc0f707e61e5c24585e7016e0e7c174848b07e603345f48a42873f1e8c19987211e160e7c126c1751aea25d20c7c2eb05d2277a066c3f302e61e5c1f98781091603dc25180cd0f3e2b8422f818f049a0bac17484e313bd09363d183330e423c2c1268974873f29d41f6897a831f0c1432e815103de02c416382190bea15b4287849b0652065c0c7839f09ee1bf424183c51eee006409a87770efe301a287c0b10bea1aac397850f083a3aba3d0c9f705d61e823d1c309061a256a3d0c97714e61d961868932819b1e5c1f9848b01ee1e7c05b87a113ea0bac572849b0c222b843d180cd12ea1d9428647a385d61be418689748f4303dc1f9879f016e1e5c24589f505d633f43cc89748f3f122c2f3479982c21c823cbc48b0f022a521f9c48b07e51e2e0b2833286971a741a54781891605ec1f94769833207a2345c48d1251162e18281510ede08a46f5441188221f42155c2ab1961110e19e84428aef0c847dd4301860202c478d8577058f0c040f780b10ed10436086810701a20354005424d9f1a05d20c5d06f02be0b1a05bc32102a207bc2768531016e034406a824c82c30c8469082cb03ea06e4042818b02c1098e1528262832f0ca424d908d0b1e162c34486070b2219740f78303031e0d6c0cb8d78831f0c0c19481ef168e063c0028f9b0abe02b478386770112067c2e081cc831f0ca40f7818f1ace3c1c056819f0d150d5e1188fca81ef0d5c24580f7091a2b8c2bf8ae486af122c510848b01ee0d5c0bb89748ef3123c45e45d7891e230a0d0c5d7022206823adc07b01dd191622e896c83cb09ec2af800503c9178624788de86270c4c2f0463385fe191221ec5030c650bce21f843c84eb0bcc3ad400184ea000214cc2991c751a5e2fc86968a1b0c342864767870636ca3b1c0b10be91ade185830d129513d6185830f061a253a0b2c30909e903de2458ad30d6e122c0b280f714422b8c3a08f8a8d6f122c35b8ad284431d743b382210ec51d9608a877e8d6f122c0b280f7061a28841f98f8b1e161c842718e7d148503de24580f712e9179e2468ae281ef03dc0b983f3891e242a07bc0f702e60fcc240c48f1229089611283e504450b1e17f808b0ce5059607b8a9507e62a7207bc0f70916288207bc16501ee0b1c3cb835783aa122c56942c78916) (ReplayFast.packedGroup 6 0x1c9438b87130dc2062c08d851f05c22c04312814a84470ba42088332841308240e9820a841318dc104420b8c662b6a104c20900460c0c2b48b0484132b6c2c58aa516020824105822309262372111ca5302c60ba428484931225082601180b10bea04041dd8af502a20c34104849b1c861dbc308840b215a165c2908777088a045422884c28417058c5688a410bd6287a104ca57145a0ba43ab41fd81a2429a0e1c8c10b5e248a04ac11f012905fe52a859f14ad032605583de804705fc5828023154a07f40e180c900462a9412382a10a1d070e0bf8b0500462a940e181fd950205dc4c18df5032b167c58040c980462a940ca80c91502294c0bf8b05004607f455240c980462a9418d82091c3a27345298a0302fe2c1417c865d02f605dc4908983020a0c647258af520e6082c5158223067e032433990890a0216fc14781bb0309088e4e68621067a110c38890850b62305c02c858c841708c4113420980462a94529817f160a070c54081fd8b5e05dc4c141c380462a940bf8b0502ee260c0d6863682ff008c552817f032b37d4580417f80462a94349874d0c4205fc5018023154a05ec49082f514a638742708177056e260c73d810515ea0474725845b0582052c371825a82ff008c552831f0d260be4153819502ee2a0458089830c0a15fc57a416d88ae3bea0adc5d518ea3cc40a488071cb60bfc2d585d518ea3cc40a480d7022d05267478f610399045e103822d05fe201c3c18116801307dc004414188e2176204ac10508b62c442f186c30db901160828dda804f1dac53d86ed0e2609d2011ca03008a009c04a898302e624845408b05065a050452980230e421eac3a686490d560ee457a4141950205cc4908b050486052418782eb0af618f439081fd097d02560138a81008a280c3158b04804f0114582830f012a009c501814101ae05cc5768bc312422bd419c8b01035a273411b83350e461c0438985c7049a273450182eb0cca294c70e810504b6070c12f824509de16d43c6879b0ef616142b2414193061c0c2718140808b025450182eb004e2b6c0188b01008a2a043b2898301ae05cc1168921022a056c529820715ea178c0b6415b85d62ddc39087230e4a1c5c38986e10b35052618482eb065e056c3914045804e2b6c04a8aed00622c04022898301ae05cc5e1822d12422bd408a812d024e116c055850b07be31d42018a53157e106436440459406011411b89cd035a0252098c3170cea15ac2b885bf039a038a022c30d004e2b6c04a803114060bac19787211e160cec57a82070c22294c14f8044812b02545768b0514561b54501409582622a045018a2b03da1c5418582eb004e2b6c32e85b91306054c0b9849f12420cc439087230e4a1c5c380815b0dc2294c17f8c0118ea1d347988b010abe15ac0a4820b15ea02543c884f707820f440bf81eb014904c65018a2b02622bb436a8b0482630b744c18a2b0e2a280c0138adb02e6127c5c183310446082409842239602248419886a115ea116c39286e10e421c140f6830b14a61b2408a822d0182088a2dccb1b06610b765018a2b0e2a0c2c16e8b171455166e13a859b0c4a1b2220cc6dd06b2374a14ec0dd01ca0a4c0f5c5d502223ff20a4cb1117f2040412086b48013142c7c0829d0ba61644004413f88b216e2098c2ff0cba127c0a98deb03f2023c09881271e6231d42b58017027e201c29083231732175409680ab022a07ac2d582470e461c9438086e10d6a040420c81490bb217043c38ab6811f07e4116808f01ba03942b583da8b831c9437087230e02197424f815305fe37ac0fc81eb0b56091c5c18323022a04b409380ab18ea1754798856b027e1ad400b8807020210645cc8521029605242ec87870b73116c560424d848e09320adc1050486056a14fc30d065e1c84785872306420cb4082815b0482059c08a829f035a0aea2c6c54f1c610c5e18b86750cde17442c880e28a17127c2b58571027e002414581cd0cd241da104c6d90cd5081e103856b0ae21d0c27b85c10c25081e7c08317053a174c2c8858c83ff174420f415b8e261ba40ad825b04ba081c0ff8208859341dc0e641179e620ca432e850b045e0b6416f81b1031a00f4206842480630ca43478ce9022e00c416485b9039a142c00b45b98d1e16e47bd411789ae164408b413f8ad615c409f41218186048232ac22905c9009e319802703a705cc4c1402794060bac01384d5160a074c6ba8a8083a7074c0134227844e2bb20e9c305140605042e48fa9048e0a9432d855f04f628ac0c3871503da0cc43598c9082830c3450182eb14a639f428687230e4e1c0438986ff0ec606b44e68e1d046e074c0a081c30caa097a3b1c2eb0ec5196e12385c9054a06b46404027804e162e4c181730c65009e013830d14062a0417589328317058c509850914ed009e013832d078e162c3558a0315da2c1452986d505fe091c2498a2b12420c840a88c1b0315162e013830d14062bb452982eb06662cfc249872115ea2484785858b1f1628aa013c32d02c6009c32d82e9061a0ccc3908f0b1f1a0f4a3b5cf8d14f5196e249876b008b09541968a03124201140d682bb0cb62732022c30520e201123b5c2e90ec728ac3abc1630a122bb238ac233140517ae17485098a1217aa353c92503aa244a34bc2d90d07092c07f46778cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x158c63e827b02121b9c0d981b500160b8c1e084a10e7502a610d8961034a262a03cc80101522d0c087880105ee1d3463a85d51e620cf42b583d504fe069c0df842708ea09b403c421b891a0e7c4c4420d8bca060a105c101062a391a0b4c19702d2123c0bd891a83f324ac0ea891482d3065c0f5819f03f205ec0b480c3090105a618a81690de61ec42478037125507e60bd848d03f1082622f892683f3126c012816a83e325f42c3898a83d7065c047817b0bad0796246848f1189075e24686f4838725b41fa897c836f123457d41a992d208cc49f419f941a065c0bd85e08337047422f831080f314f403c83b6832f023c01986291ee906561b98dcb100d05fe24788f4825703b41ef40f783363be2069c451083d033e2f1811f086902ee2c38a9c806f00dc48a408f811e123c0bb817311e902c62428bda811f123c047817311c902960698c88811f023c247817311bd023e0588033091e04ac052845f0cda0bfc07b81730656054c092864d066e0fbc39286e10176091c6f5808f03f204540968127029602ac08083db03d617541409013054610f205dc3d30ade246a052c0f7091e05cc196812b019e049432683ef05fe127c195865f02a6175463a8f310f2210ac60b80bb0ad60f0408882f309ee029207bc12b065a188407b40b1816200cc095866d02fd033e78c80b50aea2d8c0cb85d305fe16ac1e1849f0656033c17882b9032a201a0cbc0b50419065605a857505fe086c0ce85330c1607c429080a482ff04ac0bf81730317123c493417f85fe172434786711b5216ac33c416b891e24a209fc48d160d04ae247848d02e624a2092c23311a903960938f16819f2f0c3b786850546049205dc49f0cbe054c3c883c1077e102c3ac84f70d621d4428381110a4902c605880bb065a128c06786ab04b200ca067c68d006502f61e98649123502ee05d848f02e6235436a8914816302c405dc48f02e624aa05bc5cf081e04243218422814b0574052844f0826033a058c0b1091e05cc246892d0f3e02d448b80370f661b0431788d10b9e0fb2058c173091e02dc058892a816f123446b40b18daa123457840a18bf23352038c30d00e102561ec83bf07be30dc2ec4047808e016602c839d091501661c58397073234ea023cf991a9501160348136804f01f403b800a8047008c013857518ea01640bb8023004e016412c833d0046009c02c8303016a15d478d84cd056216640bd8095008e011405888c0808f008c1818059004e02d42ba8f1b099a0ac42cc8fab1f6605ec78c841b008e0d1420e858108060f747f58479088e028475640959496282c4a981d514ad016601180270aea0c0c7c28023004e0164355825880b3008c013857518ea02ec04a849f0656008c013853303e63c6418180b50aea3c6c12c868f007a2e6405b82bb1cee358c20180588177025401180270aea02ec29981f1060602d478d80bd01ca08b40f0816a817b008c1a28026814304fc0508af6812b008c0138095017a060a04ac023004e02d478c853303e607c401e81830bea06dc042402780460c0c32e8027012a054c09581ef0be60c9c3018943068e2d1c0298523035e0d6c1338f80825702540bb80270e9a008c04a81730316009c0ca812b016e0ee40bf868f012a05cc5528eff0e421eac105864915e90656013874d032a1aac0b58094832b008c18180270d5602540cf865d06021dd20c5c023004e0c0c32e819303161724157852f16163dcc37e81968317009c3a68023004e02540c5816b0d55062e0a9832305f90256013874d012a062c34e869313062a040ca8b04832f1d3463a85d50e3a1b14029824b036e0d6a0c5c023004e091c04a82a106360c0c2ea81e518e902de5528a2b046a2732058c6a711b902560c180270bca008a013c0b102ee37d4058802303160c0c0d48027146a29544a9859f14ae1a4c0cb8a4f0bc60a24120802508fa149a013c027035202c40bd8095044e082204ac8eb03862492013c1a90316008c058817b0d26065c0eb802712be261404a897e804f009c2498adc804f041405b859d0da23fdc312802683af248c47588c10b3a24620d4c0b103160c7401181ef0af9062e0588df514a606a4058817b031605dc0eb822796022a042d7849312e5062e0c580b102f6082e492820989262b7a0ebc1c311d5062e058817b02ee15fc0c541a9816205dc33081a91609074e0088112835302c40bd81771cf6062e4908a53020a124c56e8a1f12e633b456b40b1954a02c4105417f91d602de2498a6e8163062c0bf8023016217d40f784df008e0b1c0d48173016e0c0c78d81d314a6008c05881ef09be061c2fa810105d2090c12d8713197d074e2e2899903de28d44af8a8305d20ccc30e81b10e4229ec1ad8d210c020b420bfc023031607bc26f818702e602dc4cc80b10bea040415a81d303ae1cbc2d8822302fe254a0ebc023016217d40f784df008e0b1c0d480b702e60544181865d03620ca429385a70dfa094c0868f3d0d02075c14c80ef08121dfc61f85b31c0238fc52a41d382a20c0c51a82e90666088c39185b10e261cbc12d82410a4d062e5528a530416089c1048023016217d4080817305d2263c73e87230e26062c28f85b121261a3c0e987570461062e0c5895e846328b46ba8a12844f082c0e98023041202c42fa810105d2263c73e87210e46) (ReplayFast.packedGroup 6 0x9cc854400d839a0fda003c03304aa0134006803304aa013400380d7002a08b402482a5064e0abc6058177094600741148baa8057349c11c83fb069e0eba00ac00700920abc1528255009a045c06b8327209a00ac00a86530a3a394c2a5817108ee1d6200ac255009a001c02482a5064e045c06b904d0056173c00a810304aa01340038049054a0c9c08b80d7209a00ac2518177003a1aa42e78015055e054c03c83ef011604a4065806681170984137843d0e8a109203cc255009a001c02482a5022e413401584a302ee007435482af00f203ac76a8d4f1d0e3b9c1c481d100cd01e6024800704aa01341528327022e035c2518177003a1aa42e78015055e054c03c81290a9901e6130826f087a316a00ac111002a312c212402b88e2100c1d9802b076900760038049055e0a9412a804d01ae173c19382ff0e9a31d4798856b0c9602dc31c8f1d003a3bdc0de801680cf04fc4d5404984aa0134003811701ae173c19384a301ee039403c822d10f6012419385cf01ae03dc0d7800b081e0424212404984aa013460582cb1eb6019c0244079864e173c06b80f701ca022c08b81770d5201e406982d9049203ec0b881af08f2002c055809281a70c9c2e780d701ee039408b80d302121e9413f827d059608bc72e80f281a7035c0d780d2800303fc00040e581ae03940dc80d38216002a03cc0d30be60b64165807881a7034c079408b864e173c06b80f702a6197417f874d18ea3cc405b869701160b9407fc1f5035e002a07bc111034203dc0ad8425081a03fa08bc469017a045a079cdd50cad01e64ff80f300f2279205bc249016d056e0888c0918b505267728e0b085a3b5209fc9a3034a26d2096c185132d04a6094877d174904a674681cf1a51045e06b8327178e04bc094815d021702ac087407b80f61da207bc2d9059631f2079cf3913fd034e28b8b151aba37542c9865907563c02065c3f51389022e0d3867716161a0a024cc05003a0b6463e40299d0e310c6db401d89ea3012004c2d901ee0612003c255009a035c0b98255009a002400e800708520c9c014822d02e241340d686190e9a022c0198327001a0122045c429094604b2014c255009a002400e80a3000e10a40d6874d0116197c6d4828b02d2042c2c785910c36170c01984290c3616a449b85db02de128c0a9802901a61cec62b80f3083e11d41db852b0196399c0b282db027d032e554849511e9022e019800708520954026801d094600240d686190e9a058c006802901161154826821f1b823bd476c809f00aa14540658fd70e7e3f141af408b835a186477b832708ea020482683b70106068c78040838a7a150c00b401d84aa013406b801d045a002472d828a803b095402680d7006609540268327010605c423c80070852022c0bb8009001a00a400e82cb022d04b676784751c1a3b642188ef4803b3c5c2148327001a00a40b88477209a054c251801d048e306c09685792166012423a412d8372032200ec4790572007416c8117845e3c7c79183d6803b00745ef8ff2803b00747f94083810600ca062cc7d0342193a041c08b0012001c2148255009a0c9c006802901060b2c11780670a46301473281270156043c07781e102560e8401f801d04fd020e12a804d000e10a4004808b001a00a41938153209a0314123812d024e306c06480ab003a173404180ef1fba0a02014c4a3080611d401440c584aa0134003842902ee003415c801510f63d6c033800a81171d34004c03304aa013406b8255009a128c0bb86ad0d5600240d682ff000e10a41938153045a03ec60d808b1f0215c40a48116811706c4045400984aa013406b8255009a128c0bb86ab093e1ab417f87fd000e10a40a980c5057200241f940c589461aac11686ad0baa31d43368c810a1603ea003c177000d028e17b82aa8053035c1938163043e03ac07684031fd63b3c76c80291b82365c7458d5509a2135c0d185471de63f24777400d864e054c0f782fb001a02d44a18346803b068c61b400782e6007400381b68107043c1ec83df077e30dc2bc8ffd09f6044408483b703c22e3a024c40308f23fcc1ec80e70346020c1db400784aa013406b832702a612740518bc7025e04a4055810f02ba02f412a804d014602ac027810f087e01243ad8006809f07bc17d8cf0800f02ac02780070f22032408883bf186e3cca027c02707be304c1db404988a2028c25186ad07de03b420184a5000e1d843c881110d7a0f4479980490b6209c40cc854f0042013c3168dbb1b0e39e475a8ea31f9234ca04fcdc11db20f8c7724029878e100c7678dc11db2015407580ed1b2e3a2c6aa80870052031436b86af013e11ec1008ef30b9a39a200ec0330946007417f8255009a035c2d5815b045905a60348194821f07d447e40bd8816317a03cc4d3099e187a026c16908aa065c0cf808f009a07ac03c820b0d3101e618a833b0de61ec4247848d009a0d2c156842902f602f4498404d8066115417b804d091a123c03c82a10416404c2ea8629125101e602684290272123c24680330852128c78b80a90e9a1a4c087866d00f1043e18a833b0de61ec42478429017a23c40cd892e815305ec477819b1259013601984a3043602a4087866d0099043e054821b006610a4251810f009b1a8c026410f8542091c17b865d18ea17547988c810ad6)) (q (ReplayFast.packedGroup 6 0x240c580330012001c32f815102e60c1405986231e62002c1748049140a261c577861d0eca1b3457c8175145e0c943b78655049e1d0a024c2e9020215d478c86630b621adc10b8e7d030e1042005c0670013001c004803302e6002c02480a50dee018c233848f122a0fd448040a585d2123c37c891b0d420592024c0070012002c174803302e6123c067804907de02940b283d30eaa1e2a052c0d7015208b2024c173019e035c11681150852117c01984a30df2114c0b28761014a049c37080ab0296040402440a9814a142c09380c880c7127c0a9865f08161e440ff83bf09ee201c8158fbd0a4200f2005c00902e600940bf4009894600940c1800700660094182862309e2041c07f82e9015203d4004800d0c9a018c03c81090015003605983ef03860eb41e081031301002600383050066188c07f80f501520ba408384f10166003403c810d0016042400481c282131be418480a7837205d2006c03301660094031864d066e070c4a487210e460eb41858747014e24fc0ba8325058a090400640f585d2040422f80331e320d142d883ef0df203d425240a9815203fe07f802512d103fe0038033060a188c0808f310166117c7fb80ff020e0c1479884f102a2009432f8a9f0936102c3c883bf078213dc0058751083a172c84981750ede04cc83b82cf0eed03fe22f8ff70066009409d811d1c961b7436f86e1057a0b0418a8f0b0e8e1c4c3b0825d216e114c2d880af086610d41d683e30bb611e45308a1705923dda07ac75f05821c4c6f740a985d200cc00380b3060a188c080845f061a02a437c814f018203ae1f788fa81130eb41e0810280cf00945534007891a019c00381db004a001c55682e9094618743b280eb15fd001e033817301fe03d417480670066009425180890aba001c37c83ef00f20422003c30d000d022604482e90df20fbc019849b02a2197c3c883c1021302dc081d0a908ce1b2c013872d01090226186808881ff019c07dc17301ea262430e8afa81eb009455440eb8aba2a2a071cf75004b03ac01980250936038c018869302f605dc247891b124e230c0cd80f481ef123452d40f582620f4a079c48f11c9038e075866701d6009424d848f02f6246c6fa80eb0f021a4c17c8f2d0ae215ac12c848f01d605ec34982f911be230c49388d5122a0c540cd8f8b01860f4c37882a701c61c1c467858306ad03ae246848f02f624a2072c5b12109000e070800281a70eb423883bf04763ef2067c48f0d16033c047848f11be00cc33388f5061639f439087290e0a1c7c146891507de0d1401088d503da0892067c48f122a023c24780cf02ee23d2067c2e9091e24ac36d88de8093142c1ef8049080611d205ac0b50aea0c0c78d40cb880619f2062c0c512d6095c55640c58c3a16844c640bd83e22522057c0af153902de57883f5158d02c61fa8a1c815f0fd454840a9861a393a053c45b019d01662288058809f02b4027404d84aa0132051c1550e61026e1b0821c812b0b2c690408b811635fc1028d708117398c2578e8881130c2c4a6407b860a41bc2b5829080eb2b2455a81d51439018e0d4894880932d5c2104021824a237a00ac03711bd003624380b0800f0c244b14001894609540268007000200cc10682fb03de0c7403180b51f3609a2000c0330c52019c019862900020d2c0038f74800300cc000800704aa013425186290306028c00a854f001a11447678e55017a102c7418d610251003612a804d0002128c00386290306028c00a854f001a087c010813908ea38347458eef0092355407080e701da0e8400180af1b2d012674581d120b20e247f58ed88043095402680010946001c31481830146003418e874d004203845c681f701ce2e2426785790255008612a804d002a000425180070c52060c051800d063a0bdc19f840b0a9e04f40248011004204a40d3850504de3cca024c13d0a9e07142678021025227f478740218a9e00844d74015800e09540268001094618a40c1800d063a0bdc19f80150e9a123c24681d701520792006c32105ee0a8419f4009880603d2000c62909461ff40038255009a060c0008009001a0cf40d68247063a0bdc03c8f5b0116182430781b9015601fc00581a1031900362518255009a001c31481830002091c19e86a3035a143a004c247067a0c7417b807901961dbc2b380490b1e031409940018946001c314818304aa013403c800108a20024767813908063c5c013904d0769002619e831d05ee1ff420580cb0eb2003403a800880f307d406883c1014e024a000c00701a6095402684a30c52060c17b831d067a04e4000839f03ca123424781d711de048c49640019e2e1ff43518c750baa02dc2af850f18fa09f413d8005000101d602480890a8d0026024831d05ee01ec03c80e100ea039c04d810f0526002c2ca800881130124103831d0806305c23390a90b86025405e8109039a061404440d384aa013425180070c52060c17b831d067a032c1038067891a05aa006c04900ce3bdc00640cb8ffa1a8c63a85d50abe001405b850f18fa09f4172810901fd02de63a855f000a3cc416c869701a2035414e408b848e0bdc0c7407985ee0ca403d870f035e026c03c824b052a07340fe407980920ca40c682e50c0e08a41fb4067865219fc303812c8093164430683f6803b3c042c94015982e) (ReplayFast.packedGroup 6 0x47408f8960809b1254033404980ea3e2c03c4023871e02aa00ac07b002a05e44aa4015802a008c0264015809223940118a39061a058c03d801508a212c40578a51023a0cec37786e10ea611bc2368a59147a0ce452e814d016228dc09c82b50bc637f41c18436816301ec21d85db02da2932057c07b002a12c420a401580f600545288415080a012447284931485005602488e5004628e4186833b1e161c8400a857b14b900560118a39061a01ec19d86f10d7e126425b8407080a28f45218a4d07d200542c184e71419008e0c0807a8003000401140ab80021fca054c0010c8d029e0008f2e814b00041fc409d80022c0a04ac00107fd024e00083fc811f000457a40898002260a042c001154901ee0008a5280f300045764075800228aa036c00115b5019e000892080c70004540405b80022c1202cc001157d01360008a5302fa000451c8a5311ca0bb459f90c914a21c8424b84650816132c24a8a5d0d22296a024c00102fa294a004c6110011009e0498026808b10841da840f0089011e27d8784806f1a6c25b403388e6101c272403189fe2f52012c06d0e9d00567c5835907e2030c1f5400d808e0164006848b071e3b1a006c39b1eb1002e34d836e800f02ec50d40018002123c00688e5091e009424780070016115400685c708ba00dc60b89008017001c247800d0411001e2478031001a001c0bb88c2800f00540188007006600340058049034a013402d832701ae2f1c08a85b30e69016e006848d11890136006848d12390126006848d11dd00ce019800d00160f4c12181a5006e012419380d7178e045418985b3077223da01bc00d123500c600a800d000e123c018848d11de06947fb8f8d123a040478590a90eba245c2c489048063001c00a80311bea00341e9859f124d00562478015004b00343454015802a0094019c1770091009601b8033002a0be4798800b016a001c00681ad009a1c443ae84a511aa246c467891507ea0094480404d8632197419087ab1a4219ec16c82df03ee176c0dd818d007a41da01bc01502ee001c00a8df5006e012600688c2806f003412b8926802b00dc005800d002a0b3448d40378066002c05a8007001a012400a80d7035a384401b82e9172a1e6c394871f094a2354467891503120f946d18db50ca236aa024c00d006e16844934037801a23d2018c00d1f2100560068f74800f123c003892b001b0054006800101ed0056006800102e62554018800b0002003400a803705d635d451b80070a6201e405985f50372021201bc0070a6202d44f04031800e00340008a5c802b00040bd8a39001b00340b980370f25003601b8015000e14c40b9804d085200c40068049172a1ca438f8645094901360038531001601e405985f5010a05cc01b804913023ebc0534037802a0ba43b28175000e14c400a82e921921c8401b830d0016393c0608c47064206e404280950c4500de00a82e90a1a04543b2861d000e14c401b8063151211a40188feb206500de00385310166002c00a82e9061a393c0608c4721921ca438f861d065a128c355806300622b3424684a5016e01ec2fa81bd010900560bd8014804b42a460b810101c900562468173002a00dc55480070a6202cc01285f502020134018896900b61174548405b9fee05d2026c0070a62259c53182831fee2a8422e85c702822a3a00ac037000e14c40058015155202cc03c830509e23cc42fa85c71f0a02142b580df20ee005c54f846902660da48194015800e14c400584a30d5600545544037804a3ebc01b817312ae095c0268a66806f05cc012803712d2013600385310a6e2aa405985c7028202ba01bc025000e14c400584a30d56031400ac1bb00f5002e033800b011e016c01b8b95091e013439087ab002900de50d800b02ee016c005808f009a123c01b87b30d822e5447a406782ee002a031c00715f9016e003829b009b05cc005c04d0016175a026c04d0016255402d800b000e018c0bd896880c70ba405e879a80b7002c024c0071315002e24780490016237a024c00b0092067c019800702f6018c033803100ea0ba416187290f361c7c003805b08ba12940588a2680eb05ec50d406782f6067c0038a1905d202743cd4063833e187450d40498016001c518400b891a123c005800703f1002e00581d5009a00cc024806315d200c45268af1006602cc2fa8101062a001c17482211c9e01d4060845d029e03ac252406383aa013430e8a4c809307540bd80330092018c01880bb015e2a34843845d1ef1018e0bd8a9a809305ec08e80bb16b5002e0bd804d000e002c52e8315000e0ba40d58e4e806302cc2018088804b05ec005c007155500260998448800f000400380f7000e03cc0198009000e293400580b513c20bac0188a5902b205cc4aa830d167e14343b286f914a204541e983f5093618443bf8a3c8017001c0128a388013001c047804d12aa001c02680f7001600240268007033e27843668a4c801700cc0268007033e1c3452c8a4d08be3e2c785875d094a0fbc1a24009800e00940268a38800f123c246800b000e00cc01880091251002e00580330012001c02480cf1235012624f81530cbe17f4318879108d20efc0e0902a8017038c004c48d0066001c26a80fb0bfa126c0a8865f08161e442348445077e0f043a885ff010a14847368622800f))) (q (q (ReplayFast.packedGroup 6 0x12b400380e70606197420580a70156086200cc0190001008600084b7092e096400cc18100ea05f405a400780ea000400c8179001a15dc01e8007084e30ec21085351f6a19a401080010032001c21381810baa14d461d817900ea05f4077805300f20114034803704ee005408280a280f300640038075001a15dc01e81dd00b301e42318143028a342a010c0010302030406e871b042e078c0104007803201d40068577007a0774003404b8b7e1fba01ec0b70019001e00080190096001c006857700ea05f4181808d007a137426b85470e7a428c0568cb8807b0034047841f0b7e00f4041851b00b200da047c40d01f2020c061408d98ea17540c986c50ada107c06185ad0199001e0258101003200342bb800102f214b41a280750606197424b8415089a102c0558fc10c2a1a7c2d885d50b7e029c28d8e190c6a33d40418215043203141b3818701ba16f402984ed215a1bf418380150446001c50d8a9d042225a2025c04b068a0004181865d092e113420580ab0baa029c01c82188097000400c817900ea05f41818acf050a04e40348581076a1754123808f0bd2012a00cc0010606197400c80ef0966129c79686730abe023400284168033006406a80d100020d1403a846d1fd601c42bb854709ae0f1425385bd00020c0c32e8417019d0066000846508da0b5c0008303003216f40bc865d01b2024425984a701ad00660388577000211b403a854709ae0d14181865d00320f1406e84b3094e3e6c06bc4170ce5033e2598672819b020c0f44021804201e2064c1810001031618181e3010615b45b94075a01e0002006c00d077a00da025c0370a9e0032010c00102fa028c05d80210236047453e804b018a2bf478585b6804300044c0898700ea0084025898a818b04746368afc817725a408e8a9e816b01b424980a2815f0f345a940ab889a19a420a408f832606742a78fdf00e102261aa80891ada080c6c5408984020814724407b816236041e48d8280e30edc055803680cf00ac01b4059817602d41bf83831a5d00de01b809d152100de0448037015e016406284990d221d3403383ef143a05e400a896d156a0ba4038807b047a032455c406780b20224062869100ce00dc20a817902fa2404176832f0e423c2c55c833b12d9022601b80af158e2874047896d0c4e2ad2033c30b00cd00de02c80370111019e0578059061a05e44a04037815e00dc02c8a1d159208cc34889ef02fa0964033408982fa022448040af80b205f402c80af080a019a064c61114d502be02c817d120203140578691011102be02c80c5093202bc13c8ac4815f03141948059015e28f42f38088815f0314194805909321a242ed80af020a1b441dd8a6b1c862ae2062c037159102be047896c806f016414b8059006e2b140108ab9092e15ec39084650816132c0bc896c80430ce40104037815e2b1c01b8058815f01640be8fbe811f05e402c4089892a2b1a01bc46f0d36426448085c7092600dc2028fb8810b125c25b406792020196249806c80c7125c024405b82f20122026c0651b95012603380af009a02140b9804900b61c82024c0af0092154c031405b8092018c0448f0b1f190126057805b00ce02bc04780010d520124044408f811e019c042408f815e0bbc0628089011e0454286408f818a0224057800105de0cb459f8561011d0316057805b82e60132024c08505de058c59f90c90306023c3908e4300b63c2c0b08048818740940f4409d8302019e0008067092a0272033c18102f6019a05ec3cb1f1e1ea404a40bb9d3e37ec0a28d2a817315c431d40b78a920d4c2a740b59bfa34b40a28ea48167353c1f18d08800f001c55540ab81561cac220834081633a6475483cb1b0902ae39580ab071e0ddc6a240ab9a760e0c75d40a785be02e2051c8f5124e02c448d406d80da00dc0c08a94806f01b401b80a305da119405a8ad88147028c485403780da00dc05340a382fa01b201bc06d01462b945698037080e02cc56c849701562b8405b80ba81572b4c0368037080e02cc56c840b09d205f40558ae281672ac408e8f8706b211643778753086500de0518ae500da05e44ba80b302fa242c05b8ae1006e125457140b7867215ec2258ad8816701b4187849715b23e1c37987b11fca2b843a08ae30d36171c7dc40a782f225d2051c06d014e101c05140a780da126425b80a702fa02ae24a890a814701b405980ab15c22ac4230840b0932028c00c8011001229c405b806b1f8102de184840b022a04bc4ba8efd0985028e03680b30932028c7e082a90c2205e42058f430841028e24c865f180e3d4c3b784d70c1a028c40381350c2902ce05980b6817705f448540b395b201b41a48a71023e13940bc840702722ac40598ad306b2116470340b795b2008417680b5816a2cfc4ba40b582f201b204cc49905a607bc0f980991d6502ce1b58f930a42177a058c621004302c40108001011217bc04e4021816200841e980b3016a05f446140b58bc63e1c78582890e420afa059c17d124d0086058817d124e230c1868f871e161bcc39087b11fca24ac01084c112510086192820f0dca0b9c46a807104c60082058c17902e6019a057c0010139003e34d800e8157102c24b86950bfa033484782a90a420b5420f90ad047501ee08d828680f334546ff81471b8d00767a6801c80eb) (ReplayFast.packedGroup 6 0x48c01f8033013a002c2c18027020202b40478b08804f2aa408080fe8017145c0058047024600fc2a28027009a01f483484c909710136091803f006e009c07d8123007e151401b841f0bda01148264027824600fc28b853f08fe102c207840d002e07cc013804d00a601ac23f8037081e009c07d404d806e03bc02680fa804f039c0708026812302fc7ca8f64811f1254248891080f334fc01e8ecc80e7382c05e8e0e80bb023c704404580c6045c086401d8a420072020c0eb008203ac0488045017a3b6a020c14100f23b9a001c0ed01d6027401b8123023a0324001874d057602dc0794003823a048c01b809d01da03240758109016a0f7c1ec847f021601748138425024a010400183bf078e30dc0fd8091032203e4039409182823afc0488ecc8223048c2a7410b806e03b4075811d015503b608480eb006e049408e82d701da03ba084c125023a13cc06480e7006e01c207cc255057501ee03d806c80f301e476a40b5824a048c04e8101016903b602f80748193048c08e854e816f02dc02280bd1d4102de74b80911d2102b607c879a812f025c474403f9fd600dc01880190a3a077c056854b007e332a056c05d2089029e07c833280cf094426d8134806f031401b81111fd603b4033403781da0444062810b0212029c01b8feb1f8100de0888e21006d029e7d08036812f047c08d88be811f38140228e0a811b1474044407582660db200cc019011900c605680b7015a00c469c80451a8500c6056809701863ae200cc0190062029a00cc075011e006475d40759d8601d476940a7811a029c0648eb6811b02347608eb901223b1a046c08d1da201e4770408d808a02f476b4049811a01220a6c6eb009100de01b8048816302c402440fb81f6012206bc0d70091052e1328048828f3ed40244085810a012204cc099009100ce01980488017002c024414186c6012209fc4e5009104ee30a804882671054024413186920122097c4bb009104b62268048825714b402441299f620122093c539009104962328048824711bc024411d88da012208bc46b0091044e24c80488223101c024410f88020122086c4b70091042e25a8048821312ac02440df81be057a083c4a7009100b662985f1005904161f085130115040e2628048820305f402440f7885e03dc5ce8d1681ef051c0a28dc881d712cc02440e38e320122044c54f0112151a068c0e706e1022e04580d0816f02dc04780191a6902ae05780e2811b10041d884b701ce11e479a40739d623a6c03c8ea2805b00b40e580728113022405585431fd6077c0ee808c81c703ac762408d9d263a740468d2c815703b402484b10a863fac25a803781ee038c05580371d7d03de38486fb011a3b62062c4b1009102b60568ec11a6e02ac75b40ad815a00dc0468ed0815b350403a8d4a811313ec2a18049020201b404483c9015a079c08140ad80920f241f7810301ce01ea044c1050a86040403683ef09fa15040848089015a039c07b40ad81ce02b2044c4ff09f607643b88089018a2812056c049020e02b2084c543009204140ef84b3015d04162a184cf09fa0412056c049096634e405680c5089a2be2080c4fb09fe13f42a18541099e04041f7804907be039c0848019004601140858feb015d042e07384b31fd6350a084c04907de0f7c0738fb30212348c68d8d3f040612cc50280c51a71042602483ef07be039c0828107812e02dc05784b31d7104160828048820313ec1f7804907be13f42a184cf01ce0404082c44d06d5040e00c80c31ab612cc6a941018202011404b8d3c82033af40618d4681ff124424a88f281f711cc1da40b18d363382057c0af008a025c69f40af9a92030c75f407b816202bc03d40f985da0bac46a40f781ee3b2c77280c31aa903de07b8ec5016e34fa07bc019006e353a07acb3b0f3903ce7538e9300f23a72075cd4f011a3b52072c4eb006a08fa04dc51307c2026a071cd3f00ea352206fc0070ed9026e04d80d081b301541f1808b019d035e7da843881373eb4049408b9f5a0292027c24705f63e6c0f7804f1ace0c8421e82128113026c045808f011101ce1ba8072814b0dd4052409586ea0252049c375012503561ba835081a30dd41af40cf86ea0d7201bc393006d03361ca803681930e4401b40c588c200da061c38f006d02f61c68036816f0e6401b40ad88b200da055c387006d029e1c28036812f0e0c01b4091870200da047c37f006d02361be803680f30dec01b407586f200da022c377006d00f61cd803680630e5c01b400989360022015c38d0179008e0178022800703b400140218a3a00c2000cff90001006e00d81d280330e2c01b4013892a275a008c5f70c7d003e28c8156800f001c0768001000e101c01b817d0026003c00c84b50e9a3f541b68d77003600440898058801f000400384b10002125c00384070606003c205841f008a3fac01b84450aa200aa009c001000e0c0c04b8001000e12ac01085d500320004003840502fa1974210803d0abe15b40028489078a004c034c01f022500f60008007060600f2022c001000e1014181865d0ae6141479682150952029a010c00700020c0c010803d896a3cb2010c0210cd21a1a010c6690b4a0d6c064874d056a06d415d4019800212c4003c075000205f40c080070966096423280b4800f0d1400c80210002)) (q (ReplayFast.packedGroup 6 0x2e080805b118600160328003800602740058aa9092a000c04e810111e9000e002801b0abe040402d8009006e230c08e800b12520bbc006813f019624ac4678d75000602841e9400d820224a402d88c3013a028c09685b10bba1302002c00b001a044c32f82ed0036157c002805b092a26241868b3f0f3a2bec390812d0f223c2c280855702ce13dc08a813a801b00341768495003a2cfc57d400d801a039c00b400d8012006404e86a5019600340018012801b002400c811700c6027402d803709a600c400683670d4a003c008864100cd005e0048019022e006c04e803701021a941d6847f002e0ecc1b280d28017006c0048037023a012c05c83530016039c33485d8803b002408e8037003a0d0c073801e803b002408e801b00b600dc00f80811272000c00e85bb0086214a00fc009209a038a00dc009023a00dc004837101ce00341a981290e8a3c04080814d084219047b680830b86168c01c801b0276428a00ec4d90006037a00bc11709f60ea40078102801300fc07580088017005c01b814700b600a400b803f003a012401b83a901ce002c011806d004200ba005c037002e00fc00e83a901ae3b940a4800b15d1007601b802d002f00dc00e803300120ec401b801d1dce3b146628cc3002e045c03e80770102016c0738107026e364c00f80fd007a0f3c24483c7212a3baa00ec0e7002e009c0048117076201dc02d80e1026e00ac078805507c602a47668d99006a0f2c043801d004a029200bc0e1004e005c00483b100fa01dc040803701ce01fc01d8ee71d8a36fc6c9803d078e0f3c77580410e720392020c0371dce3a1c35d8c69043a140c06f8510807b021c01a84eb006e3a1c06a87330e721b4c35d8e3908f631a40fd8eeb2106087201dc05700560f8c0548ecd1b3200d41e5808701b200740528119004b131c012402b9b86357c0158dbc804f00241d383b1006e3b5475f8edb0056009a019c0e11b7d00a60148420805f3b546c683cb1d7d00a60998dcc804300fc00b8057085a002c0498fad019d002e06b805b0042002c4c04021813a035c00b805b0175002e00b81450052050c08d80d70202002400580811a9e03bc6a480c107c2309c07a810d0226247a005c02901ae040404e800b1986353c6628eab1bca3b540708dbf07ce3bb401085fb05760acc3cd813115f900a607380dd01663522005c30d01ae040402d8009013a00a401785fb06661c84785879501820f8c1f280ef1d463b7c016804900160162014c30d05d60ccc3908f0b0f2a03041f1802901de3a8c6c68de3040200b471b8e50805f005c019802f140100ce00b8033007628644f381d51f362a8c04c8616807700ec46d88cb046a048201dc70b05da1d24514403394c6025c35c874b142100be003804f012e125453f4023801200b4765802301ae005c07380e100b601246cb809f079625ba016c02307660022013c0e71b19008e00483a3010a4132010c26b04550026004802100be00dc03a4009807e048c01b808d0011008601f80c50042008c066803d1d89008e6a780bd1a7d00860118d4f015e008c0108d568047008c0138ee68047008c013c0210155008e0618078802f005c01b8e0a802f005c702402182663e8200ec055005d005e0138033078e00ec6fc80491a2e005c2a2801d074a3824028802d004237da00bc03b004e00cc0248d170046384c1f780171c2a38bc0268e34802f009c019803b0092345c00c8017209a382201dc02707de030c02e84bd1a2d005e02880170065009e0138e0f00563592017c3e30115009e07383ef00e6383c68b8027005e0f1c7cb87a9012900ce0138033007e039c6b2803b075200ac707403b804e039c6b280e11b42031c7044033804e0fbc0198073097a0172019c3a70762382470780a91b4200ac06d8d64804f345c061802f0046384c00e8123022e00cc1d280271c120724037809b1c5e3852019c3ef209a01c2013c3a51c121d9c70a8027008d00766fc8d17005e030c1f7800d01ee1cdc71b8df7038e13e40e58d6501ba368424186c71e5600ea00cc063022e052a004c0410031000e03480030012038a00bc3c70209000e0e4803700c2002400b80030765005e0e48017022200fa00bc033006e039c1ec83bf0a76072480640098a520022001c1c900050026034801706e2072403580b901a60eb41e0847f021e0724826813d022e0034022801d00fa0022022c10f008a1dbc04e86a480d7146c1d68371077e14ec6e7401780d201ec034801701ce043c006401780d20e9428d84bd021e072404480171e0215642aa806b0d9e03a41a6408989fa13ec0a6407b822e4132034c1c900c3000c01f405983ce0aea029c037009b048c09f4031876a00c201dc23f007600bc68f404389a6313a019c4fb01a1009e013800b000e40dc0ee8517024e3db47c082ba804f010c01b851700160224019811702563c8402685170016022401b8033022e016c0958007004e38b40774027822e0404013805920163e547e9902302690136003903718e900ce003903718ea04040194043806e001c81b80e700f500ce28b800b0112047401980430102333a021c03700b604ac0038059050a04e4021809101dd010e005865d0ab60374030871b1e4201fc2078489035a04ba019c007206e00dc03d8027808601a405f400b804e002c81b80b0804f) (q (ReplayFast.packedGroup 2 0x1b400080a3022e001c09584911251001e000800502020274051892b0012045c03188f500160c3401b813308161a9426580070e42029a000c00b000a040404e88f5061a048c000801500a624ac0068063089639f2006c101000a027447a8001002a0ba40058b3f12350006001800502020004494849100d9) (ReplayFast.packedGroup 0 0x5000602740808009006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30604 : (runProg 6 (evenMask 217) (s30604,get4 s30604 0) p30604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h46 h56 h64 h72 h76 h80 h83 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s30604 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4316,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,(R (R Z5495 u56 56) u120 120),Z1107,Z1107⟩,⟨Z2067,Z6366,Z2067,Z2067⟩,⟨Z3033,(R Z7351 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R u72 Z186 72),Z4611,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1358,(R (R Z5698 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2323 109),(R Z6554 u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3245,(R Z7655 u88 88),Z3245,Z3245⟩⟩,⟨⟨Z459,(R (R Z5153 u56 56) u120 120),Z459,Z459⟩,⟨(R u93 Z1534 93),(R (R Z5863 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z6696,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3528⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5299 u56 56) u120 120),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1824,Z6092,Z1824,Z1824⟩,⟨(R Z2786 u120 120),(R (R Z6982 u28 28) u98 98),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4440 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,(R (R Z5555 u56 56) u120 120),Z1158,Z1158⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u110 110),(R (R Z6452 u28 28) u88 88),(R (R u106 (R Z2184 u98 98) 106) u110 110),(R (R u106 (R Z2184 u98 98) 106) u110 110)⟩,⟨Z3052,(R Z7506 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R Z273 u8 8),Z4688,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1440,Z5740,Z1440,Z1440⟩,⟨(R Z2433 u103 103),Z6586,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3309,(R Z7699 u28 28),Z3309,Z3309⟩⟩,⟨⟨Z525,(R (R Z5183 u56 56) u120 120),Z525,Z525⟩,⟨(R u93 Z1590 93),(R Z5988 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2613 113),(R (R Z6818 u28 28) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3614⟩,⟨⟨Z929,(R (R Z5336 u56 56) u120 120),Z929,Z929⟩,⟨Z1850,Z6150,Z1850,Z1850⟩,⟨(R u49 Z2895 49),(R Z7067 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4516,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,Z5620,Z1254,Z1254⟩,⟨Z2225,(R Z6488 u88 88),Z2225,Z2225⟩,⟨Z3089,(R (R Z7530 u64 64) u98 98),Z3089,Z3089⟩⟩,⟨⟨Z300,Z5068,Z300,Z300⟩,⟨(R u29 Z1473 29),Z5780,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2494 49),Z6624,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3339,(R Z7741 u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z567 12),Z5225,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1659,Z6020,Z1659,Z1659⟩,⟨Z2669,Z6848,Z2669,Z2669⟩,Z3647⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R Z5391 u103 103),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R u109 Z1906 109),Z6210,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2979,(R Z7157 u64 64),Z2979,Z2979⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4567,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1335,(R Z5655 u103 103),Z1335,Z1335⟩,⟨(R u12 Z2262 12),(R Z6520 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7546,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5118,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1497 93),(R (R Z5811 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),Z6658,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,Z7797,Z3434,Z3434⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z5254 u56 56) u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1789,(R Z6060 u28 28),Z1789,Z1789⟩,⟨Z2742,Z6903,Z2742,Z2742⟩,Z3760⟩,⟨⟨Z1029,(R (R Z5439 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1983,Z6268,Z1983,Z1983⟩,⟨Z3006,Z7257,Z3006,Z3006⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4333,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1117,Z5512,Z1117,Z1117⟩,⟨(R (R Z2077 u103 103) u120 120),Z6374,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3038,(R Z7369 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u65 Z221 65),Z4619,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1383 u28 28),(R (R Z5704 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6562 u98 98),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3260,(R Z7668 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u106 Z495 106),Z5159,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1554 29),(R (R Z5871 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,(R Z6747 u64 64),Z2575,Z2575⟩,Z3542⟩,⟨⟨Z894,(R (R Z5308 u56 56) u120 120),Z894,Z894⟩,⟨Z1828,Z6114,Z1828,Z1828⟩,⟨(R Z2808 u56 56),(R Z6994 u98 98),(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u83 Z1187 83),(R (R Z5573 u56 56) u120 120),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z2189,(R Z6460 u88 88),Z2189,Z2189⟩,⟨Z3066,(R (R Z7512 u28 28) u98 98),Z3066,Z3066⟩⟩,⟨⟨Z282,Z4707,Z282,Z282⟩,⟨Z1448,(R (R Z5748 u56 56) u120 120),Z1448,Z1448⟩,⟨Z2469,(R Z6598 u64 64),Z2469,Z2469⟩,⟨(R Z3314 u120 120),(R Z7707 u28 28),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z551,(R (R Z5188 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1594 93),Z5996,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u83 Z2617 83) 113),(R (R Z6828 u64 64) u88 88),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3618⟩,⟨⟨(R Z933 u81 81),(R Z5374 u103 103),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1854,Z6160,Z1854,Z1854⟩,⟨(R u113 Z2933 113),Z7087,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3875⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4539 u56 56) u120 120),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u93 Z1286 93),Z5624,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,(R (R Z6496 u28 28) u98 98),Z2238,Z2238⟩,⟨Z3093,Z7534,Z3093,Z3093⟩⟩,⟨⟨(R Z323 u8 8),Z5079,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1485 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2501 49),Z6632,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3353,(R Z7749 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z5231 u56 56) u120 120),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6028 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2676 u120 120),(R Z6855 u64 64),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3689⟩,⟨⟨Z989,(R Z5396 u103 103),Z989,Z989⟩,⟨Z1936,(R Z6232 u64 64),Z1936,Z1936⟩,⟨Z2985,(R Z7187 u64 64),Z2985,Z2985⟩,(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4576 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1344,Z5666,Z1344,Z1344⟩,⟨(R u106 Z2271 106),(R (R Z6530 u28 28) u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3195,(R Z7551 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u72 Z392 72),Z5132,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1501 29),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),Z6666,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7810,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z5264 u56 56) u120 120),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1811,Z6068,Z1811,Z1811⟩,⟨(R Z2757 u56 56),(R Z6948 u28 28),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3765⟩,⟨⟨(R Z1041 u88 88),Z5464,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1998 u37 37) u47 47),Z6278,(R (R Z1998 u37 37) u47 47),(R (R Z1998 u37 37) u47 47)⟩,⟨Z3017,Z7285,Z3017,Z3017⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4356 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z5526,Z1140,Z1140⟩,⟨(R u109 Z2121 109),Z6384,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3044,Z7390,Z3044,Z3044⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u83 Z1391 83),(R (R Z5713 u56 56) u120 120),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6570,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3293,(R (R Z7688 u28 28) u98 98),Z3293,Z3293⟩⟩,⟨⟨(R u106 Z505 106),Z5164,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1565 29),Z5962,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2586 49),Z6756,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3563⟩,⟨⟨Z908,Z5317,Z908,Z908⟩,⟨Z1832,(R Z6130 u98 98),Z1832,Z1832⟩,⟨Z2831,Z7011,Z2831,Z2831⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4468,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1202,(R (R Z5583 u56 56) u120 120),Z1202,Z1202⟩,⟨Z2209,(R Z6468 u88 88),Z2209,Z2209⟩,⟨Z3080,(R Z7516 u28 28),Z3080,Z3080⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4715 u56 56) u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1457,(R (R Z5757 u56 56) u120 120),Z1457,Z1457⟩,⟨(R u80 Z2479 80),Z6606,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3318,(R (R Z7722 u28 28) u64 64),Z3318,Z3318⟩⟩,⟨⟨Z557,Z5192,Z557,Z557⟩,⟨(R (R Z1628 u28 28) u64 64),Z6004,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2650 u56 56),(R Z6833 u28 28),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3633⟩,⟨⟨(R u83 Z969 83),Z5379,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1864,(R Z6190 u28 28),Z1864,Z1864⟩,⟨Z2946,Z7092,Z2946,Z2946⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4552,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1299 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,(R Z6504 u28 28),Z2242,Z2242⟩,⟨Z3097,(R Z7538 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u72 Z329 72),Z5086,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1489 93),(R Z5791 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),Z6640,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,Z7769,Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5238,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1735,Z6036,Z1735,Z1735⟩,⟨(R Z2680 u120 120),Z6863,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3716⟩,⟨⟨Z1008,Z5410,Z1008,Z1008⟩,⟨Z1953,(R Z6250 u28 28),Z1953,Z1953⟩,⟨(R u106 Z2989 106),Z7206,(R u106 Z2989 106),(R u106 Z2989 106)⟩,Z4196⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4587,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1348,(R (R Z5676 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u106 Z2282 106),(R Z6538 u98 98),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3206,Z7559,Z3206,Z3206⟩⟩,⟨⟨Z406,Z5137,Z406,Z406⟩,⟨(R u29 Z1505 29),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),Z6674,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,Z7825,Z3464,Z3464⟩⟩,⟨⟨Z776,Z5279,Z776,Z776⟩,⟨Z1815,Z6076,Z1815,Z1815⟩,⟨Z2777,Z6952,Z2777,Z2777⟩,Z3795⟩,⟨⟨(R u93 Z1076 93),(R Z5473 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2031,(R Z6290 u64 64),Z2031,Z2031⟩,⟨Z3024,Z7312,Z3024,Z3024⟩,Z4265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4424,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u88 88),Z5536,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2166 106),Z6396,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3048,(R (R Z7502 u88 88) u98 98),Z3048,Z3048⟩⟩,⟨⟨Z265,(R (R Z4679 u56 56) u120 120),Z265,Z265⟩,⟨(R u83 Z1400 83),Z5723,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u109 Z2411 109),Z6578,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3300,(R (R Z7692 u28 28) u98 98),Z3300,Z3300⟩⟩,⟨⟨(R u12 Z516 12),Z5178,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1569 29),Z5976,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2603 113),(R Z6795 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3575⟩,⟨⟨Z923,(R (R Z5323 u56 56) u120 120),Z923,Z923⟩,⟨Z1836,Z6138,Z1836,Z1836⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7026 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4499 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1222 u8 8),(R (R Z5604 u56 56) u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2219,(R Z6476 u88 88),Z2219,Z2219⟩,⟨Z3085,(R Z7525 u98 98),Z3085,Z3085⟩⟩,⟨⟨Z291,Z4731,Z291,Z291⟩,⟨(R Z1464 u76 76),(R (R Z5775 u56 56) u120 120),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u49 Z2490 49),Z6614,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,(R Z7734 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R Z561 u76 76),Z5206,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6012,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2654 u56 56),(R Z6841 u98 98),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3641⟩,⟨⟨(R u83 Z979 83),Z5385,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨(R Z1868 u98 98),Z6198,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2973,(R Z7124 u28 28),Z2973,Z2973⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4557 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1327,(R (R Z5647 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u12 Z2251 12),(R Z6512 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3101,Z7542,Z3101,Z3101⟩⟩,⟨⟨(R Z352 u103 103),Z5106,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1493 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R Z6650 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3385,(R Z7781 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z671,Z5248,Z671,Z671⟩,⟨Z1770,Z6048,Z1770,Z1770⟩,⟨(R u113 Z2714 113),Z6876,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3729⟩,⟨⟨(R u83 Z1019 83),Z5422,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R (R Z1972 u98 98) u110 110),Z6258,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2994,(R Z7241 u28 28),Z2994,Z2994⟩,Z4219⟩⟩,⟨⟨⟨Z177,Z4599,Z177,Z177⟩,⟨Z1354,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1354,Z1354⟩,⟨(R u109 Z2319 109),(R Z6546 u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z441 65),Z5146,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1530 93),(R (R Z5857 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2532 49),Z6682,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,Z7844,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5283,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1820,Z6084,Z1820,Z1820⟩,⟨(R Z2782 u120 120),Z6957,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3811⟩,⟨⟨(R Z1091 u81 81),Z5479,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z2052 u8 8),(R Z6358 u28 28),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3029,(R (R Z7342 u64 64) u88 88),Z3029,Z3029⟩,(R Z4281 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4320,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,(R (R Z5499 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u72 Z2069 72),Z6368,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3034,(R (R Z7352 u28 28) u64 64),Z3034,Z3034⟩⟩,⟨⟨(R Z191 u76 76),Z4612,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1359,Z5701,Z1359,Z1359⟩,⟨(R u109 Z2324 109),(R Z6556 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3254,(R (R Z7659 u64 64) u88 88),Z3254,Z3254⟩⟩,⟨⟨(R u12 Z460 12),Z5154,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1535 93),(R (R Z5864 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),(R Z6700 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3531⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5303 u56 56) u120 120),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1825,Z6094,Z1825,Z1825⟩,⟨Z2787,(R Z6984 u28 28),Z2787,Z2787⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4447,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1169 u19 19),Z5556,(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6454 u88 88) u98 98),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3054,(R Z7509 u88 88),Z3054,Z3054⟩⟩,⟨⟨(R u72 Z275 72),Z4691,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1441,Z5742,Z1441,Z1441⟩,⟨Z2435,Z6588,Z2435,Z2435⟩,⟨(R Z3311 u120 120),(R (R Z7704 u28 28) u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z531,Z5184,Z531,Z531⟩,⟨(R u93 Z1591 93),(R Z5990 u98 98),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R (R Z6819 u88 88) u98 98),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z3615⟩,⟨⟨(R Z930 u81 81),Z5353,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1851,Z6152,Z1851,Z1851⟩,⟨(R u113 Z2921 113),(R Z7084 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4519,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,(R (R Z6490 u64 64) u88 88),Z2235,Z2235⟩,⟨Z3090,Z7531,Z3090,Z3090⟩⟩,⟨⟨Z320,(R (R Z5069 u56 56) u120 120),Z320,Z320⟩,⟨(R u29 Z1477 29),Z5781,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2495 49),(R Z6626 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3341,(R Z7742 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z569 12),(R Z5227 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6022,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2670,Z6849,Z2670,Z2670⟩,Z3649⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R Z5392 u103 103),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R u109 Z1917 109),Z6214,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u106 Z2982 106),(R Z7162 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩,Z4156⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4568,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1336,Z5657,Z1336,Z1336⟩,⟨(R Z2263 u42 42),(R Z6524 u28 28),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7547,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z386 72),Z5121,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1498 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6660,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3437,Z7798,Z3437,Z3437⟩⟩,⟨⟨Z724,Z5256,Z724,Z724⟩,⟨Z1791,(R Z6062 u98 98),Z1791,Z1791⟩,⟨Z2754,Z6918,Z2754,Z2754⟩,Z3762⟩,⟨⟨Z1030,Z5445,Z1030,Z1030⟩,⟨Z1984,Z6270,Z1984,Z1984⟩,⟨Z3009,(R Z7264 u64 64),Z3009,Z3009⟩,(R (R Z4239 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4336,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1119,Z5516,Z1119,Z1119⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6378,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3041,(R Z7376 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u65 Z226 65),Z4620,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1384 u19 19) u28 28),Z5705,(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z6564 u98 98),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3261,(R (R Z7672 u64 64) u88 88),Z3261,Z3261⟩⟩,⟨⟨Z502,(R (R Z5161 u56 56) u120 120),Z502,Z502⟩,⟨(R u29 Z1555 29),Z5954,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),(R Z6753 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3546⟩,⟨⟨Z905,(R (R Z5309 u56 56) u120 120),Z905,Z905⟩,⟨Z1829,Z6116,Z1829,Z1829⟩,⟨(R Z2809 u56 56),Z7004,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4463,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u83 Z1192 83),(R (R Z5577 u56 56) u120 120),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2197,(R Z6462 u88 88),Z2197,Z2197⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7513 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4709 u56 56) u120 120),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1450,(R (R Z5749 u56 56) u120 120),Z1450,Z1450⟩,⟨(R u80 Z2470 80),(R Z6600 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3315 u120 120),(R (R Z7711 u28 28) u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z554,(R (R Z5189 u56 56) u120 120),Z554,Z554⟩,⟨(R u93 Z1595 93),Z5998,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2628,(R Z6830 u28 28),Z2628,Z2628⟩,Z3619⟩,⟨⟨(R Z934 u81 81),Z5376,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1861,Z6162,Z1861,Z1861⟩,⟨(R u113 Z2934 113),Z7088,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3880⟩⟩,⟨⟨⟨Z88,(R (R Z4540 u56 56) u120 120),Z88,Z88⟩,⟨(R u93 Z1287 93),(R Z5627 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,(R Z6498 u28 28),Z2239,Z2239⟩,⟨Z3094,Z7535,Z3094,Z3094⟩⟩,⟨⟨(R Z324 u8 8),Z5082,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1486 93),Z5786,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2503 49),Z6634,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3357,(R (R Z7753 u64 64) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5232,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6030,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2677 u120 120),Z6856,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3690⟩,⟨⟨Z1001,Z5403,Z1001,Z1001⟩,⟨Z1937,Z6238,Z1937,Z1937⟩,⟨(R u106 Z2986 106),(R Z7203 u88 88),(R u106 Z2986 106),(R u106 Z2986 106)⟩,(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4580,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1345,(R (R Z5668 u56 56) u120 120),Z1345,Z1345⟩,⟨Z2273,(R (R Z6532 u28 28) u64 64),Z2273,Z2273⟩,⟨Z3199,Z7553,Z3199,Z3199⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5133,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1502 29),(R Z5825 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),Z6668,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,(R Z7811 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u80 Z755 80),Z5266,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1812 u103 103),Z6070,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2768,(R Z6949 u98 98),Z2768,Z2768⟩,Z3767⟩,⟨⟨Z1042,(R Z5465 u103 103),Z1042,Z1042⟩,⟨(R (R Z1999 u37 37) u47 47),Z6280,(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨Z3018,(R Z7309 u28 28),Z3018,Z3018⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4363,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1142 u88 88),Z5527,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2122 109),Z6386,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3045,(R Z7391 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z244,(R (R (R Z4636 u56 56) u103 103) u120 120),Z244,Z244⟩,⟨(R u83 Z1394 83),Z5719,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6572,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3294,(R (R Z7689 u28 28) u98 98),Z3294,Z3294⟩⟩,⟨⟨(R Z506 u76 76),(R Z5167 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1566 29),Z5964,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2587 49),(R Z6763 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3564⟩,⟨⟨Z920,Z5318,Z920,Z920⟩,⟨Z1833,(R Z6132 u98 98),Z1833,Z1833⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7015 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4472,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1203,Z5589,Z1203,Z1203⟩,⟨(R (R Z2211 u41 41) u47 47),(R Z6470 u88 88),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨Z3082,(R Z7522 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4716 u56 56) u120 120),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1460 u76 76),(R Z5762 u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u80 Z2480 80),Z6608,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3319,(R Z7725 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z558,Z5193,Z558,Z558⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6006,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2651 u56 56),(R (R Z6838 u28 28) u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3635⟩,⟨⟨(R u83 Z970 83),Z5380,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨(R Z1865 u98 98),(R Z6192 u28 28),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2959,Z7093,Z2959,Z2959⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4553,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1304 u81 81),(R (R Z5643 u56 56) u120 120),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2248,(R Z6506 u28 28),Z2248,Z2248⟩,⟨Z3098,Z7539,Z3098,Z3098⟩⟩,⟨⟨(R u72 Z331 72),Z5093,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1490 93),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z6644,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,Z7770,Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5242,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1736 u42 42),Z6038,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2682 49),Z6864,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3719⟩,⟨⟨(R (R Z1010 u19 19) u28 28),Z5411,(R (R Z1010 u19 19) u28 28),(R (R Z1010 u19 19) u28 28)⟩,⟨Z1960,(R Z6252 u28 28),Z1960,Z1960⟩,⟨Z2990,Z7207,Z2990,Z2990⟩,Z4204⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4588,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1349,Z5677,Z1349,Z1349⟩,⟨Z2285,(R Z6540 u98 98),Z2285,Z2285⟩,⟨(R Z3207 u110 110),Z7562,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u1 Z408 1),Z5139,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1506 29),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),Z6676,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,(R Z7826 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5280,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1817 u103 103),Z6078,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2778,Z6953,Z2778,Z2778⟩,Z3799⟩,⟨⟨(R u93 Z1077 93),Z5475,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2032,(R Z6292 u64 64),Z2032,Z2032⟩,⟨Z3025,Z7314,Z3025,Z3025⟩,Z4273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,(R (R Z5538 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u106 Z2172 106),(R Z6398 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3049,(R Z7503 u88 88),Z3049,Z3049⟩⟩,⟨⟨Z267,(R (R Z4680 u56 56) u120 120),Z267,Z267⟩,⟨(R u83 Z1403 83),(R Z5726 u103 103),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u109 Z2420 109),Z6580,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3302,(R (R (R Z7696 u28 28) u64 64) u98 98),Z3302,Z3302⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5179 u56 56) u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1580 93),(R Z5982 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2604 113),(R Z6796 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3589⟩,⟨⟨Z924,Z5330,Z924,Z924⟩,⟨Z1837,Z6140,Z1837,Z1837⟩,⟨(R (R Z2838 u103 103) u120 120),Z7029,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4500 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5608,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2222,(R Z6478 u88 88),Z2222,Z2222⟩,⟨Z3086,(R Z7527 u98 98),Z3086,Z3086⟩⟩,⟨⟨Z292,Z4732,Z292,Z292⟩,⟨(R Z1465 u76 76),Z5776,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u49 Z2491 49),Z6616,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3328,(R Z7735 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R Z562 u76 76),Z5213,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u80 Z1644 80),Z6014,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2662,(R Z6842 u98 98),Z2662,Z2662⟩,Z3642⟩,⟨⟨(R u83 Z980 83),(R (R Z5386 u56 56) u120 120),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1869,Z6202,Z1869,Z1869⟩,⟨(R u106 Z2975 106),(R (R Z7127 u28 28) u64 64),(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z4143⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4559 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1328 u28 28),(R (R Z5648 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u12 Z2252 12),(R Z6514 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3102,Z7543,Z3102,Z3102⟩⟩,⟨⟨(R u72 Z380 72),Z5109,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1494 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),(R Z6652 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3427,(R Z7786 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5249,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1786,(R Z6054 u88 88),Z1786,Z1786⟩,⟨(R u113 Z2719 113),(R Z6877 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3756⟩,⟨⟨(R u83 Z1023 83),(R Z5423 u103 103),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R Z1974 u110 110),Z6262,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2999,(R Z7244 u28 28),Z2999,Z2999⟩,Z4220⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4605 u56 56) u120 120),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1355,Z5693,Z1355,Z1355⟩,⟨(R u109 Z2320 109),(R Z6548 u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7643 u88 88) u98 98),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z5148,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1531 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),Z6684,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3495,Z7846,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5284,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1821,Z6086,Z1821,Z1821⟩,⟨(R Z2783 u120 120),(R Z6973 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3813⟩,⟨⟨Z1095,Z5480,Z1095,Z1095⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6360 u28 28),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3030,(R Z7344 u28 28),Z3030,Z3030⟩,(R Z4284 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4327,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1111,(R (R Z5503 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u72 Z2071 72),Z6370,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3035,(R (R Z7361 u64 64) u98 98),Z3035,Z3035⟩⟩,⟨⟨Z194,Z4615,Z194,Z194⟩,⟨Z1360,(R (R Z5702 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R Z6558 u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R Z7662 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u12 Z471 12),Z5155,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1536 93),(R (R Z5865 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2557 113),(R Z6708 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5304,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1826,Z6096,Z1826,Z1826⟩,⟨Z2801,(R Z6987 u28 28),Z2801,Z2801⟩,Z3824⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4455 u56 56) u120 120),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1170 u19 19),Z5557,(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R Z6456 u88 88) u98 98),(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨Z3055,(R Z7510 u88 88),Z3055,Z3055⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4695 u56 56) u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1443,(R (R Z5743 u56 56) u120 120),Z1443,Z1443⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6590,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R Z3312 u120 120),(R Z7705 u28 28),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z538,Z5186,Z538,Z538⟩,⟨(R u93 Z1592 93),(R Z5992 u98 98),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2615 113),(R Z6820 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3616⟩,⟨⟨(R Z931 u81 81),Z5358,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1852,Z6154,Z1852,Z1852⟩,⟨(R u113 Z2927 113),(R Z7085 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1261 29),Z5622,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2236,(R (R Z6492 u64 64) u88 88),Z2236,Z2236⟩,⟨Z3091,Z7532,Z3091,Z3091⟩⟩,⟨⟨(R Z321 u8 8),Z5071,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5783 u56 56) u120 120),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2496 49),(R Z6628 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3351,(R (R Z7747 u64 64) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z574 12),Z5229,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6024,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2674,Z6850,Z2674,Z2674⟩,Z3651⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨(R Z1920 u103 103),Z6216,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2983,Z7165,Z2983,Z2983⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4573 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,(R (R Z5659 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u106 Z2269 106),(R Z6526 u28 28),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3158,Z7548,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z5123 u56 56) u120 120),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1499 93),(R (R Z5813 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,Z6662,Z2522,Z2522⟩,⟨Z3439,(R Z7802 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5259,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1799,(R Z6064 u98 98),Z1799,Z1799⟩,⟨(R Z2755 u56 56),(R Z6931 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3763⟩,⟨⟨Z1031,Z5448,Z1031,Z1031⟩,⟨Z1987,Z6272,Z1987,Z1987⟩,⟨Z3011,(R Z7271 u64 64),Z3011,Z3011⟩,(R (R Z4240 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4340 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1128,(R (R Z5517 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6380,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3042,(R Z7382 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z227 65),(R Z4627 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1385 u19 19) u28 28),(R Z5709 u103 103),(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨(R u46 (R u45 Z2332 45) 46),(R (R Z6566 u64 64) u98 98),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3263,(R (R Z7677 u64 64) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u106 Z503 106),Z5162,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1556 29),Z5956,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2577 49),(R Z6754 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3547⟩,⟨⟨Z906,Z5310,Z906,Z906⟩,⟨Z1830,(R Z6122 u88 88),Z1830,Z1830⟩,⟨(R Z2810 u56 56),(R Z7008 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4464,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u83 Z1193 83),Z5580,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2198,(R Z6464 u88 88),Z2198,Z2198⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7514 u28 28),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4711 u56 56) u120 120),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1452,Z5750,Z1452,Z1452⟩,⟨(R u80 Z2471 80),Z6602,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3316 u120 120),(R Z7714 u28 28),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z555,Z5190,Z555,Z555⟩,⟨Z1606,Z6000,Z1606,Z1606⟩,⟨Z2648,(R Z6831 u28 28),Z2648,Z2648⟩,Z3620⟩,⟨⟨(R u83 Z967 83),Z5377,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1862,(R Z6168 u64 64),Z1862,Z1862⟩,⟨(R u113 Z2939 113),Z7089,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4547,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2240,(R Z6500 u28 28),Z2240,Z2240⟩,⟨Z3095,Z7536,Z3095,Z3095⟩⟩,⟨⟨(R Z325 u8 8),Z5083,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1487 93),Z5787,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),Z6636,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,(R (R Z7758 u64 64) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5233,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R Z1733 u42 42),Z6032,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2678,Z6857,Z2678,Z2678⟩,Z3691⟩,⟨⟨Z1002,(R (R Z5408 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1940,(R Z6246 u88 88),Z1940,Z1940⟩,⟨Z2987,(R Z7204 u28 28),Z2987,Z2987⟩,Z4184⟩⟩,⟨⟨⟨Z141,Z4583,Z141,Z141⟩,⟨Z1346,Z5674,Z1346,Z1346⟩,⟨(R u106 Z2279 106),(R Z6534 u98 98),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3202,Z7555,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5134 u56 56) u120 120),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2526 49),(R Z6670 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,(R Z7814 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z5273 u56 56) u120 120),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1813 u103 103),Z6072,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2769,Z6950,Z2769,Z2769⟩,Z3793⟩,⟨⟨(R u29 Z1044 29),Z5467,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2001 u37 37) u47 47),Z6284,(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨Z3022,(R Z7310 u98 98),Z3022,Z3022⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4364,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1143 u88 88),(R (R Z5528 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2128 109),Z6388,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3046,(R Z7394 u64 64),Z3046,Z3046⟩⟩,⟨⟨Z247,(R Z4648 u103 103),Z247,Z247⟩,⟨(R u83 Z1395 83),(R (R Z5721 u56 56) u120 120),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u46 (R u45 Z2339 45) 46),Z6574,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3296,(R (R Z7690 u28 28) u98 98),Z3296,Z3296⟩⟩,⟨⟨Z512,(R (R (R Z5168 u56 56) u103 103) u120 120),Z512,Z512⟩,⟨(R u29 Z1567 29),Z5966,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2589 49),(R Z6768 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3569⟩,⟨⟨Z921,(R Z5319 u103 103),Z921,Z921⟩,⟨Z1834,Z6134,Z1834,Z1834⟩,⟨(R Z2835 u120 120),Z7017,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4492,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1206,Z5593,Z1206,Z1206⟩,⟨(R (R Z2212 u41 41) u47 47),(R Z6472 u88 88),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨Z3083,(R Z7523 u98 98),Z3083,Z3083⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4719 u56 56) u120 120),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1462 u76 76),(R (R (R Z5764 u56 56) u103 103) u120 120),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u80 Z2481 80),Z6610,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3320,(R (R Z7726 u28 28) u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z559 u76 76),Z5198,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6008,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2652,(R Z6839 u98 98),Z2652,Z2652⟩,Z3637⟩,⟨⟨(R u83 Z971 83),Z5381,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R Z1866 u98 98),(R Z6194 u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2967 u42 42),(R Z7094 u64 64),(R Z2967 u42 42),(R Z2967 u42 42)⟩,Z3950⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4555,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1307,Z5644,Z1307,Z1307⟩,⟨(R u12 Z2249 12),(R Z6508 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3099,Z7540,Z3099,Z3099⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5098 u56 56) u120 120),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1491 93),(R Z5794 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),Z6646,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,(R Z7775 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5243 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1737 u42 42),Z6040,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2708 113),(R Z6868 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3722⟩,⟨⟨(R u83 Z1017 83),(R (R Z5412 u56 56) u120 120),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1966,(R Z6254 u98 98),Z1966,Z1966⟩,⟨(R u106 Z2991 106),Z7209,(R u106 Z2991 106),(R u106 Z2991 106)⟩,Z4215⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4591 u103 103),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1350,Z5679,Z1350,Z1350⟩,⟨(R Z2293 u76 76),(R Z6542 u98 98),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3208 u110 110),(R (R (R Z7633 u28 28) u88 88) u98 98),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5144 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1508 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),Z6678,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,(R Z7832 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z5281 u56 56) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1818,Z6080,Z1818,Z1818⟩,⟨Z2780,Z6955,Z2780,Z2780⟩,Z3800⟩,⟨⟨(R u93 Z1082 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2035,(R Z6354 u88 88),Z2035,Z2035⟩,⟨Z3026,Z7316,Z3026,Z3026⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4435,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1147 u88 88),(R (R Z5547 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2178 106),(R Z6400 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3050,(R Z7504 u88 88),Z3050,Z3050⟩⟩,⟨⟨(R Z269 u8 8),Z4684,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u83 Z1406 83),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u109 Z2421 109),Z6582,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3303,(R Z7697 u28 28),Z3303,Z3303⟩⟩,⟨⟨(R u12 Z519 12),Z5181,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1581 93),(R Z5984 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6798,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3591⟩,⟨⟨Z926,Z5331,Z926,Z926⟩,⟨Z1838,Z6142,Z1838,Z1838⟩,⟨(R Z2839 u103 103),Z7039,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4507,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z5613 u56 56) u120 120),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2223,(R Z6480 u88 88),Z2223,Z2223⟩,⟨Z3087,(R Z7528 u98 98),Z3087,Z3087⟩⟩,⟨⟨Z293,Z5064,Z293,Z293⟩,⟨(R u29 Z1468 29),Z5778,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2492 49),Z6620,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3333,(R Z7736 u98 98),Z3333,Z3333⟩⟩,⟨⟨(R Z563 u76 76),Z5216,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u80 Z1651 80),Z6016,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2664,(R Z6843 u98 98),Z2664,Z2664⟩,Z3644⟩,⟨⟨(R u83 Z981 83),Z5387,(R u83 Z981 83),(R u83 Z981 83)⟩,⟨(R Z1870 u98 98),Z6204,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2976,(R (R Z7136 u64 64) u98 98),Z2976,Z2976⟩,Z4147⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R Z4560 u103 103),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R Z1330 u28 28),(R (R Z5649 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u12 Z2260 12),(R Z6516 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7544,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5110,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1495 93),Z5808,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z6654,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3432,Z7789,Z3432,Z3432⟩⟩,⟨⟨(R u80 Z708 80),Z5252,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1787,(R Z6056 u88 88),Z1787,Z1787⟩,⟨Z2731,Z6887,Z2731,Z2731⟩,Z3758⟩,⟨⟨(R u83 Z1024 83),(R (R Z5427 u56 56) u120 120),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R (R Z1975 u98 98) u110 110),Z6264,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z3004,(R Z7248 u98 98),Z3004,Z3004⟩,Z4231⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4607 u56 56) u120 120),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1356,(R (R Z5694 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u109 Z2321 109),(R Z6550 u98 98),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7646 u88 88) u98 98),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5149 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1532 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2550 113),Z6690,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3496⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1822,Z6088,Z1822,Z1822⟩,⟨(R Z2784 u120 120),(R Z6974 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3816⟩,⟨⟨Z1098,(R Z5482 u103 103),Z1098,Z1098⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6362 u98 98),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3031,(R Z7345 u28 28),Z3031,Z3031⟩,(R (R Z4297 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4332,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,(R (R Z5505 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u72 Z2074 72),Z6372,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3037,Z7363,Z3037,Z3037⟩⟩,⟨⟨(R u1 Z195 1),Z4616,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1381 u19 19) u28 28),(R (R Z5703 u56 56) u120 120),(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨(R u109 Z2326 109),(R Z6560 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3259,(R (R Z7666 u64 64) u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u106 Z492 106),(R Z5157 u103 103),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1553,(R (R Z5869 u56 56) u120 120),Z1553,Z1553⟩,⟨(R Z2574 u98 98),(R Z6712 u64 64),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3540⟩,⟨⟨Z883,(R (R Z5307 u56 56) u120 120),Z883,Z883⟩,⟨Z1827,Z6106,Z1827,Z1827⟩,⟨Z2807,(R (R Z6991 u28 28) u64 64),Z2807,Z2807⟩,Z3825⟩⟩,⟨⟨⟨Z35,(R (R Z4456 u56 56) u120 120),Z35,Z35⟩,⟨Z1172,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1172,Z1172⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u110 110),(R Z6458 u88 88),(R (R u106 (R Z2188 u98 98) 106) u110 110),(R (R u106 (R Z2188 u98 98) 106) u110 110)⟩,⟨Z3060,(R (R Z7511 u64 64) u88 88),Z3060,Z3060⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4696 u56 56) u120 120),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1444,(R (R Z5747 u56 56) u120 120),Z1444,Z1444⟩,⟨(R u80 Z2468 80),Z6594,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3313,(R Z7706 u28 28),Z3313,Z3313⟩⟩,⟨⟨Z550,(R (R Z5187 u56 56) u120 120),Z550,Z550⟩,⟨(R u93 Z1593 93),Z5994,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z6823 u88 88),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3617⟩,⟨⟨(R Z932 u81 81),Z5373,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1853,Z6156,Z1853,Z1853⟩,⟨(R u113 Z2928 113),Z7086,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4535,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),Z5623,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2237,(R (R Z6494 u28 28) u98 98),Z2237,Z2237⟩,⟨Z3092,Z7533,Z3092,Z3092⟩⟩,⟨⟨(R Z322 u8 8),Z5078,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1484 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2498 49),Z6630,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3352,(R Z7748 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z580 12),Z5230,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2675 u120 120),Z6851,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3684⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R Z5394 u103 103),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1924,Z6218,Z1924,Z1924⟩,⟨(R u106 Z2984 106),(R Z7177 u28 28),(R u106 Z2984 106),(R u106 Z2984 106)⟩,Z4171⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R (R Z4575 u56 56) u120 120),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1342,Z5660,Z1342,Z1342⟩,⟨(R u106 Z2270 106),(R Z6528 u28 28),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7550,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5129,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1500,Z5814,Z1500,Z1500⟩,⟨(R u49 Z2523 49),Z6664,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3451,(R Z7807 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5262,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1800,Z6066,Z1800,Z1800⟩,⟨(R Z2756 u56 56),(R Z6947 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3764⟩,⟨⟨Z1035,Z5458,Z1035,Z1035⟩,⟨Z1996,Z6274,Z1996,Z1996⟩,⟨Z3012,(R Z7277 u64 64),Z3012,Z3012⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4348,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1139,Z5523,Z1139,Z1139⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6382,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3043,(R Z7387 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u65 Z232 65),(R Z4628 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u83 Z1388 83),Z5711,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u46 (R u45 Z2333 45) 46),(R (R Z6568 u64 64) u98 98),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3291,(R Z7680 u88 88),Z3291,Z3291⟩⟩,⟨⟨(R u106 Z504 106),Z5163,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1557 29),Z5958,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),Z6755,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3550⟩,⟨⟨Z907,Z5313,Z907,Z907⟩,⟨Z1831,(R Z6126 u28 28),Z1831,Z1831⟩,⟨Z2828,Z7009,Z2828,Z2828⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4467,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1198 u88 88),(R (R Z5581 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2199,(R Z6466 u88 88),Z2199,Z2199⟩,⟨Z3079,(R Z7515 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4712 u56 56) u120 120),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1454,(R Z5753 u103 103),Z1454,Z1454⟩,⟨Z2478,Z6604,Z2478,Z2478⟩,⟨Z3317,(R (R Z7717 u28 28) u64 64),Z3317,Z3317⟩⟩,⟨⟨Z556,Z5191,Z556,Z556⟩,⟨(R (R Z1627 u16 16) u28 28),Z6002,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R Z2649 u56 56),(R Z6832 u28 28),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3632⟩,⟨⟨(R u83 Z968 83),(R (R Z5378 u56 56) u120 120),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1863,(R Z6186 u88 88),Z1863,Z1863⟩,⟨Z2942,Z7091,Z2942,Z2942⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4551,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),Z5638,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,(R Z6502 u28 28),Z2241,Z2241⟩,⟨Z3096,Z7537,Z3096,Z3096⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z5084 u56 56) u120 120),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1488 93),(R Z5790 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),Z6638,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,(R Z7761 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5234,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1734 u42 42),Z6034,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2679 u120 120),(R Z6862 u64 64),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3696⟩,⟨⟨Z1005,Z5409,Z1005,Z1005⟩,⟨Z1943,(R Z6248 u88 88),Z1943,Z1943⟩,⟨(R u106 Z2988 106),(R Z7205 u98 98),(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4187⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4584,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1347,Z5675,Z1347,Z1347⟩,⟨(R u106 Z2280 106),(R Z6536 u98 98),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3205 u110 110),(R Z7556 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5136,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1504 29),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2527 49),(R Z6672 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3463,(R Z7822 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u80 Z757 80),(R Z5277 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1814 u103 103),Z6074,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2770,Z6951,Z2770,Z2770⟩,Z3794⟩,⟨⟨(R u93 Z1070 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2030,Z6288,Z2030,Z2030⟩,⟨Z3023,Z7311,Z3023,Z3023⟩,Z4257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1144 u88 88),(R Z5534 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2165 106),Z6394,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3047,(R (R Z7501 u28 28) u88 88),Z3047,Z3047⟩⟩,⟨⟨Z255,Z4675,Z255,Z255⟩,⟨Z1396,Z5722,Z1396,Z1396⟩,⟨(R u109 Z2409 109),Z6576,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3297,(R (R Z7691 u28 28) u98 98),Z3297,Z3297⟩⟩,⟨⟨(R u12 Z513 12),(R Z5170 u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1568 29),Z5974,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2602 113),(R Z6778 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3572⟩,⟨⟨Z922,Z5321,Z922,Z922⟩,⟨Z1835,Z6136,Z1835,Z1835⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7021 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4495,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1212,(R (R Z5594 u56 56) u120 120),Z1212,Z1212⟩,⟨(R Z2214 u47 47),(R Z6474 u88 88),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3084,(R Z7524 u98 98),Z3084,Z3084⟩⟩,⟨⟨Z290,(R (R Z4720 u56 56) u120 120),Z290,Z290⟩,⟨(R Z1463 u76 76),Z5774,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R Z2482 u110 110),Z6612,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3326,(R Z7733 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5204 u56 56) u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6010,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2653 u56 56),(R Z6840 u98 98),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3639⟩,⟨⟨(R u83 Z972 83),Z5384,(R u83 Z972 83),(R u83 Z972 83)⟩,⟨(R Z1867 u98 98),(R Z6196 u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2970 u42 42),(R (R Z7117 u64 64) u88 88),(R Z2970 u42 42),(R Z2970 u42 42)⟩,(R (R Z3958 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4556,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1316,Z5646,Z1316,Z1316⟩,⟨Z2250,(R Z6510 u28 28),Z2250,Z2250⟩,⟨Z3100,Z7541,Z3100,Z3100⟩⟩,⟨⟨(R u72 Z334 72),Z5100,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1492 93),Z5802,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),Z6648,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3384,Z7776,Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5247,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨(R u113 Z2713 113),(R Z6873 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3724⟩,⟨⟨(R u83 Z1018 83),(R (R Z5413 u56 56) u120 120),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z6256 u98 98),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u106 Z2992 106),(R Z7240 u28 28),(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4216⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4592 u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1353,(R Z5682 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R Z6544 u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3209 u110 110),(R (R Z7637 u28 28) u88 88),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z440 65),Z5145,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1527 93),Z5854,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),Z6680,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,Z7835,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5282,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1819,Z6082,Z1819,Z1819⟩,⟨(R Z2781 u120 120),Z6956,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3810⟩,⟨⟨(R u93 Z1083 93),Z5478,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2041,(R Z6356 u88 88),Z2041,Z2041⟩,⟨Z3028,(R Z7319 u64 64),Z3028,Z3028⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4436,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z5554,Z1148,Z1148⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u110 110),(R (R Z6450 u28 28) u88 88),(R (R u106 (R Z2183 u98 98) 106) u110 110),(R (R u106 (R Z2183 u98 98) 106) u110 110)⟩,⟨Z3051,(R Z7505 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R Z270 u8 8),Z4687,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1409,(R (R Z5739 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u109 Z2424 109),Z6584,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3306,(R Z7698 u28 28),Z3306,Z3306⟩⟩,⟨⟨(R u12 Z522 12),Z5182,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1583 93),(R Z5986 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2612 113),(R Z6805 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3613⟩,⟨⟨Z927,Z5335,Z927,Z927⟩,⟨Z1849,Z6146,Z1849,Z1849⟩,⟨Z2893,Z7054,Z2893,Z2893⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4511,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5619,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2224,(R Z6486 u88 88),Z2224,Z2224⟩,⟨Z3088,(R Z7529 u98 98),Z3088,Z3088⟩⟩,⟨⟨Z298,Z5067,Z298,Z298⟩,⟨(R u29 Z1469 29),(R (R Z5779 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2493 49),Z6622,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3335,(R (R Z7740 u64 64) u98 98),Z3335,Z3335⟩⟩,⟨⟨Z564,(R (R Z5218 u56 56) u120 120),Z564,Z564⟩,⟨(R Z1654 u88 88),Z6018,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2668,(R (R Z6847 u64 64) u98 98),Z2668,Z2668⟩,Z3645⟩,⟨⟨(R u83 (R Z983 u81 81) 83),Z5389,(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨(R u109 Z1905 109),Z6208,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u106 Z2978 106),(R Z7151 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩,Z4151⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4565,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1333 u28 28),Z5654,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u12 Z2261 12),(R Z6518 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7545 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z5111 u56 56) u120 120),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1496 93),Z5810,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),Z6656,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3433,(R Z7793 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u80 Z709 80),Z5253,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1788,(R Z6058 u28 28),Z1788,Z1788⟩,⟨Z2734,(R Z6900 u64 64),Z2734,Z2734⟩,Z3759⟩,⟨⟨(R u83 Z1025 83),Z5434,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R (R Z1976 u98 98) u110 110),Z6266,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z3005,(R Z7249 u98 98),Z3005,Z3005⟩,Z4232⟩⟩,⟨⟨⟨Z183,(R (R Z4608 u56 56) u120 120),Z183,Z183⟩,⟨Z1357,Z5696,Z1357,Z1357⟩,⟨(R u109 Z2322 109),(R Z6552 u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3242,(R Z7654 u88 88),Z3242,Z3242⟩⟩,⟨⟨Z455,Z5152,Z455,Z455⟩,⟨(R u93 Z1533 93),Z5860,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),Z6694,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3512⟩,⟨⟨(R u80 Z819 80),Z5298,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1823,Z6090,Z1823,Z1823⟩,⟨Z2785,(R Z6975 u88 88),Z2785,Z2785⟩,Z3818⟩,⟨⟨Z1101,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1101,Z1101⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6364 u98 98),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3032,(R Z7346 u28 28),Z3032,Z3032⟩,(R (R Z4300 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30604 ok30604)
