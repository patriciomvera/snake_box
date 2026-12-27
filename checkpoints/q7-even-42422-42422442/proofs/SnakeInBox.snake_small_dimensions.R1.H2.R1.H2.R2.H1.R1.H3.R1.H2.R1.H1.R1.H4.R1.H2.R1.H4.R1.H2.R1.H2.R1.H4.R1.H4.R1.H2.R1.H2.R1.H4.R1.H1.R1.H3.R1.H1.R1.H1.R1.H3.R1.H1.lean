import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s42652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 7674674275065304383502) (lf 57349)) (node (lf 1062946280693858444) (lf 1080959575597277230) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928820162629) (lf 783720898799976492) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803303) (lf 1130485978969063432) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2751602697) (lf 3506491) (lf 828759099465728036) (lf 2751602697)) (node (lf 134702591025301) (lf 131948912214083) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 819750795330633774) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143666995246) (lf 1130512369261789222) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1237015) (lf 3211631) (lf 1098992670099800144) (lf 1237015)) (node (lf 1564843) (lf 963865983540641808) (lf 1564843) (lf 1564843)) (node (lf 136354006221000) (lf 9371909858729212428340) (lf 136354006221000) (lf 136354006221000)) (node (lf 64328208916533) (lf 16846340214) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1026919682631049378) (lf 136347495456784) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127007083520135) (lf 810743593928343592) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892515) (lf 1144024264971386952) (lf 1892515) (lf 1892515)) (node (lf 13872496543863466164312) (lf 127552476479496) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597579) (lf 3457297) (lf 8560027921910960783380) (lf 1597579)) (node (lf 96218744414351) (lf 1116991674574110772) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 7527091331768779194412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 1130493675819008012) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3457353) (lf 8560172045895129923620) (lf 11476787339)) (node (lf 93696104730989123407855654) (lf 131952334995552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 9298077843139431333934) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040911023) (lf 2056368) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972877333) (lf 3211639) (lf 9076734934150581715000) (lf 5972877333)) (node (lf 1564855) (lf 963870381587218448) (lf 1564855) (lf 1564855)) (node (lf 1827019) (lf 9298059833138968330294) (lf 1827019) (lf 1827019)) (node (lf 1135043461982748852) (lf 6789077433839769534472) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1035923583015338118) (lf 107214597963816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 1080962874132037672) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 1080976068271931468) (lf 7852564517) (lf 7852564517)) (node (lf 1121531563521933496) (lf 7969732107153134878732) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 134150351650836) (lf 11074084997)) (node (lf 3691421747) (lf 1135007169977540662) (lf 3691421747) (lf 3691421747)) (node (lf 14966907023) (lf 9298077842039919706156) (lf 14966907023) (lf 14966907023)) (node (lf 68726792233005) (lf 1130533258372415502) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 3539285) (lf 134151425392676) (lf 918828891447050372)) (node (lf 135801968320663) (lf 1144050657881211000) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 1144009971320225838) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192074417) (lf 1130537660042870852) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1810573) (lf 3473789) (lf 8707800059272789360708) (lf 1810573)) (node (lf 1630403) (lf 112156629106704) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 9298122883533751631926) (lf 1826911) (lf 1826911)) (node (lf 136905775538391) (lf 828759097586679816) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10920940896786378424328) (lf 136350381572136) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128107132035271) (lf 1135017065582231592) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 136347495694420) (lf 7986815079) (lf 7986815079)) (node (lf 14020088513050138345532) (lf 118756651761676) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617434119) (lf 3457327) (lf 11812388886) (lf 2617434119)) (node (lf 64325255864357) (lf 112163272949836) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750363153) (lf 1144008871808598060) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127590573) (lf 16845537300) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080250851336) (lf 3514795) (lf 8707908129171172032550) (lf 1225023080250851336)) (node (lf 8120639541) (lf 810742494416699408) (lf 8120639541) (lf 8120639541)) (node (lf 6510288983) (lf 9298059832039456702516) (lf 6510288983) (lf 6510288983)) (node (lf 16443662515) (lf 1130537661385048152) (lf 16443662515) (lf 16443662515))) (node (node (lf 29140078370853) (lf 107214061027344) (lf 9076770976141740277840) (lf 29140078370853)) (node (lf 112713432342661) (lf 131948912312336) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457315920) (lf 9298077857433082495048) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372063017957968363702) (lf 7674728314962298044424) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11068532865973856059404) (lf 1080971124496269356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560226109437932765320) (lf 1080981565829988392) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781959) (lf 9298276023513268551766) (lf 16577781959) (lf 16577781959)) (node (lf 1148555359906676926) (lf 7969732108252646506510) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 9002983963562884136974) (lf 77978150488493595035746308)) (node (lf 11142112669538808283150) (lf 1135002774548742190) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947140) (lf 9150368781461153497132) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388489) (lf 1130511267736879112) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 11812503588) (lf 79791760605864921497911300)) (node (lf 1098979476296319124) (lf 138546787287107) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327403610181) (lf 9150404811357684154414) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192090799) (lf 1130537658029604902) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 712727) (lf 3342703) (lf 15570698344) (lf 712727)) (node (lf 2056363) (lf 1135002771930857488) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 1144013269855109172) (lf 761939) (lf 761939)) (node (lf 139104933028083) (lf 6789032397843495747592) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1368103) (lf 138546787147792) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 95663149137960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 9372081006510169096264) (lf 1990851) (lf 1990851)) (node (lf 13872496542763149099064) (lf 6051171644292049518604) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1089541) (lf 3408153) (lf 828759098391986196) (lf 1089541)) (node (lf 7010555477762724118670) (lf 900827140072210486) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 8855256905078282829868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 1130512367516958732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740152582155) (lf 3375437) (lf 7969885242734605287460) (lf 24740152582155)) (node (lf 101717107957927) (lf 138549404860512) (lf 101717107957927) (lf 101717107957927)) (node (lf 103366625961301253300994070) (lf 1080959575597416494) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129856946281) (lf 1130531062167699512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3825377289) (lf 3342711) (lf 8707908139066776682552) (lf 3825377289)) (node (lf 17114325175) (lf 1135007169977434128) (lf 17114325175) (lf 17114325175)) (node (lf 2056395) (lf 8855355989767643299894) (lf 2056395) (lf 2056395)) (node (lf 66528440377399) (lf 82472499068936) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 22542605918217) (lf 109964249595944) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 963870381587218472) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 9150666036628746534988) (lf 16443580645) (lf 16443580645)) (node (lf 1121530463204868280) (lf 9076536751577721241612) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 7231862349700968775702) (lf 13221601413)) (node (lf 12282405043) (lf 918844288233209928) (lf 12282405043) (lf 12282405043)) (node (lf 999913480043151502) (lf 1080958476085788716) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507057873101) (lf 1130485979774369812) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3154255887) (lf 3539287) (lf 936845490657034278) (lf 3154255887)) (node (lf 9076626847213796245654) (lf 95660598951952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 9298276001523035996206) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507057660081) (lf 1130533262130511942) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 157236471513110) (lf 3383707) (lf 8707908145663846449220) (lf 157236471513110)) (node (lf 46734412161093) (lf 1144026463994478608) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 1135007169977778230) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672183) (lf 972874285662797832) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11611234443) (lf 139648916504616) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013061) (lf 112156629106728) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927751) (lf 1135039055815114836) (lf 7449927751) (lf 7449927751)) (node (lf 139105000128732) (lf 792714907807285262) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 114359276273686) (lf 10134560903)) (node (lf 93091568025198314593337380) (lf 112156629106755) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716465226405969936) (lf 9372080991117006307372) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9298240007368016167084) (lf 1130511268676403222) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5570224147) (lf 3228003) (lf 936849889374634040) (lf 5570224147)) (node (lf 16711622839) (lf 94563637493776) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332425) (lf 9298077846437966217268) (lf 53332287332425) (lf 53332287332425)) (node (lf 9224480056519836713138) (lf 1130534363923857512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 55528894308389) (lf 109964249595920) (lf 129756331606096) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 1117024657037197328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 1080973869248577608) (lf 942181) (lf 942181)) (node (lf 9372058511608756486326) (lf 107761266884616) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 130304007577771) (lf 810743601377476654) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 131948912312360) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1135039055815114848) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 90169483231246) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 6051207677487115059220) (lf 1335429)) (node (lf 11142328850567594819598) (lf 1144021519413788718) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939107644646129676) (lf 7527082324569524437036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117024664621465828) (lf 1130531058946473992) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 109960357789828) (lf 3293509) (lf 8560118002699601379364) (lf 109960357789828)) (node (lf 31339772796967) (lf 117654187327555) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 900815588623450158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114734831) (lf 138001998282822) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782145159) (lf 3482023) (lf 16510222454) (lf 118209782145159)) (node (lf 8389107757) (lf 963869282075574288) (lf 8389107757) (lf 8389107757)) (node (lf 1007711) (lf 9298276004821570879540) (lf 1007711) (lf 1007711)) (node (lf 139104933028021) (lf 792711608869699592) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88859811084653856798556166) (lf 139651063988240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 1116988373152940072) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 1117004865827668044) (lf 7315726437) (lf 7315726437)) (node (lf 136905775456473) (lf 6051198665889813790732) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 11812372500) (lf 1409392645)) (node (lf 8781505959783715618958) (lf 963870386754863158) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730823) (lf 7527172396562072010796) (lf 16040730823) (lf 16040730823)) (node (lf 68726792478765) (lf 1130533258238197772) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887797105876965343236) (lf 3211601) (lf 114360215797796) (lf 9887797105876965343236)) (node (lf 101717107859607) (lf 139648916504672) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 963865984212058158) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510992464) (lf 1130538758749208632) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1261038683465875464) (lf 3449251) (lf 134152767569976) (lf 1261038683465875464)) (node (lf 1515697) (lf 963880277192015888) (lf 1515697) (lf 1515697)) (node (lf 6510321741) (lf 100062001266742) (lf 6510321741) (lf 6510321741)) (node (lf 66528440279127) (lf 90169080578056) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 57727112241161) (lf 13086916648) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 1135007169977434152) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 9372062994310682837068) (lf 15906676933) (lf 15906676933)) (node (lf 2072827) (lf 936845488912203788) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1105927) (lf 3424553) (lf 8707601875600417259542) (lf 1105927)) (node (lf 16308953267) (lf 963880284506996808) (lf 16308953267) (lf 16308953267)) (node (lf 1071978770662473870) (lf 963864884700430380) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307900154029) (lf 1130511268542185492) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222791) (lf 3490139) (lf 11812519974) (lf 11745222791)) (node (lf 31339772813353) (lf 5637472272) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 7896026217641687826484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367919390896) (lf 1130531063778312272) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 319523) (lf 3506559) (lf 8707800060372300988486) (lf 319523)) (node (lf 55531042086981) (lf 136347495596048) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587351) (lf 9298276005921082507318) (lf 17114587351) (lf 17114587351)) (node (lf 140204310421719) (lf 7674674271766769500168) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15771984011) (lf 819749701120606252) (lf 15771984011) (lf 15771984011)) (node (lf 119310502109321) (lf 1144026463994478632) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 1144052852273938516) (lf 6912794663) (lf 6912794663)) (node (lf 69826975227999) (lf 792716007318929422) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 134150485868566) (lf 11208351879)) (node (lf 93091568025198314593222676) (lf 1117004870861127756) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948557) (lf 810743596075876398) (lf 16174948557) (lf 16174948557)) (node (lf 9298240007367613317292) (lf 1130537656955863062) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013723795) (lf 3506533) (lf 12349472824) (lf 12013723795)) (node (lf 499763) (lf 1116987273641295888) (lf 499763) (lf 499763)) (node (lf 8120901717) (lf 1080962874132299828) (lf 8120901717) (lf 8120901717)) (node (lf 68727329415253) (lf 1130534364192292972) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88255274378863047984037892) (lf 13086916624) (lf 129756868477016) (lf 88255274378863047984037892)) (node (lf 12027736550504451858498) (lf 1144050653250650128) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892581) (lf 963880277863219272) (lf 1892581) (lf 1892581)) (node (lf 66528440393785) (lf 108860778528776) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 97318390243469) (lf 900827139535339566) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 1117024657037197352) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 1144052852273938528) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326211) (lf 828759097989333006) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 6789140490831622602772) (lf 1335431)) (node (lf 105015240155303) (lf 98966986031156) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 8855247897879028072492) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117024664621449416) (lf 1130538755527983112) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1006739467) (lf 3227975) (lf 9076626836764408348708) (lf 1006739467)) (node (lf 30239992635415) (lf 1135024762163740739) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726246480931749908) (lf 7896125293534955274286) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773485231) (lf 138004548419692) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870385950048390) (lf 3277173) (lf 107764488110136) (lf 963870385950048390)) (node (lf 8523341879) (lf 1135006070465789968) (lf 8523341879) (lf 8523341879)) (node (lf 1810643) (lf 7896107283534492270646) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513076) (lf 792714907404632072) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 127005875364007) (lf 95668450738216) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 918833285130780712) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 8855401037858544992332) (lf 7852630117) (lf 7852630117)) (node (lf 136905641238713) (lf 792723703766220812) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 114359142055956) (lf 4630683653)) (node (lf 16174686383) (lf 1080963977066709046) (lf 16174686383) (lf 16174686383)) (node (lf 16040730767) (lf 918828887621337132) (lf 16040730767) (lf 16040730767)) (node (lf 68727060930637) (lf 828740405016592398) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835723) (lf 3277139) (lf 118758262374436) (lf 112711552835723)) (node (lf 135801968418983) (lf 1117024662070427760) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441649815) (lf 9371909855430677545006) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107241) (lf 1130522266879852612) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1261056277933637640) (lf 3375485) (lf 8560181070686570725444) (lf 1261056277933637640)) (node (lf 581699) (lf 1135017065582231568) (lf 581699) (lf 581699)) (node (lf 8389369933) (lf 1144014369366638646) (lf 8389369933) (lf 8389369933)) (node (lf 69826975162455) (lf 7969741112153366380552) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 57728185999369) (lf 13087014952) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502125765) (lf 963880277192015912) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 1117010363385823316) (lf 15369543845) (lf 15369543845)) (node (lf 2072701) (lf 8707691942095406694412) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764803079) (lf 3457325) (lf 828759098526203926) (lf 4764803079)) (node (lf 31339638579237) (lf 1135017070347386952) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 9371909854331165917228) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091597) (lf 1130533258775068692) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361898505) (lf 3408225) (lf 7969876236634862157862) (lf 44531361898505)) (node (lf 66524279136297) (lf 136347495235600) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882133) (lf 900818887158333492) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986913395) (lf 16846028880) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 13086556176) (lf 127556637229126) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1080981565829988368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 7896125307828606435400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310323383) (lf 9002839845076273135624) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 59926403915789) (lf 918841537910636588) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 136347495596072) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 1144031961552781398) (lf 15638257831) (lf 15638257831)) (node (lf 115457101795695841518534718) (lf 792723703900438542) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 7231871364596804927524) (lf 13356032135)) (node (lf 134702322573477) (lf 117653516222531) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 9150395804158429397038) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 16845668388) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704687637) (lf 3342697) (lf 1044943977013116998) (lf 5704687637)) (node (lf 1007679) (lf 819750793317302288) (lf 1007679) (lf 1007679)) (node (lf 8120901705) (lf 963869282746941492) (lf 8120901705) (lf 8120901705)) (node (lf 66528305913909) (lf 1130538762373087342) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 125906229502117) (lf 10939531280) (lf 135255500439656) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 963864884028997672) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876131) (lf 9371909869724328706120) (lf 1876131) (lf 1876131)) (node (lf 66528306077785) (lf 114358336749576) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 792728653582860428) (lf 107214061338670) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 1144052852273938472) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 9372081032898448162936) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3482023) (lf 1044931880103510030) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 8560117990604973473806) (lf 286725)) (node (lf 1433647) (lf 1080971124630487086) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 7895990184446622285868) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404873) (lf 1130494775062216712) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 4899086345) (lf 3522875) (lf 891809494249029668) (lf 4899086345)) (node (lf 134702322458773) (lf 131954482479188) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 7896026214343152943150) (lf 16309182611) (lf 16309182611)) (node (lf 13503584177088541540398) (lf 1130522264866586662) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 188435) (lf 3244399) (lf 13960085584) (lf 188435)) (node (lf 2056383) (lf 95663954444304) (lf 2056383) (lf 2056383)) (node (lf 136354006221000) (lf 1080962874132398132) (lf 136354006221000) (lf 136354006221000)) (node (lf 112434676557187077582389332) (lf 5239505895649074839560) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1026915284114751620) (lf 136352529055760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503909063) (lf 819750793317302312) (lf 15503909063) (lf 15503909063)) (node (lf 1990891) (lf 9150666034429723279432) (lf 1990891) (lf 1990891)) (node (lf 13872496543863466164280) (lf 129751499767816) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335443) (lf 3490065) (lf 9076536755975767752724) (lf 1335443)) (node (lf 131403384971431) (lf 1116999922052169780) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 819749695819005996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 1130494775330652172) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3244363) (lf 9002893903664964468772) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 131954482479200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 9371864819434403758126) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114718383) (lf 1130511270958104632) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825393673) (lf 3252619) (lf 114361557975096) (lf 3825393673)) (node (lf 1564847) (lf 100062001020944) (lf 1564847) (lf 1564847)) (node (lf 2056415) (lf 9371846809433940754486) (lf 2056415) (lf 2056415)) (node (lf 2023543) (lf 7674521149379438624776) (lf 2023543) (lf 2023543))) (node (node (lf 1035927981061849222) (lf 109955994943523) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 1144013269854748712) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 1117004865827766348) (lf 6778560549) (lf 6778560549)) (node (lf 1121531563521802424) (lf 8560027917512914272268) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 6125057705276382412822) (lf 13221568645)) (node (lf 3557187603) (lf 1135014320695902262) (lf 3557187603) (lf 3557187603)) (node (lf 16040648847) (lf 9371864818334892130348) (lf 16040648847) (lf 16040648847)) (node (lf 110016824881924623630630988) (lf 1130537656418992142) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1171471) (lf 3359063) (lf 135250937036836) (lf 1171471)) (node (lf 7010591510958326464662) (lf 1144052852273938499) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 9150666020136072118318) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507191877809) (lf 1130538759554515012) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14765162636) (lf 3506557) (lf 114362363281476) (lf 14765162636)) (node (lf 1663171) (lf 1080976068271767568) (lf 1663171) (lf 1663171)) (node (lf 6510338135) (lf 9371909859828724056118) (lf 6510338135) (lf 6510338135)) (node (lf 136905775538359) (lf 882802293115224072) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1400875) (lf 136347495456808) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 1144024264971190312) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 138546787385428) (lf 7047274567) (lf 7047274567)) (node (lf 114852565098911132447113276) (lf 127552744914956) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764917767) (lf 3506479) (lf 7674674279463350894614) (lf 4764917767)) (node (lf 64325255864341) (lf 963882483530252364) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843385361) (lf 9298239971626505338924) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307497500845) (lf 1130494776001740822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023080250834952) (lf 3539297) (lf 127554489745446) (lf 1225023080250834952)) (node (lf 8120639529) (lf 819749693805658128) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882121) (lf 918833285667848244) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880275) (lf 1130538760896692312) (lf 16577880275) (lf 16577880275))) (node (node (lf 24741763391493) (lf 98966985670672) (lf 118761215164496) (lf 24741763391493)) (node (lf 125907840311429) (lf 136347495694352) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401323098192) (lf 9371864833728054919240) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9372063017957968232630) (lf 7969876220142187741192) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11068532865973856010252) (lf 1135014320024813612) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262138234951729288) (lf 1117010363385823272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 9372062999808240975958) (lf 16577781927) (lf 16577781927)) (node (lf 9408965512754617893054) (lf 8560027918612425900046) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 118756785979406) (lf 1106053)) (node (lf 11142328850567594852390) (lf 1135002771931029550) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344237589254090412032012) (lf 9297942734051098345516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899593) (lf 1130512367248523272) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9195012228) (lf 3195205) (lf 7231952429390097743908) (lf 9195012228)) (node (lf 1098977826827436180) (lf 138551552344148) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972254741) (lf 9297978763947629002798) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735783) (lf 16845684774) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838921751) (lf 3375473) (lf 15839133804) (lf 5838921751)) (node (lf 137451705614506) (lf 1144009971319816208) (lf 137451705614506) (lf 137451705614506)) (node (lf 761931) (lf 9150666023434607001652) (lf 761931) (lf 761931)) (node (lf 136905641320629) (lf 76974940848136) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 30239724216359) (lf 138551552344080) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 963865983540641832) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 963882476215369804) (lf 1990819) (lf 1990819)) (node (lf 136905775554793) (lf 792711609138135052) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 872488965) (lf 3424537) (lf 936845489449074708) (lf 872488965)) (node (lf 8781505959783715651750) (lf 918834384642424867) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027415751) (lf 9150404810258172526636) (lf 14027415751) (lf 14027415751)) (node (lf 1941613) (lf 1130517865075179532) (lf 1941613) (lf 1941613))) (node (node (lf 42332338626571) (lf 3391821) (lf 8560181053094384680996) (lf 42332338626571)) (node (lf 135802102669491) (lf 138546787385411) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 1116988373153251374) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946257) (lf 1130533261190987832) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5972860937) (lf 3375481) (lf 127555697705016) (lf 5972860937)) (node (lf 17114325167) (lf 1144014369366392848) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967398977738) (lf 9150503894947532996662) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69827109511271) (lf 6125057697579801018376) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 57727112241189) (lf 112155286634531) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 100062001020968) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 9298239989218691383372) (lf 15638241477) (lf 15638241477)) (node (lf 2056315) (lf 90169349013516) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 7305649325995941199894) (lf 11074183301)) (node (lf 12148170899) (lf 109956800512067) (lf 12148170899) (lf 12148170899)) (node (lf 1071971074081079438) (lf 1116987273641623596) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057873069) (lf 1130494775867523092) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3154239499) (lf 3359067) (lf 972874287676063782) (lf 3154239499)) (node (lf 9076653869361651826838) (lf 100059182333968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 9372062977818008420398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132506789224625) (lf 1130537660177088582) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 157236471513102) (lf 3408255) (lf 127556503011396) (lf 157236471513102)) (node (lf 55530505183301) (lf 117653516222480) (lf 55530505183301) (lf 55530505183301)) (node (lf 778327) (lf 1144014369366736950) (lf 778327) (lf 778327)) (node (lf 136905775440087) (lf 1044931879700856840) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15772000427) (lf 139651063988264) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 1080976068271767592) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 1144046255204073556) (lf 7449927719) (lf 7449927719)) (node (lf 139105000063196) (lf 6789068429939049660430) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 118757322850326) (lf 11208302727)) (node (lf 93091568025198314593337364) (lf 112163273048140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078755344) (lf 6715425586424339398702) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8855504637150434525356) (lf 1130522263792844822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 3260771) (lf 972878686393663544) (lf 10134659219)) (node (lf 16711622837) (lf 963864884028997648) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769429) (lf 9371864822732938641460) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007157) (lf 1130537662458789992) (lf 2007157) (lf 2007157))) (node (node (lf 55528894275589) (lf 112155286593552) (lf 134154378182736) (lf 55528894275589)) (node (lf 1026930679425286276) (lf 1135039055815114768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942187) (lf 1117002666804412488) (lf 942187) (lf 942187)) (node (lf 2039929) (lf 7674737322161552801800) (lf 2039929) (lf 2039929))) (node (node (lf 95119232770189) (lf 878300895061114926) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175328511995280900106) (lf 136347495694376) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129454227497) (lf 1144046255204073568) (lf 62129454227497) (lf 62129454227497)) (node (lf 3219847) (lf 792724803412082702) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 792716007721582612) (lf 1597573)) (node (lf 97318524510375) (lf 819754099167117364) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 810742496564248620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992019110461640) (lf 1130533257969762312) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13422895238) (lf 3342661) (lf 8707691955289546227748) (lf 13422895238)) (node (lf 31339772698647) (lf 117660831187030) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 900815589428756526) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735727) (lf 138002669371472) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100065692762246) (lf 3539313) (lf 7674728341350577111096) (lf 100065692762246)) (node (lf 1564735) (lf 98962489376784) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 9372062981116543303732) (lf 680011) (lf 680011)) (node (lf 136905641205941) (lf 6789041405042750504968) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88859811120682653817520134) (lf 94560953106467) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 1135002771930857512) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 1135019264605585484) (lf 7852597349) (lf 7852597349)) (node (lf 136905775456441) (lf 6051207673089068548108) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 7674674278363839266836) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 100066497658934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027382927) (lf 900814489111822380) (lf 14027382927) (lf 14027382927)) (node (lf 59930564993069) (lf 1130537656284774412) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 8560262117887677497380) (lf 81000834017446539126980612)) (node (lf 135802102669479) (lf 139646433230915) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881991) (lf 8855401021365870575662) (lf 122610110881991) (lf 122610110881991)) (node (lf 1657386792662171728) (lf 16845832248) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1261056275651919880) (lf 3539321) (lf 135252279214136) (lf 1261056275651919880)) (node (lf 12752191664) (lf 109957605818384) (lf 12752191664) (lf 12752191664)) (node (lf 8389402717) (lf 1080963973643927606) (lf 8389402717) (lf 8389402717)) (node (lf 66528440148023) (lf 792724803009429512) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 31338833158153) (lf 117660831105064) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745161) (lf 1144014369366392872) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 9372081008709192351820) (lf 15906676901) (lf 15906676901)) (node (lf 2089211) (lf 972874285931233292) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006706695) (lf 3457321) (lf 90170020102166) (lf 1006706695)) (node (lf 16308920467) (lf 1080973869248479267) (lf 16308920467) (lf 16308920467)) (node (lf 1712209) (lf 8855401020266358947884) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 1130512368053829652) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95667109314694) (lf 3539291) (lf 7674674288259443916838) (lf 95667109314694)) (node (lf 3825655861) (lf 117653515862032) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 819754094670823476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367650955440) (lf 1130534362313244752) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 352291) (lf 3539327) (lf 114362497499206) (lf 352291)) (node (lf 46734412128261) (lf 138546787287056) (lf 46734412128261) (lf 46734412128261)) (node (lf 2089183) (lf 9372062982216054931510) (lf 2089183) (lf 2089183)) (node (lf 140204310421687) (lf 7969822176946659196936) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8633859947400709554314) (lf 900814488306286627) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 117653516222504) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1080981565830070358) (lf 16040927463) (lf 16040927463)) (node (lf 14093884496544902529086) (lf 6789077437138304417806) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 135249997512726) (lf 13355835527)) (node (lf 101716973740197) (lf 1135019264605519907) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948553) (lf 7896017207143898185774) (lf 16174948553) (lf 16174948553)) (node (lf 1957999) (lf 1130538756467507222) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 3178857) (lf 891820490170613828) (lf 14161436819)) (node (lf 499755) (lf 1135001672419213328) (lf 499755) (lf 499755)) (node (lf 66526963769417) (lf 1116991671688134708) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329415221) (lf 1130537662727225452) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274414891845003001860) (lf 117653516083216) (lf 134154915053656) (lf 88255274414891845003001860)) (node (lf 12027664485213765386246) (lf 1144052852273938448) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925349) (lf 8855401035659521736776) (lf 1925349) (lf 1925349)) (node (lf 66528440295513) (lf 7969930263337716285448) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 130304007577765) (lf 918829986595848227) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925323) (lf 1135039055815114792) (lf 1925323) (lf 1925323)) (node (lf 66527500509225) (lf 9298276037806919712880) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 882802293517877262) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3375377) (lf 7231862348601457147924) (lf 1597575)) (node (lf 97318524477583) (lf 98962489499700) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 9297969755648862617644) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 16845438984) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033287691) (lf 3260743) (lf 101166076067876) (lf 5033287691)) (node (lf 65424633258007) (lf 1135024766928781398) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400518164) (lf 918829987938271278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040943791) (lf 138004682637422) (lf 16040943791) (lf 16040943791))) (node (node (lf 117659959222406) (lf 3309941) (lf 108863999754296) (lf 117659959222406)) (node (lf 516143) (lf 1144013269854748688) (lf 516143) (lf 516143)) (node (lf 1810635) (lf 900819987475267638) (lf 1810635) (lf 1810635)) (node (lf 1135043461982863540) (lf 7674512142180183867400) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 127005875298439) (lf 107214061027368) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745223) (lf 98961684070440) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 9150548943038434689100) (lf 7315693637) (lf 7315693637)) (node (lf 136905641107641) (lf 6789140486433576091660) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 118757188632596) (lf 4630814725)) (node (lf 16174686381) (lf 1080963973643788342) (lf 16174686381) (lf 16174686381)) (node (lf 16040681671) (lf 918828888426643500) (lf 16040681671) (lf 16040681671)) (node (lf 68727060930605) (lf 1130511268139532302) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11610988677) (lf 3375445) (lf 9076843009546522525732) (lf 11610988677)) (node (lf 135801968418967) (lf 1135039060579942512) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 1080959575597514798) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192107217) (lf 1130531062973005892) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1261056277933621256) (lf 3391869) (lf 108864805060676) (lf 1261056277933621256)) (node (lf 614467) (lf 1144024264971190288) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 963870382258569270) (lf 16980353229) (lf 16980353229)) (node (lf 69826975031351) (lf 8560036922513145774088) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10920724715757726105608) (lf 131948911853603) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128106595147973) (lf 109957605818408) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 1135024762163740756) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 14020088513050675347548) (lf 101164465455116) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1543626759) (lf 3506477) (lf 936845489583292438) (lf 1543626759)) (node (lf 29140480991253) (lf 1144024264971190339) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 1080958476085887020) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091565) (lf 1130534358286712852) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44531361882121) (lf 3440993) (lf 114360350015526) (lf 44531361882121)) (node (lf 8120639543) (lf 138546786926608) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 7896107282434980642868) (lf 5973401685) (lf 5973401685)) (node (lf 7986896979) (lf 1130531064315183192) (lf 7986896979) (lf 7986896979))) (node (node (lf 1400995) (lf 94568939094032) (lf 129755660517446) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 1117010363385823248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 918844281589432392) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310192311) (lf 9076626821371245559816) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11068316684945203691532) (lf 94563637682220) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906121) (lf 138546787287080) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577847527) (lf 9150666042126304673878) (lf 16577847527) (lf 16577847527)) (node (lf 1148555360443678942) (lf 6789140487533087719438) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 7305658340891777351716) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 117660831105108) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 9297969756748374245422) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324271) (lf 138000521805862) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147925139) (lf 3195245) (lf 13288996934) (lf 12147925139)) (node (lf 417835) (lf 900815587817930768) (lf 417835) (lf 417835)) (node (lf 136903762043081) (lf 8855401024664405458996) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329300565) (lf 16846274670) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 125905692565637) (lf 6442999824) (lf 134156257230956) (lf 125905692565637)) (node (lf 14430052551) (lf 94564442800168) (lf 14430052551) (lf 14430052551)) (node (lf 1925351) (lf 1080973869248675912) (lf 1925351) (lf 1925351)) (node (lf 66528306077753) (lf 8560262102494514708488) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1062946280693907620) (lf 963877534318641198) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388921925) (lf 6641611587432091074604) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751456828358694338600) (lf 1130480481410842632) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3514795) (lf 1098975075632054286) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286727) (lf 3227913) (lf 101164599672846) (lf 286727)) (node (lf 25841409253391) (lf 1116988376039227438) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 783720899605282860) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915977) (lf 138000521560072) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 40134926016521) (lf 3350935) (lf 972874287541846052) (lf 40134926016521)) (node (lf 828761849185206420) (lf 136347495596099) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1089988771729391762) (lf 819750796135940142) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140203907735787) (lf 1130531060959739942) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 188423) (lf 3285391) (lf 1044953872617767000) (lf 188423)) (node (lf 1466539) (lf 1080959575597105168) (lf 1466539) (lf 1466539)) (node (lf 16644776136) (lf 1116991671688233012) (lf 16644776136) (lf 16644776136)) (node (lf 112434676557187077582389300) (lf 6051162634893771505672) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1026919682161262724) (lf 138546786885648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430036103) (lf 900815587817930792) (lf 14430036103) (lf 14430036103)) (node (lf 1925315) (lf 9298239987019668127816) (lf 1925315) (lf 1925315)) (node (lf 13872496543863466033208) (lf 134149546344456) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597587) (lf 3522833) (lf 90169885884436) (lf 1597587)) (node (lf 131404458746023) (lf 1135014320561684532) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 7896026213243641315372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 138000521592844) (lf 16040943819) (lf 16040943819))) (node (node (lf 909820592747806859) (lf 3293515) (lf 9076680879959936892964) (lf 909820592747806859)) (node (lf 93696104703966975552176150) (lf 136347495694403) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426781003799) (lf 963865983540953134) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372026984762366017710) (lf 1130512370469748792) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972877321) (lf 3277175) (lf 8560262128882793775160) (lf 5972877321)) (node (lf 2089151) (lf 1080963973643681808) (lf 2089151) (lf 2089151)) (node (lf 1728715) (lf 918834385179476022) (lf 1728715) (lf 1728715)) (node (lf 69827109511283) (lf 7969669054559328321544) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 8486322024707295297670) (lf 109962102112296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 900819985864507432) (lf 44535120437257) (lf 44535120437257)) (node (lf 107598678076773038304034852) (lf 1135019264605683788) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 9187586568371679461560) (lf 8781388846397831544844) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 792723704437309462) (lf 10000375941)) (node (lf 7717953587) (lf 1144014371850010678) (lf 7717953587) (lf 7717953587)) (node (lf 16040845455) (lf 963864884029325356) (lf 16040845455) (lf 16040845455)) (node (lf 110016382146554406048989228) (lf 1130538755930636302) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1140973579) (lf 3408215) (lf 828759099599945766) (lf 1140973579)) (node (lf 9076653869361651925158) (lf 1144052856904466556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068439) (lf 9298239972726016966702) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507057856721) (lf 16845930564) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 157234323701774) (lf 3539325) (lf 8560262135479863541828) (lf 157234323701774)) (node (lf 1728707) (lf 1117004865827602448) (lf 1728707) (lf 1728707)) (node (lf 8523620447) (lf 1080963973644025910) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672231) (lf 891809492369981448) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 3154485291) (lf 138549404860456) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 112155823800360) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 139646433230932) (lf 7047274535) (lf 7047274535)) (node (lf 139104664527069) (lf 129751768203276) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4765048839) (lf 3195187) (lf 101165136543766) (lf 4765048839)) (node (lf 64324987297813) (lf 112156629106723) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192721) (lf 9372026947921477763116) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127393965) (lf 138000521674774) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1204243) (lf 3162467) (lf 129753513033766) (lf 1204243)) (node (lf 12416639157) (lf 900814488306286608) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 918833286473154612) (lf 5973401673) (lf 5973401673)) (node (lf 16577880243) (lf 16846094424) (lf 16577880243) (lf 16577880243))) (node (node (lf 55528357437477) (lf 100066497314832) (lf 9076843033735778336848) (lf 55528357437477)) (node (lf 1026932878649893058) (lf 138546787385360) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 843877) (lf 963880277192114248) (lf 843877) (lf 843877)) (node (lf 9150697582724241866934) (lf 8560172030501967134728) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 97318390292645) (lf 1144021519279570988) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769480) (lf 1135024762163740712) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 9372081014206750490710) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 8781388847497343172622) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 127552879132686) (lf 1138821)) (node (lf 11142328842320922066958) (lf 1135014320159031342) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827885064449117683724) (lf 9371729710346070769708) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803273) (lf 1130517864806744072) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 109960357789828) (lf 3227973) (lf 7305739405685070168100) (lf 109960357789828)) (node (lf 1098979476296204436) (lf 139646433132611) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 64327403610133) (lf 9371765740242601426990) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194343) (lf 138001058758712) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838921751) (lf 3408241) (lf 15973351534) (lf 5838921751)) (node (lf 4094074925) (lf 900818886352863248) (lf 4094074925) (lf 4094074925)) (node (lf 778323) (lf 9298239976024551850036) (lf 778323) (lf 778323)) (node (lf 139104664576181) (lf 5534662808028219293704) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25841275035655) (lf 139648916504592) (lf 25841275035655) (lf 25841275035655)) (node (lf 44535120453701) (lf 95663954444328) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 112156629172300) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 136905775554777) (lf 6789041407241773760524) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 972874286468104212) (lf 2483101701)) (node (lf 8781442908838841073806) (lf 100061195821110) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730827) (lf 9297978762848117375020) (lf 16040730827) (lf 16040730827)) (node (lf 68727060930667) (lf 1130522263121756172) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 24740152582149) (lf 3457357) (lf 8781541981979301953572) (lf 24740152582149)) (node (lf 105015777091751) (lf 138551552344160) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 1135002771931168814) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856913489) (lf 1130534360702631992) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5973155861) (lf 3408249) (lf 129754720993336) (lf 5973155861)) (node (lf 1564857) (lf 918844280247222288) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 9298077847537477845046) (lf 1810525) (lf 1810525)) (node (lf 69827109511255) (lf 792723703497785352) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 31338833174537) (lf 112161125400616) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333810761) (lf 1080963973643681832) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 9372026965513663807564) (lf 15638241445) (lf 15638241445)) (node (lf 1024123) (lf 792724803277864972) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 7969732112650693017622) (lf 13221666949)) (node (lf 16308936883) (lf 109964249694280) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065159822) (lf 1135001672419541036) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104127639757) (lf 138000521658388) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961448974183116652550) (lf 3391835) (lf 1044931881714122790) (lf 9961448974183116652550)) (node (lf 9076653868811560468630) (lf 109955994943504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 9372080992216517935150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367919587536) (lf 1130538759688732742) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1288081174635397134) (lf 3441023) (lf 129755526299716) (lf 1288081174635397134)) (node (lf 42336097181701) (lf 6443139088) (lf 42336097181701) (lf 42336097181701)) (node (lf 1040479) (lf 9298239977124063477814) (lf 1040479) (lf 1040479)) (node (lf 136905775440055) (lf 11812274184) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11745452171) (lf 783720896249823267) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 1117004865827602472) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798663) (lf 1135043453861691476) (lf 7986798663) (lf 7986798663)) (node (lf 1139548161054703836) (lf 6051207674188580175886) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355786375) (lf 3506485) (lf 129752439291926) (lf 13355786375)) (node (lf 93091568007182266614972436) (lf 1080976068271767587) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12396716473473078722576) (lf 7379508373079091216430) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9298240007368015970476) (lf 1130531059885998102) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013707411) (lf 3309923) (lf 1044936280431722552) (lf 12013707411)) (node (lf 136351858475188) (lf 94564442800144) (lf 136351858475188) (lf 136351858475188)) (node (lf 6510288981) (lf 963869282075836468) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867123) (lf 1130538761970434152) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88253503491431971867082756) (lf 112163272884240) (lf 127557845188696) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 1144046255204073488) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942115) (lf 1135017065582329928) (lf 942115) (lf 942115)) (node (lf 66528440393833) (lf 7969885227341442498568) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 130303739125925) (lf 819750800632234030) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679563) (lf 138546787385384) (lf 1679563) (lf 1679563)) (node (lf 66528037642313) (lf 1135043453861691488) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293443) (lf 6789149494732342476814) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 7674521155976508391444) (lf 1138823)) (node (lf 97318524510351) (lf 98966985932852) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082885) (lf 7896017206044386557996) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425608) (lf 1130534357481406472) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13422895236) (lf 3162439) (lf 8781478931584518651940) (lf 13422895236)) (node (lf 65424767508519) (lf 1080981571400237142) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 9298059828740921819182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194287) (lf 138003206242392) (lf 16175194287) (lf 16175194287))) (node (node (lf 117657878806662) (lf 3178869) (lf 8560172056890246201400) (lf 117657878806662)) (node (lf 4228309039) (lf 1080962874132037648) (lf 4228309039) (lf 4228309039)) (node (lf 12765696389844770111562) (lf 9372080995515052818484) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104664461493) (lf 8559928836122088685576) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811120685952352403462) (lf 94568939094056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 1144009971319816232) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258181) (lf 1144026463994544204) (lf 7047258181) (lf 7047258181)) (node (lf 136905775325369) (lf 82472767504396) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 101165002326036) (lf 4630618117)) (node (lf 11879702701) (lf 107214598307894) (lf 11879702701) (lf 11879702701)) (node (lf 16040845521) (lf 7896107278036934131756) (lf 16040845521) (lf 16040845521)) (node (lf 68727060930661) (lf 16845471756) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11610988683) (lf 3162451) (lf 8781623046772594769956) (lf 11610988683)) (node (lf 135802102669463) (lf 139651063988320) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881943) (lf 9150548926545760272430) (lf 122610110881943) (lf 122610110881943)) (node (lf 1657386792662138960) (lf 891820486613844036) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1261056277933637652) (lf 3187075) (lf 7674737355146901635140) (lf 1261056277933637652)) (node (lf 1597507) (lf 1080973869248479248) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 1116992771199762486) (lf 6241820749) (lf 6241820749)) (node (lf 69826975260759) (lf 6789149491433807593480) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 57728185999397) (lf 10939531304) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877828) (lf 918844280247222312) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 117654187327572) (lf 16443547845) (lf 16443547845)) (node (lf 2056435) (lf 11812306956) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3375405) (lf 792724803948953622) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 1080973874818842696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 9150548925446248644652) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 1130522263658627092) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9346855575561) (lf 3318163) (lf 8707691956389057855526) (lf 9346855575561)) (node (lf 66524279136309) (lf 6442778640) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 9150404814656219037748) (lf 1777753) (lf 1777753)) (node (lf 1085497268139327664) (lf 1130537660848177232) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 417827) (lf 131954482479139) (lf 8560262136579375169606) (lf 417827)) (node (lf 97926681115943860034904130) (lf 139646433132560) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 53332690018385) (lf 9372080996614564446262) (lf 53332690018385) (lf 53332690018385)) (node (lf 135805995245751) (lf 8560117987306438590472) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1417261) (lf 900827139401121836) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 6443139112) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 1117010363385905238) (lf 16577798375) (lf 16577798375)) (node (lf 14093884496544902398014) (lf 82472901722126) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 792724804888477732) (lf 11208417415)) (node (lf 134702591025331) (lf 1135019269370642508) (lf 134702591025331) (lf 134702591025331)) (node (lf 132505178579145) (lf 810743596881182766) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574827) (lf 16845553686) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 945853788350218387) (lf 3211625) (lf 1044942877501489220) (lf 945853788350218387)) (node (lf 516147) (lf 1144008871808172048) (lf 516147) (lf 516147)) (node (lf 6510288969) (lf 1135006070466052148) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867093) (lf 16846258284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88255274414894044026257412) (lf 117660831105040) (lf 129757942218856) (lf 88255274414894044026257412)) (node (lf 12027736542807803314182) (lf 900814488306286632) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990885) (lf 9150548940839411433544) (lf 1990885) (lf 1990885)) (node (lf 66528440295481) (lf 8560226073697495678984) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 130304007577741) (lf 918841538044854318) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663115) (lf 1144046255204073512) (lf 1663115) (lf 1663115)) (node (lf 108807751488355205487820872) (lf 9372063014101892137072) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3416479) (lf 936845489046421518) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204363) (lf 3408145) (lf 7305649324896429572116) (lf 1204363)) (node (lf 131403519221927) (lf 107214464090164) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886822541) (lf 9371756731943835041836) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960523) (lf 1130481581190922252) (lf 7449960523) (lf 7449960523))) (node (node (lf 9597722763) (lf 3293511) (lf 7305793448880598712356) (lf 9597722763)) (node (lf 65424633159703) (lf 1144031961552699459) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 8855355985369596788782) (lf 1761367) (lf 1761367)) (node (lf 17114718439) (lf 138005085290612) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675913) (lf 3342709) (lf 7969930289725995352120) (lf 1543675913)) (node (lf 8523341871) (lf 918834384642424848) (lf 8523341871) (lf 8523341871)) (node (lf 2056413) (lf 8855337975369133785142) (lf 2056413) (lf 2056413)) (node (lf 1117027414004498612) (lf 81372987424776) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 819750800901554310) (lf 107214463729704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 963869282075574312) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 9298122895628379537484) (lf 7315693605) (lf 7315693605)) (node (lf 136904835801273) (lf 7231862344203410636812) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 129752305074196) (lf 9463472261)) (node (lf 131953275027628) (lf 1116992774085738550) (lf 131953275027628) (lf 131953275027628)) (node (lf 13624729743) (lf 8855355984270085161004) (lf 13624729743) (lf 13624729743)) (node (lf 62129722466349) (lf 1130522263255973902) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758472325) (lf 3391829) (lf 127554355527716) (lf 13758472325)) (node (lf 105015642742935) (lf 1144046259834699888) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 1116988373153349678) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192107185) (lf 1130533261996294212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220749) (lf 3416479) (lf 7969930296323065118788) (lf 1220749)) (node (lf 680003) (lf 112155823800336) (lf 680003) (lf 680003)) (node (lf 1810637) (lf 8855401025763917086774) (lf 1810637) (lf 1810637)) (node (lf 113038991888536552793096246) (lf 8707610875103090622472) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10920940896786378440740) (lf 131952334995496) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 110514274869385) (lf 1080973869248479272) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 1144031961552699476) (lf 1892455) (lf 1892455)) (node (lf 14020088513050675347516) (lf 8707800028486463782924) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617368583) (lf 3359023) (lf 972874286602321942) (lf 2617368583)) (node (lf 64324987412517) (lf 1144024269602144328) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418129) (lf 1116987273641721900) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057627309) (lf 1130537656821645332) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1224988445433233416) (lf 3473761) (lf 8560262118987189125158) (lf 1224988445433233416)) (node (lf 3825639465) (lf 139646432772112) (lf 3825639465) (lf 3825639465)) (node (lf 53332287348809) (lf 900818887963639860) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896691) (lf 1130533263338471512) (lf 16577896691) (lf 16577896691))) (node (node (lf 1466531) (lf 107213926793232) (lf 134153707094086) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 1135024762163740688) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 8855355999663247949896) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 135805189939383) (lf 101164197019656) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11068532865973856059428) (lf 94568939520044) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560262142083443769540) (lf 139646433132584) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 9298239994716249522262) (lf 16040911047) (lf 16040911047)) (node (lf 1148555360443678910) (lf 7231862345302922264590) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1122313) (lf 3440955) (lf 7969741127546529169444) (lf 1122313)) (node (lf 101716973625493) (lf 6443139139) (lf 101716973625493) (lf 101716973625493)) (node (lf 102158438002440724053245970) (lf 9371756733043346669614) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826438291503) (lf 1130504672680280102) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147925125) (lf 3244397) (lf 972891880533196880) (lf 12147925125)) (node (lf 11585104751533025017898) (lf 918829986595848208) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 14564376776) (lf 9150548929844295155764) (lf 14564376776) (lf 14564376776)) (node (lf 68727329300533) (lf 1130538762775740532) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 125906229436549) (lf 13087014928) (lf 135255768875116) (lf 125906229436549)) (node (lf 15503794375) (lf 1080958476085461032) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 1117002666804510792) (lf 1990887) (lf 1990887)) (node (lf 66528305946681) (lf 118756383326216) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1062946280693907596) (lf 95668451147822) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 59928551710789) (lf 6715398563727063498796) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205487591464) (lf 1130481580922486792) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3547567) (lf 11812323342) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3293449) (lf 114358739402766) (lf 548871)) (node (lf 61026049777679) (lf 1116999921649516590) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 8855220876281263800364) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803301) (lf 1130504670667014152) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 4899282953) (lf 3547567) (lf 1044931881579905060) (lf 4899282953)) (node (lf 1098979476296319140) (lf 136352529055828) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327135158341) (lf 8855256906177794457646) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194347) (lf 1130533259983028262) (lf 16175194347) (lf 16175194347))) (node (node (lf 450583) (lf 3309935) (lf 14496956504) (lf 450583)) (node (lf 2056371) (lf 1116988373152940048) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 1135006070466150452) (lf 778333) (lf 778333)) (node (lf 112434528969722038816768052) (lf 792710509358055432) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8412526040113556504708) (lf 138549404860432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777927) (lf 918829986595848232) (lf 15503777927) (lf 15503777927)) (node (lf 1925283) (lf 9372026963314640552008) (lf 1925283) (lf 1925283)) (node (lf 113643491687329514818043960) (lf 5460875833932270125068) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 792724803814735892) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 1144021519816441908) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 819749696624312364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 1130504670935449612) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3342667) (lf 107763145932836) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 136352529055840) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 95663954755630) (lf 65426780905495) (lf 65426780905495)) (node (lf 1974385) (lf 1130522266074546232) (lf 1974385) (lf 1974385))) (node (node (lf 5973155863) (lf 3309943) (lf 118759604551736) (lf 5973155863)) (node (lf 12819292335) (lf 1116992771199516688) (lf 12819292335) (lf 12819292335)) (node (lf 2056403) (lf 918834385984782390) (lf 2056403) (lf 2056403)) (node (lf 66528440377431) (lf 8559964864919107715080) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 31338833174565) (lf 109955995164712) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745221) (lf 918834384642424872) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 1144026463994642508) (lf 15906709733) (lf 15906709733)) (node (lf 1121531562716496056) (lf 9002749775282748817420) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 6789140491931134230550) (lf 11074117765)) (node (lf 92487031301390908245950482) (lf 1144021519950659638) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978771065159878) (lf 94564443127852) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104396091627) (lf 16845488142) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973575) (lf 3424599) (lf 882802295128490022) (lf 1140973575)) (node (lf 9076653869361651925142) (lf 94560953106448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 9372026949020989390894) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057856689) (lf 1130531063107223622) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 157236471185422) (lf 3359103) (lf 118760409858116) (lf 157236471185422)) (node (lf 1613893) (lf 1135019264605519888) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 1116992771199860790) (lf 794719) (lf 794719)) (node (lf 140204444672215) (lf 936845488643768328) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11745468587) (lf 138551552344104) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 963882476215304232) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986864231) (lf 1117024657037197396) (lf 7986864231) (lf 7986864231)) (node (lf 139105000128748) (lf 6051198666989325418510) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 108861718052886) (lf 9597689991)) (node (lf 93089501971846011145191444) (lf 112161125564492) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396644407632368042000) (lf 9372062976718496792620) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298240007368016167116) (lf 1130504671606538262) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1543675923) (lf 3195235) (lf 882806693846089784) (lf 1543675923)) (node (lf 136901614297269) (lf 918828887084204048) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901719) (lf 8855355988668131672116) (lf 8120901719) (lf 8120901719)) (node (lf 16309182643) (lf 1130533264412213352) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139809902597) (lf 107214597963792) (lf 127557308317776) (lf 29139809902597)) (node (lf 918844288368394372) (lf 139646433230864) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 876645) (lf 109957605916744) (lf 876645) (lf 876645)) (node (lf 9372063017957162926262) (lf 9002893888271801679880) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 97318390292621) (lf 810743593928343587) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443753096) (lf 1144031961552699432) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 1117024657037197408) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 9076536752677232869390) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 129751902421006) (lf 1204357)) (node (lf 11142328850567594852366) (lf 1144009973803499566) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947084) (lf 7379508371979579588652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063176) (lf 1130522262853320712) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 109960357789828) (lf 3260741) (lf 7969822192339821985828) (lf 109960357789828)) (node (lf 1499191) (lf 139651063988308) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 7527172397661583638574) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 138001864065092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145171) (lf 3457393) (lf 16376004724) (lf 118209782145171)) (node (lf 8389107765) (lf 98961684070416) (lf 8389107765) (lf 8389107765)) (node (lf 778315) (lf 9372026952319524274228) (lf 778315) (lf 778315)) (node (lf 139104933028069) (lf 6051171642093026263048) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 56628003282983) (lf 139646432993296) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964805) (lf 1080959575597105192) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 1080976068271833164) (lf 1876069) (lf 1876069)) (node (lf 136905775554745) (lf 78074720927756) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4630585349) (lf 3522841) (lf 1098975076034707476) (lf 4630585349)) (node (lf 8781505959783715651726) (lf 963870381587218467) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966988999) (lf 9371765739143089799212) (lf 14966988999) (lf 14966988999)) (node (lf 68726792478797) (lf 1130531059214909452) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42334217707533) (lf 3178833) (lf 108862657576996) (lf 42334217707533)) (node (lf 135802505339063) (lf 139646433230883) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415315) (lf 1144009971320127534) (lf 135804250415315) (lf 135804250415315)) (node (lf 62129722695761) (lf 1130537659237564472) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5973155849) (lf 3424633) (lf 130854232637496) (lf 5973155849)) (node (lf 1564849) (lf 109956800512016) (lf 1564849) (lf 1564849)) (node (lf 6510321749) (lf 9371864823832450269238) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511223) (lf 6789140484234552836104) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 57728185999399) (lf 112163272884264) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933703852041) (lf 1116992771199516712) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 9298276018015710412876) (lf 16443613413) (lf 16443613413)) (node (lf 1040507) (lf 91268860657676) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221798021) (lf 3408169) (lf 8560027923010472411158) (lf 13221798021)) (node (lf 12282388627) (lf 963880282359513160) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065127054) (lf 1144008871808499756) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 139104127639725) (lf 1130504671472320532) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222795) (lf 3440987) (lf 1107982276497424422) (lf 11745222795)) (node (lf 1515577) (lf 112155286634512) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 7527091336166825705524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367919587504) (lf 16845946950) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 303139) (lf 3473791) (lf 8560226107782356140102) (lf 303139)) (node (lf 55531042054213) (lf 131948912214032) (lf 55531042054213) (lf 55531042054213)) (node (lf 1827031) (lf 9372026953419035902006) (lf 1827031) (lf 1827031)) (node (lf 136905775308983) (lf 7231952413996934955016) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15772016811) (lf 878297596391964716) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 1135019264605519912) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 1144050653250650196) (lf 7986798631) (lf 7986798631)) (node (lf 2089087) (lf 6124994650483552600078) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3522869) (lf 130851950936086) (lf 10134610055)) (node (lf 93091568025196665124454420) (lf 1080976073842098252) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027432137) (lf 7527082325669036064814) (lf 14027432137) (lf 14027432137)) (node (lf 9298226494919463764140) (lf 1130533258909286422) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161191059) (lf 3342691) (lf 1107986675215024184) (lf 14161191059)) (node (lf 516157) (lf 1080958476085461008) (lf 516157) (lf 516157)) (node (lf 5973385289) (lf 98962489638964) (lf 5973385289) (lf 5973385289)) (node (lf 66528306159701) (lf 16846225512) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88255274414894044227608610) (lf 5637693456) (lf 9003074076237361938520) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 1135043453861691408) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1144024264971288648) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528440393817) (lf 8560181037701221892104) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 130303739125901) (lf 878301994572759086) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 139646433230888) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642281) (lf 1144050653250650208) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 91268994875406) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 6125057704176870785044) (lf 1204359)) (node (lf 131403519221931) (lf 107214463991860) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323589) (lf 810742497369554988) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117024664621465800) (lf 1130537656016338952) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1138699) (lf 3211591) (lf 9002839860469435924516) (lf 1138699)) (node (lf 65424767508503) (lf 1117010368419266646) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974708232082422267924) (lf 918829987132964910) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718443) (lf 138004279984232) (lf 17114718443) (lf 17114718443))) (node (node (lf 117659959222418) (lf 3195253) (lf 8707746009480191049784) (lf 117659959222418)) (node (lf 516151) (lf 1116991671687872528) (lf 516151) (lf 516151)) (node (lf 1827037) (lf 7527172402059630149686) (lf 1827037) (lf 1827037)) (node (lf 1135043461982863588) (lf 78074452492296) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 100617059360903) (lf 107213926793256) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 900818886352863272) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 963882476886474828) (lf 7047258149) (lf 7047258149)) (node (lf 136905641238745) (lf 6125057699778824273932) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 108861583835156) (lf 2483200005)) (node (lf 132503030849709) (lf 1080963973643681827) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966988943) (lf 900814489917128748) (lf 14966988943) (lf 14966988943)) (node (lf 62129722662989) (lf 1130494775464869902) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13758472331) (lf 3195219) (lf 9076770951952484466724) (lf 13758472331)) (node (lf 100617327796375) (lf 1117024657037197347) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 9298122879135705120814) (lf 135804250415303) (lf 135804250415303)) (node (lf 1657386792527921232) (lf 1130512371275055172) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10330573028832359645192) (lf 3219847) (lf 7969885260326791331908) (lf 10330573028832359645192)) (node (lf 565315) (lf 1117002666804314128) (lf 565315) (lf 565315)) (node (lf 8389369941) (lf 1135007169977679926) (lf 8389369941) (lf 8389369941)) (node (lf 69826975260727) (lf 7674593206973476683784) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 57727112224777) (lf 6442999848) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 109956800512040) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 1080981565829988436) (lf 16443547813) (lf 16443547813)) (node (lf 2056427) (lf 7674674273965792755724) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3391789) (lf 91269531746326) (lf 2617319431)) (node (lf 1482805) (lf 1117002671837872200) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 9298122878036193493036) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823917) (lf 1130531059751780372) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361898509) (lf 3375457) (lf 101166210285606) (lf 44531361898509)) (node (lf 3825655849) (lf 131948911853584) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348821) (lf 9371765743541136310324) (lf 53332287348821) (lf 53332287348821)) (node (lf 1990771) (lf 1130538760359821392) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 10939072528) (lf 118760544075846) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 117654187327504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332555800657) (lf 918844280784126024) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204310323415) (lf 8707691939896383438856) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 24741897609229) (lf 918828887084204067) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013001) (lf 131948912214056) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257863) (lf 1135024762163822678) (lf 15638257863) (lf 15638257863)) (node (lf 14093884496544365527102) (lf 6125057700878335901710) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 6789149506826970382372) (lf 13355901063)) (node (lf 99517816152213) (lf 1144026468625399884) (lf 99517816152213) (lf 99517816152213)) (node (lf 131955422757064) (lf 8855247898978539700270) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826572574823) (lf 138000521789476) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 3309929) (lf 13154779204) (lf 1220629)) (node (lf 516139) (lf 810743593928343568) (lf 516139) (lf 516139)) (node (lf 8120967257) (lf 1144013269855010868) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867061) (lf 1130537662861443182) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99517413499013) (lf 6442737680) (lf 134155988795496) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 918828887084204072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 9298122893429356281928) (lf 1876163) (lf 1876163)) (node (lf 66528440164409) (lf 8707800026287440527368) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 130303739076749) (lf 95663149137955) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 1144050653250650152) (lf 15772246155) (lf 15772246155)) (node (lf 108807751488355205487820840) (lf 9372081028500401651824) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3449251) (lf 972874286065451022) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 3440913) (lf 7969732111551181389844) (lf 1335435)) (node (lf 131403519221903) (lf 1080971125033140276) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 7379517379178834346028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 1130484879725854732) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3342663) (lf 7969876235535350530084) (lf 11476770955)) (node (lf 93694038668630720082395158) (lf 1144031966183538774) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 9150503890549486485550) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203773452463) (lf 138005219508342) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825393685) (lf 3162487) (lf 8560226100085774745656) (lf 3825393685)) (node (lf 1040447) (lf 100061195714576) (lf 1040447) (lf 1040447)) (node (lf 1827027) (lf 9150485880549023481910) (lf 1827027) (lf 1827027)) (node (lf 1135041812513980596) (lf 792716006916276232) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1035927981531652258) (lf 100066497314856) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259986953) (lf 98962489376808) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 9371909871923351961676) (lf 7852564549) (lf 7852564549)) (node (lf 1121531563521933528) (lf 7305649320498383061004) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 130851816718356) (lf 10000343173)) (node (lf 1466419) (lf 1135007172595253302) (lf 1466419) (lf 1466419)) (node (lf 16040681615) (lf 9150503889449974857772) (lf 16040681615) (lf 16040681615)) (node (lf 68726792429613) (lf 1130531059349127182) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13758734477) (lf 3424597) (lf 129753378816036) (lf 13758734477)) (node (lf 135802505322663) (lf 1135043458626453624) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 1135002771931267118) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074449) (lf 1130534361507938372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1810581) (lf 3441021) (lf 8560226106682844512324) (lf 1810581)) (node (lf 1614019) (lf 963882476215304208) (lf 1614019) (lf 1614019)) (node (lf 2072797) (lf 9150548930943806783542) (lf 2072797) (lf 2072797)) (node (lf 140204444672243) (lf 91268592222216) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10920940896786378440712) (lf 131954482479144) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 119311039013063) (lf 1117002666804314152) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449944167) (lf 131948912312404) (lf 7449944167) (lf 7449944167)) (node (lf 14020088513050675216444) (lf 114358605185036) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764852231) (lf 3408175) (lf 1107982275423682582) (lf 4764852231)) (node (lf 31339638464533) (lf 112155823800387) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 1135001672419639340) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590605) (lf 1130538756333289492) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023080250851340) (lf 3490145) (lf 118758396592166) (lf 1225023080250851340)) (node (lf 66524279119913) (lf 783720896249823248) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769431) (lf 9150485879449511854132) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443662547) (lf 1130534362850115672) (lf 16443662547) (lf 16443662547))) (node (node (lf 1351717) (lf 95668450738192) (lf 8560262142076933308496) (lf 1351717)) (node (lf 125907840344261) (lf 1144031961552699408) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348688) (lf 9150503904843137646664) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968363734) (lf 7305793433487435923464) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11068532857727317475340) (lf 107213927219244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7969930299079227113608) (lf 117654187327528) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 9372026971011221946454) (lf 16040911015) (lf 16040911015)) (node (lf 1148555360443547838) (lf 7305649321597894688782) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 22541129293829) (lf 3473723) (lf 91270471270436) (lf 22541129293829)) (node (lf 134702591025317) (lf 13087014996) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 7527091332868290822190) (lf 16309215443) (lf 16309215443)) (node (lf 110621361578709332567834670) (lf 1130511269750145062) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 98966046916740) (lf 3162479) (lf 1044949474571255888) (lf 98966046916740)) (node (lf 1564851) (lf 95663149137936) (lf 1564851) (lf 1564851)) (node (lf 16644776150) (lf 9298122882434240004148) (lf 16644776150) (lf 16644776150)) (node (lf 68727329169461) (lf 16846323828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810742502000967812) (lf 131954482479120) (lf 135256305746036) (lf 810742502000967812)) (node (lf 127008023060679) (lf 1144008871808172072) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 1135017065582428232) (lf 1892547) (lf 1892547)) (node (lf 66527500640313) (lf 8707908112678497615880) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1062944631225090188) (lf 107214061436974) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132727140421) (lf 7527055302971760164908) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807751488355205353373736) (lf 1130484879457419272) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3383707) (lf 7231952417295469838350) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p42652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b9602c92c2a5c71b8418552e18d8e184215fc2b9057e0c2a96fc93711ce15ba96ed2250cd522460ac81a2897f12fc44852db8bae0eec96cc5ab0c294b5e44b925aa58b16ac962525f82a2015c2e7c5cf24bd4b5630f866aa5a70acc0d152d1866e00bc1ad52cf893a0a3c08c52c5867e4b12957d2af0ccd4b360e7830aa59700bc95652c5809a4b12964c1510ba2064a963c5d923f14b161e7836aa5870ce42e6849f06ed4b0610e91f4a31f002c00d918ea57f472444b52bd850203fa95dc8d5109549be9378888a573160c35244b583ea107406044b1896a12c429552b7a56217ea95ac5fb25670dd4958d23311e54abe2c18716a55b0cdc2cf848906b50dce19c837289a30d041de923c899f133c28f84d0a557122c1ad52a98a0a0dec27f52a7867e463a94bc29d252d201e2e684a706ed0b2e46a880685930b2417f82caa54b00f493552a38b521e6430a425f829e097a94bc151252d4a86020929f80da024240bc923102d4a76007800b02254a6e0058114a533162c2be821b00e2068294bc5c500c2064a94ac6dd0f1e1d92949c3db01254a463a38749022d4a3e3d78545063e1f54946d18502914a2e2a7837b0991471e03c91c6a39f0cac8e75289879616ac307411b807a022c00a80c0822f046c00b81168e431d248fb471b82ae011c0bf467187da1122336c7210aea1c6a2b9c6710ae619b2943c7ad0a7202bc285864103c24a164a0885992222162051c44f088e028c06952838b8617ea940c1c5041d49fe2dc8186a4fb16d438c42af855e0aac1854fbd815e3ef293dc327058549e60758114a4ef15c493ac5730d4949ce2d8841d0ce1462e10787af231549c644288f8a4df24d444a837482e3053c01981d902e149b604e80d2a4d702740604767a3560c2c37282548ec71d8c2be8766834b178c0d244138646104a4a9c95311070bf44438882a4d30a8c4a68875926221d2933c33f0b720db2932c7610ebe0b042655263856a132a48bc937122d49860ad81c9004d491e02c9246a4bf0a540c9525d8032163292dc5d106eb0ce41ba5259867201941bb4919920a246292bc249061549560ac85df0b19494e4728800a4a3177c03581a0a49f019c90f524da49a2c6437a8b0ea49b1bdc37c8b52a49723944795249a46622ba923c33906ea022444a8935100149160e38228a4871244920c93f117f24c445f523f8d46034c224523d80860daa91dc58d0f6a1b8c295493b8ba61842497c14f238205d23fac93b0fea23642ae47f78fee24ba91cc5330f750d6619b8358a46f0ce41b85235907a48ce49a8894a4630a545d2522f829e05c23dec7ad0f7948b6034808c8f771eb43dd522b8f5a0c3c3de52238f6a488a914c3370b2a0e8c1ac522789e22f52912c1e90615488e36f852a84bf097c2cb803702e548862ca83a70bf5487e0e380a101a5487622d80dea4371ecc2a8875b0fbd486618b81070291142e18886410f81104e0e38235045d1036206850b0825485e3d983250fc148562a58109028e484e25588c710691f2e29d87caa4231ec43e487cb0dba16bc2c6520f84721b3a04ac157008216dc13f8184812702540058092a41b01a4049520b809a0d9a3f5c0090fd61fa2904c7b30e7e1f7c28f86e8a40f157c3eb9205a306235a901c8db105724c4415520186561f8a8ffc5ab06c947f62d68612a3f7165c0b851f982b247e28f2c34123c947e615881a2a3ef0ca43ee51f582b217640d051c38142088406945698e7a15a42fd4007800e00048e151f384a20c2a8b2c249058945868f980d2a243013407f511da2c2447488f8773224145868b0915f0eee45928b0c77f0eea45828f9c01d022947c649a88f2923703ac08c47e38f661f8a47fc33f06da11bc1b547ef926a23fa25fc7ef123510be215842f097e14aa8f7c83f11e947b62dc804f06d147ae46a8890a3d3044c00e80d2907f24dc41f51e78dba1d928f2c4b9077e0e22422c04b050603fa3f9c7f31089086610c82130615470e2ca85fb237a0d6a418d1c31061478621991e0a3af475c41851e38ce608ba3ffc8310ffe235c2af51e1886208ba8efc5e3034547760ac81a4a3b703c408951d981d6044a8ebc94911ad47562c18718a3a7071c11751d1a38a157a8e7c7b30aa61a8c3f051cd82b217940d2480f9246203a47ec92311f921be36e87168ffb1ff443751cb8f621f2a8e4c9371115471e2f281a2918725244614857927a215a8e2d18911b1470e4a48938918f1fdc46351c19122235442147dd8f661f728dfc5fb237b222c49b88f4a3771bdc18787bea373243c35951b790d624c449f51b5838e08aa8d9c5710ec118662788bb68c2f185c2b88618a36307e4185815f047e09a24a3c5db0ec1243e4a3894912151fe63fc890ea35f460c49c51ad859a0c1411951ab82b6057418551a9838e07f28d3c0c3046546963ff88710545468e06188238ff2208406f47fb8ff6208a434c93d10d146861a183450a55467e26c847b0929467623d84aa921b243435b519b8c7607828ccc249232f071c185519588f214aa8c9c7ff118612aa8c8c20f05f60a8a8c7c5b506d5463641e88e5926a211a3f3c7e711ca15ba8c5c7d7129e2186488886090bb252442e490d921a462649e893aa30f2524418518592a220e64708838a30725244a3456385ee07822b0c5630a0e15828c0c3f3088d) (q (ReplayFast.packedGroup 6 0x1744855537784920a1a9bac5d50f2618529b9c043253d4dc614992dca6df01ac047536d8baa1e2c98e51e9a3d242029add35b250d4afe95f8376a6d70fb42105369806a4a1c937c5c324dd17fe03591ba8bfb22cc44645658bfe15942fe536791e617d29b2c5b12699426684790b3035e41f23bbc77721321dcc848494980da25229b1c3f1014946b619391aca6c3100c1ac4815902a205c8e4889926374c6c1ac535f8b4e1ae4309535d81ae3e629adc00911114d660078114a6ab46f498c5343a116100c7cd5339a632165401c88f523920d6a999d18702914c662ca85f8a5c317741c452dda4b64aee95d92c8a50f100c91452678062122c2018356a17747ec92d47778eee1dfc85d52658a3e14942245251a3be3f9a8dfc403006a16548df9228a3f7227c4268190a3d3421c0d79074a37708748cdc5df034124f628b893ca2c317941c449498bae0e2249ec51b089124de2d792dc926b178c932493180ea034a492c5c52685248e2ed933892230c449434905809e499a478c06f23d123be037916091db0c448cd48eb867e4d52474c067011523861cd933291bf169c97048078672201a46ac0652631234e0a791fa8a171eb428547c38f5a1f0a0b7c14f02dd05d60a7817482db053c0b64173829e05ca1aac33706a90d5e19b835686bb0cdc1ae419582a206521bbc33906ed06460a881908fa71ebc3e947d98f5e1f623eac7af0fa923463d691ba8f7f1eb43df437986720de23e0c7ad0f811f5e3d787d6910f0e9c928483b910e20ea417c887105d20964438824914f2384453488591c2237a416c8e110591fc644287f09033221440c4811910a2042404c885101121f646a887c8fdb23543f6489d91aa2272456c9111159228648888a090a72444429482192222082435c93110d521464988850914b24f445247e5927a1f92455c93d115522d64a488b490e325244384881920a2202467c905124921fe491887e9167248c459447d926e11f2123c937048d203649b880c914724d44514009926a00222d2c8f10b4915be477856e919b23b42b748cb91d615ba45cc8e90add14564698514916f233c28a48b591961452453c8d10a292296466851488fb22dc23e48a3916a11f2440c8b908f90fae45383ea90ff228c1f5487d914a0faa17ec88105f921ee43e82fc90cb21fc17e47e590f60bf2123c865048d00263f280088fdb1fb400447f18fe20022975c05f25d54b960349302a5930194964527f873a4b922cec15724fd05c62ce8170a4b7019492d47cb8f621f2a12fc1b504bd482e19f920aa3ff0cfc8ff51f980ea47e28f2c07723c947f62ec91fca38701c48e146e98f6a1ba20e9c15b03a51f6e3d987da8fbf1ecc3ef47e18f661f820d0c1590341067e0ac819e830f055c0c3418582ae06120c0c1570301060e0ab8182833b05640ce4367867e0d9a1b6c33f06d918a63db86288f931ec43e447c78f621f1a1c4c341071109560ae8254890b0d14242417f82ae05fa3e6c7b10f990da619f836886cb0cfc1b251df80ea477a976c55325d94c9e2f09326a58f01d496352e982b64ba2977c07125dd486e194921aa39b01e48e651ed867e47b29abc05f00ca3f5a9aac41906d14d16182830105890dc62e18339256e0dc291ec33f2479204e4098888a52b0e9c9a245678ace1a02925c5e1056a4a520c9c5c502a2492c0c9535384f60c2a48fc06b02b2086c0d047e98d5217d22b6c8f511e624dc49a87e9123e00242b6873ca5570264066525180724aaa8f8c03f233301ac04548478b86211c8f89282844b0c9c8cc41a380d6056492885df044608940d152ff84ae03fa967c06b25a52136442884c912b06bc97f484782a20ce4423889503264b3c1bb5351893a04620d1c1a3269f0aa4185534d87da10929a5c06701194d2602183d124594d1e30f9180a68b00e491091bd25554d0e0d787750b9e492e92585faa3bf056416091dea3cf1e348f353418a4a134a99fc1590566178c0cf52d382b24b4a99ec8d9117b24f445e52ab866e1654955532f86724cba99dc0ef0a554ce695c875e8ad317042b4435b866e0d6a99bc79b0a014cd60a88192a5ff05442e292fea5d3188c974492981aa02220d2c07502b20b040d248f98b860dd22b4c8f9125215a2999c5930ef24a0a996c15926594cc60678026a65f12841bb51c782b20b048e3532d8562471a959c5c325654b4e2f192d2a65707bc1855329a37a4a0a938c80924e217e2976c6a32401130e26192ec888311042955327868201dc263838891cf1a042b78901126e239a903c545240d23ee49b88fa889f0fb4295444b8896148422753258b3e123c3834813926a204a481c92312054c8e340884d110a2422990c04301194c7e2a991a090f3252443c82fca63b1b743af531b8aca0dd2923c0c9248d4c6614992c8a62f05648e35315807e0232989c74f05914c2e04c930aa6231d3c267436b867e0daa987c03f01154c2e98592c2a61b0dd4985c0cd2613205c44c53078baa1842982c5250a421322445c88b126e4b5e03292d6a60700f40455301807a023296cc3d325b14bfe1498192a5fb149426452fb89760ad408b52f984061a0297bc3ed0899173e0a885cea5eb186c32252f38dca1d82978c5ab0c214bbe10d91f4a5774aec44e52ed897a14aa975c5c906e94ba610a81e90142074a973c73f0b19) (ReplayFast.packedGroup 6 0x42d47d086ad0bfb4a1c20185fc88db46f42fa43d189ee13846ed403180624222073c5d30b4e1ae430840319fd2024c1c590b101ce0f6c1e383d3006241ec83e907900be4e6c82184a106e6225c40693ab1f2e048409e90168063024c07383db006242e404983d30ed60e2c85883d10ba2496c44b889f2392213423680d7101622549d7876b0ba2496c44b91c9113e213406b88952022035c92d889723924e4244ac05d00d24b949d0800f00520464956828f1f4e06542d4820727623e92405cf9d25ca4e92236c3d12162024c1c5925b112e472440693a726ae202c9d6813d01260f4c1e383db071642c4828846c90174b949d4446da162499c250893d26d62cfc84c8b4a87a3024c1e390ae81cf00c4073907f0ed6024c23683d109fe42ca1e8d0b106620e2c9cd925b113e213444b91c900be414c44a908f07a24da4845880b245200e409e901890170fe4200938f023511b6049836f09aa0f7402193a108da413c093937888db0cc485140e7a0fe42c4049803101ce11b440590ab078a42ca405cfd70716202c1e2904b20360cc4846501b80ba4e1c44a480ba09a42a4036930326b63e82236d2e52035039e02e815101260e2c858846d215601b41de9303011642847d1880b005200fc04c8403209e039c810446da162024c23690af00da0ef4981808b007e4e549c0888d101e4eac7d54fa980da022a236c77300ba054403492e5274211b4007811921460ad48df8fa8a49342ac3bf908ca1471dfc84d501f880248a22fec5fd08d1406e80d907b078a41f280dcfd700d2054402e901f078a406c855501f80ba054485991bf1f413f5e7eb83c524953f5e85483bd213d1a0e3e788890fde1a0a236c101215e0ef4850877f0ee61de4851908a8063024c1c590b100620f6c1e383d308da3f5c7f08fdf1fba407c7e681272745407e97293a11f1200a401f84031f8e122c445835688cf496c924846688db024c01883db08da41f49cd9043024e0cc483b446d812600c41ed838b216211b492d8897101a4e9c9a193ab1f424b94826813d203d4eae06b9356a68742c4049838b274e496c44b880d239217441e993432756035c9d9813d1f554ece85880930716496c44b91c9101a4e9c1e985d126864eac06b9391202340440909024a7631b0449d53aba1624d5c9d593af827a4eb67c9812706623e6a9d5c09307b60e2c858939120a3404480fc331203d4046808803909160d5c1fc8401023607d48285391a722499a9a1c89f109a225c40691c900ba01a497293a1001e00a401f8119255a0a3c0ca82072752035c7c88fa71f4a122c2d486c112760d5c096879926854ea69ab8faaa4cf3e4c9339010a74f024c1e983db213e4e6c9d2d049024e0cc4845539b80d24d629ccc1f502354276101823ca12716a42ea9092a133100c2458f90a1271e2c308446d812600c41e383db215211b4972904b0242424a80ec3ed083d11b60498031078e0f4c84e83db21520e2c8588f9f08da0cc48258127211911b601a805d02a201a49d0803f203a122c9cd403180623fa2072c329061500c62369099012642c4072803120fd4de61989090806300c485e5357813200d420180b080630e2c857803124b6227c426937926ae4e26198909a8063496c44f884d112e4de40a8805f067201a4972803127114d6e081935aa03746fc7cf40e587a242e2018d1c900ba054408a811724f20394147819501961fac0188f9d00723e42018d2870062406a9abc05d26ae2254824535b866e01740a8935aa6af16540d785fb11ea23cc8e49399250e01a49818faa88db4264049838b09aa0f74021846d1fae3f8c7ef937926ae4e847e684a106ee227c426889527470cc47ed446d88da41fa9d0c069011511b6198846ca71301a49818fa30132045493c80e5204200c43f85093827a407225ac5b10ccd11b684c809309aa0f74021846d2122022c034939288db024c84c84d507ba010c0458069002a4de41c590b127124234823925b0942226491988b311e611b406b8f9b096a424c9cfc5910d5e17d2236c38b21624e7423684670d5e0fe484985b106d94e762768b4aa7134de41c581af20a60a4c9c4539980ba2394919889524b6412a84cd07f21323fa29cbc061112942661989098a72304847c85381910e4e42405c80b1f4546fe19b8099250e00d49cb8888a13346fc02e815101260ef403683c5071642c484c938127324c0c7d1880b273a413a405c403006a026406b8337272e202c058539b866e0264201939727354e660d7909aa71f07d48495381a14206bc84551bf81260ef403683c5071642c498193812166427c7d085c5237d4e06036930300ba05449c793812732413c7d1939d813200d420180e7261e4082073c33701ce122c004939b91120d5a9ccc06d0b8a488494a88f523924a1c9878f90a7034c3c9c09048a72f00240728114a72b4124090901aa727049c8275391a50e3e429c7c06d26b34d64045538d825a3f1a925c3d12139428e82490a52496428a9c5d23324b54e2602e9335270f212c44e925b215d4e162ca877f03254d6e04c803526b5204e066881306ad407e80f90190242423a9c1d04b20923e4c02f80990806205640a80cca703406c090909ea6d342447cd936921154dfe2c9877b0bf54a1e01a9286a6fb167c1ad537b8212041c68c501f823e049c80f53798b8a))) (q (ReplayFast.packedGroup 6 0x16c41b553df8e46040416453918a9a4e429c3c5370f0a4e1c3df51b7861e46dc3df53dd862e152c0868733029a4f6e15193d990ea20d29ebc5df033d4f5696f8896a7a7460c3eb53d1835243329e7c72d0fa94f360fc93cb8b6606129e4c5ef0d6d4f1e2f79176a78b0e0c2c642a183160a829e1c071004d4f0633c91b8a77f03247e853bd8cb6472a9ddc943110a15629dcc2810cd946e68dc87d6a76f4a140ee48658482062c43293b590c2082a9d9c31f0faa46140a553afa4461c728dbd1b704d54eb64a593aba31223429d4c28b060a07ea9d3c673190e030c20953a5860207ea9d1c5370dea1efa9cdc50f081d4e563c287f712994e4e39d87d4a7230c649c7c72f0fa909be0eb826ea71b174c30953878fee24fa9c1c5b703014e0649f87f70f1145be37a916ea6fb2504456840ea6f307e40e58666a6d3012c0bf536182021c8c163535d8b5a06029adc18102fe15c400581a0a43b02bc064814b243a4d664108836a6af16b4020818292930f1c4a45355807642948e092aca68717440c8532fa4ae1c72994c0ed04a94926924830aa63b083c4308864a56b117495a531b8d7e184a985c5ad0c214c26247937c86af01c41ab52ff8b061c72960c04703054ad64458358a15b012c85648998b462262955c00b03094a9e3708254a4e30b2c0295267809616dc1418184a4a701241b343b987720daa928c5b506d9492e0e9830aa493189c0e9492989f61c72029c02b00a624a28fdc0eb04fa03fa8f3c4b9077245828e3c5b9009e0daa8dfd2710111466e8de8358896710ac256c4b3095a14aa214c207085142de2d583cb11d542d602692a691d701244754441887a1102859c79d0a0942b62d690ab84fa0612852c261214942a62d18358a11f172c01580d5211d42962d08172a1470e4c1ba50a18b464d8284fc6cb0796184a84cc3ef0c51425e2eb8612a12b09241634801a7162002848c5cb00ae0364847c2070112494c0c8508b8f3a0f5430b50838bca068283ec1e5061541ee0359302a0f31274281505386b246f42fc505180c20a4c99a504f8722018c80b504d917e22da825c5b70309412601d839102e647bc9414e219c4223d2821c249064e0b1a812c5170999408e0208090a04316b40c1501189160d6a7f3c04127413f968fd83769fc301041004fdf8b4648bc8e0835a9fbb16e40c24953860207f23e9c9530fa53f361eb80929f431b2c3094f9f8b72060a7cec1f103053e4e020817e9f23153c2644e21907e05ca481c0410115226601d92ff02e510a62e281b10321108e211851b0851205e2ca9329250d0ef69b583ed0a2e111a1abc2272335068e9aa92868063024c01881a306ae3f7c03583bd1f9a0f147f0808b007e04847e343bd878a4cb47ed806b077a3f821abc1a3006201ac049838b2162022c0078029008600f401f8fdd1f123f1c2018fd923763f942e488171fc60f6c7f0848b06ae22249199237102a127c9288fcc902f17243568595250e22248e4923311ea0dd42fa80631f9a477c08c8fe705621dd47ed481580c64cba2b3c5e30acd1dde384858c8acf0b048f343bda61e4e320d1c03100d6024c1c590b1077a0f6c1e385d907a6068410193030346035c9ae930f01163e7c7ce8fa120223e4401485c925d6122c44b88992392240c1ab835b08ba159a0d1c031077a01ac98185d90342080c04983d3078e0f6c1c590b12086017c81190250eee068c7d08099080600d440a41a380d617640d0820326061ddc40b8f931c42049c0d18f9a902f017c04c8035019a4e0c40b84a111320dca3bbc05f20421ddc9848372a047410c02f90b100620ef403593030bb20684101809307a60f6c1c592c723be408c7d090b7013217349865023a09249e48118f9b025a3e42811c05f013200d40668813102e122c44c92c32045412602f8f9d26164292821c031077a024c1e3806b08964b04841502581260ef41e3844aa043427c2509048a03707bc80cc6231f2d204e04c840310253fa61908332915f00d420188ae9faf15747d2c8a511b122be23488b1115e4724919931a9f4710741b643bd877a422244ac36f08950ef61de836f006201ac8dd844a901b092414245fd8bc606821dec093077a0f1426a880d1fae00c41c590b1210601ac8dd9303215a3e7c35680d70bf90ef61de9088901713845ad4777a0923e7402d92aa8d07073c2c643bd866200c403590b11f4a1ddc06b901b006201ac98791bb012642c492483bd0bca068410186831f451dde7d2803100d64c3c8dd80932162202c018806b012642c49248777077a17948e381a104064084341c77f0ef242548459019112a16fc3568683110d3e96018806b21623e9406b8fe920374c0c7d04fe9a1623e9406b8fe920353e8e9818fa2a03700c485880d700d64c0c7c981271f353fa6018806b261e024c1c590b125ca40447cf8fa31f2216fc3568fe9110e16542364fa58062024c8588fa510173f5c406880b21513e9680d9021006201ac8dd844b006201ac8dd8093071642c47f49303233200fc9c0888d101e4eac7d285bf0b2a1ab42fa88f52392221c8125021a726424280dc03100d64d6280bc5c30b2a4ad2808c06b23764c0c7d24fe981260ef48534fa78c4e3e5e04f81d2912b1dac3bb931d212d203640690ab07b642a2406c3c5078e42ca405c06b07160f1484291bb2606) (q (ReplayFast.packedGroup 6 0x481aa82c3232a09539e1c894e6a9c70ecca7154b98b8a52e29fdc52f27f541262d19048902f0e5c40b41a38746068a847c05d211d4e161d39384a02f0e4480b546d8b6a51b29f2c31d27c94d961f69364a9fb150ca7e47e98b7e1fa2a6dc59329b553662d094d8a14701648515453861e514aa47c54b291d501616f9404879f16ac1e7509f8b56427aa8fc06f022910a602b8428a14300cc8504fdf80763f7a808c0392021228e19e88a291030cf4440447d867a11f2123c155048d21fe19d887e87d70cec1f5487d867621f2a88c54d2a214e4e18c93928fb7154c3ed50a9807642a29a1c065268506062db8180a7cf14dc9f3551d87524b2a984c03926114fde18893f68acf12ec2b343b9809a0ee28f3c07723cd237e2ec88de900f018c40354e98b6653a2a72c27b29c953862da94e09f3f013c7cf551b8a7e1f228b0c07922c11676027859caa331ec43e6865f0c9a14ac23f858caa2f0c7c8c391830a9a54440a4872302021332a8ac143216a5172a89c53108b2157aa01d40303b5544618f87d4a72715249c9550f8e861d34a45546d86ca14f4a36550d8a9a461c8c18149052e1f529b2d3650841542e28e81429c5b38b42955191862e0b6c0838145106e20d443088752321484e9098148aa13052c9ac80e0aa0f152c0848148aa0b08e419955038a8e1ebc2af920711ae19cc8c384130186052aa80c55d29ff48143ea54fd89ae46729e1c7110f8d0276115822f013a4f0a3edc69d0e8a1f6aa7dc3ed00e61092a7cc10702894e6e06f881b103a461c455939b029501ce039844ca9ef01349f054f58cca1f2aa79c6970b1953c63ff814aa9df11c49a64073a4da01cc22354ed86561a4c3ee52e78e8a4b9aa75c291041153a602381f7030d539e2e1802f0b2a539c94184f109ce4afc1ad54e7805e23d447991c924660d6c153c4db29510a9615382f5054919fe30d867ea9cb03b495354e38b2a4b2c3bc846c913320fc44c54e1809a0db23f4c5910fd113462d584d0a70b06bc9c2491b80d2246a7f5cfd91fd606a478854df89f213dc2738d70a9bb0c7410752af8b5e4abaa6dc5c10eda17eaa6cc26502e52e6e1328b9aa9af11bc33854d593e21a8c52e54d380ce112285dc0652175534601d85a3245d497600d925ca9470f2ca5150bb8ba242ea7d1c5b100923e8aa67c59506b147468e887c0a98f011ca6354cd87821132a65c04b10094c960278804897f12fc99254c98d8e1764a5854c78b6607dc0c152d98baa4b62983c793260d53160208804a12f1b1c2d3866a901f1b1c2d39096900b07cca1040b18162203c40254ad8b6a52b28c6d18d245d530e02c88892466428aa60c6cb211552fe0618448a97b06a404454bb8a9a052aa5cc591036217e2841c079210552de2ed82cca96b15349c89185243152ce46b855aa963169c30954af820e320aa4ec0c919050f362d88043079a5272a29c0f928a54ece2a693b2a95b0f241b251d5a3aa19a2a25c04b289552ae24489b0a61b017c98654a980b20ddaa53c61f24a9529619f834107c5528e2d8949ca94317043b985faa93f05dc0fc549d882e0da2a4dc669292a1f22a4cc3d306d5212e2bd866e86f3212c44e8378879f0f3ca4bc79d0c2952562d487970c1d524e29994678a8e519a991d323032152461a08450a91f04240a3418184fe0602a46c4e909d62cdaa45c6490caa1632a44c3450682132aa43c53f0f92472c38494828c4b1edc312852aa90b1414267544b8506512aa41c6530c8e1632a40c70d0e2a1632a3fc545271e48142ae547d8102038aa3dc57d0ae21c729c7c319271d51e61f6946d083d51de8eb8560a8eb158406f9473904a238aa38c08501c551be0a190b5084551b62da90b506d651ae05e8142a8d3149429084cca8cf052c0f1d1d70ab9077e0f182f303bd51968c19187063e50a40a5867328c7030c22854618a9e4d04228545f8e46040494752f788e24bdaa2ec3ed084d516e89f8f750726453aa2cc3a507463e02a2bd1431ed20ec48a55455870a112aa29c5370dfe1f0c920945188f6136c24a544f8a7e472aa26c5af0cd2160c38f544b8b6e061aa24c6eb0929511e2a7838508a151163a382318aa21f7a116c231060208b2285c5312776142aa21c659083d5106349943aa87f19b4887543d8e461f7aa1dc32b0fc1501637b83110c761ef449f894110d62164a0254398bc6067aa1bc53311a150d60e28910a867120407a543180e20672a17d317089550b6993916105894fb69f6893ea85719e4a14c31f0a9a1f5aa13c5ef221124ce499878884d321ac13454258aa2485aa11c30d02c20b7c13840a587ea0292a10c5b303054bfe2d792ff0cd54ae62be92b8a83f14e43e0541d832e0bb2a0dc6e52651506607c9040a3c7030c8f1541790f221540ee5415a816083aa09c553242d5046844910b281f16cc0c0540d8e921f7aa05c83910c550260c58208a80f103c2878558a80b05840ee940385f609a2a00c52f09d615629ffc1810b6e16cc3e653fd81023e029c7c545271d4fee2758494a7f307140f053f78c8214e43e153f58a72142a9f9c85710d24fca1c3c38708954fce0f082fb04d54fc638887c8a5ab16bc96a53ef8a1a1252499c7fd12654fb645f8494a7d71fb446653e98cae192c2c653cf8a924f3a9f3c30f0dfe1efa9f2c6790fad4f8e1248288a7c3) (ReplayFast.packedGroup 6 0x511490487b30aa653cc3f095c3087e03ec09f95a4ad4319cca09569f8a9a0c7c8328149052a20e44a89510a9e7154c3ed94f30fc15a766428cb119825a6e2a5831f2726043494656999a8a352cb4bc31b2cb55a565c68be917562fbc18a965aad2744acb48d685035e06b47c0568f863a4f3ab46d1ab0102386ab45c9b9136a54d2b44c27706151f4e18a8295040a1f4ab43c46f179158ae034962b01155a1686b8f3f036641fab41c2e31eb95a068cc962b82ee58aab3fd5d52a6959f60bb80fd050959ee0918f7cacf309243a482c4acef19cc3f056638bb64ae43b045118a220cb42889663038e0cc45f680812ce614441728d49062e598c19891b52cb21a8c6f85675807a07e2b39cf4d00d6527ea4f808aacc7144417283312cc557ee39187d8ab930324ab886792b9220da288c51106420ccc2888321049208d411d8cbf1bd20c6cb2d8df12bf61d2439082c7058a59be03a91baabf737b411a8cbf063608ec6f4965b1be257ec06485110642092490d8dd72a9620dc430966f031259c610481c3061559be5f6824905860b8cb36d005061659ae037921e8a231444b31966986460ccab33c6732852254441c963eacb3071c11491b5018619ccb2c94baacc732fcafa80c92cc55996b2d8de8acc74344a188ffc8a2308d465f80c92bea35245f682d70a2159869eb94390fb9527e981949eacbf17bc171912b225e174c3524fb39f663d2406a8ff6acbb13fc875565b8cf255c4b2cd1852851595e2449118acab021470d56539936062c693565197d232ec6a2808103163d34aaf90d0ac9f18ac212564d81023d32b25d29d274154a632b9528ac9302ec0fc519d89b64672b23c837019221841045361a6c204e2b22c1070545590e27c84ef1b815906194885aac634f5cb18563f8a9a48629b3c7e726cd58f699f93d7239a0674a18963b80ea5182b1cc0bf0a7a4d32b1bd265099558d6a1c91cd033a01d426756338102020c5dd5631a39a50c4225562f9e6206ac7c0562d84120bec14f562b807e0a12b14c1071a91589e65f94f91a91589612580eb050957d6afa8d48ac4711cc04956218eb61f8ab0fc7112a35587642c8836ac3719e4a0a5619aae23012a98d5310615585e32d93c2abe719ccaf956159f6a03547fe553daa7a0a12b09c0d51eb9584630683e4ac1f029c05781430a7a3692b06c3ed084e55248e343878d42009c9988386ac1715443b2560988ba365ab03c1cf2b1551c622b9470aaff55fc265539b88ba14d49cd560581923ff2b01c37b07bd1446802943121ad0a668c380c9053214440a555c1ab822e32b00d1a1242157fe39192ecabfb329c0c58d30abf71ecc3d88df090b71a4442d55f9a39e37c2afbc6590f9557d65f6818b197d57ce06192f6abe303245c655ef86f6112aae7d5cf184d57b698b84ceabd7112c98b8232abd34a34a8855e7aa224d840a455e5a38e578e28c8525084d57860ae9588abbf2fa4a0f8bc8a3c750a48f194baabbb040416355db85fe0a12aecc45301c1575e3db81cb061557560bc8713050d0a668c3885d053221e2ae9c673018657462a792f6ab9f4e4462e55718a9a55c2ae6c7492b3d572e31d81c503b957264308210ab8f032465d55c5817e5602ae1c1790e260a3242dc5530fc1208e41188368ff71fec42d55c1aa962f7aadfc23f10f156f618d814aa663034499851978496465a16cc2d921e156ee86d90690526448a90ac47b24294e1e37a84f1270d51ae07e946aab730b5c0c595b79fe250c4862554b81920c6caa555b5a4da002c93555b3ab2216340e289feaa6307aca9855b18cae05e40ff55af80ea0682ad6c4db1b8156ae38b8288ab5303ec07e8026ab4f0c1413b81f8ab4b1214295552389f6548aad1c18b2189568629e9548ab3f154c3ef559d860a1a0aacdc305050d52461a19490ab330f9420b83e2ab2f042469d5595849a1ba225fc4bf2611564e14382890096060aac8c9dd13be1632ac7caa115461632ac6c63b18754826126870b2411562e1f98628ab13092c01355878e261e82ac2d197235609342c6429984120a640a255838a6e46243e155818a7a050aaa6c82b02711d663ac954caaff149422343f1845655e411743ef87de0fc40e94683a3561a0c185557d808e4082abdc10b095555e60388890aaef18343695575849a0c2aab9c53914cd55c6064814aaadf032465e556d849a0a2aab5d53d051555a60bc8200aacf02045f5556581160f82ab1c8f324664baa371c6e30b1955860c590d0aabf01ac0ce555d81ae3ed2aadc0bf1b41028605081d2aab307ecaabc273061555062379540aaab2f545bd85370c761f02aa9d41f187618ec3e085371b19554634f858caa9f070c105554d8ea61632a99c6412a65552e2a5814aaa9311bc9a65547817e07f2a7cc0c929f1551634c90989f7305047dc4f9d808e3e72aa1c10d0a960522486c63908ba2434a0fc639283d5506053934caa7f1634a9a8199058954f618281feaa7709dc0ff55398de24b7aa9bc63b221554d63a1874d0b1954ce05781e0aa6304f414246878d0e1a342c6552f88e61b4a9fcc0af27f154b606184532a57153c2265529846e05e40e381faaa4f11cc3665525815e51f2a91c37b099d1a26344868f0b1951be29e946ea43b0c6c90e53c1863a4f0295ac463256954861c692b2915f0e3445752078f5e)))) (q (q (ReplayFast.packedGroup 6 0x43440d4908884e709cc0f656e19e5a06ac79956df865a0b62b6ec36d120a01240fc42d985b23fd61918ff4ac9305dcb2456d785b62eaab6ad4f50f625b5216cc2d9064a5b5c19942d985b22fbc5c680f52dba08ecb4b8be8adbb0ccc1908bab2be2546c38896b2ad030b5cb4056db88ee111a16cd6d705b15b6690a8cc0adaf08ec07a87b129ea0cbcb6ac53f2a36513c32781f5126e09ec0a14ff98bbe1a9216cc333064203d4a8d944f0e22196c7e982d903160b5c7fc90c485b3330416c8c84ada71a74a4056d18e2a19843e356cfabae1a92af4c5d90c2148562a6831f04920b147908723020257a27fcc189239a067c9eb943928620674aaf85d900ea3fe4064921485b30b6418b8de7197a5b360c595c8a99b53342284fef8a6e1eea07ac0f506463fbab65c67328515af6aa688349fdf03d41928feead470df42254fef81ea0cb47f7549f99823214a5a8cbc9fdf03d41908fef03125b2c0cf9431033a557c2ec80750642527c64296a31755527ea4f95f1020e3f52a4fd49f2d4703247fc549fad7a2e327f7d6a32d9603d4190831305fe3fbc6428d4b01921534ab88837104259f45d5831306020204a8480dd014e07f4ad8865d06da349c2018f431fe6019ca4f569f88e21b42b15c47f0e821c2caca5057a7d2562c2c64fef81ea0c847f780f505fe0b5c040810720ca58ac7ae4fefabe22fbc9d9810720ae23c47f782952009415eb4f9056ad4703d419096a32d295b2e19780f4ad9311ec90956c785ae43c2b61c5d90f4d59ce9d08e1aa51b0c7c2a6928d28514bee7ae9123206344ac1ec809281eb03d497d903105ca0bac11a81c7239e489c0409672ad07351c3968d3aacb32eac5ef873b27654bee07a823520620bac17292fb01e93dae1c88f6aa5f7071c11480d1038e46d4a4f86a32c9a489e2888beea06303d47fac23506653d6e18f96589e43092416147539eb63c8414e8f3481eb1d4c7fa80f505d60b94aaf933f27ae067403a90310fba2fbc6a58081020e3c7a818d64d0a232faca5a8baa8463141488340f59fea1d4c28882eb05ca03d411880812062321406490a19e9a019c7fe50318102041c7a6806920c108c61678b8d17d62eacaf88315020e53e441988351072462443a895127222fbc11882f12d05409e07b922684634f741518bdf0e4608c2804c11d1cc13eb67a69031023a418207acff505ca0bac3a98511204e03d480480811f5a321406492fb2d86428478852fba60607e490f8ffc9f5b14443a98ff520120b94813808105d603d416781d504ae3eb47a68107197a4c3c981828b0402050c2d78517194e1c5c27886dd02721f7c4138cc12197461cb1f50a1a43e0c2a804c2eb05ca409c5c68beb175657c418a810729f220e44a8939117de1ecc185921f1faa0b9408b85510fbe485c3918673232103d60bb808b2c9a09f413f817713722e345f58bab2be20c54a7c883912a24e445f787b30616487c0f592610286146428b8bd501ea1f7c37a84f125f64022813c1d504ae0574182824b04e607e405a80bb004e27fc51a89b901023eb60c596c520ea4c3c04993030116409c1c58fad0052010c86385a302ea210c8f590112142432c1eb90c8ad8b062c7995227a44e04d20f6c1ed06155b0e0408e04ac2b58547a64ff58ea60cca7c5cf111f16036c7fa56c182865afe28b851b08a15af604082d7020e3c82b5dce051d1a06e474b4f079e223c1c06b8f46ad730fb422855b78a5211427fccf112b6e06e47fc56b79d1a39ec0d68e04ad6b243464d56b397d65a7608382db1fe223c482c56998baa1f8ab41d3a317a91f4e90f926d03f90a4614887d2ad030b8c6a3567197d62fbcb17c72f276558961bd957f8a9e111a904c30503f14036b178f3e9f9f153cabf4753866208ec3a98159201a09249049625058e178c0d0801b00e201ac7e74f159e1e3c4c0da8f149f9f09247e796710c2259fe0bc85a9050d59c612495d72ce13f3e12495d72ce257047e7830b2b8e55bc0f285ef1f0244ac0d990bcace30924b3f56258ea64034904824900ea47d40d0857f2d0259f4ae0830b03ca5894930566d9d663bbc0da8e78ab833acc77781b91c3554c62f1807103414826124818904762e345f495f106365a5c5f787b32436570441b88612ce140363a990830476067c9eb94392abe0674a1885d900ea40343ee9209242b5184b4e520981923f3a806c7dd2d293f3e78b900d037240123a9cfcf04920b0c90492152c561d4cb418cbc8ea73f3c1249209242a08ec161962b058a1c8cb4c87b30ea60c2ca9881e52b361c5c2d4966cad6319cc225566dad2259b4b09d6131f755a66b4696972b8e4ecab46cdef2d070204b41521584920b1416187430e9e1d3412495d52c56575c92e81152d1a0094a9a52099f9e0924162872304762e345f495f12d2e2fbcb3c875b17d62f7c273921517a93f3e7e792092d3232146a380c901020b8cb57d0052d5b3d74b55c0672d4a022ab54c611127617543ee56a78baa1d82b52c00d01a548267e795f117562fac08382db20ca23c48024fcf84763f3cb5287b32356511408b96a7146a321469d9209019204247ea56a785ae041c83256a584763f3cb51cfd32d330204ad2c2d7020e4194b258f5c9fa75a646424fcf937226d4af88bab2d2a041ca22811717be48247e78fd3052a2f5426d9214a413) (q (ReplayFast.packedGroup 6 0x55c40a296d917de040412480811e425be416385e3034201ac78b51499fde032418d8f35038a192407a82ff06420a1cac996d90b5a20dc430820f0ce60cbc3674fef8c923cd465f8cc10a9a0c445c680811fde445c4198837106a215c429882b22920924143828902be04f409f93d129de326a9e8c0af0c82077a8a4cc85293e041c16b8131027203dc26a828d0f52057c2f481c0a22f0c7c2a6963f0292541c64281011962092416387230e9e329c65e82e3270d3fbe17f83210512321407b810724320b5c7dcc835105604c279ad61101ea1924602831b01923184b0c8837106a218443a8f3506362decb168c2704920c84143828929960cca79ac64901ea301418d8c612c3220e44a8883510ea20dc430854d01925c345bd80a7010258b4a848c2708a6092414395931f3e163c2d684230d9a30ec33984050806115c10887d9222e45240c689248c9358443244d8d81022fb2324c6eb1f723cd43158fef28de029c05780c9038a0c6c2d793d104920c8419986bd0d9251c441b883510c2231c1048189058a3c8439186dd02021c5c3a7874d1b1a14f4324814324ba49e26c6cda71b1a365c2a6919ca8e30324ab8954b028a369c6ec810107da5be4a9553d18192071418d96d92c4e20cc41b8311231221843e182090a6e4f42a37c0c9038a0c6cb23831103c2215442c91871282052c83dc5070f853fbe7dc831b01ea3184b0c88332312317c79a862b0dd63fbc6234f35ac223cd21f7c3ef06153cd6a7d94dd015e3ee40e2831b014e0324a37947104920c8483d883710422184104820f031219cc1628f210dba1c5c2b885b70b6a16a479a875f050a114c25d84c70222038498783e32c6541eeab8907b1b4d51c606481c506361bacb6c9627106e5774410853d2bb151be064831b28de09241909471106e20844308209041e062433982c50f161b3422980e12dff0204b198475179151c6ab88da70a7a51c2a37c0c92db220dc41a882110c221d410786732de651bc30684750d995bce5e4962d1a4d5b66ab894f91a955766aa4946fac665764a3754dd9f720c6ca7d86eb01ea317c6308c470192586429b8833106e462443094dd2b9e0c843df921505e65c0aa6ec0f52c3220d443a883710c220844199189188e14dc06486eb2db22dec04080e108a60cbcb168c2704925bcc10494dd031219cc162878b0d995bce22980a703860bcc18587c30a3a14a42028425187558b6083818b05ae58b2b6cc3330642309cadc8b7aa9f75844b6c80f51f721bacb869647038a5c2cb79853d01ea5c34b238311038a0c6c064829906425bfc06e881b230e21740a5820f0a8219cc23894faadff032404096ff17dd0a66064831b05315c6641b921510c25c0ab6cc0f51f721bacb0897190a7a5bccb8696d92c8d5c6637580f506365c340e296472e165bcc0649471106e208443080dd01be083cb1984530ce618343665471aae22ac455a9470ac8f0c6c6f8964717d95bce18d8da71792591eab880c92de5589eb1395f52c8d5c3618d8c6116f60324b0c96f3810251e2b6cc1c52e150a6614c881b01ba0204b1755ddae1656ce6d38d27296a368aa93cd2717920324adc53f781022dea7dcc6eb01ea32fc60283111f7218ac9fb9527014e02bc5c68c9b0102329c29e853702860cbc3e180f704f624e449f9187105622fca288cb12b6632f417196f2ab6727fc4fe870b288a522c660874b0a9a0c7cb1f81492bba3212a93ccbf1f7216bc31580f5180a0c449fb86bd0d922e340409527197a5c64171885b293e09247598fbb2b074064185552781ea301418889fd0dd61c2c65385370f8624e44a091871042216406e81e101860bdc2259507196254ac1c183f32b654fde37596fd066633041908c852c7e329cac188329f7303d46028fb9014e02bc64d907b8a7a53ba7dcd61101ea30145c6907b0a7a326c32093f71f720b8c65e507b971a0204a938cbd2e32527c1718fbb1eba41ecb6c552793fe27f49fb9471193551e69ac80dca8e35c3423886cd0c1a51e29fbc0f5180a27fc4fe86eb27ee2504410947119261834b869526ae4b03249cd5723a79e5c864a888392a0d5c7e0c482c4ae3b0b8c040813aae3707140ed5719864a0c84a4f571785ae02040985715880242a2b89cdef1bce0c7433c820eae2302045c6570f85c604e2b86c7130e161a1ab85c31127ee4a14a9957098bc21d82b83c315063a352ab3bc31b230e21740a5820f0a8259da14cd187053255c46a556d3ada6504ab82c5e30ec15c0e0c48208accb59946f8570198c25a5c62d56ffa42a55c40c4940aadfb0c9419955cf98c258648c295cea9d720cc41b87e510c253aab7dc1b521995be61248f212a620b1ab08c32510b5502ea0582089e7711ccb084f358b5e16a43664f2b9e6a3cac0da8f3aadef16d420f519b880e466ab7ac0db1e2558be5f78bab2be258bc5f556f3994e32f4b78c4f102755bbe6f3813b09e236fab76d25b22355a662e99698add7196ca2754639156208420780df07d2518a289c40f0a261252b74c73308f65b862a59212ada71a5cb6953d1abfa2f5225fc6d9097d421eb70908727a23d2ab70d6e1036206dc83a56e780ce01ac11456e583ee050ab6fc65b274b4e9419942d98bb6134a07ad6df05b24cac07a56c581025b12995c7b10a7e546ca27828104ea4cac0a156e39e9a) (ReplayFast.packedGroup 6 0x4284198809f047228ccb0c80f52d0e18ec8e792272d023d7489680930ae6531423790272136022c8cc806700da435c22581ab01ce44aab0cc09f1bce473cb0c4a33a1420cc451995619a922fb46c695a49467027c850823914663e2c04f91cf285e03d49fb831101025bfaa17c08117d128ce8508331013e08e4b43832301ea5b4c5d58d450c7628cc0498d1b1f0617c47c085a72ac252c2519cbab14663d747c18573204e11bc4028f31034e3cfc10e821b285d28ce51a8a33239e5bcc813846f0116005400b806700da0e1c338844b0a9e085c34d94710b1a1da43059586ade715ccb798d26ada7027c85091cf066208e4b43831101ea5b4cb7c96ff97de58fc41991892aa95be685083312b495bce057811b1f895b4ead28be8ad0f03d461395a516f558de2d685a9051958361bd95b38a9e58da850d58305ca4282a9bc5732a6e3682a13d63301025a1a850c09f239e560c17582cf013e509c6a48d8d1bda37c418f854d2c7e1cbc0838835107220ac43a895121420a943ec96d7031255d633980c30459509eac182eb244e020407a958305d65834913809f2da656ccb0c863b284e55d488556199a8a52d46f555b3813e560c17580f52c1a5b4cad9910f0dea5862ad9c09f2b060bac07a960d050256cc7da8f4d2606019c03596f18d2a08b2b6bc0dd26b34d640a256d3a44e37bc6a3963f020e20dc41a8839104220ac4a8971701ee56cc06e80e30186114cb6596c9a85e08b2b63c82b10695ace2d7866882fb03f40be828cad3b178c3b25361839a02927d8c0f518ba3ec49b054fb97d62f54b3294faad2b056c0ac822aaccb53745f75361849203d46308c5d29ba209c4958b7b27ee0b8c62384f126c21e12476c3110c7623b4942d2850f79591e2a887e2ac5f5a04b6b5627a7b20a7ab0dc2852032060aad9c0a7015e050c29e95b2ac3334c4a5a8dc4ac1b309c63094b518b9582e2a69508abcf16cc33455d98e761f62ac1d669013d1c2e12487130e1654fa966c7b72599560634d86a10b1955d62d386112ac315ec334549f8ae20fc214dc3190a9a544414d8148a8e31ed4aba546bace22eaaa05c22f0452177c4484fb18dea311a7c5c08117553c1e7838f8b01aa03647d8464989e236d204fc09f0f62192407a832d0a7e513ca8d828104ea560c0a150a181ea317cb0780f72de2370a813c53d28d524469878299a606050a04fc64901ea0bac172832d06620a64b3089112142071404f831b2c4d027e0e28649065a0b9417582cf0622027c6a38bab01920204b3b881b104e215406e9533014e349c29e8d31028613c4aec409f86221eb40e28649065a0b94b3087b301ea0bac1678315281651c4af8967729f2041c4138855106620dc81395330fca21845e4823f041e14f418586730286027c0e992170fba160c2bd960aa8e30cc4ab0540b862a55bc5f594f90316502a850c33105ca579a488ccbf180a32f45c6885b0aa632ec90b863b0bde442c0739108853303d4324833105ca0bacb179471293e071418d80812c4e0c44064829912223d3485080a72b664c3cac05471a8e23012af3cc272ac22dea8d9c6dd23661c5aaeec4810a55576607b813aab9f153cb5c55b983120b0a9cdc63d2735484e23d81092425545641a882b02694e6e057939aa78b14f4b0695492a2a0a1a535c44d08960fcc9e24a6794ce29ac01352c1a0324b04142559192721f02aa6c31b2cc9549e660963f190953762a6831f29b94f469fa928527a153ee49c93a2a9bb461c8c195e6a8e30c6cae7540d8652503280cc2850b6e0a227c7c72309a527fe239850485fb0bf4ab849fd8e461e82324c6490f6214fca8d89fd064a46ac3d8931f2da527f607a89fd13fe1924a8d87112e020714a3880c906360c84b6c883710c25c4c7e9832f2d3927fe4fe86492a361c34388853f289e1ec407a95f70c8e27fca6e83330d8e27fc18d85af0c560324a7d932f20324ba40e98143002a512c9879527179202bc7c7552781023c52a7dc0c9038a5b644198837106a215c410886110ea5bcc05781e101ba0bc40408bef17d62eac397810705b60a8aa6ec32106365b6441b8821065e0324a9380af01ba0204b598baa93ff0c6c2d78c61188e564462e961909e220d441589ff06424cbc19992e90d7a1b245bd808105c653ec22549ff984e041c16d93f7027127f6324951b0e1a1c44a2780f5180a33046538cbd09e25374199823d194e32f4278831f13fe27f4afb9483193602bc35e86c9171a020417194fb0896030ca3c94baa9f74aa41be80931ea553761908c85020e58fc16d883510565c4409c4f178a96136cb64464981ea192478b832528e308f4199546f838a3cd618d80c91e693c5e07a86491e2d445e29c86390f853cd6b0d95709e2f08f419983211e2e2e34b638c849e2f0324b4a95b91fa51926b08864885fb20e417e46498c923cd478b80f5229208fc17f824906661b1c88b81c506365b64b1388330f5a0c443f25117997e33045c68c85293e0c440409117020e0b5c3d4883509aa55328a4c2870b66564a7f7c31127453c5e7f780c906363cd40e2864901ea452478b8833106e20d4410886110ea083c339946f04920a1cac985ad0d9a114c06f80e1015e5bfaa37c8570192071407a96270f5a0c44a9987e52de608fc14382891f3e04f4211845308ea58cc0704f178192))) (q (ReplayFast.packedGroup 6 0xbec1208f3519095cfe04f8c1728de31d2b8fc74b0706134c267926509f611dab80c6ff2261572e89691d522614c769e2883323125c0283dc30b047e46dc6e248638c76071418887ad263a083c42f886310ae462441c95cb0296097483d5687906620dc3f28861047e5c7c104558dad0e18e4ac65687ad0e316ab9ec875053d5cee38487c8ae7316cc3335737803e006406955b985f608fcadc820885470b4c15151b1861e46c40fe886b0c5624fc91557358dea33bab99c6f91b851f8e18d80c9230e2174aa581451bae04043ad82c90fc60624339820c8dcf1b9c2408254ae6303dc133572f84a20b121e1c3c30119120e24186e89f6b3d347da80db22055cb63da825306150ed61a483b4ae57461c8c191e2a36f1bfc29b80f9236d5ca6370871cae4f349c6a2941f1a9157662a495d8ae2f1b5421c86ceae271c8c3a787d50a9232c2b86c2510e3d5c2e1748332ae0f15c4352494582162512b80d3e7194d5bfe084813490f7461c8c193c52852030cb7f426984d221eab79c53b2de55bfe3398232adf31d343bb568b8dba1d828d6c7cb0cbe193429d87c9137226d438487772d1656040cc91acade7197cb77c70f0f99588619496208eef14ec3e587c90c9a197c3bb56d38bae1632b4fd707190a0c64660568d862e21c48c3829f028a06240618228ab9b0ca4ae653dd8dca4f72b41cfbb027a40d29c9c6ff1b7d49a60418132928b0c6439d92692725220e44189450f7947562d791d4ab0f0584ac3568183f659c602396438b5a0612109c213268958ce7da871b211158be0208184abf3305c16f8c5cabeb461c8c194dd060a478a108cf5d261e40d2106c21105ee0832af5c6f70bde44c489595498b525aa29ecd34d2a92114c9ec8d7aab2716b41004831906223427f1c1b31fc5561e7a08f932101560e16e82e31a09554e34a969ea3c70c7c8f15543862e550a9d6c93911a14e469d69390aaa32e7c1698baaa8d73eec38d909aa84f06dc8954fdd809e3f729ecc0852a110436086854b05464f640a453dd801e09529c0c2d705ba334a97dc5a90e3148560078017011540c665f8df1063a32fcafa8df12b9237a2800c1fd03f63ede023904a9e4f032465f4aa995525a0c6a54aa9955237bc3998dd895531cbc39d8dd4954f58fc6f54a938e960e0c2f34a358ce654aa4eecfb71ea2035480046998d3255423a9c59702e5085e228837b08ed03d63108450813f27743d8809f06464e0410b833105ca0bac8d5951b04ea4b3418591cf13ba14fca8d82810286513c38a80f50cd6106c04f81cd04fe1d4c7a691031f1603647fe967104425b8a3a9c9dd0a7e546c1408143289e1c5407a866b0836409c386809f2606006c00b838724b909360839060842f027c8e782170492277407a809f270214fc19187b12582050c07e80fb2b060864a278f212742093490a8ab4849b0c8c12492cd049a1c543358f210e221ec418581cd2356009ca40811109fe0fe41c3846f284e484c7be424da2921f32125c3ed0cd5085e4ee951b042e092c1268305047e027c19189dd06661ec48d593810e221c5413d82790a7e513c0a18f27204e106c5548a932bd608744a39581003628d44dc9303022602043a94a9381864cc451a8aa727ba2a4a793caa9013e03d4335857b0c3e184428888910466030c86b946b213606ac8954511802a002c060421793ba03d410b91490f8d085e04f832313ba0ccc3d8830b042a085c0e68219259a46ac9c080f50e2214fca2789372582409c0a1880501ee03ecaa989dd0e222aa404f8511146a3e2c5d58d471a8a52047ae85ef20620e1a288c9dd0e222aa4ac3809f1e4e144486b90052136035406b81ab25f53c9e1f68711156a2fbc6f79481004e020408385ef070e511c23781170126185c79355879bd650bcb7796c72c7d554e5548fbaaa1b153418f8148a9f70c7ca8654bb807a4dba9e2c31f29754b0609e92c0a703027c1918239066627743d891ab2bee027c07a853f289e546c323828104ea050c18581cd0182004c024948101ea2774afb853f2a360a040a1811b1e9a58cc97bc4730c060df41f05213ac86359c2788d7ca14317bc9c093a2955358bcb408bea95272a4c2a791a094671a5497b49dd93ba027c51990a101ea0b946e195f904920c9c9668bed15524f146f64aa98a9a0c7c5568aa9064e09243859593050e16b4ac387a90e461d3c26a92131bad3ec60d78f3e93bb027c51990a105ca08e44ee91cf0492027c1938fb1062253ecaa996d2a70313c437a9380aaa7027c193824901ea3ec418894fb0102554c81396f3013e0c9c790921527425a32b69c3270492379c6f593c585c64854759821893bb28cc172809f064e092485096d314660b9404f8327049203d4850823913ba0c44b7c96ff010218ec9e29552adff599449c9554a78b03d45198249204e586c09e809f064e4b3485093c522923bd47c1821927423c829e2ca33049203d4b5993c4aaa70c44aa9893912825374b3288211b4e0204ab056f9813e092419392cd01ea2a8c550942f2df237aa4eec09f04920c9c96680f513be27749fb8c612df31c2c90a959302fa5bce10c91991c355b4e3d982192cf11c8610e8720ad0f19046d056198ae618f4896556188ba02bc07144ab8a1212aaa62c1cd016e4d8a519d0a10662558451994c5013e473c0409226a98b) (q (ReplayFast.packedGroup 6 0x10149c987c28497571429e96390ca203dc9b2813b026254d426a81010f465c341634211864e57d20b1c26f02c6084429f951b289e027c6829723049633e2108c09f1a06305c6838311173e058c68285ef121a339431d972319f20fb410883312e6a40c2108cb9f0102560c62d8f5d2256024c07383d92c49058e04f8c17173e340c04081630a7e513c50c8cd3270233bcb1f8107273620dc41a80f7104220ac0a1956102725694672848b0662107487b4163813e2e7c040816305d20cc466981659e9a041cb25906082c7027c6818c171a0e18ec5cf927b0646020462d8573281e14f40b2814301ee058c10893810fca5b3479848edae964c3a3f2c09f1a06153418f8c171a0e18ec18887af036a075c3f28149278a541c08080d719f21adc3a7890b2b7e0b1a3f2c573106620dc3f287f9047e1adc966845326ca19a2108c54d063e3d747dc821127360404084806b19a64c4c67c416382c63eac78581a7007e46647d74165863e15cc1f68c171a06341c31d8311083633bc29b87c11272461c8c193c52a0e50a40618a3519f1058e2b98fbb21363d7493993030836058c0b2911900d601b489188ed21ad316e5cf8081225a3e0c0498c5b1f8a02bcad08ce498b704f4972903d023e41b2476d2b5223509be13788ed18b614fca8d944f013e3174125972318a1316e4768c5d18be1bdc62d809f066250fa62dcb7b013e57e4bae48ed813e316cb6b88ed244e4fde0b083312111489e62d944f2a3614fc04f8beb04965c8c5ef424b8b5e092a476c09f18b65b5ca27951b0f62489c0b088eca44f16bc04f8be928de0c8c19992270e3a094436e82190589316e04f8c5b27ee0584a3580a7015e55546d08da3280a36929fbcbe917d62fb437b863b066240c688791d52215316e04f8c5b02c2560c9a24c5b97d22fac5f686f70c760b84ae548edab06426a137c09f04de23b4a2796d70c56316c8188161184e311c16893f7235b03e49cd5031a8220cc49c0909a98b723b4a8d87090e1e027cb6b87b10f7209bc19082e918b65db481891ad049e54dc62393f701f20b7481a8f5d007e03faa9bc161289b0b7484d48ed84de23b4a268c5f184e090416891b7188d513604f8161289a51ac05380af2aaa0cc4a9b8da4aaab14f40a1833126d24222a35c3312c6551360b0809f27024d16a35909b10f6029c9b4960f028614f4ac648ed84de0c8417488ed18be0b7462393e7236e24e411f94dc91db0ba4137809f02c223b416e946b21364da4b0748ed84de0584174809f18b618ec16e887a910711bc049487ba25a503c84d426f97d22dec43d87b92a3640c4137934490f721ec5d5824117da0b4c8db8bd490f72dec5f48bed0c761ebc04f832105d25db418f887b014e02bc5e4853d02864da44768883217e51345ea86ff2181220e18681d704c2096444148ed96f62fa45f6863b013e44b4a26970117a921ee5bd8be917da18ec186887b03be21644a0955490f7153418f823d16f62fa45f6863b061a5a0c13087bd11da24e44a081c3230e5994410887b2a0e0524183821d057e0adc10d8bdf02465184071837b08c62eeab41d68301f22f52b6bd383281e1f1a93dc09f2e7e340a50cc09f19de546c384870f289e14fc3d88c17173e286450e832105d25db411e91ad01020c7c2a68305049e49ec05380af0286339407b91212df204040a48835105604cc277936b08de337293dd76d0642027c60b8d0314322874ac0927b02925b5c41b80c3104208ccab081990eee339293dc2e91432287408081092df249ec67c56cda61e00fcba5539b863215340838fb8a68b1bac1868bab17aa090416980f904d6432c433527b8cd64c4c310821b2b02085a7dccfb9029146b68d592cd06160864a9f934524f6006c01291a78e9e0452137c30d05d20c8c3d789b9136a2fb4a8d944f063e1534375870f0e122f5407c91a7015e2f24b7c864d020254fc0a4823f10661f94434826ea34f2f54315831f0f6226d44dc83232b0246b4419883710ae22f441081e103860c2c8d38bc90cd614d49cd862128a2030c10b8bdea34f093c0f081c3136a26e419196f907da0adc11991a72a3e114c2319625177546b64dc89b52b02153418f93c50292541c061810117be46b42a7874f28c229ac2158216a06308f4bb6969f2062546ca2786eb0c565d145bd8c052d9a309aba2d7412d3e1ebc186946f02c2505c0e29744a8df51bc5c64c5b97d2316c0b0832105d20ccc11e942f05ba5dc405380af1b4214f40a193691e5e4c3c0cb80692edd5dc6bb8871b02fe010478457719e5e3e6c01e919925ca5dbe82393130212374a358c6730d615be617496f90eee0664164576d86425c2a911c1f50285092e2a7871d0b06092c91151a783c2037c0e191a6aed7081c8685769809607e2bb3c0bf2b8a07e407b815f04cd5d9614e8148aa9b553465f576388fe14aabb0c74108fe1322bafc7410e964fa291dc5e124755d763369130aeb7115c071575981f25142babd63f0e5e5d5641a88752c895d4e27c813aaea30c5c18f8d4aae9f071418687e4ae9b1974aa3564584820b4cb22574b802e03faba4c1090265549eb4f95712a4d5d1eac0822aa7b7340c6a28de7154e090418f872f020e4f6ab91c31f2e45085e2a782172a555d166428c05194e549c18680f905a620cc434826aae8703e4169826aae83) (ReplayFast.packedGroup 6 0x248e78553051e485c061843908865abc88d912321ae0e646c6c08125b91f8e6c68cbf1bae04243f184e7104e04e2098d567197a375418d854b021204c4a8480f72b8a3f125f4d42f19762fa46e98de72b06552c27381092d793fce20d91029fdb041cacb4fe38a7e58027e9cd05197a351c18d975529f13f166f3845d1b453ebe192959e8e3316dc38c4fab9f565ccc6834fab8dee5cd262ed1c3057d218eab7886295475cdc551858c90c7379c6828c5d197a37b418d88629e6b019cb52808c9e2b16dc38f4f0b8b3a061c2d9841e9bdf03547df4deb8a7e488ca274de9803a093c9244dbf89fe441a358c39f25b90aee15d86b09b43584c8024d0380822ad682581850b661f1a558c5ad2d512abeaeb93dd03092a9e00e801701a51b8e8d086e30a552a8e92e802101a528660648c7492273c540dc8fe2921b3f6c80181b71e29219e7f68fdb0356400a428c6610e1e1f1a412c5512875207e19296a90fcb16a42d387c68d6303c420444f999de136c67c44098dca09520a6c1010299043618b810c84df1bdc2f7910f2a9244220b4c221059905960b08f3081e716bc38f400981e637ac0b287e529ea369c22e944f0c56546c29f87b117de2ac455a809f1a12020416e8009038e08d4191830b154208fc05380bb01c6206c41289130156352cb85824f1bde02742f786b08157041cb464009813e34245f782dd010211745578ab319820c6c064826f2a12038428785071036207440f9187115620ac42881450812103c0828103006a029c05580090286222407b813b02d237bc17496ae82d30b742f784f109f207040b4835a8fcb03cc6f881651bd62fbc04f8d0905ba1f940e3823506463a8483d47e5813e34245f782dd01020c3c660831b019209bc19096af05d237bc2f786f7121a369c05f83311d423ff47a6924f236109be04f8d0905ba352cb6c8241020e062cb13413182625b1c0a2416581e60594a27862b013e5b5c6848bef18c2058416e9089066221ea0b2c09f01e634245f78c6102c20b740b2946b2689059604f80f31a122fbc16e80811bd631846f894051bde05845578ab3014e02bc05680a91b4e14f40a1936902ca0ba41988d4b1e5a041c01f93a1208905967978093007e4e8404591990716411c028806d20ee040c84687eb25ad058eb6b908881e7027c0b180f31a060c7cb2d8c75038e027c5cf8323046a3a847ad833306160aa4669808102c9092e2a7971e82cf06c486840f382c6219c3d8809f01e6059c0e38323046a0c2c1998aa705d9059e079816310ce092ca27864f2a3616bca7a809f04de2864ac180810bde1f941988f4d2212024c04a83d307b20f1caf4908921ee440c87d90d102ce05a495a47e58bde0204b2f8f5d225619e404983d91936117489140f382c6219ca8d853f0f62027c3f281c7064608d4185976d06662a84953879b0f1e02ec00b80f101e6502c04580c30882133cb2696588fcb058c433824b289e14fc3d8809f0fca07a40fa8331065e0c2c0a180ed01fe00fc137808105ba3d72433c16315460c8c11a833310ce027c17681c71d420c2c553c2a91eb5219e191823506660b3cbb6886701022a9a62dc07523b5219e0e38bed17560c3cb95824110ce24e4bb395de954f0b3c7a6964b20c258a40e38ea1061608fc187972b10ce24e4bb381072e4d2a8e1258aa72a9a316c1988aa298b7553404f9697197a1bdca1f4aa3813e092c137958318b60c3c0b18f5d01265a5c65e85ef15465ad2553d54d0496316c1378aa71fa656941988164954f092c62d816305d22a9a62dd6972e212a9e137830f2d2e0b7418f8f5d01262a8c64d845d283e243489189390bd20f5c8c197130f4d2a8e05f931d08de3eec06b912284df5a5c5c6424b84de37a418781630496379c37b8aa3038e0c8c11a972b127223443de85390c56556c8d44aa38dee50bc1878be919760c74ae3854d2ae220cc41b9189104223443de80dd0a5a14e431580a727b23682125cbe905ba058c1258323046a5db46a2824106322a9c7ad8107106a0624b9e424ba85e092cbb696509543050c93381f8946b0c64aec4a1982c653d46d1845d197a0c74ab3956f2c151f96bb697412d3e546c37587e51f165c44a938f352b9220cc179818b10d25d0c5ea47e582c6513ca8d870f0a7e53d43d8976d013e1f949c08a190f320cb40b1809f146a050c0f781f706164a9c00b819d2606421a51ac09f270203dc09e926703f2070c79a939b190928661998f410602024caaf96dd218a439cafe965308ba43a41eb83d921d643b424581ab2052499c8404929819254223f2cb8d179257c43f2490b903603823f2c45d063a582a3e1c31d2ae109be137944f2a3616bc29f816329ea1ec45f487c31bce0b7c0b18aa31542027ca1793db06420ccc3f281c706161b8415497468fcb153418f8da11976571cab89509106e208406e80a70806050c93394e103f23d0c9278ff28f875db46df8d4517d20b44a1791ac84df058ca27864f2a3616bca7a8da10a7e1ec45f4809f046a07a40fa8cbb065e050c18e942f2b8e0c2c07b82dd0a9a542437094e51f72115cac78101021235ec1be8dd312521d74267424b82c608d465d831d2ae220dc41095c701ba029c2a6950908a620d443a882b10c220cc8c48de9061e2a8c5508be9013e0b74b168d4506420ba41258da10a72))))) (q (q (q (ReplayFast.packedGroup 6 0x1572ac7c4b92b1d57662a784feab9713b46b255c989ea13b45db4f7b9ec60e8c7bd55c789ee138462a55bd86221efa26ec4dd21cf294426b8a4c89bb13742748a7aa18f11041ef4f479e8e06a48644f439e86431c0d690e6ab57148c22455a5a4322caaad0c0c92059567e03a9278ab2f0324ade444d8a4614a422650038a9e132a28fc51f2005563e03b8388ab1b49cc2af55898bca1632ac1c31f240d43e6a958388a1eb13b4568486589ea2192879c5310a5e2f120e8c1d10c513d167a290f5073e0eac87950f5a1ea0e4c87c5563aac61fa2ab8c7e92562428a2ddc7130b7546c68d883668b7705e42dd50578b1a072c82b554984fa5b927a5d1371ec655247bd4f459e963d0c1c88f44a0f741ec4a854ffa9fe157a9e9d3d311ad55be1f6847126894bf697e8450aad7007400780c0aacf0f8419f835f0b1955861a0955e8bfb01c42fe555f8a4614a4223555b863e2e52aaac083027155461be85e6a27b0eac89e554da38e07c4211546b92da11544b45155ad7651aa279cbf709e62f0a89bd137228a0e4c8aa554987223db289bc39f075644daa93c5310a5e325aa35ce911c0a3a5ca358e8eaa0314cc2978a8aa91b16cc337546f9692115459d546b80b2405a2fed4310bfa4252a1dc5310a5e2cf2913c31f28cd40a69139029159947b68f68365241616d4146542fa1d23d1c0d690c8a82b51fc58e541188b6118427b8d5ea81716a42d68286a80b13b46ab53dd89da13846dd53db86420c8c8e651b1809e46c29ecd4810f99411e28b9046a7271514a8053898a76107a9c0d5e105120a1c0ab95a8a68b14f420f531d8636493a1b4c36900221632425c5711095078e2a381e3028d4b5e2998531168d4ad627b84e109ea35d2948c00d0016034a93dc5b106c949d62038c30a4e7475c0a4524f8a8e078c0a4524980824d2a072c7b304920392795d6932d2241dc0d581b71e5541de79781b120ed489e2308455159d488e27b84f5177d46c6024804d2ad543362df85f89e6746c486290cd03723cca8d8d1b11e9606bc7a051b1836206b487651ad8dea48e28c8c4f709da13d46b5511780de01c479050eb88c23582846d1ab2b120c2a83dc8850abd41b6a468b5109e62cba82ec57d0ae21c5a825c65d08e258e2823c51b088d17ce2f98788a063475c0a5502d8636519a647c46108b6323a814c45b1769364e29985310a5e364a801c52508a1202e27b880a9f1721c47a481292059286614486dd0f0524b682e8f49023a40b243bc8850ac121ce27084f709da36e2438d0eb1e8204ac814486589da2cba1dbc4f5010611841db4783a03256aa3b2c5890afe1d92102c31b040912ae2c485770e390a863ed87768497092c8e78553242e1a5c34e82a085e70c6ca8342a1864a1f7c39192170ce61ecc0048b1312f22d8456a8b031fc60b745b2831b0f5a0c3c1798b230482219415081c3038a21cc43b830b15da462441c86e5265257145a091170dee2d8ca22954316ad0bce5b28b13064a1f7c391921b281a2d5c5b1854b0bde1bdc3c1892b125a230c8c4810909ce12ac468424b80122c4c0048b670012092c1798ad516460b441208a19046a0c8c43881891eb52866591824115aa0b44581818b10e121ee2d7866a85e7002456a8aed02c20c34004824b1646090456a82d12c7e20cc434826701f22d32125c87b0642400c0048ad504965db41998b631f1617bc0e38f5b2e460acc15882a916ae0c2c2a785271dde134c1bd861684970024801887b046a2c0c33c831d06422b5416e83310a9a28645b287b10a7e546ca278deb0dd607a4327830b047e093c125965f16c5092e00494f5168203dc581897d12f22144b9d8b4d0b1a14d407f800d0016034c1258833106e21a445e886104d609b4a2882f316ae082c2a7971f035204047dc424baa0e05245ab8101049528662a68a1890f7400c0048ad515da0b7443d903116ca4116b6b8fd2a063002456a8aed02c221ec5b296d72711400e0048b609fa705848444fc5a70644c2438c31f020e21c243dcb1315aa2bb40b0940510f60ba45b14f8b80122d845b38b030cf22b545b185ef221a4424793c93b0ba649d243dc63b10f5379e27381092a2a541a6c6c3192ead2fa637587c890e3589cb1f4205a30e21c443c8145040a0a7a3f1c6790a9a090418c87af2e9e07144a588330fc528669f2894b2312218e9f38b4c8fc7217c3ec9765041509be120974e814305848224009813e002200ac30b055208a2004c009064a154c3ef801501420ccc1769445252204c67f6906081430cc40048325239e00543d991ab0aa61f7c90b86970d3a3f8c3918673026202847e9826f0fc63f1479347e3ad5e3e2c8c8971084df32ecae391911a89028600a800902620c942a987df288a4a440504131a7025542050cfed20c9005600487b3064a46ac2a987df242e1a5c34e8fe30ce6473c147921b281a1f8c19982cf05660aac1858be9038604c400a80a121a2218c7fe95f104de2862431c4390886493c88190fb1e9a118c6c640a19e4e32fc6eb831b282a523a00ac1d301423e9c006801501165852098c13110c51f8e19880090aa650343d9832523561f7c90b86970d3a3f8c3f19583173e0b845f547e38012473c90d8553281a0c945f4823d0fbe1ecc09887e31f8a401462e8de69f8b0024af895eb143104c6ab781309bcf) (q (ReplayFast.packedGroup 6 0x13a404b43cb87160dac1e0c3c11efa0e4c8a343c1871e0e747b443bb8716024a059c1a721a1025e04287930baa1e4489383c1012e02cc7ae84d122360e548918fa121e102ce1c5839d22364c9c404409787821e4c04280971eba010ca4c40978f221e4c893880907821e4c04b911b07764c9a04bc3c10f261e2c8988791224e02148ef90d7012e123481a804d06da0dac1fc83cb224604f47dd80db09da119a04bc79323be435c04b938b1229025e1e087930f1644c43c89127010a17543b58801012e227c92d409780b2204404b900521e2427c89180d901663eec44785cb2135223e01694bc8daf07c47cf40b381b200ac02980990352426c7cf932503aa44b420280b2812f01bc408884d067e223c0d490f12136427c0ab8f9f009e4c9489181d503e206148968fbb04ae166420280db00561c1c05986d7012e1634afc80d2911f04ac964903510870a3c8ec43c18f2643c43c98791224e4e647ae83c11013049483245cb83e255f21e0c7930782448c88c8791224e1e2c89893991eba54744498809111248cc0179205010a17543b5909d07be18341a0807723be435c02b85cb225e110c80280d9011206a4095909b206a055c02580eb0306009c0f881e50149172e02b9119224e44c4a8e888f12322224472859f108619cc2e58fdf2136055c9bb82570e0e1b5c2c6812b206a532c02582772b16060c18095d6a6ef448c893884322324d74b3881f31f76108c89684030d56363a84ed32726ee446a1e0c0850baa1b2c309879322321e44893878b22624e647ae951d111248cc90283c12236427492c90d7024a477c832509d9eba5474444923329fd3f7e0d48fdf0322075484e5399a40a1e2c3c98791224e210c88c9131010a1754878939922463e861ec8fa0a733167c9cc849d1292446c250906523be435cabd889723920d549569011080200ec81a912d2996426aabdc9492dd94e662cf957b22364e641aa88892466496486b91df00d64194987812120694e661fc8401080644b49cc8fbaaaf70f1c04952598ba24962a7fc4a120ca4dde8ef925b21ad48163c991190f22449c04285d507160e848918fa121e1429e01d81749f0b06cc7c14d79a14e430424490b89763210c893474997621d3c3a48d78976334643a38d229087595c898435d807e4dba042c7910f263e1489380850f161e4c30585ad0b4e0d744218bb10f8e13bc5a94f85810a1e2c3c9860b0b5a169c1ae884317621f1c7c284e505ae2d743a78b289f0b1e4430585ad06ba42e40d9962c9e6f069c79b40858c0e00243c8878b0f26182c2d685a706ba210c5d88085012613d47be4ce18a8e157c902951097631f1c59c808101263d7416e82d719c24ddc690492f82c20b7484048438f221e2c3c9860b0b5a16ac1ae8843012658a4a7f84891f0a43040d99130908724bc1ae85ab0c0e182c3c987911762210aa7fd57b1ed1210e6b48b4f010a210c7be54bba9762cd422a8b42a977118422d8d5ca1cb589c8bd4bb18c16024a497c5a7125e442c3c985ad0b4e0d7449796511f062ec4a5d90e4925f1e4c3038bb10f16163c30585ad0b4e16ac1ae892f2c653cfe2a294fe925f0fe40498f3f1086024c31d892f15c93cfe049863b07f24e9479f9659125e2192b2cc00916653cfe11a80931e7e0ea4abdd0a7036644625d8d63306ba16ac2d6860b0b1e1e4c3c5957b01262ec431d8639165a24be0408f691e623d747c2803b09120d5416e892e9e7f3da47988f5d071e069c7b890831e7d594e22f8465165955ee1ae85a70b5a182c3c9957aa1cb44b485f81a721c955eeabd9651a17e06cc896563386ba16b430587930f22024cb14d1272c5242e2a5dc5d500d622443a789490b56169c30592ef0bfe52ecb5f945cac5306cc7be4bb18126210e421812f07524462421cf691eba0e3c274c1271ee24c9c794435d8f221e2c3c9860b0b5a181c2d385ab09d22ec42c7835d2b92210a8f5c3010665210e0048ad486bb0fe48a3917306ba451c37f912721720fe401d8173108647ac85496292c5b024c7be5629872647060919157264e41aa1aed0b922e6449c01d90a523820d72b13d171091245325d8cbb1177a2ed431c9171229a44b485f935522f52ec60498bb1159e020c7be84ef17892ec65d8834909de451a5d8cbb117ae18e48a64bb197620ea4abd863917ad55ee0498f829763024c7be8bb101062b5a5d8c63922e113a6305878b0b4e1f1c3038bdb0f8e2fb42978bc109d22fcc22f87232c4e2fe41928749288a2ec45f2854308f6156c46b88c32af5589e3919613863e4e4a274c4e917b5500627b8560928b041c18b924e892309044a243fd89d61bd429c87ad08f6150ca0088d711b222f48c484910f760ff445a560f8d661fe446e560b86561f72b03c60507b942663269098ac030c7c9e744df8a86137c2ae53eda7ce1bfc9f650f980e247d2489d0f908952436489890caa930c749c9550b84fa542caab427384e61474aa455fd8a5e14cc5ed554585ce59e2a73c05929cd53660e79544a6c300dca6c4483819e4d82129c253090557e634d9606908f01944235503863e540aa8cc53f2a31204e06b8812813b5a5404e5403861a500aa32c54d28c94fce18693f2abeb01bc06951d18a664742a16c077285957c6ad495e1051557ae3a784c8a05b577c8168a10abbf0c7c9e9c54527a6) (ReplayFast.packedGroup 6 0x1ed43d981570b1a172c76e96791d29172e354861b12aa2af454a872d0e6a4d9a03fc90907aa16b403f85cb2492299c293852306de1c8c2648e8f1d2a58a474e52498a460dbc2938723099216b43db87b502ae18142c68e8f1d2a127c53d848b091239349338e9c8b9701fc48483d5249216b43db87b502ae172c302858d1d1e01f474f878b0f264b2c8ef8e951d3a5adca5552cba9fe1df60978e948b9701fc747890907aa16b4533807f0f6e1ed429187b302ae3a7c2ea87610ebe1634a4482b51d2a3a742448a870efa43c203fc90907aa16b4b3c86cb00fe18442ea8a670b96149c291836f09923bcc75e8edd2c5245f22e5c90907aa16b453392492cf21b2c49d86110baa172c2de95e90672186c9658ec11d7239fc761859902a249fc36c93d4a5973b942d686cb0c2216f48fe8efea4bf06b492f51fda9865472533c7b50f621c5a2e5c3bb1d7e3b7c7788ef9005e166c93f889723924ab48088ef724ce396a03fc5cb0d9659e448483d5249216b41dd87b70f6a1ec40ab86050b1a4974009818303e2299c8fe807f25964c34a668081135d53363d886390102271a986c98b0c7225b2965c7b70f663bc471891bb08721a947438e410406174404c80d5261947f63d887b314ee2b1454786391d7a3b7424584891cb2499c7794a6792fe02044df4375880e38b203fc5c90ce60f5402c867906ea225c8e4807f0f1618d67628ee525963bfa03fc3d506de148c29384c907aa14a429187b1299a4bbc03f8a8b15362ab426b8ee480ff0094009802123fa3bd431a863914c625b45338a6109ae01fc1ac8eb8a3fb5a444d74909a4920eec3d887b312123a84b3c86cb0b9647f4b168bc317822ef45da86792d2318e485d8e86ac5b1ec40408b39166a2cb431c8ef4ab6f2f0c5de8679170924262d689091d361b2c2e58476a493386c1ec92490a460dbc2d689092b6d58a6244876f093e36e298dc6050b1924262e9931a8b9757e4294851d2cf2172c21343bb877624241c59690abf314a428e8421298e107aa16d5f91c160e4470453258d8a184a36bc5290a3a4c9436b8424921324241c59650896f1dac3da87b31d724a8425b8ec2a5431dac3ba876d1d465a9476046458c361aa43224e3f9d7a59e47474e0d852a2eba484c1570f6a1edc1a0942d0b1a17742de85230a3a14a491d95891c7e0e8c1d383ab0b2a0cdc1c592a11c1e38347018e191c2a10cc6fe820700ba38140a8962d2cf2384c30d86811202242496f884d0db2064470b81af0e32381aa16ce3f07460e9c1d5838b23ca4a8470651e58b6e16cc2ca833706060c1c21991e500a201dc03c806d1c02380c7078e131c2e37f42e284311c2a186c103942d1c325bb41619626a85b054436c829d0ade21340ca51e58a3a47940258047028547960488e1a9c7f478471f8e1107164a828f0c1570b5a5a3271fc3a9074a0d1c1c58ed11db6479497091e11cda5bb477693171d0a0a741848303086210cc77482331c7e081c0438b82a3c35bb41848303060e0b34841833123c14b8625c84fca3cb01f41c5830906060c1c75496292d3e01dc8f284b91dda4b842f2942d08663ba474282331c7e06b414a82071705589e3da87b30bc2589ab89c4331c8558a6b148ea8ae2300bc80f55898f6e1ed41a0958891f723eca9c8642a46f127c91b570989765c22b86c62f00064b7ab85d4e700b204a40918e551c92159c72f8775202d5c263da87b30bc60b043b457018f6a1ecc2f1875eadf3012c8fd56ed8f6a1ecc3ca84b6adcb1ed43d99708adb30e4498456a58f6a1ec4b5244b78bc212dc3af56d38ef24882b63cec10ef23ae2b5ac59507564b42766cecb0eda3b3238cc7b50f6209fc3cd8718ad531ed43d88f1584fe3c52b52c27f0e31579e35e95e6ad3f0e2c9938ec6ad2b1ed43d9875f0ec2127414792baad271cb47805691a38e55ec76752bba5764962b46c7b70f6a0d04b695685808e07c49355683873e016495956798d92579ab32c7b70a52148c28e8ec31d6e0d0491d565f8f1a1c5ab2cc1291cb1595e2038358aca3471c7625633824639baaf3c7b70f62579ab16c7b70f621a9c3548e132bcf07ccaf35629824639b2b13c4b70ed157e61cf83ab1d6d55f62c886a90bed55ee76283931c3553fe73381251d4d52f675987751e01526627d84c8a7331dd43b98ea6a717177474d4ec79d8e3aec1c98e10a6ef16542c98ec0a04701ac811520585d654128e0c4590c7247428a3d14716d619045a151478c7a18ec5a351198b2a0e4494147078912167c383509f893e173439e509d84ee4ca281ac5c50bf500061c684010b360dd400083589fbf09f438d4fb78cf2481a48cc4650192246278ec3110c76474248cc5470a6653c248ac54723a1224e30b80850baa184a447c3250fbd2046083921905a65452404c02f0b360d6a400c3d72601119e13f8fb687830f044008f7087971e4404b83cb08ce013402184e989d23df40968f1c89d304bc094903a89a35a140d681a71e61119e1c5879109a2024c23344d1877602142ea838b0c261b2c04b8791078213a4400932721ee0ea42684801a2760ea48ab44e9810a175430986cb1e99119e2338f691efa0e847bc446788ce0ebc1d4914288cf451c1d2916287971e44042809707760f2c1c5846723823df2268c12320d5119e1c580850f22025c1dd83cb025e))) (q (ReplayFast.packedGroup 6 0x1403f87b50f62159c76d8eeb1dda16dcb2f45678ace165476245678e32159c47988e524663b946c28eaf1d8239bc7588e17005239c446a88ec9d63170c8514d85800a16dc3da87b10e2e1e3478043758a52148c28e85272cf20dd22b3cee50b860eec3da87b11dfe16dc2b385fb0ed61c5a2b3c5b70e3200143da87b10ace597c7584567837206bc6c29267097e38646ff8567023e3802737c1b9035e385c476c4bf1d111c6677287191dfe00144768f009b0b3f3470149258f6a1ecc2f182b30ec123b6772879500fe0eec3da87b311da24942e18e6f0ebe1d8424e84bb0566361473f8e4b1cc64c2403192be9cdf178c7458ee5077601fc3ca88ed124a3616772871900ca0eec47c89bb912e472455b49259d76395c9848889246624942f1925b1d0924963da87b30ebe1d8424e82b324b23a12476c79500fe0eec3da87b314a609f49b4858f0ae216cc176875f056612747e688ed1d7638447738e85005e496444b8e97239207c41ac84071c5d23b670d8e8b03625a52403cd850bf11c0e5e08bb70dfe2e5a236c04104fa23b2002c07f06de0014353892508da1c0c76d8e6f07c51c0e2368925000a1a9c2e6807f07761c641eb8ec50e06384470b85950eda17d447a88f3239248ccb6c88071bfe5be47004703800a3b1403f8eef00b217341dd8595256626ea236c925000a1a9c2e6807f07763b9438c846d1d764a849bb85f511e648cc4038e6900521c0c704446d8e32173403f83bb204600a48aa859508da5be49658e17137623cc91992d093771a9c1dd89bb0be94b462e68702a597165435385cd0eda123c2fa88f3246637fc381d4a9093a13f2236d1550b2a1a9c81180290e32173419c83bb0e06294c9658e171bfe1db423693088e0716541dd85710b6647e43818e171de63a2496891bd29711c0e2ca86d90eda17d447a91c9122e5ad41ad83550e065c34709515580fe408c014871907763bac708915525972edc0408b2ea2ab123cb7c8e56a047148c391852706de134c27e43759dba3e741ba4925800a1a9c2e6807f06de0eec76291551db63a9c9cc8595124a17d474188f32466201c73591fb259606e48118e0ea5973b6c9cc87230f4e2efa8fdcfe707c5455609b8ec5000a47ec2ca86a70b9a0eec7598775124a06e42fa88f32466201c8aa8e1aa3f71a9c2e683bb263223cc919880723f6399c01490a31c0d47ee1dd85cd0d4e4c644799233100e165449291552146386a8aac029097e398a855ce7f1d46249603289249cdf010475c85950b9a0eec04a8ee10eda17d447a88f3239248ccb6c88071caa47ec7354e4383e2109a71dc7b70f6608747fc49099c2659e4702402980820f5c9164005800a01fc7778ee51df63b144dd8ea112123bd41dd87b70f6600a42b886a50406087474590bb03623f3470d40298b2a0eec0148f9d1c6a101ca678889239248cc47a8807250639d471d8e432cde3a2a721c1b12ce538ee3db87b50026010492a8d859c3606c47454029805200d40c18d7b83e238d24ddc72312aa1c64a5e4909acf23a82002c137000a1aa42acc5591d41001603f80050ae204dc77283bb121235ec38c89bb1b062fc41eb95c09af7173403f83bb12aa4ddc6c18bf10bea0f5c47a8d7b2b81242603f80050ae204dc2e6872307761dac48493770f4217d447a8d7ba392294c55bceff1d8a5b647304a53809642aa484c76b06de01fc0028571026e3b9439186730bce17341dd87b70f62499c38c8ec51cc23acc2ca80390bea23d447991c924660d6440383f91cea199c03a8ef5080e38d440095c12e16386a2e5ceab0372384a25fc04107ae4dba09bc07f1ddd001603f87b70f6a055c48480050b1a497425f8eef0e32173419c83bb0f6626ec09b85910b9526ee39194bc826f1c64933807f06de04dc8aa8a532cf259647554137802604da25fc1570f6a1edc2c68013030a49742e6807f06de0ce41dd87b312aa3bbc9bb85cb137612fc09b8a539c2659e48aa44bf8f660eec19c85cd00fe25549bb85cb04ae09f403f8955077612fa4ddc7b307760ce42e6807f12aa4ddc2e58257137609f425fcef52cf2393474784bf1d39172e35485cb157213ec52a49bb86de01fc4aa807d22aa1566b3c8ef4826f0f5c048400580fe16cc0028ef50d523bba002c07f0b6e25542d9858f0b9a0eec0028ee71d7a3bcc2fa88f511e6472491996d9100e4bac72c8e6f1c8203ac037951f12061274a548e12800b01fc48485b712aa163c2e683390776186c0028ebb1d8217d436c88f511e64b7c919815114a626ec40392eb1cfe0f5c7348e3b23f256bc10d96ba800b186c03f89090b6e25542c785cd0e46114c1b783390776148c293800509a6040439187b10f662adc27d87a11b0e36145de8d691af60b3c8fc87d10a6e15647458eef1dfe236c0d8848f105604da55bc7b1156e37cc6e38eef1dfe1bc49b349559dde19fe3b68efe800b16dc2c7890900fe0eec777861b0b9a0ce43d985f511e648cc3f7880725d600143f386d91ce2390c03789550e6a361c33f8bf507ae080c70b81a1249306c474449559ae652a41eb8e16800b17342fa88f32466001447c49098b9a1c8c03f836f06720eec29185271db63ae42648595121216cc2db8edd1dc21aa430d86d90eda17d447a88f325be48cc0a88ab7100e3a0c3d291f91cd524262ca83bb0f6e) (q (ReplayFast.packedGroup 6 0x60c0ea92f50d0e3ba204ac59b0b8617e447a91c9203e01647154007800a3b6400080052bf20dbc1dd87b70f6a055c22e80950b6e12fc3b5813708da122c5db89b1000d11b63db87b50f623b7476d86670c0218344d4858c826f14a4291851d0a4e170c94a88171dba531c716409580021174002836f077602542f483dd176e122c2478ee0812b000422e80052bf20dbc1dd8567026e123c5db89b107ba172c04a445d80020014afc83bb08da11742b38137091e2edc4d885cb012a3b9a2e5c7b70f6a1ec40ab94c70b6638bc2c686030ccd159e07b851d014e050a22ec0052bf211b400085c308ba100c0d18bc50d5a123c74e8ef72bce3bca22ec001000a57e423685c3077604dc2478bc526721174568446d8f6a1ec42db87170ed61e5c77788171dea531c71a42a78b861abc98c41379de6531c7194001800a000476c406b83e2046a02cc0352cad000673080010802100c0358058812b16b404a8e3080d7012c2d6806b298e02567ce8e9880d738c44028e2480b3100c200926700d60254049813d1c4e38cc7178dfb0ef60164a909118812b1004035800506de0f8420192670096022c028813d1c4e38cc717877b202d01fe9818e3080d7499c002836f07761ec4529827d0b663bcc03587028003398400295f906de0eec5da8bc5000242b4035c46d07c1000673080052bf226bc3d88bcf07762ed4025836f0f6e1ed40ab80010dea2f3403583e10b5a4c6a035c5290a46534c04540019cc20014afc87b10776499c3db806b1dd6170c0008ef3298e16cc3338e330d4e068a000c5950b861abc2fc88f511e64724919800080d73abc4d787b70f6a0c0c18381570b5a16342ec85d5058a3a2477e8295174d001eb03858c800b0eec002806b026e170c0039267097e1dac03f9221252a23cc91988151c92025472f91df24b6392a04ac5c3246d01fe003800524ce394403f81211cd101fe003800524ce39447f3812b1c11001e09b85c300d6001426a807f06de0eec9bb80072d8e17ec4799233102a39a404a8fe7054e382204ac4d5077647ec5db4007800a135409b85c300d601fc1b783bb29ce001c04a8bb707c60104236856711c21de44799295246620549d08e488acf170c72e8887111248cc2b340958912122c70b846d1cb9001e09b806b000a539c2e183bb000e12247578e170efe3f9c9108e7111e648cc40a4007826e001426a806b00fe0dbc1dd8bb707c63f9c2e184d506de148c29384cb17a61284733877f000e405a035c07f1dde01ac00284d506de1ed429187b30a4e02543b587790ee612fc70b8efd036224d474444bf8b6e299a04ac5c300d600141dd80951c1206c473f8e8f11aa59e475f8ebd0fd223cc919927f102a3b0c8ef8e68812b02542e1807f000a13541b7806b07c61ed43d884bf1e2a01fc002806b09aa0dbc1f185c3012a12fc2e5862b0b6659e45298909025639322e5cea1000a170c03585cb1de647f470945cb800a135403f806b06de0f8c2e185cb0e32492470b4719877614a428e87b1091235b438c863b0c7230cc7218d568e33538c70d45cb800a235470d85c30776172cab88ef68b97170ca7186a70d52164e71d8efa897f5aec70396790362172c73e84bf1d5e538c35386a91c763ab225fc3bb0a5214742db92671f3a393c21384bf1c4d025603f800509aa0dbc03583e3077614a428e82cf037206bc3bf96bb1c12380c4849679012a16dc9338f9d1bfe109c6fd84bf8916101c6ab40959c120b3c26a836f07c6385c24481271ad638048ef87a480d7001403f83bb008201ac2db926714ce02540c1876b097e1c642ca85931c9e06bc7258e4d2cf217fc0f88e591cb6387c3f4803523351c661dd807f000a010403585b714ce025425f85c30ed63a8c71f81af1cfe3a3c2ff8ebf0fd223cc91988151cd2477c91b8ec28b2701ac04a8eb3025a001225fcea92742049c736406b800a01fc03584bf0b263f9c7364593824e3aa225fc46d1cae3f9c0908e6c80d7001402083bb0b864ddc0358ec1097e159e40a93a11ce112fe1dd8897113a472447b90111cba11b475781af0efe3a2474e96790bfe3bcc3f48ef680d701ac25f85670b260eec2e18005102a225c8e4846d156d164e00283bb0b86205444e88f70a4e0dbc29184d50202132c3bc87b506061ecc18382c30ed2176c2c981af1d5a3a343f496791d55164e0938e7c8acf01ac02085672742398c0d78e668acf010400283bb0b263f9c731806508da39249378886897f01ac9bb8005077612fc2b38489091a3b0c7348e512df242aa2b3c06b097e001403f85668b274e8473445678ef2240c291836f09aa149c26480691ce6127c2b344bf8a460dbc00284d50a4e13243bc85c300fe0eec25088151136233c25f84890acf1e7c6dc44bf9d8639fc36c829d213d01ae0358902800b0eec00287190ace04dc25f8eb91d4e3b8c3bd8593037206bc7078e831d2a178cb3c85ff123e3b7476f95631c79164e753877b1dc6164c2e1937f11ea23cc8e488e524665b647588e551c1e23b474191df209e39aa476c065272e064c92c8e6b051e127448d44bf826e159c38c83bb097e0f5c4768e1b1d66170c9bf88f324663ac476248ed897e0f5c38c807f2b8112fe09b871900fe3acc47681af2b8212fc74548ed800a0eec3d887b317822f0c5dd85332c2523563618e3a8acf) (ReplayFast.packedGroup 6 0x159c00385e127d10dd61a087b70a52148c28e81571dba3b842d9876d24763b8a002c06d008200121aac00300b2114cafc81379dce0a9c74b4003826e000a0d1d1bb02a3086c2264091a1061a546c74005878a0242001c1510c560d0402c84532bf20eec3db87b502ae384470a8e090b221abc2ee8337080216342db8e1703460f0c6fd8407273e23d447991c9122e407c9848355000637fc47d856b06ea380c70281f10e36095c13e87051c0e06bc00244079c2217142e08e031c3201e48dd92d32d761b545e543c38d5e164494391c911ea17d42e28e0306eb01e48dd8e0483471db43bc877b1c32383cb768e0682a301641dd861b0d5604dc7088e090b2216fc2008e0506ea37ec0d19287111222348e488fd116623d4321939f078637f40a88e030436420a0a8ce09066e05440d787e71c0e1bb4b548e1687871aac203437580b219cc22995f92d0a113209bc0411f510166035805923c23bba02cc05900d70004767405980b23b6402fc4311df5016676c85590b2217a41dd861b0b7e04dc22e805f00b23a3c7028e8d2d760cdc03581231cca1df43d983bf09722f0c4d1932717724b7c39a8e9e80b33b6402f845d026e16fc2ac86a90b220eec3d88e1b00d647242148375077e0f0c0dc8bc12ca200bc02c94cf0c8235ec5ba43758ab2164400083bb02ae119c0dc85f911e623941ba8ec10b6e5624b32925f1cfd0dd61dd802f299e04bc77085b706e9119e7518ea71d5e221c9338e4e88533b642ac845d00be04dc70d806b077610a437591c90c6910a676c855908ba017c2df81371c3601ac8e4861b0b220eec3d883bf078606e4b288bc11346269ca9c8808878715642c883bb060e3a8c02c83c31c4d01ae2df86a90c3616441dd88f5120217e4a5c81b9085239f202fc45d026e16fc2ac86a90c3616441dd806b11ea23cc8e488e50fde3a84b54842900be382470b8059261237ec2338dfe88534be4841405fad5247242ac85910776017c2148e7f1d1201649848e231c96119e0f88fde80bf1564b5485bf0c360eecb89805f02a206c402b9335051e119c8e485bf0c361bac23496ed0c6911a637585910bd211a436c92df134e270c1df879e88d310cc7224467a39215642c883bb0ed6119cb5296e51d863bf419b88090dde4b7a035c5590b220eec2fa876b2d4a0d042ac83bb0f6e14a4291851d02ae119c23487791e0248ecb7689251d0652e403584b688d3385c77e94b9124a3a22233c76b2d4a19fa22ec1370b7e1564354859100020eec75b8e911c16117423391c911ea52e42fa8e810ed62494b528ecc88cf0eec02c8e2903e2119c38d8ecb04fa4c24729445d8b7e1aa42c883bb060e3a940dc931911ea472402c8e29078707c4960871a826f0004767804100da0f0a035ce0f077e479202fc4331c6d00e695691bd2da5001e3db87b1291900160028b77132618bc3f340058c6219044d587e6800304dc76280052bf20dbc3db85290f6a148c3d9815708da00042d685d30b1a004c810800700721a942248357043e3a6418187b308023d6c53b40398d823a82003c7b70f621ae433340019d8a017c200840300023b9ca638e2e800301ac2368ec500be10042018001000a57e41b783bb0a52148c15380071dce38c474381f11f3a5a140d7871b0b6e3904755827d137600e202fc46d1d8a0014afc805f08d23a5c2b38ee70b360eec71d8e8508ba5a143168e2e88d3017c00295f906de0eec2de8d5d07c2010447484688b7b11b402f806b1c760014afc856700020dbc29485230d5e3a1c0d88e13012a1122035c0050b9611b202fc46d000a57e402f806b298e0a9c71787190b7a38722e5c36f0a52148c22485bd86ae39ec00081b10b7901ae02f846d00020014afc836f0a52148c36a80070b961c6403596851c4606c404a8dfa80d738dc70e81b100d637f238cc36f0a52148ca5f45cb86de14a42918e2f008e07c4935844880bf1a9c2368ec5000a0dbc1dd85290a46172c003805f1dce3a142cd862d9116016202fc5230a520dbc002846d000e3b1402f9287239223d476285950b860eec7238095100d172e00295f9054e3a822dec0951c09017e02f80d7115d159e3db87b12e7111b61b780052abd11a6002845d86de14a4ad54407880a035c23442a78f6e1ec42d981f30cdd025602088e88073017c47c400786ae1122000cec5000a57e419c83bb0f6e1ed43d887b302ae000401c80070b3602542d6813708022ed45e789af13562f441ac858d111216f430285d30baa180c5e68bcb0d5618b477c87250fcd04de0028ed8812b001c0008039000a57e41dd87b1012a16dc09b85c3054e3b542478bdb178a18e499c42a7a03e46f415341379da23bac200848f17890256003859b000200e400295f906720eec3db87b50f621ecc0ab8137012a3b442008bcf135e26ac5e88359179618b42c688890d5616f44728ee90fce49542ed8e851dda1cdc9644095826e001c00295f9012a10043578bca812b170c003859b000200e400295f906720eec3db87b50f621ecc0ab845d1f3a025471586a9080e01647698bcf135e26ac5e88889239218b42c688f50fce176c88c87251dad11760028e92826f001c3158001007200141dd86a7026e02547ce86d4826f1a9c003859b000200e400295f906de0eec3da81571da210045da89af06b20f84446804111fa)))) (q (q (ReplayFast.packedGroup 6 0x1ccc086480781922432402c7b10a7e46823f7c6f50dee285a3f4c24905ca0a223f3c24905ca173619082c28b3f183436a455988ca25b219ac31d27a505d68d08559067e3b1400087b10f660c1c2bf802500261624402848f0fd2398407f828702ea0cd43af8f010b3e1bd4562872d1535167e3d985890afe1d7c78083411d9e009400d8a97094e045473a4335800239e41a08ecf067e3b142bf801b0ed60b9c3ce8eef11221fbc8244175900a0094009833f1d8a123c73080ff0ab20d04767801b02ea13ec4034175893a00041838805004a004c19f8ec5091e398407f82870fd215642cf83411d9e1ec42bf801b068a204c1c58817157e1bc440c84d31e02173443b8175112e49643f34175867e3b140008e790076053c3d885850aee0cd48e4883f25be42a40ba863107f207543378ef490ef173414782b10e7a3a2c493889d24b120663d9857f0b12206240bc001060e0094009833f1d8a123c73080ff050e1ecc2bf85890dea205c40cc2e50ec1205e3d88001060e0a1c73c8341068a134c7808955258e0f6c7458e1b0352271a409c7b11012296437a8a56900b156419f8ec50b3e000418388050fd2285c1438813102e0e2c4044817893a0cfc76280011cf20d04767857f068a000c444923324b23a2c49291f909a5204e54387b3151e15fc2c48a7b0ebe5a4a404c3411d9e0cfc00d8013011a55ea403c76b000239e41838257050e1e7498a8eef1c3606dc8244805800239e4183857f00361fa450b828705ce1e7477789b111221fbe0d58e8a8fd3000473c80250026095c13280ff1cc1156619f8ec5000239e401d83411d9e15fc00d85f51dca4ab4244888914fe48cc27b84e1150e29ec92c85590fcf224474547a586860d1477f852a8eff14f405f84268efb0ca4aa2473788b6157a39ac48b20811c661a1833f28851c16a1489908ddf47ac0fc46ed846a46a236bca7727ea2792360c0c914051abe0648a108d5b1ab4537864113c11ab631c863b13b11aae1919244819b206406645f580260e2c00d808d0be919fe43b89428c8744dc1ce83b3075244e231ac5510a5518be1c7839b1ec918b654586f9144917d619f83410781172e1a083451f2116f65318a950c722a6a2b5c3a71edd159e4bf898b0c7625722b2c547062e56322acc341068a57aa25fc3931ef112de1d58f6a894313542ae446d8036004c0464469940e27bcaa1944513f5119e18d891888bb022c1ef42a384820a8a226c75b022510a62a3855e880f143c2af43c388de25b21bac3750ab90eee4be809f14390dd62a285430a82114c1a08343153e111c3488a9508ca25d21adc4f709c22a5a1aac33f06820f7c156c01b0026022a153d76d243228a213ec3d90d96185a0d1c2ad269d054630f8623045d04de2b8857b0cd502462cb85f880ff3e8ca70814280d70c4431d85330f81016687f81b521d1013e1c6888b2e29001e30f97070ccd000e01d835a8003000c0038001120a1b5c7494035813e2b52017c4a11ce9001e000804f0b7223fa001c4530002000c750400588b636a2001c6d71209000602c845300d600148418079034601ac8f08e9702ae01ac00295890b6e163c98b800323c2000403e805908a657e41dd86af1d1e1004b8891c911ea3a7400396bb05663a7c2e0876d0be9001e5da856529b60f9c3bd8e9f2dda3a32002c06b23c23bbc76283bb0002000c02c86af2e22472447a94b91d15000e03591e10682000402c84532bf20eec3db87b502ae000c0028ebd1dce00bc2018e31008e001c77885dd0b1a16dc77980351d0e17140d880571d325a140f88e4102fe036404488030596472447b930926fe396413e8eaa806b001403580071de201e48dd8e98800f001474c800500b201ac0038e87210619cc2298150800f001402c80031d7a100c718806b23c23b9c000802f08a657e41dd81b121223904b428e98800b000c02c84532bf2531c153800508063892002c05908a657e41e1400380b2114cafc840700d6478402c84532bf204dc000802f00fa01ac8f0805908a600141f395f907761ecc2ca92291112472447288f500062f440038567089a1a9c86640078b2a000c03580010776001c74385c500ae40d499a828f0e5e589c8be40078b2a000c03580010776055cac485b71de6536c8be96ed2e1258cc755400380d6000402c84532bf20eec00181b903620a9c7558e872d525bb403c91bb1de645f477885c10eda1ab42fa400580d64784000805908a657e41dd8529176a000c1538ee703623a1c84185e500f246ec10d8912800701ac8f0800102ae3a5c74c81b10b66562473d40018002000c8f080048007000400180059c160104045805908a614a429194d28007016422995f900060d540028e13054e3812002c06d06ea113403f8375085200142268edd02ae1ed43db83411de217742c685b71de61224003859500da016422995f907761ecc01a8403250e472447a80910d4e1a9474c8443040646ec7208e8700ba204a048c3bb0bea17140488e86889b0d0402c84532bf21edc3da81570b660a9c9c5858c88530d043db87b502ae3af475f85b30bba16321bac05908a657e41ba84079d7a0f0e1538e8e86eb0eec2df80590d5a165400280070bea23d48e4928700da114cafc807f298e0a9c71240078682016422995f90f6a055c3b584bf06ea1de43b98ef31dfa) (q (ReplayFast.packedGroup 6 0x61c4b38805064a11a426a87df0e4613fc90d84bb13062514521498392e215dc2c487170ac2236c09f87f713061bd43c29041023e41c24c1cab91306119c503470593c2262a222c57f0aee0d0400d8013067e287221ac43506860d04533844508921c142a78a95157a0c7c3399721285111164ef84350b0a15dc1a1833f088a4d14402866894cf10d44f789de8e0b1c144ef8435078613543398343067e061c23293450c56298eb07856092eb0bdc17781e08e0b19cc1e1843514c6264418f81870e0a254441c888509aa1584a83899b09f625d2531c9912852254441c899106820d0c531854f0892030c9e24a63930626442bf8025003616243af8975022a1cb40849072942f00040fd49df93be10d42bf85850d4a0f0c33981870b0a15dc33384d50ab23b642b08a17038e15dc0098323046a0ccc0fd955903092986a2c945693bf16142bf8805088a145c4ef86a4943b1844ab249df8f6216142bf857700360c8c8e5866b038e08d4185833304520aa44484809ae46298a21ac4351012277c1c5890d08ed277e0c3843508a60f0c26a8a1d0ac2277c46b4a1d901216142bf84350d4a0f0c339846f030e114c26a85850aee158440286672342285c0a086ec901310d42bf85850d4a19cc404818693570e2c2368a249013114c50e846f101226aa50ec7b10b0a15dc3338a1c944b50b476349df86820d0ca328a5c92cf259c3d889188787277c22981870bea19cc2c2857f0aee0f0c3528435100a26ac3338919144a46840a08a6109da15843768a1694c3560c547473589121cd2514ca830c722982512c18713be0f0c21a88050ce617d42c2857f0d4a26ac2bb866708a6287648c89f90852285e46b88d923064624a1486d7158927e60008309046a07ea4d5c80508a611bc4868a5514b2297418480010a8a3c744ea844d846a02fc0fc43c3830e11a43d989df08a615dc1a08025003616241a284350d46243440289670e2e151c2af88d7230e25c41e1844d0b950f0e23b8453030e26ac4c183c313160ff44ba49ab8b0a15dc333818713c226ac55c8a9507fa29ba4f0ca9b2a9628324d5c18708ce281c4dd89aa92e32a0c4fc897108ce2a2a4efc9df0afe15dc1a0833f13c218441ee49e18ce6277c0c385f514ae151c50b88d723062784a14831b29a9285e2fa818713e214bc52649f189ee15724f7c343067e14f405f842093c3460c8c3818706820d0c1a285470292052ca1481010186400c22485532a0e2a7a4efc673030e11a42fa835514ba29544cd831f0a8a0d0c19f9207237214cc298862b14b24e2452446ab846a1aaa4ecc53b0cd126ae275916e8ab315644d546c18d8225fa226c44d0995270e2e880651fc926ee4fa86391419156622c8558937313844a249b18a6625124b3c52d234111a62a389a30aa60c94a06888f288a1c8c234831b1362259c4ba9219020e1384b7091870a1252ca234c553111e1c8c8e78325288a50344d1854708d227ec4f7918709c2042418b88d70ab61424b7049b19346151c34887b301920c6c0a5918711ae243440289190ab64f7423384ed150526ae537845b12fd268e22989a288d30c943b595cd239e11a21bac3750ac1269e4fd8547063640c42ad49a38aa60d0400d8343004248fc223499b933625fc2308a549337119422f8968932752ec22c965292530d0419f892928b60e444bec39f1ec124a61a0833f226a12dc8a7492789c20424927489b8716226a348c34100360d0c01085530d2211448e780d292374eac46c49198a6614c453a47658aa21d9248bc0f91021244e8eb855a921b14f48d0490985d60cca377c2e52df912ae1dd86ef095523fe18d8928902f50043f1c8d7230e565a377c0210b0a53d40e9857f0aee006c0098183047a0684069808b0dde1f8c40b976d0c22421c4cd960512b11f8ea8d87b104ea1f8a40bc7b1004a162412a87e3865a0c2a377c01b289e004c29f951b29ea08f4045857f034215dc0c18341004a0cfc199832506422424b0f80ff0286106c3778f3329621e5c1ef46ef932e26744cd89a1137e1f8c4e544ab8776513c315951b0a7e1ec42c28577004a162433588170dde050c053901b03ee23fc255976d04aa0c2c189801b0026022c486801b0afe4774b71490d9362266c4d789592e4a26fa484c57f0aee006c009808b0c223cac4e5899b12b25a5c4df48ffa89e14fc0a181f7103223e6196932a9033576c19946ef8776513c2c285770cd6205ca8d813d004a004c07f884505021bba40bc025002637ac19796d501fd0eeea27865b0a7e205c0a195f700362064a8288f911fe4c3c1dd48ff8a7e205c0a18805004a004c07f961f2bb123e64028541030e009400988f90bea1414b0f80fe91f325a44ea8a49243a27c240cd51b0a7e205c0a1802500264af21ddc341067e0f7c36294a4830f0eec12b81871032009400980210a7e513cafb865b0182204a476c65b0f8d1c6629d871891ab1834a5248b389de021c09d48af8f664c7a44dc5050be9204e07f81428eff0d0c19f865d0efd061e2bb80130776095c40989df030e25f400d80131372022c446c16101020b74445cf2f110f0cc47964813903208ec1dd8257155a204c2bb80250026162453f871f01fe1bfc81748778c56109a40cc00912f9205e00980212bee5bac060481394fe03e41dd42d585ca3fa2086c24105aa) (ReplayFast.packedGroup 6 0x5d60ba8355128622140c39501055a114c21441758fba05d21c8c9a9134625621aac5850aee19bc0ba8691055a290c0c3950108a6151c2af88d706820d0c23983bd28c905d61a1833f098a16142bb86690a7a109c0ba890d0b1211a438b8187027a0e4421a85510fd213fc1ad835522e50e460c384c5055a11a444d839088d3061c156817508d21314356890c92d313b4a3a46ad830e11bc1c8854f09fa17d2262c6ad0b0a15dc334910b030e16142bb8669055a114c00d8013066244b40c1808b098a3e1485f43bd830e54042a0854f0abe13f446c85f523120ef24aec79d0be924a618f9506900311bc15647dd88e20ab23b6c5332b791d9604095088c5b18b480646d7a18643043b690bc8c5b06a40db90e28b971a44506459b837206d4798445da3d211740d396fa8acf18343d344c5932e26fc2a38f1d138d11b618e93e50d82519a222c0c929250bf63d7831f05f910d61e183250fc21d9419287dc88474eec03543bd93aa29249fa8a5886ab18b455f8a230dfe2a1a156c2ad07860d0419f83bd07860d04156844b01860d0c223855306aa58942118187086a57dc23684d5088a2a6c54f84bf8a66489a222c10909aa54040f1443587860d04823833f055a40741a184470aa60d54b1285850aee2a5455e8669088a5c8c55c442387860d041a18447055a1a9c21183550b0a15dc1a1833f0a2e107c3348435088b0d0400d833f2a364c0c1ef879707c110d6353844506ab0ab40c383550846029c21a8969133612fc0c389f50ac112fe46e882128fa26a221ac4350bea0d5415681870b0a15fc2bb8343067e266c29e9345293624a221ac2ad06aa108c00d930088470d0c19f842113b2108a1aac2ad02ea24342a08343067e4d1431583550bea1354afb8187086a118425f443592ba29bc4c54355830e1a4415695f702ea0d0c19f89d514ba29642a2853306224d14486862b0f82250c442853306820d142ae84d521ce172c2629002855b061c1568a1d055a0d0400d8013067e0d542b391512282023c7bb83930869159e2c285770cde0eec335443594922754009802101823ef44b44355855a0f0c31584350d9a299c1aa44358c560f0c21a86d10c560f0c1a085670d5910d6156857f0aee184c1dd80130aee060c858801b055a023c2cd843486ab2754524863d14a90ab62c28577055a19ac1aa83c30682159c2c285770cd61ab48b44567a08e472a156c1870d220d541e185850aee0d0400d8013067e0eec33782ad07be0f8426a81832162159c368859b847247d47bc81a921b5159e4c1854513950d561a083c30896030c1a184470aa615041aa84d5030e15641dd891928ce157418f88d9158a462436b417587860d040ba955e88db0d0400d833f26060f7a0bac7b10f6611b40ba85f5030e159c1c8c45308de275452c839114b9159e3d8846d0b0a29ea236c47308e205d42fa87b114b227542c285770cde29243208ef48723151478e8a5482eb148c28e857f142e0e441ea8a83292a05d21c8ca7f142e1ec42c28577072211c43344391872229fc50b851d06820d0c19f84271d3226ac1fc833f1d1e0d0474b8e910b3600041e1801b0b8639dc74d803b0d52414c0db88011c090e4653f8a750186285c22984d50a3a1ec40c3834106860cfc2368567144a109c7648ebd1dce029c1c88a8a944b16142bb86c90cd1159e50b846f14fd11b653a8a1714fe030c22984d50a3a1ec40c38343067e18ac21380a708da11d4a3a856688db11b41a1833f14fe14743158427014e29d450b80c308a613540c38341144a2a2ea3a896894ff29d450b87b10b0a15dc1a08013067e19bc53f8ef5150611cc9a58a25149227543208a5895070c0c2bf857707aa1b2ca4b833294ff16143d88a7b8aee19bc3568ef494eb148c1e1949094df14cc1888a4d8fea1f0250bc3c32ac127961848a16872f0e5c1d88f5e935f3d1c85843c38786061a3d2c53708f603e49f6417582ea1e92361d1a1061200040fc445da18a06ac8764435935e271c3208996878711744f28545086a0f0c33983bb12321b0a4fac4ed14991b0e83d942888bb19cc4f289f5078610d44b6869512c20c7429886c327a628741a0801b00260cfc26a845c93eb27942a28435078619cc22d869513ea0c743eb895110721f0a50ed46b08b6118452449e587861a4421a8a77143a1b0c88183c30d2210d453b86c30026008411d899113ca030422d80af1f7d12fe2368341067e450c25f915294cf11b44944a1d88b626424efc08b09a11b0e1e1869106820cfc35f86c3143a11cc4ef8a5c94871b5ca278ac4943b10d41e186bb143a114c3399582943b513c48c4a0d88e629724f1c319240d273e0b08f98886b10d41e18343067e273c9a289e18d7a440a4d1c341067e268a4efc46d1e89273e23883c29347020c38ccf6913be3dc221ac343067e114c9a283c30d72197431584530e321a443398341067e10d456289910a66118452e83dd0d2a1354357902c886b0f0cb658951107210d44c587c30d2a283221ad6cb12a220e44a59189078614cc3e0831112ba1f0c34a89ce878710d44d183c28fdf1fbc4f091790ee244aa4f0c76d0ef644ca3f7d13122fe1dd48bb462d8fde18b24efc3911f0127662c2857713b219aa356c6ad1576278c31e8a749307265c4d7850b138d0f0e1e184350aa61a8c3d991a1121a))) (q (q (ReplayFast.packedGroup 6 0x4a0c09488f31cc248cc07594a9093a045225dc28f1d66000473c80931c3606cc01683030f660c1c74582c505864c9c76792c9109220fc852812f1dfe3b942de84bb02e64db42cb8eee80f33acc0008e790126386c0d9802d06061ecc18385cf051e1abc03c8e8b0586044403b8ecf2592212441f90a5025e3bfc772936d0b7a1d4c77740798b9e3acc0008e790126386c0d9802d0f6e1ed403880790336065c7238ecf24ba0984777839f0b86491c5c242619d66000473c80931c3606cc18385a90b56502c77f957b04c22e5a357c303060e0b1403a82c68b9f3acc0498e1b0b9e01d436045cf8026014400c8eb30f6e14a4291851d1d16173c78086af1d9e01dcb1396e5247639d477280850f5216d41498eef270a3b12357ce8b0ba2173c7808eb3000239e40498e1b036600b43da87b3025e3b943578eff214a20f4472934320a239d403784bb1c8e1da410385db1df51abe3d887b30f1a46ca2e7ce8b00a23acc0008e790126386c0d9802d052a173c424883f214a3bfc36180771d9e1abc96e46c39d66024c70d86c1824639d2357d18f2af519ae3da87b10cd51ab60008e790f6a1ec412b82611dfe1e5c97d466b8b521c5a2fac7b50f665a9a2dec0011cf21ec412b82611dfe1e343364589a62a39822c2c01302b21edc3da839b071e3bbc76285d90b5616321cac0011cf20e541cd838f1db23bbc76290b7079a38d40b88ef48aff176c3da87b3128e1da424e837707360f2c777455986060c1c39182c524610d760008e790ab23acc0d981a706b915de1d08ed88ab3004c0008e790f6e1ed429185271d42024c70d81b703523bbc74592ef02b24b1c2ec94c91c8e39d42c692a30b563bfc762850329821b2c772889309120ea478084cd09463592281cec51dea14a428e8ed9083e03641d2840116590d7670d835d1d1512ae0008e792982024c77781b71c3511b67628ef5000239e418485290a3a38d40ff842703b249d2226c7b1061510d6192964687870e0ca30435b860a0a121a2c16103bd0d0e1a18bd509c22f4a1a1c4ed09b62f7a1a0c0130b66529a19fc00f25350a9e36e972e848f13b46274187848e21e20bac24929b9009639194fc804311942b0401b894e3c02009c01b00260a9c4bf8175030e0d0c19f853d017e27bc457842708a62644332831f131614cca818fb712c1006e0c3801312da14c4153855902ea006c010802501a610d4a818990804b061c009896d0a620a9c2ac897f02ea0f0c1a08343082611444b0855306363edc4c84013868a004c29e88ae80270d140ba83c3002608d4209853d017e27bc21b86c280270d1415383c30b0a15fc2bb8341004a006c00983430b122a8c22896bf0896153c229846f022a02341ad86c1152a295408480831e190d6e0c3835b1422119c2558ac486b7061c1ad89fb077b0c7ca8384e128ed0dd646b856086b7061c2a3817506860cfc9e080bf10ed0d161a28187054e156422685030a8e0f0c2c2857f0aee0d041a18589067e0ef455184ab0896085c48c866708ee157c46b88d9230e460c8c487050cd617d4175897106b61f043dd82ef0dd6453480790e509121abc1ea89fd27250d6e0c382a70ab211342a389190abe235c8c1835b06ea16f426b846c8cd70c3c9f38a290f8117d615381870cd6287a1dec3bd02e9140e1538175030e2ae45608a71063e596c2989503140d11361e185850afe15dc1a083430b12154c21a8aa308a10ef611a83bc86eb26ec501435b957a29dc31c8ac4868b1dac0ba818706860cfc1a2852d0a6614c4457835b0a9e0dd405f89ef08de109c28186650bea29621bac80914ed0d6e2968175030e0f0c1a0801b0686008422891a112ce034c90f800108990d163b5818706b610d42a3837511ae461c1a24435878605d41c884130afe006c3d992ed18ba22421bac175030e10d42af845313dd0d160c38547078605d420980c3072208d41a083450296051c9e283170202291ca478a9f1396153c26982e318ba0acc746435b8ed6061c1e185850afe15dc1a083430b122a8c228844b0aa6153c229835b06ea235c8c386ad0d5e0324b9189fa8d5b523c4d342ad86420ab2348c2e522c919ae4f58a270b9715149f244dd88ca131618e8fb687773ff4bb5910c87230c8c11a91b4854f006c2bf8175077608ecbb683bd23ba061c1e1801301160e443bf96eb12320a9c3698f3308a62684234c1070ac90a9e2bf858502ea08ec1dd83bd0b1215dc551801b2eda009408981870a8e5bac3bf891907860d043068a1d0abe235c8c382a70bea0f2ca3084fc8723006c009808b0afe05d41dd823b2eda0ef48ee86910aee0bac0c296e3059e006c009808b139626844ce8491136611a41c8895d135111a627d88d4877b05d4bb683c30afe0c8c0e383f087770eec1de81870d2205d43bf8547086a23648c48469158a2b044688a27098a13dc4a28a46898b05d411d82d488d305d40c383bb077a1dfc2a3843511ae460c8c38469038e0c8c11d91e288d30f0c2c2857f0aee0d041a185891546112c22884730a9e140c2fa85cb14ae0c7c9e78a50886b0f0c1a1855d0abe0d6c229962514390ef60ba81870efe24621aac5450e6d0ab6172909482eb05d429f83bb0b0a15dc156866b23950ab60ba88050a820ab422981871002154c2a784fd09ba17d42b08a5d14a2235c18f81092665) (ReplayFast.packedGroup 6 0x1847808079000239e43d883070bae4a8c77f828b04ca00e4762848f19ea285466c968d0b4e3bd402a8ee52526595458740558db216843b7870719e6247430387f319e218ec8534039802639840008e791dfe0994183828b0f6e1ed42d583cf0b1a3b942468a14806f01e401c8ee500aa00dc77785d7079d00de02a805d006e3b641d893731c3500de03c80391dca01540008e790b2e017c7308037107e23d442088fd00c23c042188efb0112106403b8e34811317040008e790b2e17a43db87b1295a25542fb957d0d4e12d477a4077800239e42cb83f9082e3bd40ec864480bf000473c859700aa00e477285290a3a0ee42d8920b1dea0fe403b8e35084a07640b8884111fa191402f407780aa482c02e84191db20ec470d806d260101760008e790b2e015401c8ee500c23c0403c85290a3a017403b8e75011200dc73083b90b62482c09e8424811320f441f88e511ea4a5ca6d8e8b1dfe05642da9588806f000473c80370f6a1ec40b9936104ae3bfc3cd927c80ef00e4772805500c23c0403c80011cf2563c25c8571266e0ee477f8e6129b647bc9b0405d8126386c02e8e75201201540308f01216a3bfc90594db0866106447b8e4724e238d202ec05500723b94ac791e7086215c474584331df623ac723908f1c69015601c8ee500c23c0403c8ec500ba024c70d807701b63bbc02a92e11ce9015607485c1000239e42d1803b00aa022408e8e610a0a1dac2fd88f5239220fc1ac94d1015e04f471a40e98b82000473c85a300761ec440182cb107e23dc0b994db0bf6095c77f876b0cd9036ea608ea080ef3a8476c80931c36017476280391dca018478087b70f561ec43d980771c6a2f045e180db176a0ffc20083fb1dea07d4425866f0ae6203c5ba958f0b5e1af477793f51cea3bfc77d89430db2536c3e888a711e603a424384a51145036e02e80931c3601dc71a80011cf23b142d1803b00c23c043db85290a3a1ec41fc841f215207d440791c91dde23d42e0905329b61a9cb598efe80ef3b6476285290a3a029c06d840308422cb202ecec500ba3bbc1d5804480bb00e477290b300f100e60308f010a460c0c183852709aa017476280391cea133425191611d160b3414e8d19074e0ea477789491c3500e602e8ec500720ea4022c0931c3500e600980611e02017401c8eef0bae1edc3da8045134a1632022cec50b523bfc2448bb68073000473c8ec5007601e43da87b10b821dcc1d38039252a488477f8e6111ea0a040758899008a03cc236405d80c201742f285d71dde097c03b83b31c360986021922c80ef018402e85e50bae097c03b8e8b06d2098470d425f9e023bbc3b98e8b09aa148c18183070a4e39d426682cd09460a7469f81210d5e1e7a02ec4d500c23c040008e790a46149c12f8eef0b2e0174a5088f311ca0e2473a84cd252e4584745438980c2097c02e807900ee098470d836923f23a2a1b4c0011cf23c047778597294223cc47285c100ae04ac99a88431cc1098603b932080bb0184780825f1dde1dcc2e084d500f2148c29383b3075a386c76c806d08620f3421983891df63bd472384cd2afa4cb44798e8b11ca081c02e819084bf004c3db87b50b5616344d284f51369018603c82cf2dda0184777809704be09847728619177d09869938e7500f25bb4772835d0242398212fc079059e01847778097124a3a2cb768ee50bc2000473c826104be06a496d8e1b1d423b1413e857684c31edc3da806d24ba386c2d583a91d89097e0098079059e018477780972dda3b942f087b70f6a097c70d83a9075e3b1476c85ab251211c41b4425f80f20b3c0308eef012e5bb477285e1000239e418392db25464c547628eff1cc20a2c39a8b9a80c34c9c73a80792dda3b940008e7904be386c9678e8b035617140308261075a0e9c76c8ec508620f342198efb1dea391c30d86a9040e4c8a130d3271cea01e412f8e1b259e3a2c03080011cf206ac036859704c240d40c988f5051e20fcb72878f1dfe4d842c4426180f24c9c73a96ed1dca1ec43b587791dfe04849dc8e6084bf4c9c73a80792dda049477240799d66024c70d8261097619ac777807904be3b3c99386c084bf000473c8597036600b41cf9283025e23d4772883f0b7901e60008e790cd63bbc2cb8261097601e475980931c3606cc78085c104be173c767839f2506048c09488f31cea398491980eb26a252a212fc66b1e021ab43d08eef1d66000473c80931c3606cc745925f0ab221241d5883f1d8a097c357d0b51cc11ab63358eef04c212ec0498e1b1d66000473c86ad1d9e4c5c25d8eb3000239e470d81b31c1a3a2a356c597036600b41cf92831a3e0b4c710466b9d66024c70d866b025e3b92335c2610cd63c043c885f48cd7098403c8eb3000239e40498e1b036600b433587971dfe429441e88e524be3a2c2ec88908cd7004c75986ad04c212ec04980010f6e1ed4183866b050e337c66a8a21052a0a5c7458e750bb2563c2c68ecf0b5655ea25dceb30ed612ec2fa8f010ee219ac77f44bb8ed63acc3d887b31dde1deca5e91b31dfd098625d82611d9e173e2f280931c363acc091812f1cea563c7724261802612ec0ac87b70f6a173c77785d904c216322e7ceb30126386c2e786c08b7b16f40b945cf8b86000473c85970126386c1cf84bb00f23acc0d982c1297a)) (q (ReplayFast.packedGroup 6 0x1c7a243c54724e6156a236c5a72649107e0db94c72109105e0248fa306da16d43e6401380264e02200c0132be10ffe009905687f7004c9ec43cf802657821e6c01321190ee600995a88543004c150439580265d7a1c4c0130eed0e1e009870a86ef004cac0437180261a621b4c01314d50d76009868686b3004ca79430380264cc2165c013070d0996009958484c3004c341425f802656720c9c0130eb10276009809c8323004c97341738026543a0b8c013294d046600993e881d7004ca9f40e98026546206dc0130d11024600995348113004ca4340798026520a03bc0132915018e009948080c3004c930405f8026495202ec01324210156009858c804f004c01340458b8a015c2cb81b3005a011499a82db05a6388481a40458b8a165c0d9802d1092239441f88f302e60b842fd40398a6615145264037a602050a017c53727d9006e00d802f182218e460c402f8c8218ec673401b99d2306c31e8d0c8007000473c8079006e3b3c0178eef00060d7473080451d8a168c02f8ee5071e4044444923300363a2c03292592586127402a80391e01006e03c80371d9e00bc777800300be3b941ae8e61000239e40228ec50b460e3c80888892466018470d848b258e01749678e7500363592030c2cf000239e40d4927f1d163c0404b892480bf0114001802f1dde01e40008e790f3a024c70d81a91d163a8446f92ef2982140c7234045800600bc7778079000239e402f83cf0bb23a2c0d4804480bf004c01b8ecf005e3bbc00180790b564dd4780835d1cc2000473c87b70f6a148c2938ee50992127c02f8a4f0b1a176474581a91c36010c91681211ce9017e772802f1dde16ac01b8ecf073a48f470d4003805e3bbc01b8ecf00f2148c293800300be1e4c3ce805509923b9403b839d071e386c1308ec480bf000c0178eef006e3b3c03c85230f66149c02f806300c23b941ce8e1b25b22fdc27984c909c63762030c02f1dde01e401b8ecf0006018c2d585230f66149c9ba8f0100c239d426984a717cd018e762838d071e3b6406d8ee480bf000c0178eef006e3b3c03c85230a4e017c2ea85f500720ad426583cf00c5017e001802f1dde00dc76780790a46149c02f84c909a60184031d2932af501869a48e1b0732036c76c405f9e02018400180371d9e018c02f80779cea3c0418183070b0a3a2c166829d1751018e0308003005e3bbc01b8ecf00f24b1c7458be30e5e4b24424883f0a023b941ce83951c3501860178eef006e3b3c24e80391e02127c02fc5011dc900e63da87b30baa1d7a001c02f1dde00dc76780790f6600e424e805500063a2cb808bc32d262efa02ac7930f3a3c0424f8ee48007004c0178eef00aa3bec2e98039093a00dc7678079000239e43db87b50f621ecc4d28bc117864a8c2c68eff0b1e16ac762800310924b24147873b0ed23c0202ac02f1dde00dc76786731d42017c85d4039805e3bbc01b8ecf00f22ee401c8efb0b92015444f884d00ba3a2c03281911d42017e10185290a461eccadb86cb088d01762918527258e134c26587951249015692c83771d16018c9638e748073004c5dc802f1dde00dc7678079000239e43db87b50a461ec429385d3134a2f04951858d1dfe163c2d58ec50006225c92c8e8b258e134c0428924800700ec8e4883f00061bfc0b9402f806e3b3c0008e790b2e0154772839b005e3c0424f877300720dc2017c079000239e401781ab036e3a2c9678e1a805f017c77d80371d9e0154772839b00f21ecc03089251d165a542b8805d0ec60a3c15a802f2575017601b8ecf00be3bec02a8ee50736000473c85c30a46149c24e84cb24b2483402e802d1c3501861cd85c3000239e42cb876b0f1e17ec77f88f511e620fc9199361102a4bac7308e751c8e03ac15a806f108e0464745849d259e52a470d405f806e3b3c02a8ee50736170c03c80011cf21ed429187b30a4e017c74585df00c224d415992cf0f1e1da470d8eff093a06dca5492b111c1018600987b50f6e00dc76780551dca017c7459255073617a429185271e02132424f87731aea1e7c2da8d651d8a122c730835d1771017e1cd80011cf2165c0d5806500be3c04a5092b12585017e03280011cf206ac1cd85c30b2e176cb4a876b206a064c479828f246615fa02ac04500f201543ca89251d1600e401b8ecf0b86000473c802d073e5a542b885db1df6017483c94a880bb000473c87b70f62225c44e883f11ee234c04881d50d4e1aa43348ef480ab00e401b8ecf0a46149c78080931c360e7c02a8e7509a6129c5dc4055806e3b3c0498e1b073e000473c802d1e0200e42e185970bd20ce40a787b10f660154745968325061dac4aa805f051e017496492bb1dea2124426872d0e4e20fc2b78d890c62234a02fc0371d9e0e7c0008e79005a170c2cb87b300be01dc3998061295248d49174077a5761cb4691406183aa17a44aa876b073e000473c802d0b86165c19c814f0f621ccc39494a9112e227441f92df11ee05cc318809104ae3bd435391d480bf1ec43d98d890e5e348202ec7b50f6216bc38b4055800239e42cb80371d9e01e43d982b1073e170c5e18ba50e761cbc95b94a88073000473c81b7008900de03c80011cf214a4291852700c200dc01c8eef035606dc7508e8b1c3617fc8b0932d0bca247c26684ab2a5500e601b835d1cc2) (ReplayFast.packedGroup 6 0xb2e2c082ca8f230c44a99477f8002555a3bdc3172c89097e184825e8adf1544900856f0afd1de62a8857f0fbd1dde2a887728edf1dbc87995fd2bee14bc5eb846500461ec4283852d07da153c29584810ee62f7418f965b17121ddc06183032a12020c5db846f06c11dde297852d2bfa008c3b7854f0ee62f7487995f717ae0fb423287b10b7a57245db80930ac2020c46b9465095a3df23b9c325093d1dbe87995fd2bee14bc5eb846517a60d0c084856111ae461c2bb950d1712473c5ee475988c211945de449f893e485a3a3c54f14651c1e19294448d83071cba6468382b605743d9832506150cae195830a80471a0c3b787590b0e16040ac80190046055c196832f06460c84b6f87352e6e1a9409e870702261b04357874720de047c81f46c186461b023b7c3250d051da6292843b09911d66341832f003d1d5e19786828ea7151c90e409986f602623a3c15921ae44bc8029065040e041c4f6473781165b8a1e2c3c508951aee35d86c904591cd60ad815703f2007a394c5770192208a393c159065e1c2e74591aa8e0f05740ab82848e0b14cc49346e3a38a137a365c5472431168e08385a28d334f14aba94288b8b13ac24544a78a8e13dc14ec5330ab90a5e276848a81a7096cba740b38a7e050a00fc6990642034c00f815d02ae0bac1438285053a1c440598323064a0c4c0ac82970f1611742e289c9133227140e2854d0f5e0c44083921912ae416406494ea853b00648ec401f81661a641918321064a0064011801f0b161a6419283210b021d8405983230032008c0898159094e0a743978a050d87062c0839054894f2704397829d820e417a14bc6c3052e129c82c4297853a0a5c86246c3a1de0a5c82f40b381a61a64190899f0d860bac0ac8157211202cc87846c382ba055c36586c3065a0a1a365c15721111b0e1908a3d0b160c942c08761148a056400c802302ae1b0c0d581a72dc643c488891090e5a4a8c0898a31078e0f6c26746c382b24342069c6c30d320c941918321148a0064011801f8226041c5078019003e034c9df898c8d871a6436180230d320c8400c81130646007c06980110d96022c382870712ae0324371470782b2055c0c58feb20ea03240b089628e0b004400c808b02b2256cb6289948dc7041c7e846cb8d320c8c00c801f01a60c84008802302ae27445098965038a0c3406482fd1fb203fc12d8fc88d870c8419189ed13d200640118113020e0c8419189ed05a60cb482c46c193d20c8419189ed0032008c089810705a60cb483246af8ce60eea356d74f106658fa2e6c1010b991a6675091aa8b8b05640ab85c485a30b4484d464585d21912217c42f25f919160ac80190046057419086450b9b05640ae85cc8d1309048db46879d6646aa341c7b1235519ae04197528cd31d6c9764645a34e0b12314c6470c521f8428b91ca8c530c048e5851b0c5118ce0c991f6845f0c9c0e3822f0616093c1288341016a02ec013461996c62d9c3978b228bff451c5738aef0c722bca2fbc5f51e46418c09490148beb17d478d8123206517d608f811d1ea108a6117817104511776b918d548b9f027c59945c98c5e3d7a2e2c45d132916f62a7837b29ad168e26c96e88b1b1eb429b88a48adf073c84c44f388c215821a6d5b308960404339928c869716a443740379a8a2c942a3856f09e6236c41588d72306461c1a682cf2b2e321c8e78d4f063e4f14a1495112a0e052406186730e4634f4080946106960e141bd8d291a3a000c29e83ed09ea020c256813b1efa03dc01b456f9472114c592845b1a5214f41f6856f1a9e1ecc19294130aa61a748e787df0d2e321c371858d26ca02fc6144589a8e603821a6cd45164a1624614858d190e473c6a785a31a52116c1a5834d1a79168e6a28b250b1230a42c68c87239e353c18f8bad0102151c51c853d07da15bc279950911ae2374061918723062084a629507029250a4a8880e31a7a04043398723014e0f0ca23814311224c3c1dc8da126d213422b7c3ed063e151c22984611a3a15bc0a59507018634f42a7837b0ce115be2a391871072235c4a894290ce6589469e856f0b4313842ae458d8a8e0c6c90e80c92b2e07146948837230e218446b820f09e619cc22984611a3a0fb4b128d3d0ade1384a3345899fea321c5d68b25010235142a3831b0192542422d8d2929ea35342998d3309da519a24fc49f0fbd16162a1848a89e713cc2b0457f8eae1d4402a45778a8e565a2b7c52f1a6512d6a2884b52a0d15661bd90028a471d1c38484ab0869102e99e84948683071c11491a9068207e21a6c53102121384243831b063e321c8e78d4e869715142988b2508b6157c46c88ab11ae460c8c383f90f5e28ec51b831f02924f14a149511018a031c29181010206030c33987230b8e30a4a308217015e0dec1f48d1d116a102c207834d06961b6c31993ea8a474f143e193a72851140e29f944f2a36128c43d4501aa2a0522279c4ed1a65138e0848f16896b22fc41a44ab8d3a1a5c02a4057805a06a402b918d26690a5e14b8293219d129e82f829520a902c60048978813349949454053813203540588052894b15ec17382490afa15c407544a3ae7621448e5864f00a9127e2ed91cb0c3e0172247c5d326bd123630f85dd00a9122e297855c86c30d8405e842089130c1c3d88001050a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11942b088dd03b21dba464c82f2bee1ebc48e852f15022a144b78465002215841c188d70a9e0fb4a3248c1853a125c2a287af15120cf419d852f1fad013602690b527c21f1a1dfc3bf0a0920be2a287af067a0cec4868fd6892f0a7424b89b712f60b74464449794fa23842a687af066e24945558497118220bc09d897b010226da492c33d067614dc8268337067a14dc249475b9f461f1a17cc44109a50a762c6829d05f22aac54888d3156510ee3ad843b2c41234e29f863285f3249414e82f90a5a14bc46986331519234e2978a8885f3249414e89351586262448e894505f22904a33866911a524d6492853f0c66263c19b83390a8e24742ae82f911ba519c45080c3076e296c1bd85bd082e3ad221dc43b09a524962c6829d153a235454c490f8a5e29e246ac53f121d0a7614e88d512f5247e299891c91ab027c50d88d514f9247619e833b0a8e3f5a14ec547053914d64868a7d0a6a29a2486c52f0a62297a14ec33b067a1eb429988a511b20a7246ac53711a91b8e29986e311a11636084890d06720cf42a184a9118e236c2b0855d0a6614c42c68a5f151257dc4b78465150124662a98726921f154c322490d8b1a29f247ec1c50ee5125e24b88f58dd6546a20bc53f082e02cc02694e106da16c43e348f38f361f22470c97b01f2232604f8a1a916f027c4bd489b83160a9241dc0f911c1163619e833b0a96042444d858d1192231c41d814905f222dc2978535155629a4afb800912f502361c2808c91bf0c5408388de91d70cc416248e58c9a0152470c6f9092d237e064935901c1235619b833d27ce1bfc92148d38192282a462c54d1169228e31586eb0f8d16362a5833d0676136c2c688a28a2b0cf419d851510760522457c93d0e9e23c2453d3052c49228e462889a869b0dec1a6489f919220ecaa1489b867a0ce408484a88937020416e813a892f125c284849a913304f4bb480fe912f07ac3bf484b8dd61e2241fc09f16c9200e2b0947328f91fce8958f81035a438a3bcc1c7049e07ec41f8047004d0e4e3bc914b072645623bcc3ab073e44ea3bbd0eb1b49105620a933b22411dce18a940886ab14e41aa475786760cf4452473789da4f9c01789430a1a221414b46b58d6a243ca1447359f5634146e086ff1bd907663fc8853104217bc040947d05c64f240ec81c08e5314c41aa4727864a14ec24f45cf8b9e3372343c12d1e311a0e02596428c43069c85c40f58c3e03d21c4c5af0c420112008c0110711127e008849e8c8b00443b9463380221dda316c0110ef115be008856e8b9b0044319448d80221232255c011095515fe008857e8947004425145038022140a291c0110a4508be008822e894b0044252440180225a321ffc01108010fee00883fe877300441fd43958022559a1c3c01107710dde00887f285430044150437180220e521b4c011070d0d76008837686b300441b8430380220da20c9c01106b90646008835882e7004418141598022064a0abc01103210466008817281d7004408c40e9802203aa06dc01101d1024600880da8113004404840798022022203bc01100f1018e008807680bb0044031405580220172022c01100a9009e0088026803f4b8c3e4401982c2500a008c01f008a0564008801902ae1cda2c3c12102563c7a0adc31d2315008e46b8296803f008c4e28045003e056c34189c90b9a029c05f89b512ae26b42c3845b06aa1ca446b899906465caa2e6c0450e69162e0b08fda8b03515c530916707563de22bcc0ff0165134626890d7213606a47ae44dd834e438a14ad12b21ae06ac84d429386224fd432093b6852318b4806907f036242f20aec63f11cd01162c08045046a0cc40ac80110032055c4ef815c8163151c25d4045852202c41488683008a1c9c2bc85330b020a4c50789c903162912149c4dd052a0a4c947458186621a1a26ec96513da137451c4579808a1d5c5048a3f0e4e062c4e24045852216042bc832f23560cc432286110e4e1a1c0228802852308ec14845878a6655ca148c7570b0e16042bc81590b162a8c198832f1096225c4c3895b12be1eb418886830d0e46ac4c68e8b0522081c4b285cd2519225e1978331112e46ac0ac8e8b10063acc0d38998912f162c2bc85870b022a8c19780c91097391c8d5470ba306461c2a6884b029105760ae8687865e1a1a0aec159065e1c2c8d5815d136a200c3d989c900061d5c4e2899512ae151425d89bd0c1a0116001838b00220064777808b008a386a25dc4651e390576001838b0f6616040ac858b02ba270425d82c505861d7c26396951d9d22268c3857690ef04047c7484da30e460ca86884ba7be5442424c53b0f99211e0bb83ce9087551c31591d0857b0af415b830a908309fca7445d7849e50ca1e3c80526ae16b40ab89490bae0f1c30986152c560ffa3a1c74304a20b1a1e5c7a307961ea241fc2372351208e2d485a70f99016602c90b08ed30dec988438785ce0e1a290c5210ed112263da848883db00040f643618a7a0d822d1c3170b4518be1ce862e896f0e8c25b481585a61242407c0012cd9202601f93a08d230c84348425f8602097a402c5ad2c5d200e0008e788523081c1484801862a53aa3f9c7b11fc5005619380148fbb0bd4adc40eb864e03aa1c3c327070d0da62a783688fa349ec8d843ff86ba0ffa3d5c1f32a99) (q (ReplayFast.packedGroup 6 0xccc08b8313030214cc8308127020e061ea4e94668303350416b8be482bb443c0c09088812b003c04a87db04061a9c18f8187022e23244708533062241840838a2f1a7e13dc9e9939300721c94395863102b9061e18f832304061a9c3d7828f118a24342998311121e13dc253924f27a64e4c01c88d711b2040c392872b0c625cac8c48681038623440c38900921f0b0c5f1808117c60b547a68cfd1f263f4a486c2c31bc22f9427b80810d2a441c7a68fcd25261b4a462cc5718aa231425382e50422235a470cde1296a3502464cc25296a3152462cc5718aa3054460c5331236129a3edd76d240a045c16190610fb6041c6688ba9116f058404088a9a11221767c98f4c8fb70b0c6128c5716f2041c2998081251a1594794867308a655dc0494095812a1f6c65a8cb709ee52d418f8533094e493c9c98c8311b204043919189055a202e4688c728fb70b0c04a880b022e41843e18107230e35043ed8d3e90170b0c04a831d088a0c840e2831d0f5e0b0c16a87c3019220cc41b93b31ffa218439188ef04120624166823f05fa5d3c1888cfe888b315cae384448fb7235c2534095aeda045c878906105d652bc08b9061020e0b0c6128ba919a2032404081611ffa3d3404a90888fab17bca1182df12650b460b082d08ef31c8c3b4c2ad2b3e1a423adc0eb0ef106462a987df0e7e0642366c0e505ca05640bc959a8d5b1fd446845c5a74647142e2468585d659a2291c8ed0cb65b44386819307f6180c36642c38a46235416145238a46151c5ab452396ae2d7416185230d0a235c46046858a660b0ca0986730aa60c6c8c3885d029248640808b21281a2d6c25388d92312234458887e701ca0624aa74523a39e2c02161c2c316b22d7c3b48b0128562544442854d11890b0e2918b5d2dd60b0a291c2c316be08ec8258b3f16ae14e43ed854d2eda202c5ad855d0a4623649d58b1085871da45808aeb038a2d7c18f868516b250ac33c894b129e4a3443081010416062445b8b0116be2d6433c8aeb0f5e0c843f38b112e9e08fc16182cd05d2248c11e910c8d0b1a145ae876916022bac0e28b5f063e1ebca278b570c561ab4588830d0eb62c84120941702c22b4a3adcb5f0d0a2d745ab86ad2bee2cfc298951b0a9a1d6c3ea88d7101615723eac68516ba546c5af876916022d5c356875b06422bac588830d038a0c7c3d78879047e53740c08ad310160584454475b96222bac1748ad3270654da356d5f7167e14c4b0f87d48d0b2bac3b48b0116be1a145ac942b129646240358b568d0b2bac3b48b0116be0c7c3d7875b16221a1459082410d591a163ad8b110ed22c045758b570a6607143428b1115d60ba4569816105ba0a4c84d8b3f0b3a503cab7475b96be1da45808aeb16ae14cc18881c50a9a1d6c4648b21296a2d6c14d88d712721574ade84d50dd60f2c3d4860d16610a6e18f87af230e460c14d887891932d7c3ad8aeb16ae14cc188854d04920c8429a94dd2312235c9fa95bd0f82157c59f86eb0c56114c29e82871f3e4072462cb5711830a5c5a548b7820e2c82454c4ff2171229e4a880c310724f12417c2e904211da63b48b5f105e1ec458888a715d622a456996d702c20cc4a2648a98f62229c5758b11208a2b4a453c323038e08d47ad8ff503461f6a417cb570ed22c445ae830f16be1534299882f16b2470459f88a715d618ec9ce8038914f0c8c0e382352a8e5cac3159590905f14cc11c8b112a0a1f6c174868596b623448c486848fb72c8408b824c8ed32d5c5af876916ba587c5ad880b0a4614bc5a547698fb62d643b48aeb00d624e48c491870a6a58fc59047db8a6648143eacb5b1016148e18f947f249e4e4c2918b208ed308d4b34875b85d60b945ad94b516411d5e18094dc8d0b23642538b568a6b20cc4a595112a1a148e391851582020ab224cc23b2ed91046a7a836524f616d43e3433d89aa125a19dc6970c590cde3a5874100890a7623f959481df1a14314400f853a03bc007833715490ce61bd83ed08de55fa19bc4f114f9003e077800f155629f419b8a1b01de22da19bc53701f22302007c0ef12f603bc00795f70011003e29a80ef14d229f419b8339001e2aca19cc33d06761ebc4624337a89e18aca8d86eb066e0cf419d88a91176104424c80a701ee02ca077c29d067203bc41784f509da292c28a85350aae0dec23791528a2b13d42768a4b105e1d5c2a287af09aa0c7c28a8101020e1da45164497a8d254aa20cc37b0fae1f543398723114d03be14e80ef09da2a32150c419082d03be14e849701de2322026c04d28da1d6c05940ef801e1d5a060c0b7017a009a007c5530a7e1ec4150951b289e1f6c25187090e1e0e24291852b090a007400780ef018202ca464c4ed15111d5e27684f71509125e24b829d0a8e1eb4299875710660cec19e88b511ae157c470857708ca13b44648a8c91c313dc4c7898109c21c1c4b948c9ac22473c50048c1866e0cf437f93e72482126224bc497053a20be27084ed14f1125e14e84d509ea13b427b84970a660cec19e87ad0a8a3e942af449788a6125c4b78a4b150a2a0422d860d14be0fb42a7837b2c4a1636bb083dd06be064a24bc46512dd0a7614e84970b1a1ebc48f458d853a125c3d7858d105e243c48e482f853a125c46087af105e57dc464891d29ea14bc4ed8a8112de) (ReplayFast.packedGroup 6 0xb0c361854708ce12ec60146c3858632cc629820f8aee032418d81c5106e2184b50820e88d314cc23487490e5613dc25388d711b2461c8c4857711a2320c5c58c7305c60b94b2e4469864a14ccbb681172cc21b0c232846708d2320a361ccb31a7a1b0c5f047499bb6119c65a472b820e25142b2846507a106fe65c84671bbd04c665b8ddd0a8e119404a8be48233008c08c8131058658440df46a997520d0c18b858b820e121a222cbe318aa33f41e2c08102c23cb20dfc54717ce02040df8d43020e486416b8835105604e41aac4ed1b7906fe5f380810a6608e4bb68de309ee0b8c25388d911b6462441588d12e3a04e468080f702020b941248289203221bc1564119804606fc1e28331065e0b0c08c84a711ae461c2bb858a8233162c1e2823b05860d5408c844486ab0b0c2bb883710c203241aa41198aee20dc410831b019208ec2a387ad051e584462c8be706221d4c0e287650102367cb43846101ba14f408c95410e910f162c585470a660b0c2bb80c90636461ca3388d709ee157c1e2845b2c22412c6cf43c5878a162eb088cb8878b0f14222d6111bc50f161618577106e2184064976d06ab584462c8d4311fa2f9a0dfc023026358446f2409581920c6c3b240238586008c04a8dd70012027c67c823b026232c40e383232e5624e49f38db483031a541c841318476027c67c831f0f8620cc8c481311baa234429c904b1b2d04c641a88752eda34ec7f682d304820a7c0c58bde812b008c1618131012a08d40e3832303025cac46b81be8303071c6ee972b08ca235c9ee8560812b025418f81bf0302235c46e8331230e460c41087c32a1a4f1412694292a2232cc5c5810101861c2c339872308ca0204156908301c631ccb5f80a705ba050c8f88da0830306fc46b9187049a06fc46b91870f8623648c485330642060417482e5101632d20dfc5330a8a157c14b84651b6d06062a288d711b2461ca6e91890f860c141248cb318e611941878843283e3262098c54500460b0c11d8131038e0c8c36081bf0a665cac46b83550abe114c23081810d2a55dc6ac41bf84761b0419181c71b3a5cac46b87288263008c16181310a6608ec2a281bf049a461c41c88d712a20d542af81812852114c23086730da21b4c32e860d1ab109363e1963f190506fe299823b2eda060446b88d9230e460c8c487c32a1a544465a88d102021c8c1568c7283030d54253904b1b3504c61618cb70f86461c46b872920963672011c2c30046375c00482c3030208e40df8117026106fe11c809f19f23144bb68bdf1baa020416e81610dee0574ac3418198a20c442a682c3013e33e46588181286a1f0c06481c505fa37546cb883302b6090437b8471231219cc69d87bd064218ac3ed83310da1060662883110586027c67c8cb10f8603240e282fd106620dc120885710c234ec3c8832105d2365c3ee853d08e20fb45ef88ef067e3c2c16e858a80470b0c01181810646093419883c50a8a0b0c0df84bb17c2111416e82d719f634f412494dd0e551116161854509762f8404083111eba1aa48c384452c7e34f2354c5450e55111618f87af0e1653740cb823f2606240c43c8fbb03ae426a0dfc31f0a6615146298b7908ca0204670855f240e1c8c46b88dd230e214ca86963f0202309482182c9182a062418782dd037e1aa448a43c58586060419185451bba2f94232844505ba0b5c67f8d41049253741e2444585862f940408ddd18ae448c7ae809308de58646ce424d85861514011824d0a66060422284bb100214cc6ed94b5094e34f446c82d52312234467d48018586151425d8533100234f40c3894490030b0c2a284bb05d20844395c8d7052e36da222c54518a611942af88d7230e58fc612882f1189093616181810a8a315c6ee8465049a111408b8d4129f6041c46b905b2a2615846ce84f508de35da222c2cf0a8a08441e2424d85861194126844517ca37840ec88dd2801093608b824d1a81111616182e904222f94874881b010254947a088831b3906062a280950a660c7c0c084bb19660324a33818789da36da0c0cc032d2e314a04accb72d2e3772011c2c3012a0cc419782390302061c22285330e560c44011880117160b5c6414801863e1ebc3e180c9038a4ecc40094670e46135427a85671a31008e2a287db17160b746398249194a5374011472b863e15146018b79019202049d9950928ce1c8c23084d50ace30d2222c545196e1f0c8c383c591ae0a5c6dd418184720cbc19882c30e560c7c0c084450a660c441e280c90fb6519c08b84f720ca041c69f43c585862e2c65a808109ee3d741e280928e570b0c11c832f06620c7c0c085330e560c4446480c90fb64ecca3381170e46135427a90650ace4dea464c53305862e2c0408f5d012618341e284d50f4e1ea439186eb2a2246bc3b643c5863e519c9e99127018619cc7e683c48e570c7c1618c0316f2032404093b3200a519c7ae87231e6a13542b34181858632dc5f280c901025aba04ac09503020b3ca824181858606040c3c31f088a1cac47085330622232427b94b5030d23263d78cb51a7e1f0c06481c510011cae16783210e560c443ed8cb5094e0b8446b817518e51f6e18f87af0f8603240e293b30e465a1a222c44518051cae18f82cf1bc2315c65b82e1038a1f0c064971919fd060616782c32eda))) (q (ReplayFast.packedGroup 6 0x16bc3d884ff0c92458c20d92ff06b61c3408f402d8586002409380230a7e472c07080b303ea08f43158331014e1dacb0f8fa3005a031e01182c308a61cac47e80b7002202f4165860506fa48541f0402d801200b41a1880b28fa13b440e8ced10ae0d12016c00928ea158406280c711b2237442b882101c601f410d84fd071609340ef8843005a158446e87f911ae460c8c38a630d6e16fc0db859717ce17ecb1f950d2a22040c2b6424d81022de210dc4e9224d047e27f8649265e40ec8938117023e41aa093c0230a7e0cbc24f40e1824e0384161891f0011049e12680e105860024011853f2396049c191813d066210dc011853f2396532c11a951b0b5e0c8c3d882c328f65b3497f871d11ca1b8400f8213043510dea65951b09fe151c3d8827b0c920c2c10c912721723f0486f92e9034e402c5f3876f01ae156c18f87490e16235a0c3c6730a3d03860938323027a008c29f82c32c3e546c37588112d9a038419988f30f320576883910902ba3d340db834281c31c248e585af24ce0c8c3d8833101c21934008818729ca0c2c10dc21925d213446d08ba905a62e720c3c08901d2066407682c9067e03fa070c5af0012151c933862b01ee1cac234813711b223741c48261115622f441087f901da4a9c24280ff0a560cfc01f800912aa1cac375818709aa1e343cb82c90436368407084370b363f0c06a8f80886f2f1c5bc8bd3015e144a070cfd5024603820c3c009086e061c1a186b709a217a415c87a6886f458c7e08f7d086e03548054811846a071c550424d824e0c8c011853f093d049e07b802305860934190832f065a045c004881109fe43c48308127220d20462a3961f118a119467d8d3d030e2042462c547022e23148c388d721e2418409385608e7f151c39588c5230e235c234c9550abd093609e802305861cfc23488cd049923f623284611ae5093629f849f11fa04f427f86492a363f044ab88fd0c9213fc48f85610662235c89391870aee32e448e824d04f653724abc46501ae377c6db831f0a5e519a466c53f0f62587c8e580112de6546c326884501fe4484006833f26d6074c237830b09fa4a9c1748956908b0074076924a88d31cfc011853f093e04f4161884511fa151c39584ff0c9225542ad846911ae461c46680af1f812116161872b0e7e008c29f849f027a1ec4b0f91cb0012546c4aa81370a8e11a42818623061603b495380ff05d20cfc01f92911b42157c46b88dd230e208446680af1f2a048c071473f804604f416194f50e7e211401f929109fe19243a28fb2923b32d41708c728937480c24d48fd9bb2374cb4b8cb0908b008c29f849f29ea1cfc09e82c30e8a23f407f8017108923f6324872b013e569c2a389550ab6235c8c385771972093417294dc908b008ca7a873f0e8a192427f82c3027a211407f8aa7261e3eca395c8fd0e56374a422c3872b4e072422647458a7e1ec48e5951b0b5e193c0f48937003e09ec38e473f81ee008c29f87b10586587c8e5885109460024a8d864f123a151c4aa874501fe2114005833f007e1cfc4ac84d50ab6235c46d9187105615dc639849b17151cfe199976d0f321cfa4acc331126e4a9c4abc0892d860b223a2c023058600244aa864f0f62005c076893703da0cccbb68799261e1cfe0ce90870d51127e2a9849e8c9321cc3248dd48d271c3402e819325ee5a8c1be92a500ce111c05983f5070d18a60fa80b282af1a4c31494410a2e53b43a2873f02ae01dcb77415782ae582a4aac52f0a62362a4a4c0bb004d24d607c849492671be407c93fa83c302bc31e81e0924b020416e8138924719843278044923f21cc6df491da9ea1caa48dd1b5057e1b94b4e46b58bda1ad2449c7a311261ea2466c57719311fb63f688cc922b14cc2af91c527e9243e2f782df0f1124360dc8fb092030c442e24753996a31543a98d9a8fff151c3ff857691fb1194b0448fb8f6a47ca473c5070295238605f95c5061642740ff400f801e23ea3f8c00f0fe122e600788b8919b003c46648df801e4b7a465c00f11951fb600787ec8fd7003c3f5456d801e15b2325c5a71fea071c20983910c961764abc80450f6a068a464c6d30c020fc2126c24d1a8632e418b94f8918b565c90c8c82915b08ecb7e4791838a1e42441c0832eb521be040939a908702045f0482f8c06066c2f344638106118c46f46c1846e1b02405c4ed1889101e32080af1282250c4568885080e103a342c2350d0920068e294008e932f8ca3f8ba88e57119422d8d988d870c3c8e0446988d21194629446998b2300c2628c52837f08ec4844131801e0c4446b88d92306462409894288323003c188831f0a66157c90388d711b2460c8c48131aa2256f43e086d90b8e166431888e6823302fc376402382320b0c0048119004658446ec411980460b0c08c81310322473c2a385330646377c23284bb0abe316446b88dd038e08d48c388212432350c5f3808101c2038c06180a7082646a40fc834104a207b20c8d1cf1bc904c608c8023058604c429981bf064a11a419886c303221d2439584f7094e235c46c88dd11b6461c8c487f9105615dc4688cb31716320c639846527925c74072862b01ee079c0f2953c8323151c299819108ca119c2af88d7230e4864ae68c828323151c6598be1012a114c22d8d99032202fc29e93648d87) (q (ReplayFast.packedGroup 6 0x2d3c2628afe93432bec59d84c51669267e891903902523de24cec3ed088e4d94255499ba236455c8ae90af26aa44ea3a4c5651a7102e63a480b9004d26668e393e103fd265e2d5836c86571ecc0e3832a932b260cae24991835a4aea4c7cb6f16a2201c58b498d80de47624c5c4771326458a4c4c54729e1261e5c48bdb08ce2f5a4c1c53d017e10861f6842093030e14234443b8aa210ea4bfc4ed19550016232800492fb0444087802691c32584470497b89ee2d124bcc53f0e96128a2f0c5e1274125ce59384eb163d25c62768b5492df13b45a9496da49a45ca4b3c5192049259627684f716a11cde5aa8b1b01f22dcc5aa87371635258e182953a92c3198c32880448e931d24013495f8a6614bc5a9495d8eba1d5492e495bac8625667ee83e2921b0a44268879d0f26133a212c90d0fe505b6aae9102806700cc91a816c84ef571405f817904ee07b4aeb8337099e134c27d95e488431084a7b842492af1e0c50c847f09a516262c4856092931bd424a491f8e2609ecaeb8666923b0004b4448fda8b612dc4be913491cb4644883456d8d4a001c2b648cd8d9211da462c46108b6358a409c5190902204a453c47710df264c3a9403fa24200fc1f148438c0a182c022484189ea13b46b748118cae0dc4266847f01d61c7c300879e901711fc266480781f21cda38cd16320d204947bc439387261c623c6c3ed0b7a000c295847f0902448421386630ca201141c196b90bb6133a3afc5710e3d1d4e7bc8def200d1d2603093628e7f149ca4c80028e5711fc07546a9ae06179a344c993220517ee28980448bc302ec2ddc03f0165165e07f8027016a02ca2b6c1cb03fd144e23f86e8893f00342bc44858a3e400a234c0b512911116330871c886f332c4a282251aa510d627b84ed1b9d0a062978280883f093c226441d8a9e400ca2f84c88837229c20c43d181d60fec30385ba878b32b464a837d86920eda1a1c1c7046e07e2165c4fb023d0a062988d94849b062c14f422ba7ae50e421a42298346066407589f882b32d1422c8b68824f0b4c344411f88e61062063c47f0e3d02860d188fb012208aa016c023005a14fc8e5951b277a57dc16180a108a6031c11c950501c2047c09e85112ad6210408a811b078a57dc22d83d11b35047e011802d0142114c06382392a0a0384a8d853f277a57dc16180b328960a0427f815904990386a8d80790f321a3c36940c78142114c011802d0a7e472c9de95f70586038409e85112ad656d4a63811b022a031c1a1811f07a232c4064837c823f57dc1a186470662425c08f8bdf100e32c208fd5f709fe08a2063c53f2396406c32386532a361ec4b0f80791f46180408f8331065e0c2c06392a681c302842298023005a546c29f91cb277a57dc16180b32896038427f8343024e106c0acc2cb02b1106e04f82810451049ea2586472bee0cc419786bd024e08a467c8bdf18a2365c16e8161015e3e6a114c45b178e0b8c27b9126824f114c3d8809f04f60174230845b0616356497496a281c3008c059802d00f20384300811f8d1a1b4a050c023005a546c29f91cb277a57dc161811f027a1444ab58115024e08e4a8288410236028411483c5813e33e45ef83c518a108a68e59505108208e49de822905aa11141e8c4ff09ee24b2114d5f709fe19244aa8f4921fa1aa420f86c522090286a8d853f239654144208239277a57dcb0f976d11e61e647d1822919f22f7c6288fed014108a64aa86a9210e4c5c7a283e31aca336c27680f92075049e011802d2bee14fc9de811f2ad6144408a813d23960b0c11483430236049c27f892d29be161c239902a86fb3f247e8811d1e210d0e3a98dd484530b0c08f8023005a57dc29f93bd2ad6144408a813d2396587c03c94e90c02046c093976d0451049e19886c90bed047e011802d0a7e546c9de95f7058602cca25811f0472541414081270686056667c8bdf18a205646cb43438472247a126ccfd18aa2f8c6cd815982c202bc7cc415782b253b2093c023005a546c059811f2a0a0a041678239064614fc9de944b2bee538407b87b10586055cbb688f30f325b34a72830b024e37645ef886f1a75049e16189550d52421c98b91c31e8a0f8cae58fb2823f008c059802d0a7e4ef4afb82c3023e093427f9611024e1d4c165c4f7220d093608f8023005a546c29f93bd28960b0cb0f80792eda5b34300821b045306748438bdf0ede1aa210dc017001603fa0dbc30b02bb074c00680fe823f008c01695f72a36538429f91cb0c8e4ef416183310d92425cb0880e109fe047c093cdd917be32c42a68094823f1d4c88e86dd0ebe17841ee92b522c5038601187b1005a14fc8e58647277a0cbc42295f7212e1b24198951b29c2194cb0f80ff2d9a003419f81d306165394063c0890f4e0b2427e908307c100b6011853f0586038405980a7005a00248e5811f0e56119420e8be10102049c65980c7123d049e2bb80c928f1047e1618009005a247c011951b0dd614fc8e582c3005a0384059976d023e049c191833311e61e64881815d0836046a093c0091fe61cfa08fc0232a361c24016976d0a7e472c2d782c30012038405980a7017e07bc2a3873f08d20c8c11491a311b900b601180e1016614fc1618331065e00248e581f5005a047c2328ddb07a22f8417184ff224d047e05994c72a36) (ReplayFast.packedGroup 6 0x53a437386cf085a14aa04cc37b09f6153c04c42778b6e0cda07dc5bd0841026604c80fb089649943a580fd8c4a1a92046c7a30f4e16a444c4033a4ee4ae438f938d0f41005e019801705d658ac2a7890905fe0c0418995d5011a02fc29e95c52a8e19444b08aa1066e0e0c3d087a3258a210c24784d526d65ae422980c30ac2235c8c388e713110236019808d002e0bac019890905fe575418096dd1b260b54b1586850e0e0a0c0a0813d10320a240fb80fd08a611dc13b83372b1619cc13d834789da441a07ec0fd097a424c1ee806c8507005c6c982eb0066242417f95d506260c0416a86850e0e07f40fc88e3000e199c14183f31126085cb1280c308a6262213dc7ff1902041c13d427786f604f400b8d9300660bac342870702464a2ca9184810a3e040497284690ce6044413b827ba51a1d2213bc4ed1f1503f60918099000603f2091d26d00de0e1426740fd8a9e0c0c29095dd1302112207dc51906f61564457928a816b0cdc3d340338066571407b832f0a7a02fc00b82eb0d0a153c1f680b509aa13ec0498003132a14ac25684b108a611e42578277055a03ec26885fd27ae5ae207dc56111ba1fe446c88bd2bfa261c2498495068e1baca2e87a10c5617a435b84b2816b409cae2853d017e58ac05a846f0006224ca36827b244a517205ac53d017e58e49b2936b0ca207a44cc833710861e9a019c01705d600cc27d800308ee264c049832f22463de405a8753027a04a481c40b585d61a1494880610e9e0ab48b291171391018689188f1024641a2019c03303e202d405d80a7002e0bac6c98685027a570c142828d06da09241e79635070a018484980fb00fa024c40283dc81f713441f18085ab92262a030d635099e4b94268898709d213b48934033802e0bac342832f00661d3c15691650f4e04448fa4033865e005c175962b0d0a1c1c47180fd0ba61d2c25e80fb11261ea4421808503960fcc1b6891d0ada00cc7d0957e8067153cb1587a91126210caeb896301ea030c0e5891d079658d412b81d5093a018402883df09a2266c229898706e635e4019896881f71c4c13d95d7066d018607d80fd2c6a0e1c8ec806107ea24740ff856d09a2247cabf89870f520f2ca518bb109da266c835937121bd12f626384bd0e31174e2a7962b0f461e9c389827b1132575c292804510860e0c2e996da91c7005c34282eb0286146438c88f1253a4e842748da08e33156423b899301261c6244cc54f0f4e132494583830c25201622980e31042237421444b38ffe2e3a00bc017017e571425981c7046a3fd43a1c1f9054e294a259c0172b8a14f405f87070a9e0fb410d85b30b7a000c4c1852b08a6105423f881328ba012c328896109664c541c1976d08a247647fc890d13d912ce33183ed0a9e16f4001852b08fe0cc41978743096212cc257946103d205c498986e68e87086c2a7878d23b2031e3a780c68b672a9c94880fe802f005c11a808d081116062c08702881308d4bb68ff50646071c471874b0e821e4c1f8835d054e02ec204851dadce4c0a204c06d06f60f8c4ad8fa303f50a9e0fe85b303f1005e38380170e9e0ba4190849b018e13ec0498477132602047bc40c78f461e9c2d4871f0afa0a9cad78742802f031c00b808d89f601b623b8688802f031c00b833306021c1c03680bb2c6a126c0f6808b2742024c1c28067011a583428f83d9000e40043d441ed89a259c4799409789d2025a036c33306021c1c0fe81f9000e16cc333858307e61c7c10b87a90f462a9c4028097113213a200bd63d065a031c383849b03da02ec28e879308124c0c9d0806d00ce005c4e8808c88130a4400081eb0dce0c2c15d84090ab22a9c4e5c47713511476383849b2c7a238c0f596e32742548c04941ed8e0e031c24d963d065a14740a1821b2d9a47644e5879328360a4402581ed10261f4c2ac88a69397238ca91921f114d031e383849b0662031c27d809308ee264c8918f792c6206b486d40c7865e1c1c24d83312c6a031c4e589ef0176079c0f886e709a24e8404649ef8a3a050a4e5d6cd28361344000907c818f238c3d187a703ce16a406389ee8937364c3fe89cb0936261a28ec7070a32146c28e89ef0e961d044fa8217154e23c412a900306160e1490f49f58ada49dc55786a493df153c471928b099a59ac23b899301261d4a4f6c9872bfa126c4e548e38dce153c94588e300060c2a4f5c19702224c4a373c5270dce0c2a4f4c5292c4a000a4efc5330a623282046c559011a400a4edc47f0dce2766aeb804493ab119422d8c9c802f005c034806d099e0cdc20495d693a349dc28f49cb930e2e044038b929393043c03082bc938f02ec9488f0691c71b9c26484cd070a476a444c88911ad1ff6232845b1795126e24d880717e613145fc449b974213145d143b381f213b424d855a874f0ecc1d38f6084cf13b407c855b04ce1ff447149c5843647624e0c459098926fe1ee804307c926f62a89440937757740b9493192620be23e8c7130c0e1ea22dac5d52d150d961b285b50fa126de1bd8fce936b13dc6d843b98a760ee21acc3590add13ae275867e9367471c10044458a3211fc3e48445239526b62be85710e961c7c3cf49ab87da11c422349a9a2063ff406c8f4c8b1b13ec238854f06f618342c68338934f461c8c189a5a78a57cca1449a396aa)))) (q (q (ReplayFast.packedGroup 6 0x6747fc90831c760af41f99257115e112426a849b08a6200a020c23b002e0cc40da87fd0ede1ddc3ff95df172900a611d9277276210b4a2781ff00020c2c1988029033a420c15c82b711c500a6000830b014a4ae493b854f0082092448e884704f2251c0a183851b261fbc28c893d000a13ac26984c900521092020c1850082109424d442d8476001c3a280b285771a5c2a783250fbe15fc34e921b04561ecc0f4823b002e0ddc18588eb03e20aec198813d2c6e256a15dc1f1002e08ec90d854f064a1f7c3a8822b0f660bb412a9329057648540a084d12bba1ff421685f691d71ecc19281e90616153c34b869d0fbe0ddc2bf8751243608ac11d801711d62ac40bc82ed04aa4854212891291d707a4192854f0d2e1a743ef8377243608ac11d801703fe039c198895a83d3072c11d891f11d625a493b92b903ca07a41828017289e1c5c198828692d3072c180862d2da20794182823b002e0cc4b3f895b836a244a48fc19d24363fe2475c1e9039608ec00b891f0d4a0e0c2ed895b06020c14475854f03ca079c11d801705da258c49b87fd0d9d258e26784c9253a204a4add47b0f8d247e0f281e90476005c90d82ed289e247c489893789a24a4c0da491f802e08ec0f381e524360bb40f4944f126e247c3d5c0930ab214643d54937a4360bb4b25891f89a2244e3fe84b2887f153c21f89ba86830c8c11a84130d560d040cb8596845f08d43558197045d184e0cc861291cf01bc8ed475b8d2a1d6c06784128eb70dec2a78323046a071c2398695208e5894209839113d21494068830b0eb6476c47386e505f124362a78323038e1b9c295891301a210fc0b9890d0721244e2a784130d561a8462d92f309a52436b9688e68eb709440cc875a91cf476cb8284d28c9f11944a280368967364c259864e90e313dc43842ab85562762471c19d28c242548dd9277255522be26784850572178cb6746358f6618d2453d47b0c21226628380952a4d224e298852f1b2121c63ff897e89d72fdc5f884c5172112ce25984eb130d12ce3b784b3130e1ffc5c38b930c7246b2408cbf713c62eba402c4f709da2f623f9c5a72b251f4e1bf85d5099d1eaeb6681428f174c3c481828c8eef13dc32747758aa258822d5c3e507be16ac49d472b8e561b3a3acd5df0ea72514697472b88b61caa3a4d2e51fc24e82395cbcf17322f445e6830f0a8a17145e2471f86f6153c1f296032d324bc238cd29111e259ac03792570fa649b49e644bf88b6030c8258777118a504425f4713a1060d5c03880a28e07420ca9894848d0f185cafe92230d0e193c2b0808311ae3dd48c385ed0aee2e3a367c5472bfa193c2af88d923121b3ca1b87ff17251b3e3ff8b808d8b193c3ff877519c22e52343c7ff170919465c28bbd2d2e2f0a327c7ff172118963ff8cca8c271d7416445f588fe1d822f0c1110b2d061e21a841d030e4a322ebc9c5016510ee2a785d30896112493284d308761d7407e45d386f624f22cbc469027a043c2eb458188b61184a0888c51a2e51fc6af456d8bb2184a290c4d1133e1eac4c944e98ffe481c5ca44ddad0207f2266d0d1221206ac84443cb8f260f2a263c64f10850a561ee829507c909de3d382770f51128e25190b0897b1b8413c871e8947128c7a881a921a5128e0d98f36892711946d543cb8c1618144ed928a852b010c92841b5852a0f2c0d781b520fd10963f984251eba06c486b448f84f20c2a046c37b2ec2123c30284a3124614643e3878b0119123e42887a70f521d3c3a583370e22575c4ed82bb0ab1108634181e512390126b129603000e0db4482804903fd0fee86f8621224d0f2e26e90bc86cb25145c14289920607e2097cf8b10e204bc343408f838e5b9c04780412ce905463ac95fd01e31ffcaad898881db13b46b440858646071c37682a702a2199a02cd3790401005e00b94f52a3614fc20b944f12f21c24251864f00b213ec421837f07c617842674059802e03b429f951b289e53d4b7584771326021426a879b0f2e0ccc180831301262a8409e81f700b243cc2fa8486810b005c076976d2a361c244bc944f29ea587cb758085038e0c8c22686e704aa153c07884cc810b024c4c984772c6a271c9e589af010903b600b944f0c9e14fc251951b0e1253d4b0f96eb0f620cbc49b81f50166086c0768597051213ec421837f007d0a2600b961f289e07d405994f52dd65b3411a85b3114d09ee18e8420802f005c24c823b20960a0c13d92052c560d941e8874b0c021a341c1819d0bcd0a0e2a784fb0c1a11cc1bd86d30daa5d8434680ea84f7005c825854f0476126413d950506660bfc18083cb0126067479986070c020fec3a0847f0dd240043cb88110d8a23c41418288833b4734a1893d7033a50e4b1d43cba0960f2a210c6af240d0f2e6c98547205257242ad88d7230e0f2c90c8b828797151c48985768513271c78389af2ce24f2c36a427b8a9e005c24c800304f6071c191869506161b9c209839101a24b4c98b91db09a509ee00b84992c7a08ec049904b0a9e0a0c144879b0f2a1e7413d929111e25c5c1b393cb05220f2c21c84330bce1cac26943cb8b0245aa13dc4992c7a000c11d91032c2a0f2c148832d04f50f2e7a6910f01061c0a144d10709da13d4ae48547012a3242141c45b08c240a464796c51a2d09ee2a7814103d6) (q (ReplayFast.packedGroup 6 0x153c0039425002e27a4881845b097e0decb1289b7208e364c29284d505f21d4c39193b282ef03c402b804105aa005c4d4845308e659343b7922304a103c602b8007284a03c400b8007284a015c02082d504f206744d49615042e11dc215818702ee0a620c3c9a907aa12140c3910682ef10940f482908083010402b8007284a005c2a7837b03da4a4447482af2dd611cc369872b0e26028cb2182ab00de13441908176855f001ca12805701e3030cb2680f0855750c417684252c8613420f6c04106f6001caf796bf03da3f344888069090907b602080072bde114c1bd8057002e58540f683210b2e17841999461056601ea0f6d61503da0a663b7877704a31ffc1b2404180ae001ca12801704a201b4b7584bf0d9e226402042518126015c00380171352585422984772dd61b3c0f683210b2e1784199838500f64cfca3041ed85da06740f641878202061a0bbc6d30da243e42d3860302ee094407541e78da61b4422585a706f60e0c30a417b802e141447241778eaa1d74155408b8bea133a030c7b103e6079404587c7061605ec0bb972880af015cb558060834b1d84b45956c81171ec40f981e501162ad2030c057252201840038017065e0cc411d861725de030ca0980f109a200040f285ad2c860c2c3089257123a239c3e9827907aa267a078c7fd01e10186198832f00ae018421984532522030c00394130a9e03c4212880f286201c48e18c5d139249b492b881309a503c63b780f080c3005c02b854f0e26001ca09823b066210943fe84252246459c3b786c480af001ca09854f0476005c10b85250a36015c30b837b0896114c1ec83d5200613240d290930baa1f2430885750b5a1d8415a84d10965015e02b823b000e085c28d852501260dec22583d7200601a4404829880af08ec00382170a52146c00b805708a610ac03081f5239612cc0f881e70522067415f85e128c1018628d823b02860cbc19880610e8a12cc2948da1084a06740fe9461057e02040f2828f8b363e020fec52900ea2722030c331065e08ec0258745096636842cd93fc80af08ec00382170a36005c225908306f6264c02b81f103ea472c19884d10d0d015e11d886e8053007c491400780525aac0308029088610e42a78017000e015c15b828f06760ccc47882ff0602271cb7582af01ce4e940fe9643027a255a15bc44308720adc157832106ae039c30489e503261c643aa825184a20b3215bc32106ae3c9c93b82b7060a0c240e58719296e1a9219dc017005210e4030800700ae0bb41478523000e005c014843900c2015c14784430ce623c46c982af0c12064c23f900309aa440c22d8758855f0f8436a865708590a3e01484430872005c79392770891015e192921b10b6016438f833305da5b4426a8d930c9e440a003c02900c210e400b83c7000e0ccc190833a800f00a421c844300c20d5c00b80070d1a0abc147837701d6015a1bbc3210f6a1d5438c948480af0754b8b86150b1e16b402b96e32051015e8588f7921b6454c2e88056855f005c014843900c20f1c19d4007805210e42218061078e005c95c8377055e1ec400389e4855f0cb438c94850eba0abc0e586a4878f0c9442d8688867723c422183770a0a11fc801408b891e1f1a030c0290476005c198808b2762185c79385a9243623c4030806707b61e2c98187aa80c3005c04580e7276216a43e3823b0c2e0cc479380292436364c22184390b561354327806081170cc401483570476110c21c80c3067601f404980670116240c02183dd09aa24dc3fe8588867700a411d844308720cec93b83c708930f84216d29106d90f1e014843908860d5c19d823b25720cc400b899306ee0a3c7bc916721b6454c21286b086ef110c4a388f129090cee198802906ae08ec22184392436016419d83e10b723cac3fe80608677486c11d899300c301847bc42bb93ca5564199420189ee13b46c841e9865a225a0d5d0c9035643fa02cc325067500a6014801700b21a340f486bf0d7208044d4809326060f6c034960c84031fcc78382010c2a1d241e383db2b650ae619088fa856f5b741f041e980b21a34b758029002e07a40f7c45308e6364c020c505008107a605296110a9e1b544d480eb03de024c98187b508fe0dec03484d32b661c8c3aa86e51b261354185831327261d4c22d9102814b5854b11816d1ff9016600b81e924ee24ec0f492b924ee00a4339801700b202943d8951b289e07dc0b881ef056e0c8499742b784f20adc47c82ec856f0ccc22e83130ede13a2052c059017607a40148007014a49dc16a8321030a07ec2cb85e1060a072c7fc895d0599029601481e900b202ec95c92770a9e005c4a3819d04f202940f58185056e024cb25837b099e134c1eb9264856f12cc799832d0efd02960ce8029002e029202cc1e9257249dc014801700b2546c29f8aa106020ccc995871c80b307a493b80290a9e001c02c81fd0602072c19986a514a60e0c2ed81430a3224f4264847707ae585213cc46508b6001401b94b51b5907a62a78029002e0c9490d87df0d2e0ccc31682ed02f207a484987f30b4e07fe09e93a883d3005c014921b0a9e0c943ef869d0d2e0ddc316833305da05e411580a5814a13343fe40a5899a12ca020c871220d00a6197854f002e08ec15d9277276207a43398029014e07c40fa944f0082) (ReplayFast.packedGroup 6 0x2360d590b0809f0124020806100f64aa4282808d0672013c79392770522294cae2404f88de440c19c921b00b20bb41af866302f2013a046c32d00920104030807b255214142a7808d0132000405c83d50b5a3c9caf793072c4a1c649a040b9865a01240208061000e023404c8905000201ec954850512ca3d341f084530ac223648c480e701720b540bb871901e105de1dd81a4817319b405c40e7800e2594229856111b246244af867324ee4ae438b80b905aa577c0f640b992be263c92693c704c9026602096e300c10236196854f24361f7c3f082ed00b205e414887f30696039c0ff407b800e259488340618a9e0104024800700c253d413a832524361f84b7e806d85da5b4402c4061800e01240364041800e01241988041065e0184046807a812f53d4197944f0e8a18a2046c93712ca0fea03dd4f5000e234c13a404186620cbc02480070082023404b896506f6153c03d80991f9a24dc481806700d257bc932843b2cc6134a04cd0df224e06bc0d3916d217209f4793890300ce112a03dc37b084a134403d8f2703e202641ea9047028502667be90df035a449a04bc0070a9e1ecc90d87df0fc202e402c9215013224dc04b409983ca05e43b3409792ca05dc86f912702f21882046c00700db2b5c5648ad92bfa13dc036822915b901b60038ad909ee57f490d8945159501060038617012641b421281ef0a0a01044c54049811a5db413c804929ea2144036809712f2592ca9140978a9e023413c804929ea214403684fb06f65d8404b8f33098e513a04bc08d04f20124a7a885100da5db404b406d8126264c23b89af285e0bac5298ab5008e02ca024c0070e0e0234bb6895f0092024c036833306265aacb2580992a46114c3918f3f03d901b62a78049012613ec1bd9761242a001c4af8707011a5db4175832d04aa575c42189ad00da114c1a389a280db024c38381f28093001c4af8707011a09e42a7976d00da0dec27d9761220e25c42a2809706663ccc180860b0c0a210c1f9946511ae157c229804912c258e204bc4fb06f60bac19683cb12b20a42036c279000e1c1c036895f1e9a2654229808713410236197833104f2153c3838097012613ec04681b507b218140f9d6ab002d06d63d481b504ee16dc25e95d6812f0cbc19882790a9e025ca7a81f305120a6627d808c8513264c23b84a283e707cca274097865e0cc413c84d1084a01ec00081e50b5a0c2c25e828909f6025c3d14289865e0cc403d85212b8a11da13cc707000e08aa0f4c159002a51fc0f48459163908ae568852f045509d656b8ac9159e2b7429889c084cb2c544688b6a83df57f40f74251863a2be2115cad715922b7487a82298cf20cd20f7cacd15ae2b2456e845f098907b65958971128907a65928b6d28fe2da20d2caf9160e52d45854187905220ac45e88db27de156a0c0c98f0cda4934887417ba0da14140bbc98f0cda25b20b8c99308ee14148b1415196d650ac5b940fd88be2d3a04ec74b0bcd02463f2860e802f0dec2a795ef0ba6499407e401596da11645a44007800e0c8c7fa8015038e005c0a8809105da08a40038181002902467fa8323046a071ca9482bb04e659240488343013a192c8cb86d308e6000a0b7c4130d1e0c8c11a81c702a20d0407582ed13f255620a8c8fb28e20bb200ac0071fea08d40e38015011f571405f8742802b001c11a8323002a03440a8808e80a3071c15c8323046a0c2c0d1805107220a9c1ae4151838e1474144408f802a001c00b80fb038e0c8c18580d1019e3fd411a808f00a20bb4a8581f881f708d4750408f81a2033c7fa8323046a071c18581a300a20e4421c8fb4810b03440678ff5064608d40e382bb04e6592495783fe80a302ec23483cd049e0bb200ac0070d56104c2ef82350646071c00b808f07160dec01480850a3a0052014c7b1289e14fc01440158d563fd420985df23f21a6c33991cf059e0c8c11a81c70406075424e961513523a8405d813d0282114c1858015047e2434448825704ca0aec139932b034a09d4028858f0c56169c6c984cf0852135446b88dd0ff203ecb958437279202ac6a740fb90221b5c0b7883d24660dcc7b89067023a40da047c08f1395015e7fb80d91e91001e02b96ab000e16f407d405780ae001c07d846f017e3ed207dc05702f5013e86890fb221643dc027908881e34344b7181b12212422c3e9930a8173486c11584251562134203dc4250842134202bc057000e16f4b558057000e0ce42de835701860dec23783ed071608ec00b85ab09aa0cc403d84650ce608eca7a853d017e58e49b281f301ce01647958bf52bfa577a03dc4d5093a3b6403d853d096101ee8a9858921b6448cadd899080af024c11d80170c2e001ca7a832f0662010402b80c32522000c0a88425286201c44e4870280af001c049832f0662010405f95c50a7a0fb42a7823b002e185c07d800300ae14acaee902708fe02e41c2944724ee0daca2e839303e605c4268865080af114c2a794f500061b3c282821b084a1e340ce91bb058210ba020c0bf2b8a14f41f6854f0f66486c3ef87e10d3a016411587510c6a265426188e10cc61304af1843928da072403d841506c6004a003c05700820b5400380f10126592c1bd96ab2bde3f3424240f180ae005c07896eb03de015c02082d502ee23c406180f12dd6))) (q (ReplayFast.packedGroup 6 0x155413ec4d5086a0d3418f841a84f70dec29885470aba235c05d853111a609e422d85470aba236c3fb882b11b222f44348041000e11cc3538af516e22c2c18d924f28ce074402d8b1b02762d5213cc37b11a614c413c842904ee10d213cc04108e6458c29f944f2a360744323947b00aa278402440418a62010413c845308b2116c0028b0509ee0c7402c427986f60104298827484ef235c05dd183230e153ca32950d0176544213ac5450abe235c8c3854f28ca3384a8680bb8a4a21da020c8d3086a234c13a800706f6153c2988561008209dc6638c0d0c7a02bca27951b25aa02ea13bc5310ffd010613a85310082513ca8d80c301ea21ea13ac45b002909ce31e80af12e9099633980ba84ab2514643425189ea50120d1c4ef03450566462946e800b00140ac4053870220ba015c02b00a500ce01996348457135c2c241ff8f72008a0fec32124ad07ee26d87a483ef001c01641f3864e1292007c599001d07c603c850283df13ec1bd860d07ba26fc1b685b1052a3cec3e688e90ba507b68c2841883d3001c57341e58a8e252c41988d92a2250a4a8693c50aba1c8c339810101860cf20dac31f03690746a2786470ca614fc9de951b0a9e105c34941b586f6153c8c391830296052406181012bde499433995fb09a50166a3393d3018601620d5c4f727a5069e02e87c8834b14c42978d8e83470d2441d41a19076064e1a983510fd904ee18682e10df203e441d87850f1209c409d942300760d441a485c1237d0606282946882f3041c297856481cf2b7c57e80e7161505de2768dca82df13b427b8dcc81f724549fa86410a1e4df2078c4f71125039e2a28914818f13d44418531103a208445588dd280d02ee46c946311b902e62768d948133319431c8c68811f36b40358db2811b2d0c5a4867915f902161fb81d080df00f494f4069870e02ca01ec03d0b7501462a793ae802f1c243878302800f005c11a83230666001c014c235038e023a003c017046a0c8c1998029137a001c24c816f019e03443ad800300a1001e01480072dd64b5c00b82350d2a0e440e3832307e217643698453000e26f42a381ed00de157a014c01700520c8c0e388fb068208d4199976d019e034407d80508053005c11a8323066601a4014808d26560212046c01700f708d419182ed066500a600b806901a2153c11a83230666071c17586e700f600a41c883f125a64c5c2b8857b09a6199c8ed844c8053001ca1d8017046a0c8c19982eb239e151c0e386a100521cdc204806f094101ee1918235038e1bb44fc81fb0176050421f949f030901a600b91cf0a9e08d41918333038e001c20986ab0d42023403482bb28e2248c96b807b03d901a60038017239e071c11a83230666153c35584130d42023401492d700f601a2046c32305d61b9c8fc931709a61e54265407b802e001c20986732bbe13548368973069a114c4f1407189da2d3a037d72b11ad01b6a0a8b4480d32dc45b988c11635018627b8b70809f2dcc59494b516dd011e4a28b2a802f011c00b823b000e013c16a806112ca5bac4af81a503da01a40ce94672ed64f4a034c31904a1018600b823b05aa06fcb1582eb05fe0c04aea974d2dba064cb15819d07a21804549404f802e08ec00396eb0302001c00b96eb12be011c11d8737009e01a418e80612a920ccc9e987230ce6493ca33810101861abc9ed946080d3005c11d976d000e257c0238737009e0c7403093d30ce6519c06191070f3a005c11d86d308a658f413d4061802e08ec003828310c9016633995ee809f2c2457f880715ed0126282854f255211cc05189e92c4a57bc823806f0a4a0be2023d611002d01064c4831f06362c2a019d083267e0ac42674017802e00cc020819d0642011c04b8332808f06741728445033a153c841933f0562134a020c033000e005c0ce83212436153c841896512be08ac0208333008e0924aeb891f009e5ae4024404fa5de17f4407966b0579012600b819d06420924aeb891f066600cc90d8007042e151c294967d0aba495c0fe88d711b60794acd82c729ba1fdc375872316da2dc42f78780808f19b44c7924d05c644c2020c017033a0c842a79083267e0ac415484d32bae149c48f81a32386147a019c017033a0c8490d9083000e0ba401994f510a250ec02080930822264c23b89a10ada23f2020c54f053100ce00b819d05d21d3cbb683210a9e420c39f8047033a1d3c90d854f2106031c02084fb00665ae403892ef253206843af87a0808f0ba43a7832124ae0ab40e481e506b601d41c34041833a1d3c90d854f2106031c27d84770066411c223844b0a4a0fd44984017802e01840208049008e0ccc180944f0a7e546c550866103ee04f422e8819114d011e0248017065a013c003896529ea01840208171220e011c7e683db00b20b5468184cc80b353d4a1d896505da07a402c808c808f001c4b294f502e2441c1bd804f2876011c1ea8f272206411c0f487c910460b5445340478522016455a8047009602ca02cc27304fe1f1a027c54f243601b43f040178092001c030804112ca257c00b8333064a0c842a381a50132157446b90d12306062c9f28b2a802f0124020806100f60cb40278fcd00f614141ed92a90a9e0164266890300ce01a4225926505b2005a02cc54f24361f8402c82ed02f2133204cc9451649) (q (ReplayFast.packedGroup 6 0x32e2768916814712e4989408d8e2258ac9e182eb014601dc363874b0f41016e0838b2880930b5c44d4041863a1ebc137400f801e549c0208007001e2ffc57e8049193a275402d8ca30e0e327ca0088d9231201ac4698ca080b701040078afd0092275464e800717fe151425d855f1942235c8c39183278a5434a889429018604043918673042e09d4a34842b04f24aa2024c041001e0124b088ca28093010400780490a8a0c7c64b84ed052e251446b80cb18fd01262a286a70082001c0078bff13e6327c27b855d11ae04c405d8ca1255214fc13f91ca801f003c299852d00820124046805b017203ec23285070a5a03c431988171b6103c623285330a0e205c6d740b98a5a4b5c3198b48811b50ecb4b81a48093003c024961105010126020800f287614bc2838007063a012461c81c50f8603246c988372766056c03c88610e4619cc30083830d51012600780f1001e50ec0208007001e02340e2831d0a5e141c3e180c9230e20e49d9815b11ae254439186730ac211846ab8049023d02362978c38801f0104007808d01721c1c6d68b49058311943ff40b981720b0427b80050ffd0b06ad080b88557016c29f8daa81732d145a18b49017223545a340b983d202760358943110a129a046c00f0082027418e87cf27a65684046400f808258440078b4901725682007c041001e027626a84f509da0c2459e400f801e0aac02085450aba235cad08b47013a01e2007c2ab0082003c16084d509ea13b4184c31d0a8a1ffc3e184531072355c165c95108310b06ad0800f8d4e003c2768b3c801f07a4188896b063a15143b5849d2a9215749e9803911ae236433d867d230e462459e876d0de2003c16542abac22010416080410402568418e8545008258441558b4512f62d1c0d595490aba513c339872311ae012413f42ab85560b065a489b52b410aae16082d90402151415542d9862215145a285c516790b062a2800703d230fc27b82ab8fc6157213ec74f04f9099605d837481f71c1c140405b9b5618cc6d640418a62010402d845308b2116c07d81d50556264c582826501cd0aae07d805b08b6114c020853105562c249fa96112312079458542ab81f6075402d845b08a6010429882ab2c220af40ac82659272250c8c3888504c90aae07d805b08b6115422980410a620c741548b3912de0162154c54506224fd432089390072460c26a811f10c909f6174856684cb151c18d814b0292157406181010551066e063805881f7016c22d845908aa114c298800715be2b94577961115ea0c7457484ed00b1031e2a287cf04f9016e020853100b6066c16082ab015e03ec662863d05b2031c6648c950e0e333439488dd0ff2153c1bd82650d650b66662853109ee5004a3a88d914c6030c4558673081e0fa410b40fb8a6203ea155c2c1033601041558b088583066c02d8007008214c424e8adf180e302c4e68639058230243838c0d0a8a1ca48e088d711b20bbc8c391891e7e481c91c86d90cea19dc60086fb11be0b2e490963f0e790b06a0088d9231248e437a8c008337016c02085310ffe066a15fc4ed1b91068627b84ed1895066e0cd80070bfe06843838b6d16e62bd42a38f1c834314c40d082ab16d62dbc5b984f714c619cc3ba894516510aae2a389148343001c5798af1280223648c492390dea2ba20cdc0070a621514262855f11b246243ff80e796d64fd4577405b800e0104298805b01ce066c38381a1199a0acc2038c0c8343066c020800700b6039c39488d911ba462441081a127ea54945c941a18e52235c2a2918724320c7c0658bfc8337016c003804103365844155867f0565039eb0880e68337016c00380410a6215142af88d92312066c27b8041000e016c3e780e70a8a14c42af88d711b246240cd81a111ba228428580bb06de0dec1e241a1a3064e3c6058bfd286e0c845fd82e502e9066e66493f51811039e0738b0880b714c402d870703361ffc4b885310a8a0c742af88d723060b2c432419b8a621ffc020800700b61c1c2b088d92312235c8c38547057a0c7490c80cb15c6142c59440cb85d2066a02dc53100b621c44b2405bac2214c43ff856111b2462445e88d72306461c00380410a62151c15e954928521c8c4a285c70cf6013c15f850b16de261498e93c50e4a040402d810316a6032c15681a116310afe5798af1286e4c7428a8ae0809f013c9fa8ae2857b2dcc9fa8af4856f13b427b8caa856733349fa8c0c85630dec05d42af8a8e14c490c82550d8631aa155c4f719950aa626a960c8533195cab44295928a322a0cdc70b210602ea07ac6390c7a30b2051c7112786585c48482eb05fe452204ec3830175010602080f5289e01e434686010a9e0e0c04e819d2eda066c36480a285230cc426842898202030c33983c2808301048c880f50082234c298828902b215142ae88d7289e141413f42898082513c2829163119a441a13fc54f0176545c1c1847f00ed03d602088d30a6203d40768841138209ee27a84ed192103b627a80ec81eb03d4020800708ee262c13cc54f0f6214fca27951b026e1c241c481f1095a4d1a07ac041232203d20b8c45508b213dc6c140f582e2010602080f503df11cc0f740f5808213ec1bd854f2ec21ec4003961f0a7e513ca8d813703e20e2407a852b252249ac409404191a60104239827904f6) (ReplayFast.packedGroup 6 0x5ec46b82010ac101660308058818f0c340b081dc80c3513c2a2827f0abd01662a2855f11ae461c00386a7000a003c1018061009f235c003800f0472001402780592306461c11c950d278a544434c81010e4605040b640718b8a3652030d2191a5a28ac0c88c2080b30b645a3404f91b2462446b8c41187e50dc10882e51821005ebb6801680774a744b340178646513ca8d81370e1e1c240f8825f0c3e0fc2002c5470a62001422d855f11ba1fe441088d91156005c2a8800f288200ec1a8800f000e005c002803b0e0e151c298845b0abe235c8c392190cd230ac46985470a62116c2af88d7230e486446c918901ea30b43dd86f5184500ee2a894410a62151c22d855f0cd205c2002c017001e013c22c85470aa214c43839441000a00ec4f8404f802e151c298855f11ae461c90c804f122a234c90d8b28809f001c90d8ae28077486c0b84017809e14c400b845308b2116c00a8993063e01c402c401780c2013c00b800f000e00ec29885470abe23743fc882111b222ac06380af2a4a037c5fa40c7800e14c42a3855f0076235c8c39219185e2dfc17489eb064614c42af88dd1042001c04080e3014e120c62783b3183a58ac1248387259a4064074403b8a8e14c42af88d92312215c5b682bd15ea18f4b0f8b551636099c56e401780c2013c00780c70a62151c2af88d7230e4f140629183285219cca868103020a051ca88921911ba1fe441088d9231222ac42b876b093a039c057952527ea005c31e840d0d6e077c4418569029e00ec3f8401791ae461c9e280c3002e2fca073c5310a8e157c46b9187278a03148c194292a22171c39186730186543408181050202051c3d7921911ba2284442876b000e127407386750176085c0da836f07d222d436d873d1242233c23e837d183e274c1a188cb0fd6064c5ba8c0f0c6e1c040b585eb0b49039e46b91872a1a04042a3853102e20d0c5be8c1907663122063c5310a8e157c46b9183285219cc8c393c50186013c0a3921911b246240308007018e039c9fa815b1652005e00b951a82b7003c00385470a62157c46b8147018e461c07388d923124fd48c183232a221c8ca148673278a030ca86810105d20c641a189eb049e085c0da849707ea024c01385f7009609e40ad40e78a62151c2af88d711ba228400380bb036a2b1c574886506de2b942f883b4818f23648c480e702e2587c1748b1522460b7456b4061809e031c030804f000e015446c91890a8e060422d88dd0ff22084455853105520cf41a8c0af01bf18f420780df0d660fa40618673042d0cf66338b7f09ee0b3646d87f711ba1fe49e485ef05c618ac1a842a988b623744108c652a4a2fd20c0c45b000e15cc1a384f7013245a48b8847707920f541c5837b07ae45348ba915b1f06165475885c30102227447b85f917f23c745bf40998132245431e8df6828f0ac423b405591ae460ca888723285219cc8c393c50186543408080550175018602788d700c2047e2a38453002a06d44c9406191ae23743fc80070a6201845b68b7115ea18f49e48adc80c3461c8c1950d278a50a4a888101018619cc391827500ab085c1bd8180809f013c00385310a8e01542ae82970abe116c574845b08a6151c00782392eda5414070806127ea24e48c395a5063e0aa2030c45b12dd0156027800f0a8e235c8c3921911ba208446c91892306001c11c95052eda015422d80610a7e01e4479874b028e460c8c3950d0d320404af6406188b6460c8c38547067604ea02acb2b15c65434a88869927ea040439193171652133c29f88f2809f0d5c46d87f7001e08e4027845308b6015429f91cb0f92541437582cf04fe01845b886950f1217a43694055801e08e419188d92312235c8c19187000e0af434c972b0446073c36886d30b4e19ba027c8d7230e151c90c88dd1042001c007804f023e0d6c02a8147985e54945d940558a7e472c32386532a0a1f243d882390646151c46b918705aa0284182947b00aa0cf416681010222051c48880c30d7626a219ec4350472065c1108911135227fc883411f809e003c11c88d7230e151c90c88dd104223648c480070a62047c09d82d5067a0d7c634411f801e08e446b91870a8e486446c91892306001c18f950d278a1a64a8881010e4605040b6811f09ee02ec954910682db030c08081971222585409e8fac8283146428b814112ce134c1df816c86bf54945fc413b9aaa2454617404f801e08e446b91870a8e486446d87f71056236445e88690d4e001c027835b00c22dc45958af505aa2c6c09d8b5486b714fc8e5827f91ae05ee13f92a90175013e007823911b2462446b8007009e0af410882e502f6263c336924d08e645aa1abc5470a6215742af845b12c90d4eb9880b284cf0c340b082dd03ba0bec133435190961f1a1a5c53f289e04dc0d3411f8a62047c9fa8d50868f37e49fa8c6682770b8407c813b020a04d21a1c2e72085031e2a38531018e544c2ae84f71be90d0627684f719e50cf69fa8c6711a23072065c54701950cee34c9317017505c646b9187243200da08fc1a1023d031e2a385310aba157c22980c702e10c6617494dc86130b947fa427dae564eb2137c1c706860a9c00080a082cb5774013415b96722c6456d808702c905362a7837b2c4a57bc82385250186053417c411f8b1630aa07dc4fb04f9))))) (q (q (q (ReplayFast.packedGroup 6 0x2040ac8c6680db14c4270854308b6156c46d882b11b246240c08346802b003c002802d09c2150c298801500da2c6cb0f87f5057901b60078005005a13842a185310aba236445e9189057a546c375975916a9005600780050a6200545b8802d09c214c402382e509fe064c56e401596e22c6c1708af5000a00b427085430aba1b8c46c88db16e6215c415853f02c6472c053862b068a2b72007c005005a1384298801500da05b409c868502d607a4298854309c2157446d882b001e0154646416b8d0a0bac002816d06420924b3e95d52bae0224156869100ea3fe493c81150fd20a1400e8aa709120f3484181eb2d8104e627085310a86157446d882b029e04e4298817b0f6205aa0bdc54317462fd43618bf882730204298854309c2157446d882b027214fcbb691cb03ea02cc07b9748827314c42a184e10aba236c415892702120bbc09c82dd1a1e470468a416d805a05ec0b681be82f712642a184e10aba236c415814f829e07920b6c313124d053e040800f02da335a036c0150a620014016854309c2157446c88bd00da2db40bd814e82fb0b5c126417b89c2150c29886c316e6546c5aa86eb08f624d2036c499008d0056298817b002a01b4002819b005901b600281d1005900560bd8005005a00540be845b0a62150c270855d11b620ac46e87f9001e01b46a98d4f059a4f2431c8d5480db001401684e105ca0c2427f806d03270b8c893417b800a00b400a85310a8613842ae817102f6064c0cdc4e103c9064e3d8802d0a6213842a1855d02e205ae2a184e10aba235c8c3816b039905ee002817d0a62064c298854309c237d468986c31bf21ec40bd417191b620ac0b8417d88b614c40be819b03a213840f4c53103cb25145d941d18612073602a8b94833705f42a184e10aba236c4158081001e05640cd8d52801f042c007419b861218920bed6eb02fa064e27085430aba236c415818182e22e8c3718bf882fb08ecb75854309c2157446c91891bf2344c18787c10c5627940bdc17b128a354a0bdc54309c2157446b918700da05ae0b5948e82e302040b8815985c605620b8cd1302db0b740acc109027100562988005005a13845b88159002a011c0b88b730f6205b20b8c3fd16a905b62a184e10aba235c8c38055291e2c2c0b5c0c3045d058e059815b81ee04c20acd6eb16e61b8c0a7cb1b09c2011c02a83091615051e00280c70059050601b85cb15f104de002802d0a62031a098c4e12dfd037e29880de823f0c3416e8161068a077405382fb06a503d660393f5198903a6399907281cf1af4a2740df80aa0aca063c31f124d02e63d382c7058a1804ad7406d9996378c02ac31b124d013e22f8560802f1d3c19382e703e60924b15834313d64b34022810f06d240640be8027050e073448e400f81020b5c09c4005801e01543838007009e00145a48dad188611942a384bb1b66587c1408d9519d60ecc5e8400f801e080c002804f00aa01b400380b9018e14bc6c98c39002e587ca8d833119c64e0ca9b876e818f11942a7831f0a8a1ebc3b58007093a3384903898904ea157c33986770cea030c1b7837b11ae236446e821708ee094445083e90a4a251492788a52a2e040c36d873d124211f406f84bb04f229cc0638d6081bf275c61880c791be0d3c1db40b9863e1514383800703d250ec59e84ed052e577c9c99467249e235c3398723018604040a3811f092e3c7413c8b4680db15140038a6d187a0c7c6c781a509da0a5c9c993d328ce493c46b81310e4619cc0618101028e36ac13c849680b3114c0f2405580aa001c0278005001e151c03680b9018e11942a38007000a500446b918724320164a0088dd000e00140078669188607645e840b9800a003c05c8b4912f625143348b1c80b3037c69784bb00b1031e61f8db10976234c6d7406d9b5a36a415584f70a6625143348d2880ab0014027820100da01542298465132650ec0734055809e0152036c05508a6264c0d280e680ab01542b04061a38a01aa02cc8d31a59013e027800f137a08e40028059240a5db40638cea80b3001c0278059001e26f422981590d2a57bc1bd904701a2153c8c080050472541436986d10c12018433781d105d901866218b4905aa33ac5e8891126ba2232027c05908a6003c11c8005009e5db4a8280e104720c7c6c984530d2a5b2436980c30c1a0944a33404f809e016400789bd000a080403680e90a5e0182036d43b00d903a622980e70b01013e003805908a6003c11c8323000a013c3d8951b289e14fc16a95050dd64e0c2d782cf014203a42ab817b12561a540f386d301a208842f489110f125b8c5e640e9801e013c11c944f2a3616bc16a853f0a8a016422980050d2a080402881e70aba10f413b404f9b2600142a28201009e1572073c31f0335031e69780cb1b290296a8282390646235c46c918710ae486469782d5014233ac5e881c3018d016600780590472001c90289bd000a02945a48ceb188622dc5e840a580b2003c11c976d000a1514073852f28761dbc18f80e9106e20843b2947d0186029c05240e9a4323492073c5450abe235c8c391830675038e0b088a881bf48646104059800e003c4de8239000a016462189b51b62151c2b088d711b2461c8c492191a5e0b546758bd1286e05840b18db280c3224ca5a8d2480b301646c9944f000a) (q (ReplayFast.packedGroup 6 0x78627381e083e7042494641f185e246920f5d3b5129d07a62ce940f084d07960f2864d0cbe0d642bf870d0539079629d87cd29b20ee438a869f0add078639693952d1d074e34a889483a305845d541cd860a1d5a0dac735287d05562678967091a472a0a9c15302aa21e20d2c47b1291066e41887c281eb03d4aa141978a9a06d20c9c1c7064608ec32d88ed057640020b5c7c32c3a1e420b1d08301865ac2077c1c701de0ae40cc819708d2248c3764147a27e457c1d48f7481e31a842f28433045903be0e38327083d01b67a586430b91006ea2786532dd614fc07787b30652006c036816a802b03c400a40a589fe045c0b1802c802b023c02980050046005400781170212051c05282eb20ca0b5c5e785331371029608484e1014a26e20a3c4e1028d02962848533014a36ba047c05311aa023a072c4ff20d5023e002802d09c20054029800f022e042404780e520d6051c16990650f2a3eba0a3cd2d163a14ccad091cf18fd0396270808f032604344a285331b5d025e05285091289023e66789b119d1006e07781a70ae2023a00ac01b05ca014c0cd95cd002a039404b96fc802b014cae6819b001e014c00d8015039a069446b91872a0e0c6ca4780c311b246243d98147239e328464e809d17fd069600983090dd606920e6c4e101321584299849325ad069646b88d9230e4624a8382ef0636277c3df8ca083375904029401b803603c646a80528037014c007800500e2008c00d85331b565734084850909c2150c96b80f108ca277c2b092ed11ae1c8c8c9401bab9a026446d882b11b2462446b918709c21ecc084892700aa523c17780c3028e006c5a3813b179d006e3e086e3003608bc63741479b5e36a464f806b045e30fa047c68b0b9901c6b088053800a003c0388d9f00a61384140875280a70014007807100a6023c6cf84e11b5a051cb0f8db10502137c5a48465059a2f420a3cceb0502367c08484e10132236c4158b49124a2f42047c005001e01c46cf80531b6614cc04c88d92312023c6218533013223648c488d7230e1384084950700aa078c1778ca301861f0411a862b13ca08ba038c053033601c406384e1287624a4232947680e30694063405380a60a0403840a5862e1cccb704053814a01c42978509001e00140a38955082e1384084831f2dc21cec0298d24828f01c400289552e46224a052cd9300e301c429f91cb0ca618ac0a3800f2dd6310c0028d9f013213842a187b1169256840528ca2833700140164071801e051c6d9819b1b6200140078d9f0a86249c1778070833700140078d9f09c21d4c02a82e92a0a328a0c9cd2b0dc634b20c0c4f70d5904e6b0b813882fb08e416a417b96aa5d6458d417182120c7c24340df8482037a0b6c511028505ae2e6868b1bd201dc47d8fa7093e074a0acc10b0e764672029c0790c02513c29f976d05d20c843a686bd0d921e9c27e80531222055e1f085e505920b14127811482731c449e182e70492452207ac83912a228d204cc5430b4101b607781570ca6472a00ac0050045003e036800f11aa02640028023002a003c29884e108b6150c2ad88d92312215c46b91872a96249c17b82ef239e03d40f091c11815005600788d5001e473c00780152c2207dc0ac853103ee138422d85430ab623648c488d7230e552c49382ef2b9a04e414a4159801e14c4270845b0a86156c46b91872a9657341578294802b003c8e78015001e584429881f709c2116c2a1855b11b620ac46c918911ae461caa5892702120bbc09c8cc9029f2e4c09dc0812e1d04e629891c10f7e095409bc6eb0025005600783250f66001400a81c7046a0cac351891b25d90056b08853103ee138422d85430ab623648c488bd11ae461caa5892705de04dc6648c7b002a32b209bd1c118ee50dc66140e5aa361c54a2780e505aa188c1a586bd0b9901b6007800505862354b0891cf00d9037e18a817c81335844007401386521ecc124830b0392575c172967d0d9a004c156807522c901b62a18531124e01541778b0923822c1200ac6f92eb1003e0028137005a003c00a806d01be14c4270854308b6156c46e88210132587c0b6815908b614c4a9283b3189d026629884e10a86116c2ad88d92312215c04c892705ee0bbc3e08c6903c237da06fc06d0a62001401684e10a86005422d855b11b2462400780df2c3e01b4002802d001e005422d853109c2150c2ad88db1056053c22d853109c2150c2ad88dd1042235c8c382e92a0a552c0e695251819037e27085430a62037c4a282392eda04ea036c06d0a62001401684e10a86005422d855b11b620ac46e8821001e04e40acc53109c2150c22d855b11b2215c5fa816b16fd01b60368531000a00b42708543002a116c2ad88db10562374410800f0272056427f944f22c61b2416a81e482b3138422d85310a86156c46e882111b620ac09c8bf90a162dfa036c005005a0054007806d0a62138422d85430ab605c40ac416d8a6213842a1845b0ab6236442b8c1d1a1e05ae139892682b314c4270854308b6156c46c885717ea2dfc5d1863d015e0c342b1892680db0014016800f002a01b4353951b289e1bac315815882c70424835415989c2116c29885430ab6237441088db105604e43fb88d911562dfc5fb8ba3015e0b840848131081a1e143c4955501f21cc499c4139aa4a) (ReplayFast.packedGroup 6 0x17e064831b28524a04123405b80ce016c18d805f02ea0544299852f02625a5c6e8417589aa00142a3897110ca16f4237841a82a3135418d85472b2e1ffc16088390283114c07682cb02ed017e002805b00ce0c6c02f852f12be06fc0e6405f80b6019c002853d000e0c6c2a395a128ce157492780c311ae04042de91830006054402f8175008e0714188829b0281019e002827300b60c6c0d580670a5e06fc0e68b4f16aa2d44597867908be1ad20e6c5472b2e461c46b856108c211946b441bf8a8e16f419c80c30ce6052c8c3883911ae25442b0942916aa11946e541ab800a0c6c2a384d512ca464421a959708de07b2033c00504e61ec429e805b000e0c6c2a395a1249e519c2ae810111ae017c8c18047285655240a0872f16d1016e002921b0a7a15443938707064a016c19885510fbe1ecc00283ed0a5612bc47285bd08de5aac38f405b800a14f42a887b3000e151c02d853307da14ac23f8067232256842ae88d9231205d403595bd169e1bd45b44175928a2b8a02dc0050a7a15443d983ed0a5611fc033919100b614bc098895f1a6e118c6b6405b8636568402d924e80cf15443d9853d07da57742de833906f611bc34e86970956267409e80c12c6e019c1ca414f8da21b4c300806282670bc4b0d41318a6614bc6e440b981ee1402047c37b2c06265c1f24071abee01c2009c013011e04c463b95f718f614cc05c8c73018e0bda05cc01301721c1c63e808f026231dcafb8c7b0a8e279c0038af717f60644230858d18d904c6009813118e6004c27080b918e214bc063894518fa57346354131802604c463d80130a8e001c57b84bb17f504c600980b90e0e31f418f808f002231c43a5852f09da577c927828928cd02e60098c79017204c4639972305ed04c60098c79011e02e4afb8c7b094e235c8c384f70a662514635921b18fa0c7c0d595d3278902e60098c790a8e02e4639813118f614cc49382ef056504c6009972318fa246404740b9802631dc63c849d017231ec04e81f717f502e60098c7918ee13dc57b846528020b345c04085ab9a00da009c013029e02e400a813305d614f404281ff0a66138406389270132251418982ef11b232340df9189049211c41f687c12582593a05cc133093a005429e808503ee14cc05c81310a8e15744a288d7230e460c0ba40b985d60c8412480fb0e9e0b6400182ad096202e20bac2171919053e00996110267053c2a3801504e6021409984e109da07dc6548aff09763002099c5330a8e15744a288db105605d40fb95c50212031c07b8133161602045ca41758a8e14cc2ae88d7230e073418f93932a1a1c8c08082ad15f2321c25d8bfc810b151c13982eb199a02148c386cb19160c840ba414f829e14cc00a870703fe138408489452b9a321c08b8af920d61194834846f09f9053e00a870704e632dc14088d7230e04de36595cd191504c62c6827a80bb4f4cae9946680270054009805d2bee33242a3813119120924172813711ae0a5c655413786425374b088cca826314cc15b894480bb412c02e84a711ae151c098832104920b94a6e9611181a0c44155413180ba13dc29989450a8e2ff418885c519010176afb854700ba322c190824905ca584466694dd010b235c13a405da96a58446664013802a01740098b07198633242a38465097614cc2af8c0911ae23640fb95c5230e22f40638cab01ee550c6659451026e3222009c08503ee571427b854302e203dc2ae88d711b2236c8c39183118622f48c4882b2a8658040a781710212249c09882ef03b21bac3b8801329fa32ba0ecd19f0f7e32b20a7cc8b034a3202042c54709ee053c0e694b5010a0c8412482e529ba235c25385611612119466241cd9616303466384bb1999025e08484f7012d053e27b854702e225142ae808511ae236c8c3882b2436008ca8382ef029e17140e68ca8829f008c08484f7029e2c220e6c547013a171460041718a660aa2042cc8b17fa0274643405da9ea017448c8ccb063e2c1c66184650a761ec415b8cab0a5e25140b8924f28ce3224016810100bd0176a7a82b70a8e017414b856115fe1194654405d92321ec446b91870d9601742978caf19020b940e681fc80bb237446b82b712320214b91831f00ba00b2042cb0b181a331c5ca846503b101768c386cb0a761ec492794670202017402fc0c3064209240fe82ad0fce0b643aa84c32b9e49dc313805e80bb519c061924f0202409c29d87b1191a4f4c9c986730e460fb42a783c3288e577406d805d004e193404242f7ac2231f2178c0f72e3902d627d80b485cf13449ae842485b314a41f742c7919622e4440887f1fad0af65f48494857713d402742b38b8a31c2157c52f15fd0aae2e28cae855314bc656429d83ee2b8214ac52f16a90a061158cac84ff0a5c5a942798ce60ce213ac297195909ce29d93f084cf13d42794255ab7e53720b3d10902ce3d320f4c71b03d1021e0438f2e837b237c0c7c18f041616fc0de41b9a50a07720d8c25f04a906be0d88267035e06e479e4267a1c206b47bf425f84be0e9c0a3425f87420eb41d78f64836344a47ab81b121a909567bd8f7284a313bc2728db4824b24b42c39013024a3c62126c24d0c9105662a48158849b139cad6422f83621e1a10bc54f134908065cf8241175507d6172824928161844af485d50d21))) (q (ReplayFast.packedGroup 6 0x94623282510162119c6044251900250da126cb19048f14cc02a423191ae461caa18036806316f4018414f8d2a11c4118847f029d08ce0b0888684631d1c34a955308e20fb436986552afe100422042238c1a1a54a97421f86420ba4b43421d8e364da40a142198e0e0b0c584831b0212541c41a85532b9a21d44478b290e460a8a10bd0dd21b20eac79c42118a860a5c29786f9267a5d620b1d187230621349e281632851069629b81a483df16340f741e390e609320ecc4d504bd074e27a825083671ae432541a7a322484a0c8c01318e9007612b801c830f15340c840a1864e02820c1c52f076503fe2a782f8807f00fc07f417d8a5e061a00fc7b5003d05d616f85f282df058423790b0816b0044b7987cb0c9a181405a416582c20b7c84d414185be0062099c61d0d0221f448340d588ca108a028c5af00a1033e29f944f0c8e069a052c37b04ed025e390877c810b1b24a27406ba62e0354448402980520a3c7ae40298052509c84d40298366166c85e4025804a095c00e801500523fd202dc51101650096012801480b313841aa4025804a095c00e920500b2138401689bd086a0c7c02d919080b3009412b801d02fa01ac0128257003a481402c8533128a151c04b80851aa5025e4de80a4810b34e44808c2e80b314cc2a3855d11ae460c8c382390646031c02c972a80b711d402d406b804a57dc12b801d240a05bc0128257003a08e403586ef2bee4814042802d012e14bc6e897231b99025e08485470aba031c0f188d71ba2030c461847b095211c40e94085804a01ac2a395f704ae007404282970ac22d4c2308d6d0d2a0ce2042c2e504721bbc12490272bee481446b88db042220ac6fc8b7302662fe2035c257003a481403589bd019d01aeafb8257003a4814042852f09da01aa042cdcd1a6e52d46e8406b8a8e57dc11c83230aba251446b8d511aaa461c8c1972b012e01669e28699005a030c11195d0804b009400a4027863e138a012c1d9004e016401684e1021200940358533018e249c04c894505de235c46c803711864624ae687bf1b961bac0b2406b826213840638945010a37da012c059005a13840138257003a050429980c7124e02644a282ef11ae2364461918900d61efc375810902ea57343f48c4f004a1da20bad1cf185d050602c802d03b2009c08484e104ae00740ba852f12be11942b088d7230e1b2ca8681412b9a37420bac10909c2095c00e8323018e02644a288d71186050412495cd259a37441b48165a9fa1de43f44141a39e355202cc547204e07640138257003a1c1c00b8059026200dc18b81070d9625142b2883909aa050202cc5470a7a060c299817500b230bc611831f09da0a5c1f6854f28ce235ca3280c306f60e140b240598a66151c03584bb1e3a462402c8b2a82eb0c5c08389450aca11940ba4183830614bc4af8dd11a6e041c365928d230e19cc0f6c8d70672099c6b641838a7a07b46aa8183063e481c4c4867301860fb42a78339288e0596a62800302c907b608389450aca11944b741d983b200520b9c3ed02e60e0c2a7835d08a107661398027804e005207ec431045903562f184ce80e70cfcb0d402784ae00748e78026805706fc2de402787f2095c00e802709fe21cc07e824905ca0b5477281f503fa01cc10c916d042a0cfc9d084252582402c7be8fc101aa00ac56c85ed15ad03f601380cf90e60292013c257003a033c0d685052322185c0d6809300060fb42a7849d040645b47be83310a7a409c89395dd02e653140138385288e455c10e839f01f906b62de821f0671033e12b801d035a14f481383ed019e03440df8387079e1ec43da87b70002000c145846f2d665bdc38b41cd8a5e372a0dfc54f07da26ea0d6c257003a0b540d6822d262e573a0d6c67305aa06b421a84f709da4a340838d34835b16f4118406d9e9601b4321862f0ad5015e02b90fc82a34b341b440fd9efa437c8ab81ad1385022e1ae823280eb03f45974073849208643f340478116132a00ec04709c2150c24e8013002a0074175831b0212541c02a8835230e142446388d72dc212a42b0872306de114c0df8321049201cc15686910fd2406403a8489022a05445538de9089506fe27081090636015428496e10e4614bc2998015003a09cc7d781ab9ba25a6c69b415184920bacaea83212b8a575c044876881cb1ecc2a9844e803b00542708543093a0c6c084950700aa20d48c38509118e235cb7084a90ac21c8c1b7845301ca0c8412482e500e60ab43488285067e01d40008115003a0f341728249093a054405995c511de3e9c22541518a5a57140a840e5893a045c0724097812e17720c1cd4d08ca2ca2072c10909c21274072415182861e0c2c18f9680e703dc18d8543093a015408485090a025b841678723212a567c8b24067934e235a007c3f9001d011e023802c80b713540028547086a464420d85bc808f004c023805a80c70fb4238854f135601cc1c1805f80c653ba023c0052bee004c18d85472c22153c23883ed00be257c0ba924f28ce157408080c311ae16f433889a70006011c156853d0985017e00280072c2257dc18d85472b2e032441b91871072218446b895100be56842b0848b0a6611846268d6d04f24a0202fc0050a9e001c26a81ab00be0bac2c686730fa257444d592911e6a420c0c184d12b91) (q (ReplayFast.packedGroup 6 0x13842b088db10560424492800704222fda02ec05d000e01c45b9405d80ba114c00380530a7a004c5b98b6d0f62117c1f68b3b06c2022c01582c28117001c5aa801daa361bac00e405d80ba001c59580cb16a901760458025000e014c0098b7316da07dc1618af500ba2dc400882e903322b7405a809305cd017600384f72802236446d885710d21fdc56e805d023d022e270856111b222f4012800716e60a5447a817a8097071cae280bf046a07e4153804b030901be9fb82d080cf0b24193951f0115017e0b090b880bb228c4874059817e1994376400580261a541618005009f153cae880d1009d0156170866a809f26ac238853d07da27a4aee83830a56030423f805e8067201c0038b54803b03e402a40158a6615140c04013809e00cc353805d002a016418f801d002605c403389f7195a2304493904b195600b4600858d030e1184648406787f21a9c04a802d0a8e0a5c2a78066803b00cc027805d00b20c7c00a853d0a8e15dc41c89510fae19cc00e806f012200b406d85330ffe114c1f6854f13d25d8c03140db8aee461c0f6409181924ecc39185771072254418f87af2d1e091c0648577000e33d46e681ab2096313418681c5043d01be2bb918711ae151c14b4059800e01640098ccd100e32ba02cc015000e15dc8c388d7003a01bc67b8dd11182099c2998dcf1ade56842c6805880df151c003822b091600b421a858d108101760278033002a01bc18f809105860c7c4af805d12ca1634432409192be249a037c00716aa2dcc00e88071635013e00a95f7006700940278091002a00cc03780db19660c7c0098ca90a5e13b4403939328ce4f4c9278cc500a31c8c06186730202014206dc3f91952025618f87af0a8e14bc26b847b2726519c9e98fd70e720314099409180de013c0198015012202540118547063e05c429e84650abe235c8c3950d240e19cc4c480c307da153c15880bb288e000c13d84ad017357740608143262a3ecc198967b224d025600a853b0f620244019846500de013c00380b90a5e32941f6854f0a5611fc04a856109aa09ec15b83390b7a02d400892770bb6055417488f0812b0fb43d8853b11ae461c8c180bb278a50a426180948173119418f85470abe3cfc4c4920711ae1c8c04ac673230e543408080c3005a014629d87b107da153c19c83c3288e14acaee804d01b6004406080512bc502460198465077a01be0278033000e331c65784650a8e001c00981831729013e01980150192013cb4b93b30e4601bc297857710722544a1486730f5e461c46b883710c220cc064831b026233c4a7a8c49038a5d3c0208267041208fc6998d6903120c8419c82c5005a0ba49e78dc680df00cc02787ff08a6568426a857710722544b4b918711ae0c6c2a380ed09c20a5c20c8db6809f00cc003804f039a56840038176809f00cc16084650a8e02543b74033802a00cc157804f05862bfc2a783ed000e2c2c18f80130a8e201c27680f9052e2c249e9939328ce493c46c87b10a7619cc39180c3020222f41e1852b01b611e4a24404f855e001c0638b0a806700542a3831b017200cc58a93e50cf225449468839110a052c0618109058616f415d8b0c806702e400a80e50066257c0ad8b6b100e2d3a019c1f70586013c577830d038a04dc1f6853b0f621ebc18d8547169e13b414b89172a920cd4a33924f11ae00dc39186730186081c08082b101760f0c1908b35009a12b40378011012209540198216809f0c6c2a393e512a220e4442814b0186056c29782c30b7a21940278b2e82b7151c18d93e512a220e40a584c50452114c26a80c305860d3443240e58172039406381378a5e2d3a072c67903e502e600a8007163602e45b9880716a902e600380b905860a542a783ed000e14ec5aa87b10a8e13b407c829711b222f42958479057902e618d8007052a249a04ec7051631018658c8f1d15c10156297822b08f6135c2054021900e2ba2003d1cf11aa0074b08800700260154383802309c209342bb95a1230e14cc46b80211a1901560038013003a584402a853300c20b04ad084f71a15018602a8b15162e093404e829c80ab343458c82751a21001e00a8061000e008c07280b90a6604dc04c88db105613840848055128a2494ae68b82826f14cc00a805501322b2446d95c505ba20ac0ad40b9800e008c05c84e10a86042409b8835230e20ac46b89250ede157205cc007004613842a18b0915b6042418d95c505ba02e2072c061000e008cb0880e503f6083c371825f08ce32aa107c007004614cc02a86e3160d0396003802309c2005410780e508ca158446b88db230e20ac2bb8cc905c2056cae240e5998a03946f9420f800e008c5848b6f01cb0c6cae282e101ee379a030d61101ca1c1c011820f0a66018410c853309c2150c06a8467128a57345fe4219ac220264ae6823080c314cc10c853300aa02640308ade84330154582420f81ca1c1c01184e1041e0864232856111ae461c09bc577026d086610c80e4841f58446318cc5041e2daa072d61101ca097c12888c1100e2d4212fc8071182371a072d61104be09cc23280e519921ffc2978dcc81cb119400a853d2802236445e827501ca11e44998cac84eb1194444940084e7005429e8b6f0a8e039423c827f11b222f44998b5284bf33145b58df30636032427b813128cd) (ReplayFast.packedGroup 6 0x3e0018aa8800f07446134005861a4fe2001c013000e014c0018011000a14cc01b40058006004400780048023151c009800700a61b0400a802519ee307403882390a5e13b468a89450622171466b976d1a2500160018025000e005458d831f00e202740024003802200540128013003a00842a28533002a009406381f7005a00ac67884ed052e000c46b402b8a8a14cc00a802508ca02c42af8c1311ae13b40014021800e014c68780b10096307200ec0110a661ee400a8025000e014c2a38b1b162a2c3c18f80c709da4f4c0fb802d28ce19cc03083ed2a590046010801d002a00940088d0d19ea119427683bd005633fa008c00700a60fb4010801d002a14f401280130f620164b6b80390a9e5774295847f009e004402f82e92eda5bcc0cc838302e6184c05a803d0962013414883c1172d013e00a8025068200aa01cc545005a13840338015004a0a5c2b0846519e1008600e8015004a001c0298b0f16320c7c29784ed124e493ca3395df00a24e4a00ec015004a001c02980131636343c68a8cf708ca151c02c84ed02f20a5c66b8ba3059a200c68980a700220ba405981992d9a0b9a00ac021003a14cc0098015000e014c01bc0c7006d008600e8021002a003e009800700a6003c01bc02d0d2a013a007c013047201c4353800f0406001cb91809503565db46e64021803a005403880130472001440a972316525db45b74015802a007402e8021007213840fb800700a600b427a808b01da00dcb338338802b00e427081f7000e014c016805d0042007429e8025043a004c27a8015100e001c029806f05d2022c62480ed00ea2f5a045c533100e151423284bb0abe0294619406f800e014c4028c4b232206b47e9403980ba0c3c4038533004200742a2855d007223648c487bf0dfa1bcc03785450aba235c8c191870f5e003c18f93c52a1a50a4a888153018a040c2e3861b058d01be00e805d0a6615142ae806791ae461c494405d8042001c029853d004a017426a84e109ee13b40168067057e03b46e38011239602d43a5860506fe0ba4267959925ca175a033c00700a6138401684f509da0094009846500de019c29e805f1ada0fb423781ad0b7a3a4c1b081be80df138401681f709ea13b4033801305d227ac00380530a7a009410e891100de31345ed8d6d00eb06b4497406f85d2004405a819905ce2eda033c465000e014c27081f709da13dc01281a123223734b6b816f1009017e2a783ed064614f43d880112de614acaee857d0e961a841c181730dce573c05e821512c623cc199405d8042007402e802d0057151400380530a7a004c1f6800311ae0a5c133856108a611946e48d690f620d8401540038a9e001c02983ed0a7a461c15880bb278a54340018385095a030c05c405d818e0ef449481090a5e119441a882b124a2f5a010c02112ca017c4324021803a001c029801300ba201c1878b4f007218ac31d81190041017602e801d000e014c29e83ed00be000c033802d0a9e4654003805300de14bc4af8b4f165e004422f838304c901be18f85450f5e003c00982031fae493c9e994670c3a026c1f581050199019e00e80c7077a14bc03a405f800e014c1f6801d0a7a004c237836100be00b401584fb06f6149c20e405f803a001c0298013102a031c084852f12be4a3c9468b1f00221c8c33981990c0a554202ec01d004a001c029806700ba2da45b78b51166e14bc22f831f018e577c6708989249e0146028802c80bb019c282805d004a01bc297805f12bd01be00380530a7a0fb40338003003a5c8c016854f0a5611e4282805d0a8a00942ae88d9117a24cc5a9805f95d25b5c02f8ad080cf00742a2806716a214bc14b80c711ae0ac4016406780ba0074012800700a6004cb91802d071614f410183ed08de0d8478581ad0b7a0ce41bd802b044e1ec47458ecf15e63f4c85d405d804a001c029804b002500ce0b488fa803b001c029853d0026007402e82390066019c0ff814f100e001c4608dce80cf201c29984e10dc6019c00389451a71019e04c88db105613840098239000e5db4084892517ed017600e88070066019c18788070a66001c02980130a86138404c88d923121f04315811900b900ce019801c80cf07dc0038dcb0162313a02ec533000e372c06a8c4e803b001c02e801d00e202fc003805300e2019c1f684611b12114c00986952c4a00b411c976d1bf208446e84067800e01c4045401d80ba001c029853d0026019c229846508c237dc1f68d870f620d84015802d000e00746e54067800e019c03780bf9aaa001c0658dd080df001c029853d002601648e5862b0a8e0094b6b8007017e0a5c5ee8d3900de313a05fc00711ae23648c3885710d21b2c617811f1765019e00380670117022c6e8409182c23cba045c547000e060c5fc4067804a001c029801300b25b5c033802d01160044174951b0332184c05a89eb0dd6040408780931082030426880b317ba2f0c07b817d24d1022e003808b0a8e2fd40c18dca8117019c0168547000e10d40458dcf03062fda045c56111b61fdc41588d9117a001c02987b10a7a0b841668bdd01f21be4499866b026a1e1423c8bc302021c8c07f85bc80cf004c191800700a6127404580112eda0ba4b79857d03321d3410982c5049e019a045c4e10ac2236c4158109124a022c0038bdc8117)))) (q (q (ReplayFast.packedGroup 6 0x1f0c07c84f1106a20acb8e4035806e08242a687cf002205a40d881ad020e486441a8875118e0564161808d03da012401a4037841215343e79505059e14fca8d86eb006e00449f8803502d206c404f81ed09e2041c90c8073106a21d43fb822f054900dea8d853f2a0a0b3c11c832303260824afb87b1024e084c03c80e111e61e3c3cc8417007a1a3c0e680b32ad6144408992a7061603c4116931700d600dc036802d02f212440f941cd824e0c8c3d8813d29ca086c2eb830b01e208b47d9931700d6074c1f1802d039a12440bc40f1844203c42f3421385da5412104d61100ce05ce10480be82a7084c0b9809d002204141698107062e1534060808102a63ee2109d61100dd07d604f94b500cd07c608194b5021d02ae18b8879038602aa0ccc0090331079611b91d2807300e41304187861e48ac3e086f70a72061a0ebc1d705ba0b8405841d783ae03320b3c16726ba5b8a0efc0cd01f202f20ebc2e3021d045628982530229054e07c8152836f013c02986f700e906be3d787ad00dd054602480cc8137026c47e84b7072d026e47e809b074a0e347b7409b9eca0e6489c4029805210948e390830725025e93d89b2812b4e1c0f8892a80e7153418f96bd029101a619082e904921da40399094804f19b4a0c400b812a08e40048095004e02e411c83310016074403482d7036101a6034832304920544143406981720b8c04f4027804e08e40e84027846a08e40058331004e026c034809681370c1c3d887b71d565acc14340978136002c198828d0dd620340d88027046a03fc05c82390332025c388809d06221ef48658938812f1f3c04f81ed0bde44cc2da912a80d301a404f961f0662009c005809d027a05a429b80968137473c0334097846a03fc188832321363eec3e081d7127246248c3809700ce0a6c29a81b0812f511404b82c32a8606c2034c23501fe02e411c819900d2027418890a102d101a61988323017208e40cc85ef0ed608d40b484f12a364d4c0e7834b00d2019c0f2881f09fe4492034c0b9033217bc3b594b5225607d40d84027846a03fc11c81990c5606dc31d87cb0139002e198800a801b18ac013400b8472002411a800b2706503c11c800d004f03fc0cc81b70c76212404e400d801604c411a938326d2503c896903d04c645ea005c001047208d4005800d0022066405c80ff013a18ec89682d705c606c404f81fd0426025c00b81690e46019c01382c2801b513c005c239046a508400590270ae5002e11a942100160034a638068812b026c0d5809500c2584411e4163a6b6503c9ae8f93035d026e11d8214812b025419881ad00220644065816103aa18aca2781a105ba190404d853d043a426a04ac217012a08ec0d580cb035a00440c88161066208640d095f72dae026c16890bf015e060436481df02c6215210cc1ab019600440c8816127a2026c29e821d2899085e3538215801206b2107c13105ba02e20dbc18301fe18f40cc415d860e0004142401f8a7e472c32387c92bee1ec40ae80b3065a55ac7cb830b003e0ba4953415d8a7e472c32387c90f620cb4422815d05d253940db415d8a7e472c32387b1065a21140ae801f865a14fc3e491cb0b5e007c38e403d807a004490a811b0af10826008853f02060b74104803d11d2083c00a96d700be058410880c900c20854a828008842b0cc4b78800884233f6c1988fd88413020408182dd0a7e0054104420f807a4662104c1032dae017c0b0888a840f0904083831705a64864419886901f23ee404081a98a7e00543e486eb04d60c340634127836204c418b8241024e027429f810705a605a43e480f90dd6081c033963f273620cc41a886910ea09b414f81a90171081e29f864511a6150401684db122d049e0d88131024e05a2100d43d0ef507fe038805f286a01ba0a5d1870a1a052a001c003040107de001873483e7000c2e74035800600d20f6c0030c3107660018fec83a3000c12541cd800613e20dfc0032ea106d600189768363000c59141ad80062c0a0d5c003180906860018cbe8333000c5b041878006368a0c2c00314c9060e0018b408303000c642417d8006334a0bdc0031a4d05e60018d1a82ef000c6a34173800635220b8c0031a9505be0018d6682d3000c5a6415b800634c20aac003194d054e0018dc2829f000c6e24147800635c209bc003182d04ce0018ce48263000c589411f800633ba08cc00319f1043e0018d04820b000c68341038006342207fc00315d903b60018c2681cb000c62f40db800630ea06ac003188d03360018b9e8197000c5c640c780062dea062c003175503060018bec817f000c5f740bd80062f5205dc003179102e60018ad4816b000c5dd40b180062faa052c00308d5027e0018b62813b000c5b2409b8006326a04cc003196102560018cba8117000c65e4075800635fa038c0031b4d01be0018df080cf000c5b340618006330202fc00318c101760018d8080b3000c6ad4053800635f2028c0031665013e0018cdc809b000c649404b800630da023c0470d1a3f3a01cc7b50f6e011201bc3e505420f8a015c1b103b200ac0a383a5228900ae1d8913c804b03647f84019800621a442b8b1315da006456a402180062c4c4318b64803b000c0da401580060052004c003001100569de80088027000c41f40118006027a003c003000d) (q (ReplayFast.packedGroup 6 0x6b408081112a1a20e44a8942b033203ec05c809323ea00a40254001804200b401380670032003417283210492537449c804902d2027c00087b900320034172832104923fbc07f823b2bae59f40e4897d212a1d743aa8a19008a04f414c4001813e1ee400c800d05ca09240fe82b900020574143813d0e2e56c4027816880930c7c172832103320b54005867928564a344a7810110c23c840c4820b0386164c0fe4027a4360032010c0190042027cb918067004e235400940278042027cb91806702d21ecc2738019001a0b9419082490f72009c45d8939034a03dc9f18a1920ba45941568049009f3fbc07f4049844a56ba013c1090a96461c46182f3233a57fc0d640218212152c24e8019001a0b940b495cd00ce0c7ca8684e3106620e4391918912a21da49f186eb0042066424c806880430064b0f809d02d214dc9f295bd035a1a1407f400d83620034161889f004d003600687070041009e01387231f5e0032013c1b1021605a42a5919c8043027c013872303620c5c010809d020e05a4278808c804f003419281b10fbe154416181d9022e03a2006c0670042027400c81b1004e027c0b485372d3600b4083963f2c564a3441986732312012407f831127ea56f43e081830dd6003429e920500c501260d8963f10722544b4d802d0032009c04f816905d6153434281ad27ca066411d904b0506060c02591ed069202e40ce80931e85009ea5a81b0804306c401080192c3e07d2010c1b10032587c04f88d302d2168c1614019824e009c0d6805300ce008407f804f013e04c4024809d0dee071418687af063601440cc8321036a02e416f816104d20a4c0dc823f048a060c315863f0c620b6429e8471269a07a485880a7014a0064458884f10be06f2024c02101fe009c0288199009e027ca8d86eb003e0122010c05103325bac010805300ce01440cc8027035a24e48c1904b030650a433995110e46013c04f813105c25bac04e86f703c200b42a6893f117e461c11d831b02d219b40d1804b1d3a11cc0a64027824e01440cc8239009e027c190813100a654140339723005a016404e86f700ba03fc02d813f004e05a202ec26f1eb650742cb405b809e027c0988059013a1bdc05c81d502c2087433690c080b301440cc80b9047204c429f93bd27fe3f4c07f405380b60146027809f026205a41708051013a0c3c02940518262049c027809f02d21be4028806709e203e402c80ff00ba50ac4a687f7121e02e202ec321001602240d640598faa02e2028c051005a05a4027809f0262234c04e830f05c2014e85080b880a3013c04f813102d2127426c84ff01f2042481d906b043649e2027c16903a204c407c8127093200dcbb680ff013a002c05c820f06221bfc29b831b02c209c425a886d005a20b407d88b3009501360258093010d012e02880090096014405a809301020cc47a6404b816a01440498081009e01440f9804b00a602d416f80112bee06dc3368f588097013c29e805103e6004403680b50126020416e8059009a025411d8331009608740484059809e014405a8081012601b400881f30a7a5414360804b043a08ca027c099009a0c8c00580790332016402881f3002201d429c80770096071c8e7805d04fa014cbb6950502f202d41678081009e4e6a03bc1f3061e1eb40288323015e190403b976d2a0a05e405a82cf04820d14055885480ef1ee403b407580a2026400580790332016403a80370a7e5bac029804b015e01fa04cc0790332016402881f30192026411d80b500960584057830d038a028c0ed803510aa0c848c39677278a017204cc05100f2066402c8099009602bc0518075006e14fc03f8052814705acb08805c8133014406481f306365bac03a8539012a014c04c8179014604240a3921b03360172051c0531062051204cc1f3020e04349c88145028e017441a8551064a21d4100409580a203240f9831b2eda05e40838145106a21d406f80b4811303bc7ad404f809e03e40b7407f83e6095c02881d5016a4ffc0b082df139e420428893030102221a03bc051015e07cc12b805300ee06dc49f894110d621640a080b480ef0fe403a81f30c82061a01bc7b90d4e00d4a2782e90ca6191c044976d0d8e1e8438480770f8a1e9c09c865b281e1b241978659012a01fc01b8911013203ec05185e501360144025804f111a02d2051c0a30bcd02660ab84fc812b513c3dc86a7006a1af4bb6408d85b61bd404a878480f31a9c036c00900a1016eb08819880ab06b4004961100c25c8c04c854d063e1bdc065805500b624e449f91870fee052409082b102ea013202ac061035a016cb918099127224fc41580550562013202dd3e702a901260ea813101720b7c7e2816480830c740f587d8800f001c0be4037abee086c02d4035833200160a982090a9a57dc01b80350092001490c88332dd601b407f81ad008204c2036d6eb0a9a486441a88c7106e2084afb806d0266047c09b8159015e046444181ef03e501b6b75854d00da081c0aa406d8a9a0b4c1209219106a21d44198869020e010406f80d501f206a2002c1b102f606040be87c31066215cb75944f01da18ac0024049841200dc01a806d009206c2036c54d020e486441a887500da022c05880df021d01b62a69219106a21d40838d8d0e5e05440c84049830205dc062817d02b6) (ReplayFast.packedGroup 6 0x84020401b8012006a010c4730091007e020837b0a9e004403e813d131a258c2ac848108fe44842d9803f07be1f4c0188439104a1d8200dc07d0249005e03e804d00ae04f40958fc901b240aa00ac0150092584402084710a9e0dec19c858d0d2a23c402340158b7a0102002c049001a14fc3e48049006e0044a2785af0e3a1b7ca3d80210086006c00a87b9000a57dc00483210666007c01e87b10142075c34a86d303ce4a8c1108017010e040426a81670162065c413804a803701243dc8005003605ca025c0110276077c09a4043802a004402487b9000a513c0048321066614fc3e485af0f6257dc01e8037082e13fc0f1947b0e3a00ac02b86df218e4a8a002c0050091005629f8014801b000423880430002003402584730126004c0208055006e007c0eb8f4080ab000423884730082003402580132c22114c02a804f8196064407181aa809711cc006800100260104b0896eb0096018406581910052000c16e976d030201fc9cd404b80025844239809308e2004c0208453035e012c08180bf00de0c3c16e804f02e208ec0378013000201047a082e90cda014402f404b800211cc025405580aa07fa027c0c9020e0904102890a8097114c02a400d801a08e4bb6823908e6024c00080410a0a069c7a4400d800211c419182390d2a004c23980412c22024c033833300960034068821b03ca5afc0b6404b80ce0004239804108e21354025400d859e016435380350406013c859879b241e49ec02f8073020e05ec0ad817d001a018a02fc10300be053c031c6ff1ecd013e0278101253a01cc1b3805f1ec5013e7b68f2502120764083804f099e01ac79c40598a0a069c17681d71ea5012e02c8f7d23fe012a02fc14f001a01c202dc05f017e058408140558a9a010447f404b80aa016c025913a80ab3dc402a8f6880a701a4029806500c63d52034d1131ea201a488f40539e9e014c88a40858a2e14640424087a5160ad42ac4085a4c61322041c1f102f901fe07c81548013002c004407985c2009a036c2d305ba0312035d1df00d5019e219806680b33df47c080591ee1019e98b80fc8053022c0148190809b3c1c00040218dba0082018c60d00110086009871c80170004001c06d0016010c11d853d0042050c05380310192000c040816101ba206c8c393c52c22017a001c00b047601b40188067061e010c29e8021065e050c05b83310472031c0e280032c2202fa001c0c904ae1f0c17e88370006096412d88610fba57d47e540318476002c0368067061e010c29e8021065e050c053833104ae087411c8031018e071406481db10aa461cb3b93c5017d00c604082dd1e5e0134b5584750061008607b823b00da095c021853d043a019c187800b04725b342d9802100820cc403c81d705ba031c05e831b0192071429b86ff096a3c3c01682590e0e0bf405f407980823d72010c06d04ae08e42d996cd01ee010c23a80790662008203cc06d04ae019c00581d705ba0b4c05e80c5063614dc37f84b501f600b2010c13d004101de9f380bc80db004c033800b0476033409b81c506220324b0881030f8620dc430877306620cbc3ed817c80cf08ec02195f704720394060800b010214f40648013043a041416e8161061a019c05381430b660842033c0dd0ff65c6a021c06d0476002c00980c90086075c01b8077106e2084033808105ba0374057813680cf002c11d961100cd01de18d80130f86541c016870700ce0b74081406780fe031a021c013047601dc0af823900da002c198804300ce56d4b5596111e12020406380cd017e071418687c302d60bf441980c104ba096c29f91cb0c564fca033c0c90636004c7c68e39027a046c7e58f13023a02040a280c7019a034c41940438016032411d8239015e031c040961100be153447f806708065ab47ff8f1307a6010c8cc886680ef08e411d806d00160cc400980c900ee031c09b80812c220b7402f854d0f8623fc41b882110a603740e081bb080a17a40c4816310ce5aac83b4077801608ec0098331019201b411c80af00ee1c6c0bf8f9326d24a447818f8702523e3203bc06d015e002c11d80130662032411c807703ae00dc03c8f892d565844782808100ff02fc0b580c080f356d409e811b1f8e04a478740779fb656d47cd406d801608ec06d80bb030a0714040961100e21ebc18e80c90f86004c41988370266215cba7882110a6218416e8161061a0774121824501ba063c0e081bb2502164405680a9031a01b203ac0b1017e52d4062406d8cf61fb2025c3a9009501a61d5804a80cf115c0254065874a012a031c3a300950176272804a80b70e7402540598736012a02ac38f0095014e1d8804a809f17440274051a4a6025a027c06506f20652024c009000101163a0880a8083020c0254025a1d200947a040338032110c369402193ba0084b7a8f8c805700ac1f3804a805301540d0402782ee0b4c087402181b2035c784401987c2026c02540178dc200ca009c011000100361a4804a8003006400682e506420004005833280030084016802700ce006400b8199001a000400987b103fa070c2a682e5064219e49468101212a3c8439181890081005e00680190002004c3d881fd004200b406782d5289e15f42b8808501ce4ba41814001804200b4013806700320034172832100021d3c00b9165055a))) (q (q (ReplayFast.packedGroup 4 0x24c1b880090c0211b40d986b901d6006c19982ff0602144c3cb801f03f21a0c097401f827a048c02b8f19025a009200dc47f0f3a1e6400f86e904a64824234812328a9005e00a80490022000c00d80170c02181c3c9879909ba0c140e585fa803f42b4b3896430076050a00bc0490006005a00dc0110092000c19993a512a659c400bc00d0da9005600480490006076408b8015002e024c794401788e6167a00ac04903b2045c00b84730006183436986730c5600b402486a7006a0044b08801501ea05f4a29815a802f00b4004809300ba13f479240158206514c0a7400b80921a9c01a80110106000c0bb817b02e214e44688939230e1f0c0058180801f12740ec8117001e1d8c839400b8646071c13e40098012004404080050016008a009c079004e0b6c0be400b819a03040fd80bc8013002c00a8013002e002c00281f70cda002400d80210a09006e7fd80d92201005e005804109f6001426a80c30026075c04080cd018202f407c91b727ce00bc17a814b1271005627d80408017001404080c1002203340058015002e030c33480bf278a20cc8c48076802f0024020800b002a01f41bd8017003604bc15a80850246050a00bc0110b65002e0208049001611cc00b40158012010400a8021002d005600a804100fa007c00d929d011e) (ReplayFast.packedGroup 3 0x2c00880030012217200ac049001a012400180130da6183402081d9022e024c78f40138092000cbb6400b8092002c24c8011000a003e001801c8017004402486a7006a1ee400a801305da22b4007802d2096002c00b8029033a012400195a300e9005e008807b002b0124001801505060054024801706e2197438380090d4e00d400880030126006c00f82cf00421e7c26a805100be003403980330032041c7839317018a531c8434021803e1e6c02480030022005400b801b01261974028800d0055007e02480030022005400b801b01260dc435380350f7254143d0946d01e615f40cf8f33001a033403680528037)) (q (ReplayFast.packedGroup 2 0x1e7495181150089001e02480110016000c00b9089001a001c00c86d30c1a0024049804f020e3c7c06488f11e21006633980492c2200440058003002e42240df805b000e0024027963f019220dc4309281041a062c0634015809200dc0119611001600440018013002a19cc00b9089000e03d402d40178092) (ReplayFast.packedGroup 1 0x200140018011001e0122001c013002a153c0248003001a001c191869504465b2406888c90da61b4418281cf0b4e1804a828039066e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42652 : (runProg 6 (evenMask 217) (s42652,get4 s42652 0) p42652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h64 h72 h76 h79 h80 h84 h103 h106 h112 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R (R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80) u112 112)
  have u96 := (R (R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80) u112 112)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u96 (R u93 (R u78 Z1529 78) 93) 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have good : Claims4 f s42652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z7120,(R u1 Z3 1)⟩,⟨(R Z1147 u94 94),Z4407,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1936,(R Z5424 u106 106),Z1936,Z1936⟩,⟨Z2659,Z5968,Z2659,Z2659⟩⟩,⟨⟨(R u12 Z158 12),Z3595,(R Z7501 u24 24),(R u12 Z158 12)⟩,⟨Z1349,(R Z4659 u106 106),Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R Z5525 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2810 u39 39),Z6416,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z512,Z3820,(R Z7664 u24 24),Z512⟩,⟨(R u93 Z1490 93),(R Z4820 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5642,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2966,(R (R Z6712 u64 64) u128 128),Z2966,Z2966⟩⟩,⟨⟨(R Z931 u84 84),(R Z4039 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1801,(R Z5327 u84 84),Z1801,Z1801⟩,⟨(R u113 Z2514 113),(R Z5782 u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3073 u64 64),(R (R Z6873 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3395,Z7209,(R u65 Z30 65)⟩,⟨Z1186,Z4458,Z1186,Z1186⟩,⟨Z1972,Z5445,Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z6048,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3656,Z7525,(R u65 Z232 65)⟩,⟨Z1382,(R Z4694 u112 112),Z1382,Z1382⟩,⟨Z2198,Z5557,Z2198,Z2198⟩,⟨(R u103 Z2832 103),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z569 12),Z3852,Z7710,(R u12 Z569 12)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z4843 u72 72),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u109 Z2319 109),Z5670,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2998 u106 106),Z6768,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4268 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1829,(R Z5348 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2531 49),(R Z5807 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3100 u128 128),Z6952,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R (R Z7291 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),Z4507,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2021 103),Z5479,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2754,Z6152,Z2754,Z2754⟩⟩,⟨⟨(R Z296 u72 72),Z3715,(R (R Z7565 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1406,Z4728,Z1406,Z1406⟩,⟨Z2231,(R Z5580 u112 112),Z2231,Z2231⟩,⟨Z2873,Z6560,Z2873,Z2873⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3877,Z7743,(R u80 (R u78 Z712 78) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4871 u72 72) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2382,Z5696,Z2382,Z2382⟩,⟨Z3028,(R Z6818 u24 24),Z3028,Z3028⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4302 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1850,(R Z5380 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2577 49),(R (R Z5844 u106 106) u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3182 u64 64),(R (R Z7021 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,(R (R (R Z7342 u24 24) u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1322,(R Z4596 u106 106),Z1322,Z1322⟩,⟨Z2048,(R Z5502 u112 112),Z2048,Z2048⟩,⟨Z2778,(R (R Z6232 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3763,Z7618,(R (R Z378 u16 16) u24 24)⟩,⟨(R u12 Z1429 12),(R Z4800 u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u12 Z2249 12),Z5615,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2928 113),Z6644,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z894,(R Z3996 u72 72),Z7801,Z894⟩,⟨Z1751,(R (R Z4894 u72 72) u112 112),Z1751,Z1751⟩,⟨(R (R Z2460 u16 16) u64 64),Z5759,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3047,Z6840,Z3047,Z3047⟩⟩,⟨⟨(R Z1119 u24 24),Z4356,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1867,(R Z5404 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2615 113),Z5860,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R Z3261 u128 128),Z7088,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,Z7155,(R u1 Z18 1)⟩,⟨(R Z1169 u24 24),Z4414,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1945,Z5428,Z1945,Z1945⟩,⟨Z2666,Z5992,Z2666,Z2666⟩⟩,⟨⟨Z164,Z3632,(R (R (R Z7511 u24 24) u64 64) u128 128),Z164⟩,⟨(R Z1356 u94 94),(R Z4667 u106 106),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2150,Z5529,Z2150,Z2150⟩,⟨Z2817,Z6440,Z2817,Z2817⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3825,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1497 93),(R Z4824 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),(R Z5646 u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2973,Z6720,Z2973,Z2973⟩⟩,⟨⟨Z936,(R Z4043 u72 72),Z936,Z936⟩,⟨Z1815,(R (R Z5333 u84 84) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2518 113),Z5788,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3078 u64 64),Z6887,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3433,(R Z7227 u24 24),Z35⟩,⟨Z1195,Z4476,Z1195,Z1195⟩,⟨Z1976,Z5450,Z1976,Z1976⟩,⟨Z2731,Z6068,Z2731,Z2731⟩⟩,⟨⟨Z250,Z3671,Z7532,Z250⟩,⟨Z1388,(R Z4702 u112 112),Z1388,Z1388⟩,⟨Z2211,(R Z5568 u106 106),Z2211,Z2211⟩,⟨Z2841,Z6512,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z579 12),Z3857,Z7718,(R u12 Z579 12)⟩,⟨(R u93 Z1592 93),(R Z4847 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2325 109),Z5676,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3003,(R (R Z6778 u64 64) u128 128),Z3003,Z3003⟩⟩,⟨⟨Z992,(R Z4276 u84 84),Z992,Z992⟩,⟨Z1833,(R Z5357 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z5811,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3104 u128 128),Z6957,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z7310,(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),Z4556,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2025 103),(R Z5490 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2763,Z6172,Z2763,Z2763⟩⟩,⟨⟨(R u15 Z308 15),Z3724,(R Z7570 u24 24),(R u15 Z308 15)⟩,⟨Z1410,(R (R Z4785 u72 72) u84 84),Z1410,Z1410⟩,⟨Z2236,Z5584,Z2236,Z2236⟩,⟨Z2882,Z6584,Z2882,Z2882⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z3881,Z7754,(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1723,(R Z4875 u72 72),Z1723,Z1723⟩,⟨(R u45 Z2394 45),(R Z5700 u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3032,(R Z6822 u24 24),Z3032,Z3032⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4310 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1855,(R (R Z5385 u84 84) u112 112),Z1855,Z1855⟩,⟨(R u49 Z2587 49),(R Z5848 u106 106),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7041 u24 24),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R (R Z7376 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1329,(R Z4603 u112 112),Z1329,Z1329⟩,⟨(R Z2053 u39 39),Z5508,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2782,Z6256,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z421 1),Z3769,(R Z7635 u24 24),(R u1 Z421 1)⟩,⟨(R u96 Z1446 96),(R (R Z4806 u72 72) u106 106),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2253,Z5623,Z2253,Z2253⟩,⟨Z2942,Z6660,Z2942,Z2942⟩⟩,⟨⟨Z898,(R Z4012 u72 72),(R (R Z7811 u64 64) u128 128),Z898⟩,⟨Z1761,(R Z4898 u72 72),Z1761,Z1761⟩,⟨(R u49 Z2492 49),(R Z5770 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3051,(R (R Z6847 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z1125,Z4370,Z1125,Z1125⟩,⟨Z1871,(R (R Z5408 u84 84) u112 112),Z1871,Z1871⟩,⟨Z2628,(R Z5864 u112 112),Z2628,Z2628⟩,⟨Z3319,(R (R Z7094 u64 64) u128 128),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,Z7174,(R u65 Z22 65)⟩,⟨(R Z1173 u24 24),Z4420,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1949,Z5434,Z1949,Z1949⟩,⟨(R Z2676 u84 84),Z6008,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3639,Z7516,(R (R Z191 u76 76) u84 84)⟩,⟨Z1362,(R Z4675 u112 112),Z1362,Z1362⟩,⟨Z2157,(R Z5544 u106 106),Z2157,Z2157⟩,⟨(R u103 Z2821 103),(R Z6460 u24 24),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z558,Z3830,(R (R (R Z7687 u24 24) u64 64) u128 128),Z558⟩,⟨(R u29 Z1509 29),(R Z4832 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2304 45),Z5650,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2985,(R Z6736 u24 24),Z2985,Z2985⟩⟩,⟨⟨Z959,(R Z4048 u72 72),Z959,Z959⟩,⟨Z1821,(R Z5337 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2523 49),(R Z5799 u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3086,Z6903,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R (R (R Z7237 u24 24) u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1199,Z4490,Z1199,Z1199⟩,⟨(R u103 Z2009 103),Z5464,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2743,Z6084,Z2743,Z2743⟩⟩,⟨⟨(R Z269 u14 14),Z3690,(R (R Z7545 u64 64) u128 128),(R Z269 u14 14)⟩,⟨Z1394,(R Z4706 u112 112),Z1394,Z1394⟩,⟨Z2219,(R Z5572 u112 112),Z2219,Z2219⟩,⟨(R Z2863 u24 24),Z6528,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3861,(R (R Z7731 u64 64) u128 128),(R (R u12 Z586 12) u16 16)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z4862 u72 72),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u45 Z2331 45),(R (R Z5688 u106 106) u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3007,(R (R Z6805 u64 64) u128 128),Z3007,Z3007⟩⟩,⟨⟨Z999,(R (R Z4288 u84 84) u106 106),Z999,Z999⟩,⟨Z1837,(R Z5361 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z5815,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6974 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3510,Z7315,Z88⟩,⟨(R u93 Z1293 93),Z4568,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2029 103),(R Z5494 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2770,Z6196,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z345 103),Z3739,(R (R (R Z7577 u24 24) u64 64) u128 128),(R u103 Z345 103)⟩,⟨Z1415,(R (R (R Z4792 u72 72) u84 84) u106 106),Z1415,Z1415⟩,⟨Z2240,Z5592,Z2240,Z2240⟩,⟨(R Z2890 u128 128),Z6608,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3885,Z7771,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1729,(R (R Z4886 u72 72) u106 106),Z1729,Z1729⟩,⟨(R u109 Z2420 109),Z5705,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3037,Z6831,Z3037,Z3037⟩⟩,⟨⟨(R u93 Z1088 93),Z4322,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1859,(R Z5389 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2591 49),(R Z5852 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3228,(R Z7056 u24 24),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R (R Z7396 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1333,Z4612,Z1333,Z1333⟩,⟨(R u103 Z2059 103),(R Z5514 u106 106),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2786,Z6284,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z446 65),Z3782,(R (R (R Z7642 u24 24) u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u29 Z1469 29),(R Z4810 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2258 12),(R Z5634 u106 106),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2952,Z6676,Z2952,Z2952⟩⟩,⟨⟨Z906,(R (R Z4024 u72 72) u106 106),(R (R Z7826 u64 64) u128 128),Z906⟩,⟨(R Z1786 u39 39),(R Z4902 u72 72),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2506 113),(R Z5774 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3056,(R (R Z6855 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨Z1133,Z4384,Z1133,Z1133⟩,⟨(R u109 Z1906 109),(R Z5412 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2647,(R Z5868 u112 112),Z2647,Z2647⟩,⟨Z3327,(R Z7107 u24 24),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,Z7204,(R u65 Z26 65)⟩,⟨Z1179,(R Z4450 u112 112),Z1179,Z1179⟩,⟨Z1963,Z5439,Z1963,Z1963⟩,⟨(R Z2680 u84 84),Z6024,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3645,Z7520,(R u1 Z195 1)⟩,⟨Z1374,Z4687,Z1374,Z1374⟩,⟨Z2161,Z5553,Z2161,Z2161⟩,⟨Z2828,(R Z6476 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R Z562 u76 76),Z3847,(R (R Z7696 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u29 Z1566 29),(R Z4836 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2314 109),Z5666,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2994,(R Z6752 u24 24),Z2994,Z2994⟩⟩,⟨⟨Z980,(R Z4258 u84 84),Z980,Z980⟩,⟨Z1825,(R Z5343 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2527 49),Z5803,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3093,(R Z6947 u24 24),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R (R Z7271 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u96 Z1236 96),Z4498,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u103 Z2013 103),(R Z5474 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2748,Z6127,Z2748,Z2748⟩⟩,⟨⟨Z283,Z3703,(R (R Z7551 u64 64) u128 128),Z283⟩,⟨Z1401,Z4712,Z1401,Z1401⟩,⟨Z2224,Z5576,Z2224,Z2224⟩,⟨Z2867,Z6544,Z2867,Z2867⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3873,Z7735,(R (R u12 Z590 12) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4866 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2337 45),(R Z5692 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3016,Z6811,Z3016,Z3016⟩⟩,⟨⟨Z1009,(R (R Z4296 u84 84) u112 112),Z1009,Z1009⟩,⟨Z1846,(R Z5376 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2558 113),(R Z5840 u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3158,Z6987,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,(R Z7332 u24 24),(R u1 Z92 1)⟩,⟨Z1309,Z4584,Z1309,Z1309⟩,⟨Z2044,Z5498,Z2044,Z2044⟩,⟨Z2774,Z6216,Z2774,Z2774⟩⟩,⟨⟨Z360,Z3759,Z7590,Z360⟩,⟨Z1422,(R (R Z4796 u72 72) u84 84),Z1422,Z1422⟩,⟨Z2245,(R Z5610 u106 106),Z2245,Z2245⟩,⟨(R u49 Z2895 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z3988 u72 72) u84 84),(R (R Z7786 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R Z4890 u72 72),Z1735,Z1735⟩,⟨(R Z2456 u64 64),Z5755,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3043,Z6836,Z3043,Z3043⟩⟩,⟨⟨Z1114,Z4336,Z1114,Z1114⟩,⟨Z1863,(R (R Z5400 u84 84) u106 106),Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z5856 u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3237,(R Z7083 u24 24),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z7491,(R u65 Z130 65)⟩,⟨Z1342,(R Z4651 u106 106),Z1342,Z1342⟩,⟨Z2083,Z5518,Z2083,Z2083⟩,⟨Z2796,(R (R Z6400 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z475 12),Z3800,(R Z7654 u24 24),(R u12 Z475 12)⟩,⟨(R u29 Z1476 29),(R Z4814 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2262 12),(R Z5638 u112 112),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2962,Z6696,Z2962,Z2962⟩⟩,⟨⟨Z927,(R (R Z4030 u72 72) u112 112),(R (R Z7842 u64 64) u128 128),Z927⟩,⟨(R Z1791 u39 39),(R Z5321 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2510 113),Z5778,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3066,(R (R Z6862 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R Z1142 u94 94),(R Z4396 u106 106),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1924,(R Z5417 u84 84),Z1924,Z1924⟩,⟨Z2651,Z5872,Z2651,Z2651⟩,⟨Z3335,(R Z7112 u24 24),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,Z7122,(R u1 Z6 1)⟩,⟨Z1148,Z4408,Z1148,Z1148⟩,⟨Z1937,Z5425,Z1937,Z1937⟩,⟨Z2660,Z5980,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z159 12),Z3596,(R Z7503 u24 24),(R u12 Z159 12)⟩,⟨Z1353,(R Z4660 u106 106),Z1353,Z1353⟩,⟨(R u109 Z2128 109),Z5526,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2812 u39 39),Z6424,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3821,(R (R (R Z7666 u24 24) u64 64) u128 128),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1492 93),(R (R Z4821 u72 72) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5643 u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2967,Z6713,Z2967,Z2967⟩⟩,⟨⟨(R Z932 u84 84),(R Z4040 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1808 103),(R Z5328 u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2515 113),Z5783,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3074 u64 64),(R (R Z6877 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3397,Z7213,(R u65 Z31 65)⟩,⟨Z1187,Z4460,Z1187,Z1187⟩,⟨Z1973,(R Z5447 u106 106),Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z6052,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3665,Z7528,(R u65 Z233 65)⟩,⟨Z1383,(R Z4696 u112 112),Z1383,Z1383⟩,⟨Z2199,Z5558,Z2199,Z2199⟩,⟨(R u103 Z2833 103),Z6496,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z573 12),Z3854,(R (R Z7711 u64 64) u128 128),(R u12 Z573 12)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z4844 u72 72) u112 112),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u109 Z2320 109),Z5671,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2999,Z6771,Z2999,Z2999⟩⟩,⟨⟨(R Z986 u84 84),(R Z4273 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1830,(R Z5351 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2532 49),(R Z5808 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3101 u128 128),Z6953,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,Z7307,(R u65 Z65 65)⟩,⟨(R u29 Z1260 29),Z4508,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2022 103),Z5480,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2755,Z6160,Z2755,Z2755⟩⟩,⟨⟨Z300,Z3716,(R (R Z7566 u64 64) u128 128),Z300⟩,⟨Z1407,Z4731,Z1407,Z1407⟩,⟨Z2232,Z5581,Z2232,Z2232⟩,⟨Z2876,Z6564,Z2876,Z2876⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z3878,(R (R Z7747 u64 64) u128 128),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4872 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2383 45),Z5697,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3029,(R Z6819 u24 24),Z3029,Z3029⟩⟩,⟨⟨Z1042,(R Z4303 u84 84),Z1042,Z1042⟩,⟨Z1851,(R Z5381 u84 84),Z1851,Z1851⟩,⟨(R u49 Z2578 49),(R (R Z5845 u106 106) u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3183,(R (R Z7026 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3542,Z7345,(R u1 Z103 1)⟩,⟨Z1323,Z4600,Z1323,Z1323⟩,⟨Z2049,Z5504,Z2049,Z2049⟩,⟨Z2779,Z6244,Z2779,Z2779⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3764,(R (R Z7622 u64 64) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨(R u12 Z1433 12),(R Z4801 u72 72),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2250,(R Z5618 u106 106),Z2250,Z2250⟩,⟨(R u113 Z2933 113),Z6648,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z895,(R Z3998 u72 72),(R (R Z7802 u64 64) u128 128),Z895⟩,⟨Z1757,(R (R Z4895 u72 72) u112 112),Z1757,Z1757⟩,⟨(R (R Z2461 u16 16) u64 64),Z5760,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3048,Z6841,Z3048,Z3048⟩⟩,⟨⟨(R Z1121 u24 24),Z4364,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1868,(R Z5405 u84 84),Z1868,Z1868⟩,⟨(R u113 Z2616 113),Z5861,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3263,Z7089,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R (R Z7157 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R Z1170 u24 24),Z4415,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1946,Z5429,Z1946,Z1946⟩,⟨Z2668,Z5996,Z2668,Z2668⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3633,Z7512,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1358 u94 94),(R Z4668 u106 106),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2151,Z5530,Z2151,Z2151⟩,⟨Z2818,(R (R Z6448 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u12 Z522 12),Z3826,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R Z4825 u72 72),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u45 Z2299 45),Z5647,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2976,(R (R Z6730 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z941,(R Z4044 u72 72),Z941,Z941⟩,⟨Z1818,(R Z5334 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2519 113),(R Z5796 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3080,(R Z6889 u24 24),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,(R Z7230 u24 24),(R u1 Z36 1)⟩,⟨Z1196,Z4477,Z1196,Z1196⟩,⟨(R u103 Z2004 103),Z5451,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2734,Z6072,Z2734,Z2734⟩⟩,⟨⟨Z251,Z3672,Z7533,Z251⟩,⟨Z1390,(R Z4703 u112 112),Z1390,Z1390⟩,⟨Z2212,(R Z5569 u106 106),Z2212,Z2212⟩,⟨Z2843,Z6516,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z580 12),Z3858,(R (R Z7722 u64 64) u128 128),(R u12 Z580 12)⟩,⟨(R u93 Z1594 93),(R Z4848 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5677,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3004,Z6793,Z3004,Z3004⟩⟩,⟨⟨Z993,(R Z4277 u84 84),Z993,Z993⟩,⟨Z1834,(R (R Z5358 u84 84) u112 112),Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z5812,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3105,(R (R Z6958 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,Z7311,(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),(R Z4563 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2026 103),(R Z5491 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2764,Z6184,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z314 15),Z3733,(R Z7571 u24 24),(R u15 Z314 15)⟩,⟨Z1411,(R (R Z4787 u72 72) u84 84),Z1411,Z1411⟩,⟨Z2237,Z5585,Z2237,Z2237⟩,⟨Z2885,Z6592,Z2885,Z2885⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z3882,(R (R Z7758 u64 64) u128 128),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1724,(R (R Z4883 u72 72) u106 106),Z1724,Z1724⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5701 u112 112),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3033,(R Z6823 u24 24),Z3033,Z3033⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4312 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,(R Z5386 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2588 49),(R Z5849 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7042,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R (R Z7382 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1330,(R Z4604 u112 112),Z1330,Z1330⟩,⟨(R Z2054 u39 39),Z5509,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2783,Z6268,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z434 65),Z3771,(R Z7636 u24 24),(R u65 Z434 65)⟩,⟨(R u96 Z1452 96),(R Z4807 u72 72),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2254,Z5624,Z2254,Z2254⟩,⟨Z2946,Z6664,Z2946,Z2946⟩⟩,⟨⟨Z903,(R Z4013 u72 72),(R (R Z7816 u64 64) u128 128),Z903⟩,⟨(R Z1762 u106 106),(R Z4899 u72 72),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2499 49),(R Z5771 u106 106),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3052,Z6848,Z3052,Z3052⟩⟩,⟨⟨Z1127,Z4372,Z1127,Z1127⟩,⟨(R Z1894 u39 39),(R (R Z5409 u84 84) u112 112),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2641,(R Z5865 u112 112),Z2641,Z2641⟩,⟨Z3320,(R Z7095 u24 24),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R Z7176 u24 24),(R u65 Z23 65)⟩,⟨Z1175,Z4422,Z1175,Z1175⟩,⟨Z1950,(R Z5436 u106 106),Z1950,Z1950⟩,⟨(R Z2677 u84 84),Z6012,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3641,Z7517,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1368,(R Z4676 u112 112),Z1368,Z1368⟩,⟨Z2158,(R Z5546 u112 112),Z2158,Z2158⟩,⟨Z2822,(R Z6464 u24 24),Z2822,Z2822⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3832,Z7689,(R (R Z559 u76 76) u79 79)⟩,⟨Z1553,(R (R Z4833 u72 72) u112 112),Z1553,Z1553⟩,⟨(R u45 Z2306 45),Z5651,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2987,Z6737,Z2987,Z2987⟩⟩,⟨⟨Z960,(R Z4253 u84 84),Z960,Z960⟩,⟨Z1822,(R Z5338 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2524 49),(R Z5800 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3087,Z6918,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,Z7240,(R u1 Z41 1)⟩,⟨Z1200,(R Z4494 u112 112),Z1200,Z1200⟩,⟨(R u103 Z2010 103),(R Z5466 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2744,Z6092,Z2744,Z2744⟩⟩,⟨⟨Z270,Z3691,Z7546,Z270⟩,⟨Z1395,(R Z4707 u112 112),Z1395,Z1395⟩,⟨Z2220,Z5573,Z2220,Z2220⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6532 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3864,(R (R Z7732 u64 64) u128 128),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z4863 u72 72) u112 112),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u45 Z2332 45),(R Z5689 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3009,(R Z6806 u24 24),Z3009,Z3009⟩⟩,⟨⟨Z1003,(R Z4292 u84 84),Z1003,Z1003⟩,⟨Z1838,(R Z5362 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2555 113),Z5816,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6975 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3512,(R (R Z7319 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),Z4573,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2030,Z5495,Z2030,Z2030⟩,⟨Z2771,Z6200,Z2771,Z2771⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3741,Z7580,(R (R Z347 u72 72) u79 79)⟩,⟨(R u12 Z1416 12),(R (R Z4793 u72 72) u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2241,(R Z5593 u112 112),Z2241,Z2241⟩,⟨(R Z2891 u128 128),Z6616,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3886,(R (R Z7775 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1730,(R (R Z4887 u72 72) u106 106),Z1730,Z1730⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5706,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3038,Z6832,Z3038,Z3038⟩⟩,⟨⟨Z1091,Z4329,Z1091,Z1091⟩,⟨Z1860,(R (R Z5397 u84 84) u106 106),Z1860,Z1860⟩,⟨(R u113 Z2602 113),(R Z5853 u112 112),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3233 u64 64),Z7057,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R (R Z7397 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1335,Z4613,Z1335,Z1335⟩,⟨(R u103 Z2062 103),Z5515,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2787,Z6288,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z452 65),Z3793,(R Z7643 u24 24),(R u65 Z452 65)⟩,⟨(R u29 Z1470 29),(R Z4811 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2259,(R Z5635 u106 106),Z2259,Z2259⟩,⟨Z2953,Z6680,Z2953,Z2953⟩⟩,⟨⟨Z907,(R Z4027 u72 72),(R (R Z7831 u64 64) u128 128),Z907⟩,⟨(R Z1787 u39 39),(R Z4903 u72 72),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2507 113),Z5775,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3060,Z6856,Z3060,Z3060⟩⟩,⟨⟨Z1134,Z4385,Z1134,Z1134⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5413 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2648,Z5869,Z2648,Z2648⟩,⟨Z3328,(R Z7108 u24 24),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3392,Z7205,(R u65 Z27 65)⟩,⟨Z1180,(R Z4451 u112 112),Z1180,Z1180⟩,⟨Z1966,Z5441,Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3647,(R (R Z7521 u64 64) u128 128),(R u1 Z207 1)⟩,⟨Z1376,Z4688,Z1376,Z1376⟩,⟨Z2162,(R Z5554 u112 112),Z2162,Z2162⟩,⟨(R u103 Z2829 103),(R Z6480 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3848,(R (R Z7704 u64 64) u128 128),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z4837 u72 72),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2315 109),(R Z5667 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2995 u106 106),Z6756,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z982,(R Z4260 u84 84),Z982,Z982⟩,⟨Z1826,(R (R Z5345 u84 84) u106 106),Z1826,Z1826⟩,⟨(R u49 Z2528 49),Z5804,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3094,Z6948,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R (R Z7277 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u96 Z1242 96),Z4499,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u103 Z2015 103),(R Z5476 u112 112),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2749,Z6132,Z2749,Z2749⟩⟩,⟨⟨(R u78 Z290 78),Z3707,Z7555,(R u78 Z290 78)⟩,⟨Z1402,Z4716,Z1402,Z1402⟩,⟨Z2225,(R Z5577 u112 112),Z2225,Z2225⟩,⟨Z2869,Z6548,Z2869,Z2869⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3874,(R (R Z7740 u64 64) u128 128),(R (R u12 Z591 12) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4867 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2363 109),(R Z5693 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3018,Z6812,Z3018,Z3018⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4297 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1847,(R (R Z5377 u84 84) u112 112),Z1847,Z1847⟩,⟨Z2574,(R Z5841 u106 106),Z2574,Z2574⟩,⟨(R Z3179 u64 64),(R (R Z6991 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3533,(R Z7335 u24 24),(R u1 Z99 1)⟩,⟨Z1315,Z4587,Z1315,Z1315⟩,⟨Z2045,(R Z5499 u112 112),Z2045,Z2045⟩,⟨Z2775,Z6220,Z2775,Z2775⟩⟩,⟨⟨Z366,Z3760,(R (R Z7611 u64 64) u128 128),Z366⟩,⟨(R u12 Z1423 12),(R (R Z4797 u72 72) u84 84),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u12 Z2246 12),Z5611,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u49 Z2907 49),Z6632,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z3990 u72 72),(R (R Z7790 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R Z4891 u72 72),Z1736,Z1736⟩,⟨(R Z2457 u16 16),(R Z5756 u112 112),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3044,Z6837,Z3044,Z3044⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4343 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1864,(R (R Z5401 u84 84) u106 106),Z1864,Z1864⟩,⟨(R u113 Z2612 113),Z5857,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3258 u128 128),Z7084,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3591,Z7492,Z139⟩,⟨Z1343,(R Z4652 u106 106),Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z5519,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2802,(R Z6404 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R u78 Z491 78),Z3811,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u78 Z491 78)⟩,⟨(R u29 Z1477 29),(R Z4816 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2276,Z5639,Z2276,Z2276⟩,⟨Z2963,(R (R Z6700 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z928,(R (R Z4031 u72 72) u112 112),(R (R Z7847 u64 64) u128 128),Z928⟩,⟨(R u103 Z1796 103),(R (R Z5322 u84 84) u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2511 113),(R Z5779 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3067,Z6863,Z3067,Z3067⟩⟩,⟨⟨(R Z1143 u94 94),Z4400,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1925,Z5418,Z1925,Z1925⟩,⟨Z2652,Z5956,Z2652,Z2652⟩,⟨Z3337,(R Z7115 u24 24),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3353,(R (R Z7127 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z1160,Z4410,Z1160,Z1160⟩,⟨Z1940,(R Z5426 u112 112),Z1940,Z1940⟩,⟨Z2662,(R Z5984 u24 24),Z2662,Z2662⟩⟩,⟨⟨Z160,Z3613,(R Z7505 u24 24),Z160⟩,⟨(R Z1354 u94 94),(R Z4663 u106 106),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2133 u106 106),(R Z5527 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2815,Z6428,Z2815,Z2815⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3823,(R Z7667 u24 24),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1493 93),(R Z4822 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5644 u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z2968,Z6717,Z2968,Z2968⟩⟩,⟨⟨(R Z933 u84 84),(R Z4041 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1809 103),(R Z5330 u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2516 113),Z5784,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3075 u64 64),(R (R Z6882 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3399,(R (R Z7214 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1192,Z4464,Z1192,Z1192⟩,⟨Z1974,Z5448,Z1974,Z1974⟩,⟨(R u113 Z2719 113),(R Z6056 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3668,Z7529,(R Z244 u77 77)⟩,⟨Z1384,(R Z4699 u112 112),Z1384,Z1384⟩,⟨Z2205,(R Z5566 u106 106),Z2205,Z2205⟩,⟨Z2835,Z6500,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z574 12),Z3855,Z7712,(R u12 Z574 12)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z4845 u72 72),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 Z2322 109),(R Z5673 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3000,Z6772,Z3000,Z3000⟩⟩,⟨⟨Z988,(R Z4274 u84 84),Z988,Z988⟩,⟨Z1831,(R Z5353 u84 84),Z1831,Z1831⟩,⟨Z2548,(R Z5809 u112 112),Z2548,Z2548⟩,⟨Z3102,Z6955,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,(R Z7308 u24 24),(R u65 Z66 65)⟩,⟨(R u29 Z1261 29),Z4510,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2023 103),(R Z5488 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2757,Z6164,Z2757,Z2757⟩⟩,⟨⟨(R u15 Z302 15),Z3718,(R Z7567 u24 24),(R u15 Z302 15)⟩,⟨Z1408,Z4732,Z1408,Z1408⟩,⟨Z2234,Z5582,Z2234,Z2234⟩,⟨Z2878,(R (R Z6568 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z3879,Z7748,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4873 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2385 45),(R Z5698 u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3030,(R Z6820 u24 24),Z3030,Z3030⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4306 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,(R (R Z5383 u84 84) u106 106),Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R (R Z5846 u106 106) u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3201,(R (R Z7030 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3555,(R (R Z7352 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1327,(R Z4601 u112 112),Z1327,Z1327⟩,⟨Z2050,Z5505,Z2050,Z2050⟩,⟨Z2780,(R Z6248 u24 24),Z2780,Z2780⟩⟩,⟨⟨Z406,Z3765,(R (R Z7626 u64 64) u128 128),Z406⟩,⟨(R u96 Z1440 96),(R Z4803 u72 72),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u12 Z2251 12),(R Z5620 u112 112),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2934 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z896,(R Z4002 u72 72),Z7806,Z896⟩,⟨(R Z1759 u106 106),(R (R Z4896 u72 72) u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2490 49),(R Z5768 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3049,Z6842,Z3049,Z3049⟩⟩,⟨⟨Z1122,Z4368,Z1122,Z1122⟩,⟨Z1869,(R Z5406 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2617 113),Z5862,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3317,Z7091,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R (R Z7162 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z1171 u24 24),Z4416,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1947,Z5430,Z1947,Z1947⟩,⟨Z2671,Z6000,Z2671,Z2671⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3635,Z7513,(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1359 u94 94),(R Z4671 u106 106),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2152,Z5531,Z2152,Z2152⟩,⟨(R u103 Z2819 103),(R Z6452 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u15 Z531 15),Z3827,(R (R (R Z7684 u24 24) u64 64) u128 128),(R u15 Z531 15)⟩,⟨(R u29 Z1505 29),(R Z4828 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2302 45),Z5648,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2979,Z6732,Z2979,Z2979⟩⟩,⟨⟨Z942,(R Z4046 u72 72),Z942,Z942⟩,⟨Z1819,(R (R Z5335 u84 84) u112 112),Z1819,Z1819⟩,⟨(R u113 Z2521 113),(R (R Z5797 u106 106) u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3081,Z6890,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,(R Z7231 u24 24),(R u1 Z38 1)⟩,⟨Z1197,(R Z4487 u106 106),Z1197,Z1197⟩,⟨(R u103 Z2006 103),Z5452,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2736,Z6076,Z2736,Z2736⟩⟩,⟨⟨Z259,Z3675,Z7535,Z259⟩,⟨Z1391,(R Z4704 u112 112),Z1391,Z1391⟩,⟨Z2217,(R Z5570 u106 106),Z2217,Z2217⟩,⟨Z2846,Z6520,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z581 12),Z3859,(R (R Z7726 u64 64) u128 128),(R u12 Z581 12)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z4859 u72 72),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2329,Z5678,Z2329,Z2329⟩,⟨Z3005,(R Z6794 u24 24),Z3005,Z3005⟩⟩,⟨⟨Z997,(R Z4278 u84 84),Z997,Z997⟩,⟨Z1835,(R Z5359 u84 84),Z1835,Z1835⟩,⟨(R u113 Z2552 113),Z5813,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6959 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,Z7313,(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),(R Z4564 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2027 103),(R Z5492 u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2768,(R Z6188 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R Z323 u39 39),Z3735,(R Z7572 u24 24),(R Z323 u39 39)⟩,⟨Z1412,(R (R Z4789 u72 72) u84 84),Z1412,Z1412⟩,⟨Z2238,Z5586,Z2238,Z2238⟩,⟨(R Z2887 u128 128),Z6596,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z3883,(R (R Z7762 u64 64) u128 128),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1725,(R (R (R Z4884 u72 72) u106 106) u112 112),Z1725,Z1725⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5703,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3034,(R (R (R Z6828 u24 24) u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u93 Z1082 93),Z4313,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,(R Z5387 u84 84),Z1857,Z1857⟩,⟨(R u49 Z2589 49),(R Z5850 u106 106),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R Z3209 u94 94),Z7054,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,(R (R Z7391 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1331,Z4605,Z1331,Z1331⟩,⟨(R Z2055 u39 39),Z5511,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2784,Z6272,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R Z7637 u24 24),(R u65 Z440 65)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z4808 u72 72) u112 112),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u12 Z2255 12),(R Z5632 u106 106),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2947,Z6668,Z2947,Z2947⟩⟩,⟨⟨Z904,(R Z4016 u72 72),(R (R Z7822 u64 64) u128 128),Z904⟩,⟨(R Z1763 u106 106),(R Z4900 u72 72),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2503 49),(R Z5772 u106 106),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3054,Z6849,Z3054,Z3054⟩⟩,⟨⟨Z1128,Z4374,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5410 u84 84) u112 112),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2645,(R Z5866 u112 112),Z2645,Z2645⟩,⟨Z3325,Z7096,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,Z7180,(R u65 Z24 65)⟩,⟨Z1177,(R Z4442 u106 106),Z1177,Z1177⟩,⟨Z1951,Z5437,Z1951,Z1951⟩,⟨(R Z2678 u84 84),Z6016,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3642,Z7518,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1369,Z4680,Z1369,Z1369⟩,⟨Z2159,Z5549,Z2159,Z2159⟩,⟨(R u103 Z2823 103),(R Z6468 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3842,Z7691,(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1564 29),(R Z4834 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5652,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2990,Z6742,Z2990,Z2990⟩⟩,⟨⟨Z962,(R Z4254 u84 84),Z962,Z962⟩,⟨Z1823,(R Z5339 u84 84),Z1823,Z1823⟩,⟨(R u49 Z2525 49),(R Z5801 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3088,(R (R Z6931 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R (R Z7247 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u96 Z1229 96),(R Z4496 u112 112),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u103 Z2011 103),Z5467,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2745,(R (R Z6100 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u78 Z281 78),Z3697,Z7548,(R u78 Z281 78)⟩,⟨Z1396,(R Z4708 u112 112),Z1396,Z1396⟩,⟨Z2222,Z5574,Z2222,Z2222⟩,⟨(R (R Z2865 u24 24) u64 64),Z6535,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3866,Z7733,(R (R u12 Z588 12) u16 16)⟩,⟨Z1659,(R Z4864 u72 72),Z1659,Z1659⟩,⟨(R u45 Z2334 45),(R Z5690 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3011,Z6807,Z3011,Z3011⟩⟩,⟨⟨Z1004,(R (R Z4294 u84 84) u112 112),Z1004,Z1004⟩,⟨Z1839,(R Z5373 u84 84),Z1839,Z1839⟩,⟨(R u113 Z2556 113),(R (R Z5838 u106 106) u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3527,(R Z7320 u24 24),(R u1 Z90 1)⟩,⟨Z1304,Z4576,Z1304,Z1304⟩,⟨Z2041,Z5496,Z2041,Z2041⟩,⟨Z2772,Z6208,Z2772,Z2772⟩⟩,⟨⟨Z354,Z3756,Z7583,Z354⟩,⟨Z1417,(R (R (R Z4794 u72 72) u84 84) u112 112),Z1417,Z1417⟩,⟨Z2242,Z5595,Z2242,Z2242⟩,⟨(R Z2892 u128 128),Z6620,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3958,Z7776,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1733,(R (R Z4888 u72 72) u106 106),Z1733,Z1733⟩,⟨Z2440,Z5707,Z2440,Z2440⟩,⟨Z3041,Z6833,Z3041,Z3041⟩⟩,⟨⟨Z1095,Z4332,Z1095,Z1095⟩,⟨Z1861,(R (R (R Z5398 u84 84) u106 106) u112 112),Z1861,Z1861⟩,⟨(R u113 Z2603 113),(R Z5854 u112 112),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3234 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R Z7489 u24 24),(R u65 Z128 65)⟩,⟨Z1337,Z4616,Z1337,Z1337⟩,⟨Z2068,(R Z5516 u112 112),Z2068,Z2068⟩,⟨Z2789,(R (R Z6292 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R Z455 u77 77),Z3794,(R Z7646 u24 24),(R Z455 u77 77)⟩,⟨(R u29 Z1473 29),(R Z4812 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2260 12),(R Z5636 u106 106),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2958,(R (R Z6688 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z908,(R Z4028 u72 72),(R (R Z7836 u64 64) u128 128),Z908⟩,⟨(R Z1788 u39 39),(R Z5317 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2508 113),Z5776,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3061,Z6857,Z3061,Z3061⟩⟩,⟨⟨Z1137,Z4388,Z1137,Z1137⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5414 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2649,Z5870,Z2649,Z2649⟩,⟨Z3331,(R Z7110 u24 24),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3393,Z7206,(R u65 Z28 65)⟩,⟨Z1181,(R Z4452 u112 112),Z1181,Z1181⟩,⟨Z1969,Z5442,Z1969,Z1969⟩,⟨(R u49 Z2693 49),Z6032,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,Z7522,(R u65 Z221 65)⟩,⟨Z1380,Z4691,Z1380,Z1380⟩,⟨Z2189,Z5555,Z2189,Z2189⟩,⟨(R u103 Z2830 103),(R Z6484 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z567 12),Z3849,Z7705,(R u12 Z567 12)⟩,⟨(R u29 Z1568 29),(R Z4840 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2316 109),Z5668,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2996 u106 106),(R (R Z6763 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4264 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1827,(R Z5346 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2529 49),Z5805,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3098,Z6949,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R (R Z7286 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4502,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2016 103),Z5477,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2750,Z6144,Z2750,Z2750⟩⟩,⟨⟨(R u78 Z291 78),Z3708,(R (R Z7556 u64 64) u128 128),(R u78 Z291 78)⟩,⟨Z1403,Z4720,Z1403,Z1403⟩,⟨Z2229,(R Z5578 u112 112),Z2229,Z2229⟩,⟨Z2870,Z6552,Z2870,Z2870⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3875,Z7741,(R u80 (R u78 Z708 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4869 u72 72) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5694,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3023,Z6813,Z3023,Z3023⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4298 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1848,(R Z5378 u84 84),Z1848,Z1848⟩,⟨Z2575,(R Z5842 u106 106),Z2575,Z2575⟩,⟨(R Z3180 u64 64),Z7011,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,(R Z7336 u24 24),(R u1 Z100 1)⟩,⟨Z1316,Z4588,Z1316,Z1316⟩,⟨Z2046,(R Z5500 u112 112),Z2046,Z2046⟩,⟨Z2776,Z6224,Z2776,Z2776⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3761,Z7612,(R (R Z374 u16 16) u24 24)⟩,⟨(R u12 Z1427 12),(R (R Z4798 u72 72) u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2247,(R Z5612 u112 112),Z2247,Z2247⟩,⟨(R u113 Z2921 113),Z6636,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z3992 u72 72),(R (R Z7795 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R Z4892 u72 72),Z1737,Z1737⟩,⟨(R (R Z2458 u16 16) u64 64),Z5757,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3045,(R (R Z6838 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4350 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1865,(R (R Z5402 u84 84) u106 106),Z1865,Z1865⟩,⟨(R u113 Z2613 113),Z5858,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3259 u128 128),Z7085,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3593,Z7494,Z141⟩,⟨Z1347,(R (R Z4655 u106 106) u112 112),Z1347,Z1347⟩,⟨Z2107,Z5520,Z2107,Z2107⟩,⟨Z2805,Z6408,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z502 78),Z3813,(R Z7660 u24 24),(R u78 Z502 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4817 u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5640,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z2964,Z6704,Z2964,Z2964⟩⟩,⟨⟨Z929,(R (R Z4032 u72 72) u112 112),(R (R Z7848 u64 64) u128 128),Z929⟩,⟨(R u103 Z1797 103),(R Z5323 u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2512 113),(R Z5780 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3068,(R (R Z6868 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R Z1145 u94 94),(R Z4402 u112 112),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1930,Z5419,Z1930,Z1930⟩,⟨Z2653,Z5960,Z2653,Z2653⟩,⟨Z3339,(R (R (R Z7117 u24 24) u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3357,(R (R Z7151 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1167,Z4412,Z1167,Z1167⟩,⟨Z1943,Z5427,Z1943,Z1943⟩,⟨Z2665,Z5988,Z2665,Z2665⟩⟩,⟨⟨(R u12 Z161 12),Z3620,(R Z7506 u24 24),(R u12 Z161 12)⟩,⟨(R Z1355 u94 94),(R Z4664 u106 106),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2144,Z5528,Z2144,Z2144⟩,⟨(R u103 Z2816 103),Z6432,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3824,(R (R (R Z7672 u24 24) u64 64) u128 128),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1495 93),(R Z4823 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),(R Z5645 u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2970,(R Z6719 u24 24),Z2970,Z2970⟩⟩,⟨⟨Z934,(R Z4042 u72 72),Z934,Z934⟩,⟨(R u103 Z1810 103),(R Z5331 u84 84),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2517 113),Z5785,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3076,Z6884,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,(R Z7215 u24 24),(R u65 Z34 65)⟩,⟨Z1193,Z4468,Z1193,Z1193⟩,⟨Z1975,(R Z5449 u112 112),Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6060,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z3670,(R (R Z7530 u64 64) u128 128),Z247⟩,⟨Z1385,(R Z4700 u112 112),Z1385,Z1385⟩,⟨Z2209,(R (R Z5567 u106 106) u112 112),Z2209,Z2209⟩,⟨Z2840,Z6508,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z575 12),Z3856,(R (R Z7717 u64 64) u128 128),(R u12 Z575 12)⟩,⟨(R u93 Z1590 93),(R Z4846 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2323 109),(R Z5675 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3002,Z6773,Z3002,Z3002⟩⟩,⟨⟨Z991,(R Z4275 u84 84),Z991,Z991⟩,⟨Z1832,(R Z5354 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2549 113),(R Z5810 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3103 u128 128),Z6956,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,Z7309,(R u65 Z67 65)⟩,⟨Z1278,Z4512,Z1278,Z1278⟩,⟨(R u103 Z2024 103),(R (R Z5489 u106 106) u112 112),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2762,(R (R Z6168 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u15 Z305 15),Z3719,(R Z7568 u24 24),(R u15 Z305 15)⟩,⟨Z1409,(R (R Z4784 u72 72) u84 84),Z1409,Z1409⟩,⟨Z2235,Z5583,Z2235,Z2235⟩,⟨Z2879,Z6580,Z2879,Z2879⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z3880,(R (R Z7753 u64 64) u128 128),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1712,(R Z4874 u72 72),Z1712,Z1712⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z5699 u112 112),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3031,(R Z6821 u24 24),Z3031,Z3031⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4308 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R Z5384 u84 84),Z1854,Z1854⟩,⟨(R u49 Z2586 49),(R Z5847 u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7039,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,(R (R Z7369 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1328,(R Z4602 u112 112),Z1328,Z1328⟩,⟨(R Z2052 u39 39),Z5507,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2781,Z6252,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z408 1),Z3767,(R Z7633 u24 24),(R u1 Z408 1)⟩,⟨Z1443,(R Z4804 u72 72),Z1443,Z1443⟩,⟨(R u12 Z2252 12),Z5621,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2939 113),Z6656,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z897,(R Z4004 u72 72),(R (R Z7807 u64 64) u128 128),Z897⟩,⟨(R Z1760 u106 106),(R (R Z4897 u72 72) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2491 49),(R (R Z5769 u106 106) u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3050,Z6845,Z3050,Z3050⟩⟩,⟨⟨Z1124,Z4369,Z1124,Z1124⟩,⟨Z1870,(R Z5407 u84 84),Z1870,Z1870⟩,⟨Z2626,(R Z5863 u112 112),Z2626,Z2626⟩,⟨Z3318,Z7093,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R (R Z7166 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z1172 u24 24),Z4418,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1948,Z5433,Z1948,Z1948⟩,⟨Z2675,Z6004,Z2675,Z2675⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3637,Z7515,(R (R Z190 u72 72) u84 84)⟩,⟨Z1360,(R Z4672 u106 106),Z1360,Z1360⟩,⟨Z2156,Z5542,Z2156,Z2156⟩,⟨Z2820,(R Z6456 u24 24),Z2820,Z2820⟩⟩,⟨⟨Z554,Z3829,(R (R (R Z7686 u24 24) u64 64) u128 128),Z554⟩,⟨(R u29 Z1507 29),(R (R Z4831 u72 72) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2303 45),Z5649,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2983,Z6734,Z2983,Z2983⟩⟩,⟨⟨Z943,(R Z4047 u72 72),Z943,Z943⟩,⟨Z1820,(R Z5336 u84 84),Z1820,Z1820⟩,⟨Z2522,(R Z5798 u106 106),Z2522,Z2522⟩,⟨Z3082,(R (R Z6900 u64 64) u128 128),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3439,(R Z7235 u24 24),(R u1 Z39 1)⟩,⟨Z1198,Z4489,Z1198,Z1198⟩,⟨(R u103 Z2008 103),Z5453,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2742,Z6080,Z2742,Z2742⟩⟩,⟨⟨Z263,Z3689,(R (R Z7538 u64 64) u128 128),Z263⟩,⟨Z1393,(R Z4705 u112 112),Z1393,Z1393⟩,⟨Z2218,(R Z5571 u106 106),Z2218,Z2218⟩,⟨Z2852,Z6524,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z585 12),Z3860,(R (R Z7729 u64 64) u128 128),(R u12 Z585 12)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z4861 u72 72) u106 106),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u45 Z2330 45),Z5679,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3006,Z6795,Z3006,Z3006⟩⟩,⟨⟨Z998,(R Z4280 u84 84),Z998,Z998⟩,⟨Z1836,(R Z5360 u84 84),Z1836,Z1836⟩,⟨(R u113 Z2553 113),Z5814,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6970 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3509,Z7314,(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),Z4566,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2028 103),(R Z5493 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2769,Z6192,Z2769,Z2769⟩⟩,⟨⟨(R u103 Z342 103),Z3737,(R Z7576 u24 24),(R u103 Z342 103)⟩,⟨Z1413,(R (R Z4790 u72 72) u84 84),Z1413,Z1413⟩,⟨Z2239,Z5589,Z2239,Z2239⟩,⟨(R Z2888 u128 128),(R (R Z6600 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3884,Z7770,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1726,(R (R Z4885 u72 72) u106 106),Z1726,Z1726⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5704,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3035,Z6829,Z3035,Z3035⟩⟩,⟨⟨(R u93 Z1083 93),Z4316,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,(R Z5388 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2590 49),(R Z5851 u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3211,Z7055,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3570,(R (R Z7394 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1332,Z4608,Z1332,Z1332⟩,⟨(R u103 Z2057 103),Z5512,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2785,Z6276,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z441 65),Z3774,(R Z7641 u24 24),(R u65 Z441 65)⟩,⟨(R u29 Z1468 29),(R Z4809 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2257 12),(R (R Z5633 u106 106) u112 112),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2949,(R (R Z6672 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z905,(R (R Z4023 u72 72) u106 106),Z7824,Z905⟩,⟨Z1765,(R Z4901 u72 72),Z1765,Z1765⟩,⟨(R u49 Z2505 49),(R Z5773 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3055,Z6850,Z3055,Z3055⟩⟩,⟨⟨Z1131,Z4376,Z1131,Z1131⟩,⟨(R u109 Z1905 109),(R (R Z5411 u84 84) u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2646,(R Z5867 u112 112),Z2646,Z2646⟩,⟨Z3326,(R (R Z7106 u64 64) u128 128),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,Z7202,(R u65 Z25 65)⟩,⟨Z1178,(R Z4444 u106 106),Z1178,Z1178⟩,⟨Z1962,(R Z5438 u112 112),Z1962,Z1962⟩,⟨(R Z2679 u84 84),Z6020,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z194,Z3644,Z7519,Z194⟩,⟨Z1370,Z4684,Z1370,Z1370⟩,⟨Z2160,(R Z5552 u106 106),Z2160,Z2160⟩,⟨(R u103 Z2827 103),(R Z6472 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3843,Z7692,(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z4835 u72 72),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2313 109),Z5663,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2993 u106 106),(R (R Z6747 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z979,(R Z4256 u84 84),Z979,Z979⟩,⟨Z1824,(R Z5342 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2526 49),(R Z5802 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3092,Z6946,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,(R (R Z7264 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1231,Z4497,Z1231,Z1231⟩,⟨(R u103 Z2012 103),(R Z5468 u112 112),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2746,Z6120,Z2746,Z2746⟩⟩,⟨⟨(R u78 Z282 78),Z3699,Z7550,(R u78 Z282 78)⟩,⟨Z1400,Z4709,Z1400,Z1400⟩,⟨Z2223,Z5575,Z2223,Z2223⟩,⟨(R (R Z2866 u24 24) u64 64),Z6536,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z589 12),Z3868,Z7734,(R u12 Z589 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4865 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2335 45),(R Z5691 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3012,Z6810,Z3012,Z3012⟩⟩,⟨⟨Z1005,(R (R Z4295 u84 84) u112 112),Z1005,Z1005⟩,⟨Z1840,(R (R Z5375 u84 84) u106 106),Z1840,Z1840⟩,⟨(R u113 Z2557 113),(R Z5839 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6984,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3528,(R (R Z7331 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1307,Z4580,Z1307,Z1307⟩,⟨Z2043,Z5497,Z2043,Z2043⟩,⟨Z2773,Z6212,Z2773,Z2773⟩⟩,⟨⟨Z357,Z3758,(R (R Z7587 u64 64) u128 128),Z357⟩,⟨(R u12 Z1421 12),(R (R Z4795 u72 72) u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2243,Z5597,Z2243,Z2243⟩,⟨Z2893,Z6624,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z3986 u72 72) u84 84),(R (R Z7781 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,(R (R Z4889 u72 72) u112 112),Z1734,Z1734⟩,⟨Z2446,(R Z5754 u106 106),Z2446,Z2446⟩,⟨Z3042,Z6834,Z3042,Z3042⟩⟩,⟨⟨Z1101,Z4333,Z1101,Z1101⟩,⟨Z1862,(R (R Z5399 u84 84) u106 106),Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z5855 u112 112),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3235 u64 64),Z7082,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,Z7490,(R u65 Z129 65)⟩,⟨Z1341,Z4620,Z1341,Z1341⟩,⟨(R (R Z2082 u72 72) u112 112),Z5517,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2792,(R Z6356 u24 24),Z2792,Z2792⟩⟩,⟨⟨Z459,Z3799,(R (R (R Z7651 u24 24) u64 64) u128 128),Z459⟩,⟨(R u29 Z1474 29),(R Z4813 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2261 12),(R Z5637 u106 106),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2959,Z6692,Z2959,Z2959⟩⟩,⟨⟨Z926,(R (R Z4029 u72 72) u112 112),(R (R Z7841 u64 64) u128 128),Z926⟩,⟨Z1789,(R Z5318 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2509 113),Z5777,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3062,Z6858,Z3062,Z3062⟩⟩,⟨⟨Z1140,(R Z4393 u106 106),Z1140,Z1140⟩,⟨(R u109 Z1917 109),(R Z5416 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2650,Z5871,Z2650,Z2650⟩,⟨Z3333,(R Z7111 u24 24),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3394,Z7208,(R u65 Z29 65)⟩,⟨Z1184,Z4456,Z1184,Z1184⟩,⟨Z1971,Z5444,Z1971,Z1971⟩,⟨(R u113 Z2708 113),Z6036,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3651,Z7524,(R u65 Z226 65)⟩,⟨Z1381,Z4692,Z1381,Z1381⟩,⟨Z2197,Z5556,Z2197,Z2197⟩,⟨Z2831,(R Z6488 u24 24),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z568 12),Z3850,Z7706,(R u12 Z568 12)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z4842 u72 72) u106 106),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2318 109),Z5669,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2997 u106 106),(R Z6767 u24 24),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4266 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1828,(R (R Z5347 u84 84) u112 112),Z1828,Z1828⟩,⟨(R u49 Z2530 49),Z5806,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3099 u128 128),Z6950,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R (R Z7289 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1254,Z4506,Z1254,Z1254⟩,⟨(R u103 Z2019 103),Z5478,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2752,Z6148,Z2752,Z2752⟩⟩,⟨⟨(R u78 Z293 78),Z3710,(R (R Z7560 u64 64) u128 128),(R u78 Z293 78)⟩,⟨Z1404,Z4724,Z1404,Z1404⟩,⟨Z2230,(R Z5579 u112 112),Z2230,Z2230⟩,⟨Z2872,Z6556,Z2872,Z2872⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3876,Z7742,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4870 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5695,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3026,(R (R Z6817 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R Z1014 u24 24),(R Z4300 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1849,(R Z5379 u84 84),Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3181 u64 64),(R (R Z7015 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3538,(R Z7341 u24 24),(R u1 Z101 1)⟩,⟨Z1321,(R Z4595 u106 106),Z1321,Z1321⟩,⟨Z2047,(R Z5501 u112 112),Z2047,Z2047⟩,⟨Z2777,Z6228,Z2777,Z2777⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3762,(R (R Z7617 u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨Z1428,(R Z4799 u72 72),Z1428,Z1428⟩,⟨Z2248,Z5614,Z2248,Z2248⟩,⟨(R u113 Z2927 113),Z6640,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z883,(R Z3994 u72 72),Z7797,Z883⟩,⟨Z1750,(R Z4893 u72 72),Z1750,Z1750⟩,⟨(R (R Z2459 u16 16) u64 64),Z5758,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3046,Z6839,Z3046,Z3046⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4352 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1866,(R (R Z5403 u84 84) u112 112),Z1866,Z1866⟩,⟨(R u113 Z2614 113),Z5859,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R Z3260 u128 128),Z7086,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z153,Z3594,(R (R Z7500 u64 64) u128 128),Z153⟩,⟨Z1348,(R (R Z4656 u106 106) u112 112),Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z5523,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2809,Z6412,Z2809,Z2809⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3818,(R Z7661 u24 24),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1489 93),(R (R Z4819 u72 72) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5641,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z2965,(R (R Z6708 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z930 u84 84),(R Z4036 u72 72),(R (R Z7852 u64 64) u128 128),(R Z930 u84 84)⟩,⟨Z1799,(R Z5326 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2513 113),(R Z5781 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3072,Z6869,Z3072,Z3072⟩⟩,⟨⟨(R Z1146 u94 94),(R Z4404 u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1935,Z5422,Z1935,Z1935⟩,⟨Z2654,Z5964,Z2654,Z2654⟩,⟨Z3341,Z7118,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42652 ok42652)
