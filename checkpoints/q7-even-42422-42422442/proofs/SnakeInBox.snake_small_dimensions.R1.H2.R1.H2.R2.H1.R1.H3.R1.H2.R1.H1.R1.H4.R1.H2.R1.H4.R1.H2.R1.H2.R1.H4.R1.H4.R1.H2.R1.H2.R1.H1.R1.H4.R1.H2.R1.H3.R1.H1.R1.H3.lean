import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s39926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139544861982818492) (lf 16375832692) (lf 57349)) (node (lf 103914386137229) (lf 864776894858919964) (lf 1107986671322202144) (lf 103914386137229)) (node (lf 135801968418967) (lf 6346382606463792283672) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 1135023662652096552) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 79790579942186610048679940) (lf 3326245) (lf 8707655911099364409352) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 963864884029186092) (lf 8560118009296671146032) (lf 30239724216359)) (node (lf 4094009373) (lf 8265042148516679974936) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 7084369478396991160372) (lf 6510338079) (lf 6510338079))) (node (node (lf 26939175854093) (lf 3490133) (lf 6789077437138304417806) (lf 26939175854093)) (node (lf 130303739125925) (lf 954875282128011340) (lf 130303739125925) (lf 130303739125925)) (node (lf 7822338331541218279556) (lf 7379562406379015110684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 85221547401228) (lf 7449927719) (lf 7449927719))) (node (node (lf 47832447000599) (lf 98966985670672) (lf 6789194534027151147028) (lf 47832447000599)) (node (lf 105564995961004) (lf 95660598951952) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707800064226900869260) (lf 7822284265248361283614) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577299093589848621104) (lf 96767425511456) (lf 13577299093589848621104) (lf 13577299093589848621104)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 6789041405042750504968) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 783713201077731358) (lf 6789149506826970382372) (lf 999903581552459926)) (node (lf 35737953542185) (lf 7526983234382605828120) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951382) (lf 7527091331768779194412) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 5033517067) (lf 3457327) (lf 6051171644292049518604) (lf 5033517067)) (node (lf 8486322024707295297670) (lf 1008901980485607470) (lf 8781713125362212110384) (lf 8486322024707295297670)) (node (lf 4362592303) (lf 6715326497336932417564) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 7896125296833490157620) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44533509398537) (lf 3408225) (lf 1107963581577822222) (lf 44533509398537)) (node (lf 26941189316623) (lf 1008923970718318659) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259987013) (lf 8265105201110486532124) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 738675560435449868) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118209782210711) (lf 123151745310736) (lf 1062931982679539734) (lf 118209782210711)) (node (lf 29140480991253) (lf 954857684640038928) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879407022094) (lf 8265105202209998159902) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443662517) (lf 1044925283906158628) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074117765) (lf 3293453) (lf 8559964864919107715080) (lf 11074117765)) (node (lf 35736342732817) (lf 963877533244899358) (lf 108862657576996) (lf 35736342732817)) (node (lf 12953526425) (lf 7084324427007554584600) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 9298077842039919706156) (lf 1810587) (lf 1810587))) (node (node (lf 95118293049483) (lf 3277113) (lf 936825693675978764) (lf 95118293049483)) (node (lf 57727112224777) (lf 864791188308672547) (lf 129755526299716) (lf 57727112224777)) (node (lf 35737953509409) (lf 963856087935942684) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876163) (lf 7896125297933001785398) (lf 1876163) (lf 1876163))) (node (node (lf 1220629) (lf 3457393) (lf 9076590795872761413646) (lf 1220629)) (node (lf 131403519221927) (lf 900803493189845008) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455598217) (lf 7379472335485979164702) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 828747553117241358) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31337759285257) (lf 878301993096364056) (lf 114359276273686) (lf 31337759285257)) (node (lf 101716973625493) (lf 918833285130780688) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448785) (lf 963865983540641832) (lf 5436448785) (lf 5436448785)) (node (lf 2023655) (lf 936845487771353136) (lf 2023655) (lf 2023655)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 90169080578056) (lf 10134560903)) (node (lf 29140078370853) (lf 112161125400616) (lf 8707655927592038826022) (lf 29140078370853)) (node (lf 1548443) (lf 7527082313574408159256) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 7896026214343152943150) (lf 8389369933) (lf 8389369933))) (node (node (lf 25839664226311) (lf 3211591) (lf 107761535320076) (lf 25839664226311)) (node (lf 15772016811) (lf 954868679756505152) (lf 134156257230956) (lf 15772016811)) (node (lf 1630403) (lf 7822203199355556839452) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 9298113881832055013440) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516071190661) (lf 89620398407696) (lf 8707538824106122330132) (lf 99516071190661)) (node (lf 26941189333009) (lf 963856087935844368) (lf 26941189333009) (lf 26941189333009)) (node (lf 42336231399437) (lf 7084360459103108497438) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 1044920335634071572) (lf 16040911023) (lf 16040911023))) (node (node (lf 101165338624136) (lf 1134996726496591896) (lf 1044926379994693664) (lf 101165338624136)) (node (lf 65424767508519) (lf 1008911876090232848) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 900825483422728232) (lf 16309215443) (lf 16309215443)) (node (lf 135256306679992) (lf 936857584546742342) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1204357) (lf 16510730430) (lf 1108013062084804712) (lf 1204357)) (node (lf 990895282651873420) (lf 954852741669879836) (lf 936857579513495584) (lf 990895282651873420)) (node (lf 9076653869361651925158) (lf 7084252369413516525592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 6715398563727063498796) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 79791760605869320014209030) (lf 3408169) (lf 8560117987306438590472) (lf 79791760605869320014209030)) (node (lf 56628540153895) (lf 1135001672419213347) (lf 107763951239216) (lf 56628540153895)) (node (lf 12953559213) (lf 8265060162915189489688) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 8264961099116549947444) (lf 15101321431) (lf 15101321431))) (node (node (lf 44531361898505) (lf 3424599) (lf 9002686725987477143566) (lf 44531361898505)) (node (lf 103915728511117) (lf 1008918473160097859) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 8265006121918684200988) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 698134917183275016) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832447049751) (lf 105564055535632) (lf 8560172037099036901396) (lf 47832447049751)) (node (lf 12886352044) (lf 109955994943504) (lf 12886352044) (lf 12886352044)) (node (lf 7449747527) (lf 7527172388865490616350) (lf 7449747527) (lf 7449747527)) (node (lf 16443662515) (lf 108862053597216) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 8781289765007005958152) (lf 2483101701)) (node (lf 18144022470673) (lf 878301993499017246) (lf 8707610890496253411364) (lf 18144022470673)) (node (lf 11511025036863824265240) (lf 9297870665461944008728) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778333) (lf 7379562415175108132908) (lf 778333) (lf 778333))) (node (node (lf 13624270987) (lf 3391797) (lf 8707502790911056789516) (lf 13624270987)) (node (lf 57727112241189) (lf 1135014320159031342) (lf 8560181064089500958776) (lf 57727112241189)) (node (lf 4228243487) (lf 7822131141761518780444) (lf 4228243487) (lf 4228243487)) (node (lf 15101313232) (lf 9298113875234985246772) (lf 15101313232) (lf 15101313232))) (node (node (lf 82209907429036952849072140) (lf 3514795) (lf 7305649321597894688782) (lf 82209907429036952849072140)) (node (lf 34637770711055) (lf 1135024766928781398) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259986953) (lf 783713199668396062) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 891797947766325260) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026202252887867526) (lf 138551552344080) (lf 8560027923010472411158) (lf 7896026202252887867526)) (node (lf 64325255864357) (lf 810743593928343568) (lf 64325255864357) (lf 64325255864357)) (node (lf 663629) (lf 864785690750451752) (lf 663629) (lf 663629)) (node (lf 16443547861) (lf 828753601303609382) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221798021) (lf 3440913) (lf 828737101985218568) (lf 13221798021)) (node (lf 53328528744465) (lf 1134996726899245086) (lf 129753378816036) (lf 53328528744465)) (node (lf 499755) (lf 8264916047727113371672) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 9298122878036193493036) (lf 1728715) (lf 1728715))) (node (node (lf 112710479093893) (lf 3506491) (lf 1071933684510359564) (lf 112710479093893)) (node (lf 57728185999369) (lf 954863182198366262) (lf 114362497499206) (lf 57728185999369)) (node (lf 106115557171377) (lf 6641602571436743295004) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892547) (lf 9298167919530025418806) (lf 1892547) (lf 1892547))) (node (node (lf 29139004497941) (lf 3342711) (lf 107761669537806) (lf 29139004497941)) (node (lf 131403384938639) (lf 1008889885857349648) (lf 131403384938639) (lf 131403384938639)) (node (lf 936859236700815496) (lf 8264916051025648255006) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 936833944174329870) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330428900450345598996) (lf 900827138058944536) (lf 747687700647411744) (lf 10330428900450345598996)) (node (lf 134702859460773) (lf 1135006070465789968) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085556937) (lf 864790088797028392) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 891813891691561016) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 6494001586253917896712) (lf 11208351879)) (node (lf 88255274414894044227608610) (lf 123151745310760) (lf 8560118003799113007142) (lf 88255274414894044227608610)) (node (lf 1466539) (lf 7084369463003828371480) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 7822284274044454305838) (lf 15101305037) (lf 15101305037))) (node (node (lf 3154370575) (lf 3440973) (lf 8707754992490189996044) (lf 3154370575)) (node (lf 59926672416805) (lf 963877535526600768) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734412161093) (lf 6715425576528734748700) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 9298077857433082495048) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108525670533) (lf 85766403489808) (lf 792714901499150356) (lf 117108525670533)) (node (lf 3288719377) (lf 774706000279355408) (lf 3288719377) (lf 3288719377)) (node (lf 100344237589254090412032012) (lf 7896017198347805163550) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944145) (lf 747680004065943574) (lf 7449944145) (lf 7449944145))) (node (node (lf 221203) (lf 878288799225069596) (lf 882802288551657504) (lf 221203)) (node (lf 93696104730989123407855654) (lf 954875276826345488) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158293) (lf 1008911876090232872) (lf 64327135158293) (lf 64327135158293)) (node (lf 16376463544) (lf 1071965573368102982) (lf 16376463544) (lf 16376463544))))) (node (node (node (node (lf 1204359) (lf 1024097) (lf 6789032397843495747592) (lf 1204359)) (node (lf 86440483642843358226989070) (lf 1008892084880957468) (lf 1044949469739221024) (lf 86440483642843358226989070)) (node (lf 9076653868811560468630) (lf 7895909108658213191704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617996332616565440534) (lf 9297942734051098345516) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 83572078723204) (lf 3375405) (lf 114358336749576) (lf 83572078723204)) (node (lf 88859811084653856798556166) (lf 864786796906020910) (lf 114361021104176) (lf 88859811084653856798556166)) (node (lf 12685058205) (lf 9298113859841822457880) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 7822284277342989189172) (lf 14967038111) (lf 14967038111))) (node (node (lf 18143082815497) (lf 3359067) (lf 828740400520101902) (lf 18143082815497)) (node (lf 130303739076749) (lf 1135019264605519939) (lf 130303739076749) (lf 130303739076749)) (node (lf 127008023044231) (lf 9298059818845317169180) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 792718755695558664) (lf 16577847527) (lf 16577847527))) (node (node (lf 87421443301511) (lf 112163272884240) (lf 9003074038853966594068) (lf 87421443301511)) (node (lf 12148170899) (lf 123151745089552) (lf 12148170899) (lf 12148170899)) (node (lf 5033746447) (lf 9298059819944828796958) (lf 5033746447) (lf 5033746447)) (node (lf 1108019665060905138) (lf 127553751547936) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 81372987424776) (lf 2483200005)) (node (lf 35736342749209) (lf 900809546275553310) (lf 8560081973902582349860) (lf 35736342749209)) (node (lf 101717107974297) (lf 864774695634141208) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 8265006130714777223212) (lf 778315) (lf 778315))) (node (node (lf 24740957888523) (lf 3522869) (lf 81373255860236) (lf 24740957888523)) (node (lf 31338833174537) (lf 918833290969448500) (lf 130854232637496) (lf 31338833174537)) (node (lf 1581247) (lf 774704900767809564) (lf 1581247) (lf 1581247)) (node (lf 827459) (lf 7527136373262611120182) (lf 827459) (lf 827459))) (node (node (lf 5570224147) (lf 3211625) (lf 6494001589552452780046) (lf 5570224147)) (node (lf 91277957880799342247591950) (lf 702645106632753168) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874249) (lf 900806791724859422) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071986469458493610) (lf 1044920335097200652) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 18143619768341) (lf 711652308504789016) (lf 7674638250666331865110) (lf 18143619768341)) (node (lf 93091568025198314593337364) (lf 918829986595848208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436416017) (lf 963864884028997672) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 11141341222) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617319431) (lf 3358995) (lf 9127067656) (lf 2617319431)) (node (lf 303139) (lf 107213926793256) (lf 8707908128071660404772) (lf 303139)) (node (lf 516123) (lf 7084333434206809341976) (lf 516123) (lf 516123)) (node (lf 1810525) (lf 7527082325669036064814) (lf 1810525) (lf 1810525))) (node (node (lf 918820095354028164) (lf 3440961) (lf 6494001588452941152268) (lf 918820095354028164)) (node (lf 3154485291) (lf 1008913531129298998) (lf 129755660517446) (lf 3154485291)) (node (lf 106115624304816) (lf 7822194192156302082076) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925283) (lf 8265042170506912530496) (lf 1925283) (lf 1925283))) (node (node (lf 86321931657363) (lf 3375485) (lf 8781587005880947834894) (lf 86321931657363)) (node (lf 8781505959783715651726) (lf 774704900767711248) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044949476249731208) (lf 7084333437505344225310) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1067481769849749676) (lf 1071941932995690510) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094462613) (lf 954852741401444376) (lf 11006148640) (lf 101715094462613)) (node (lf 9002857885867424759972) (lf 954863182198259728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034097864) (lf 1008905279020367912) (lf 15034097864) (lf 15034097864)) (node (lf 16577781975) (lf 1044936279022436408) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 8560036922513145774088) (lf 13356032135)) (node (lf 125906229502117) (lf 783720904101576748) (lf 114360350015526) (lf 125906229502117)) (node (lf 1548349) (lf 8264961083723387158552) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 9298059828740921819182) (lf 16980353237) (lf 16980353237))) (node (node (lf 783713206178758790) (lf 3359055) (lf 127552744914956) (lf 783713206178758790)) (node (lf 90673421238059478307651620) (lf 1135012667535654947) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 117111747322053) (lf 8264952078723155656732) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 7896161338824648720460) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230220957885309074) (lf 107212987154448) (lf 1098959680723746836) (lf 7822230220957885309074)) (node (lf 35737416605713) (lf 864777994168942608) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082829) (lf 7379517371482252951582) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449747505) (lf 891797948437413910) (lf 7449747505) (lf 7449747505))) (node (node (lf 1269899) (lf 878296495806578716) (lf 1044931877552914464) (lf 1269899)) (node (lf 93696104730988573316399126) (lf 963886874261880848) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544308438262509879316) (lf 963880277192015912) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072701) (lf 1044949473161969744) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335435) (lf 3162371) (lf 639585916024897544) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 1135014318951071772) (lf 16375513120) (lf 86441664369572064459407374)) (node (lf 31339772813337) (lf 6420178589958019465240) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164759) (lf 7822230229749414133804) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 109961364447366) (lf 3506477) (lf 134149546344456) (lf 109961364447366)) (node (lf 819750800901554310) (lf 900815587818102830) (lf 134152230699056) (lf 819750800901554310)) (node (lf 16980091037) (lf 711654505716105244) (lf 16980091037) (lf 16980091037)) (node (lf 6510321745) (lf 7527172400960118521908) (lf 6510321745) (lf 6510321745))) (node (node (lf 44532435656717) (lf 3490139) (lf 1044913185855111182) (lf 44532435656717)) (node (lf 8707709976289488486540) (lf 1008922877850550356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8486466154191170060422) (lf 9298077833243826683932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1071941932593037320) (lf 16577781927) (lf 16577781927))) (node (node (lf 118207768879239) (lf 117658683621392) (lf 828744798566613014) (lf 118207768879239)) (node (lf 8929043885775664726162) (lf 819749693805658128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920488879407054918) (lf 9298077834343338311710) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13724936101522781667380) (lf 828752501791981604) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 6051207670890045292552) (lf 10000343173)) (node (lf 53330676293663) (lf 954849988058832926) (lf 101166076067876) (lf 53330676293663)) (node (lf 12416639129) (lf 963853888912687128) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608356753915930) (lf 9298059827641410191404) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42334217707533) (lf 3473719) (lf 738667307118886924) (lf 42334217707533)) (node (lf 26940786647049) (lf 1008913530995081268) (lf 108864805060676) (lf 26940786647049)) (node (lf 12819226783) (lf 864776894657396764) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 9298023804341949300790) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013723795) (lf 3244397) (lf 7674638246268285353998) (lf 12013723795)) (node (lf 97318524510351) (lf 783709901133381648) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 1008893184392364062) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 85221680873486) (lf 7315497005) (lf 7315497005))) (node (node (lf 31338296188951) (lf 774708756306296856) (lf 8707691947592964833302) (lf 31338296188951)) (node (lf 99517816152213) (lf 1135002771930857488) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 819750793317302312) (lf 5436448841) (lf 5436448841)) (node (lf 1684411688424226870) (lf 828759098861748272) (lf 1684411688424226870) (lf 1684411688424226870)))) (node (node (node (lf 2617434119) (lf 3473689) (lf 6125057697579801018376) (lf 2617434119)) (node (lf 1368227) (lf 98966985670696) (lf 7231916401692590342182) (lf 1368227)) (node (lf 94905178124558540946620442) (lf 9297942723055982067736) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 9297969756748374245422) (lf 6510321693) (lf 6510321693))) (node (node (lf 918828892453707908) (lf 3195205) (lf 8560081960708442816524) (lf 918828892453707908)) (node (lf 11745468587) (lf 918839888039215168) (lf 129756331606096) (lf 11745468587)) (node (lf 581699) (lf 6641611578635998052380) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 8265060184905422045248) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670547) (lf 3473789) (lf 130851414065166) (lf 117108525670547)) (node (lf 35737416622125) (lf 864776894657298448) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772262603) (lf 7895990176750040891422) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 792718756500865044) (lf 1957999) (lf 1957999))) (node (node (lf 84122707067016) (lf 963877532842246168) (lf 828753594659684384) (lf 84122707067016)) (node (lf 9002857885867424645268) (lf 900825483422728208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151123) (lf 954863182198259752) (lf 5839151123) (lf 5839151123)) (node (lf 16577896633) (lf 13153894427) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 22541129293829) (lf 3195173) (lf 7231916385199915925512) (lf 22541129293829)) (node (lf 1026915284114751620) (lf 864785690951942188) (lf 8707908129171172032550) (lf 1026915284114751620)) (node (lf 8389140541) (lf 7822284261949826400280) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 9298077843139431333934) (lf 16980353181) (lf 16980353181))) (node (node (lf 95668115988614) (lf 3375445) (lf 675618011578810382) (lf 95668115988614)) (node (lf 97318390292645) (lf 918844280247222307) (lf 97318390292645) (lf 97318390292645)) (node (lf 125907571875973) (lf 7822239228152575868956) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 9298122895628379537484) (lf 15369543845) (lf 15369543845))) (node (node (lf 1237015) (lf 94562496643088) (lf 8707601874500905631764) (lf 1237015)) (node (lf 4362477609) (lf 963857187447488528) (lf 4362477609) (lf 4362477609)) (node (lf 130306155323533) (lf 8264961087021922041886) (lf 130306155323533) (lf 130306155323533)) (node (lf 860241) (lf 1071941933532561430) (lf 860241) (lf 860241))) (node (node (lf 85837127537679366701088780) (lf 810733699330375708) (lf 936849882931986464) (lf 85837127537679366701088780)) (node (lf 101717107859607) (lf 1135024762163740688) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 963882476215304232) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104597410012) (lf 15570526312) (lf 139104597410012) (lf 139104597410012)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16577847519) (lf 16510050422) (lf 77978150488493595035746308)) (node (lf 846763051944411276) (lf 878307490923020316) (lf 891820483057057824) (lf 846763051944411276)) (node (lf 105015642742935) (lf 6420169582758764707864) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 1008923970718318632) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 79791760533807327459983364) (lf 3162407) (lf 9002803816279254106120) (lf 79791760533807327459983364)) (node (lf 25841275035655) (lf 1008900885470511148) (lf 8707691961886615994416) (lf 25841275035655)) (node (lf 8389107757) (lf 9298059816646293913624) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 7379517383576880857140) (lf 778327) (lf 778327))) (node (node (lf 44531361898509) (lf 3539285) (lf 7674521152677973508110) (lf 44531361898509)) (node (lf 103915728511141) (lf 954875276826345539) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412634141899923931268) (lf 7527136358968959959068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 90170356359204) (lf 7986798663) (lf 7986798663))) (node (node (lf 30238650327059) (lf 100059182293008) (lf 96766955749396) (lf 30238650327059)) (node (lf 11879694508) (lf 98959536488464) (lf 11879694508) (lf 11879694508)) (node (lf 8707854109071898132620) (lf 7896071241543333707806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679251) (lf 96765278027808) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 1089541) (lf 3293443) (lf 7231763262812585050120) (lf 1089541)) (node (lf 999903581552459918) (lf 810734798842003486) (lf 7305658340891777351716) (lf 999903581552459918)) (node (lf 35737953542169) (lf 7822131139562495524888) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108003719927611542) (lf 7822239236948668891180) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 9597722763) (lf 3506479) (lf 6493893502061884063756) (lf 9597722763)) (node (lf 26940786663461) (lf 1008913530592428078) (lf 7674728341350577111096) (lf 26940786663461)) (node (lf 4362592287) (lf 7084261378811794538524) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095056) (lf 8265060178308352278580) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44533509529617) (lf 3440993) (lf 6125057700878335901710) (lf 44533509529617)) (node (lf 61026184060967) (lf 1008923977362178134) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 9298122869240100470812) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 747682759690207244) (lf 15638257865) (lf 15638257865))) (node (node (lf 6715326495144419672198) (lf 123158389325840) (lf 6493992586751244533782) (lf 6715326495144419672198)) (node (lf 64324987412517) (lf 963864884028997648) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322920488879004368910) (lf 9298122870339612098590) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16980549861) (lf 1071946881670430756) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221601413) (lf 3162383) (lf 738665108095631368) (lf 13221601413)) (node (lf 53328528777233) (lf 1008895937332641822) (lf 8560181053094384680996) (lf 53328528777233)) (node (lf 864792845495992472) (lf 7379472332187444281368) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 8265096202707324796972) (lf 1827027) (lf 1827027))) (node (node (lf 112710479093899) (lf 3359035) (lf 9395503116) (lf 112710479093899)) (node (lf 31339370061833) (lf 864791194952532022) (lf 130855037943876) (lf 31339370061833)) (node (lf 4362543153) (lf 1008892084880736284) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 9298077847537477845046) (lf 1876131) (lf 1876131))) (node (node (lf 15944596496403) (lf 3482023) (lf 7674674275065304383502) (lf 15944596496403)) (node (lf 131403519221903) (lf 918817891967762448) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595131529) (lf 7527046288075924013086) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 882790748645785614) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31338296188937) (lf 864780748853870616) (lf 127553416003606) (lf 31338296188937)) (node (lf 134702591025317) (lf 954862082686615568) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223433) (lf 1008901980485435432) (lf 6510223433) (lf 6510223433)) (node (lf 2023639) (lf 11812429872) (lf 2023639) (lf 2023639)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 8560027915313891016712) (lf 11208302727)) (node (lf 29139809902597) (lf 116559171977256) (lf 9002803832771928522790) (lf 29139809902597)) (node (lf 1564851) (lf 7896017195049270280216) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 8264961095818015064110) (lf 6241755165) (lf 6241755165))) (node (node (lf 25840603766799) (lf 3293511) (lf 8560172032700990390284) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 954870336271843392) (lf 135255768875116) (lf 8633859947400709554314)) (node (lf 1663171) (lf 7895990175650529263644) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 8265105220901695832128) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235077) (lf 83567380201488) (lf 9002686729286012026900) (lf 117108257235077)) (node (lf 3288719401) (lf 1008892084880637968) (lf 3288719401) (lf 3288719401)) (node (lf 44535388872717) (lf 7379508364282998194206) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 1071941933398343700) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269787) (lf 1134990677303123992) (lf 1062940778772611104) (lf 1269787)) (node (lf 30239992635415) (lf 1135012667535654928) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 918839882200645672) (lf 14430134419) (lf 14430134419)) (node (lf 16510779576) (lf 13288128539) (lf 16510779576) (lf 16510779576))))) (node (node (node (node (lf 1335429) (lf 16510599358) (lf 1108016360619688046) (lf 1335429)) (node (lf 8117414155484147122316) (lf 954848888547205148) (lf 13288128544) (lf 8117414155484147122316)) (node (lf 9076653869361651925142) (lf 7379400274593406222360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 7084333445201925619756) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 79791760605869320014209028) (lf 3424553) (lf 8707691939896383438856) (lf 79791760605869320014209028)) (node (lf 56628540203047) (lf 1135001675037114412) (lf 8707746005082144538672) (lf 56628540203047)) (node (lf 12953559197) (lf 9298077831044803428376) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 9297978767246163886132) (lf 1843423) (lf 1843423))) (node (node (lf 26940249612303) (lf 3473751) (lf 738668406630514702) (lf 26940249612303)) (node (lf 130304812916909) (lf 1008918479804039244) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839069255) (lf 9298023790048298139676) (lf 5839069255) (lf 5839069255)) (node (lf 16577798375) (lf 85221278220296) (lf 16577798375) (lf 16577798375))) (node (node (lf 87421443301523) (lf 105557613084688) (lf 108861583835156) (lf 87421443301523)) (node (lf 1466419) (lf 112155286634512) (lf 1466419) (lf 1466419)) (node (lf 5436399631) (lf 7822320294045380313118) (lf 5436399631) (lf 5436399631)) (node (lf 16577880275) (lf 114359611818016) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 666607513789169672) (lf 4630585349)) (node (lf 35736342749213) (lf 864780749256523806) (lf 9002758795676143108132) (lf 35736342749213)) (node (lf 11511056563710617518104) (lf 774702701744554008) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 761939) (lf 7527136367765052981292) (lf 761939) (lf 761939))) (node (node (lf 7453250302387237781643) (lf 3424565) (lf 666609712812425228) (lf 7453250302387237781643)) (node (lf 31339370061863) (lf 864790095440904244) (lf 114361557975096) (lf 31339370061863)) (node (lf 12953575607) (lf 7895918118056491204636) (lf 12953575607) (lf 12953575607)) (node (lf 15101296848) (lf 9298122882434240004148) (lf 15101296848) (lf 15101296848))) (node (node (lf 82209907429036952849072136) (lf 3162467) (lf 90169483231246) (lf 82209907429036952849072136)) (node (lf 61026049777679) (lf 1135030262339436640) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874309) (lf 810734797835272222) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 936833944040112140) (lf 15906726059) (lf 15906726059))) (node (node (lf 7896026205551489900678) (lf 734172511369134104) (lf 8707601875600417259542) (lf 7896026205551489900678)) (node (lf 64324987297813) (lf 819750793317302288) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 900814488306286632) (lf 5436448785) (lf 5436448785)) (node (lf 16443547829) (lf 882796796832153638) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1105927) (lf 3457297) (lf 882780298318970888) (lf 1105927)) (node (lf 53330676293657) (lf 1134993975838007326) (lf 130852890460196) (lf 53330676293657)) (node (lf 1007677) (lf 9297933715856727310360) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 9298167914032467279916) (lf 1728667) (lf 1728667))) (node (node (lf 112711552835717) (lf 3350935) (lf 6493992581253686394892) (lf 112711552835717)) (node (lf 89464347826477860678582280) (lf 963870386754863158) (lf 8560226107782356140102) (lf 89464347826477860678582280)) (node (lf 869299194305118384) (lf 6715389547731715719196) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 7527172407557188288576) (lf 1892515) (lf 1892515))) (node (node (lf 46731190542357) (lf 3449251) (lf 7674737325460087685134) (lf 46731190542357)) (node (lf 131404458745999) (lf 1134990677302771728) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560226109437932765320) (lf 9297933719155262193694) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127393965) (lf 936826796073680910) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330428900450345598984) (lf 918823944382414872) (lf 792723697592205344) (lf 10330428900450345598984)) (node (lf 134702859460757) (lf 864791188308672528) (lf 134702859460757) (lf 134702859460757)) (node (lf 123159329734856) (lf 900818886352863272) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577650871) (lf 936849887965347896) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 6789149491433807593480) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 123158389325864) (lf 8707691956389057855526) (lf 88255274378863047984037892)) (node (lf 1466523) (lf 7379517368183718068248) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 7896071250339426730030) (lf 16980386013) (lf 16980386013))) (node (node (lf 81604190059559036492267526) (lf 3457357) (lf 114358605185036) (lf 81604190059559036492267526)) (node (lf 59926672416781) (lf 1008911880586788928) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926090784102505085681668) (lf 7084360458003596869660) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 9298113886230101524552) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136348821) (lf 107212852920336) (lf 828743699054985236) (lf 117110136348821)) (node (lf 35737416605737) (lf 783713199668314128) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344827885064449117683724) (lf 8264952079822667284510) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449944113) (lf 747682760361295894) (lf 7449944113) (lf 7449944113))) (node (node (lf 1286299) (lf 89620666974236) (lf 891809487940616224) (lf 1286299)) (node (lf 93696104730989123407855638) (lf 963882476215304208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 1135012667535654952) (lf 64327135043605) (lf 64327135043605)) (node (lf 1024123) (lf 1107994370387132486) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335431) (lf 1024065) (lf 7674476113383164837896) (lf 1335431)) (node (lf 86441664234464075638292494) (lf 1008913529384468508) (lf 1062963868517138464) (lf 86441664234464075638292494)) (node (lf 1515577) (lf 8264843990133075312664) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 6715425585324827770924) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 900803497552822404) (lf 3391789) (lf 8560226073697495678984) (lf 900803497552822404)) (node (lf 88859811120682653817520134) (lf 864786790463569966) (lf 8707800048277673082928) (lf 88859811120682653817520134)) (node (lf 16980091061) (lf 8265105198911463276568) (lf 16980091061) (lf 16980091061)) (node (lf 1826975) (lf 7896071253637961613364) (lf 1826975) (lf 1826975))) (node (node (lf 26939175837705) (lf 3391835) (lf 891790796242812942) (lf 26939175837705)) (node (lf 6936768500368374268044) (lf 1135019269370642508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575462789314) (lf 7822338307344378200092) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 828747552714588168) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985504407) (lf 116559171977232) (lf 738672804677025814) (lf 100615985504407)) (node (lf 16308936883) (lf 138546786926608) (lf 16308936883) (lf 16308936883)) (node (lf 7449862215) (lf 7822338308443889827870) (lf 7449862215) (lf 7449862215)) (node (lf 2007157) (lf 130852286480416) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630683653) (lf 3260681) (lf 8707529810309797806088) (lf 4630683653)) (node (lf 53328528793625) (lf 900827138461597726) (lf 8707655926492527198244) (lf 53328528793625)) (node (lf 12416639157) (lf 900803493189976088) (lf 12416639157) (lf 12416639157)) (node (lf 1007711) (lf 9298023798844391161900) (lf 1007711) (lf 1007711))) (node (node (lf 15944059559941) (lf 3359031) (lf 8707529812508821061644) (lf 15944059559941)) (node (lf 57728185999399) (lf 954862087988478004) (lf 134152767569976) (lf 57728185999399)) (node (lf 12819292335) (lf 783712100156768284) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 7822284278442500816950) (lf 942183) (lf 942183))) (node (node (lf 82814444134824463330082835) (lf 3260777) (lf 6789149494732342476814) (lf 82814444134824463330082835)) (node (lf 91277957943850287122169870) (lf 711652306021711888) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455614661) (lf 918821190502776862) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1071941932861472780) (lf 1941613) (lf 1941613))) (node (node (lf 13745439023113) (lf 878288798956634136) (lf 96767089967126) (lf 13745439023113)) (node (lf 93091568025196665124454420) (lf 954858784151683088) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 794705) (lf 1008900880973791272) (lf 794705) (lf 794705)) (node (lf 9298262528114529304756) (lf 1044926383417786406) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4764803079) (lf 3375385) (lf 1044909887320227848) (lf 4764803079)) (node (lf 319523) (lf 95660598951971) (lf 8781695104366632828964) (lf 319523)) (node (lf 1007679) (lf 7527055291976643887128) (lf 1007679) (lf 1007679)) (node (lf 6510321749) (lf 7822230230848925761582) (lf 6510321749) (lf 6510321749))) (node (node (lf 918828891447050372) (lf 3473729) (lf 8707610877302113878028) (lf 918828891447050372)) (node (lf 3154468875) (lf 1135007172595253302) (lf 130855172161606) (lf 3154468875)) (node (lf 106115624272048) (lf 7895981168451274506268) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990851) (lf 9298059838636526469184) (lf 1990851) (lf 1990851))) (node (node (lf 99516071190675) (lf 3391869) (lf 9002947934765865107470) (lf 99516071190675)) (node (lf 8781505959233624260750) (lf 783712100156669968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 630859) (lf 7379481342685233922078) (lf 630859) (lf 630859)) (node (lf 1135037413930401964) (lf 675621316220600340) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101715094462601) (lf 954846689523949592) (lf 1044925280483049504) (lf 101715094462601)) (node (lf 9002857885867424759956) (lf 963870381587218448) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329734856) (lf 1135006070465789992) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577781943) (lf 1071957876786708536) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 8707610875103090622472) (lf 7305658333200028598407)) (node (lf 125905692565637) (lf 810742501865848876) (lf 127554489745446) (lf 125905692565637)) (node (lf 4362575925) (lf 9297978751853001097240) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 7822338317239982850094) (lf 14832803997) (lf 14832803997))) (node (node (lf 86871016292486) (lf 3408207) (lf 129751768203276) (lf 86871016292486)) (node (lf 90673421184014633310388236) (lf 1135012670153392192) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 125907840344261) (lf 9297969746852769595420) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 8265096220299510841420) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230218758660702340) (lf 10939072528) (lf 6125057704176870785044) (lf 7822230218758660702340)) (node (lf 4362477613) (lf 900806791724777488) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323589) (lf 7527091324072197799966) (lf 130306155323589) (lf 130306155323589)) (node (lf 893033) (lf 936833944711200790) (lf 893033) (lf 893033))) (node (node (lf 1286173) (lf 783715955829489692) (lf 1062946276330831904) (lf 1286173)) (node (lf 101717107957911) (lf 1008922871206674448) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308434414017740820) (lf 1008916274136809512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566573) (lf 1071971070926241872) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 6051171642093026263048) (lf 1597579)) (node (lf 122606218043535) (lf 89620801191966) (lf 16509747232) (lf 122606218043535)) (node (lf 35737953558569) (lf 6641539518842936737816) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 8264952087519248678956) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 109961364447364) (lf 3359023) (lf 8707908112678497615880) (lf 109961364447364)) (node (lf 1035927981531652258) (lf 918829992434565166) (lf 135251742343216) (lf 1035927981531652258)) (node (lf 9298023808193998979228) (lf 6346391615862070296604) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321697) (lf 8265042163909842763828) (lf 6510321697) (lf 6510321697))) (node (node (lf 44533509398541) (lf 3539291) (lf 1062927584633028622) (lf 44533509398541)) (node (lf 8707709974640019669132) (lf 1135023665269669972) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575395639430) (lf 7896161312436369653788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 698136016963354636) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782161559) (lf 117653516083216) (lf 891795194289324054) (lf 118209782161559)) (node (lf 1482805) (lf 864785690750451728) (lf 1482805) (lf 1482805)) (node (lf 12322848423588385046542) (lf 7896161313535881281566) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 13724936101521842143284) (lf 882795697320525860) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 11074084997) (lf 3195149) (lf 6493929528659879837704) (lf 11074084997)) (node (lf 18143888220177) (lf 954870333990141982) (lf 8560118002699601379364) (lf 18143888220177)) (node (lf 106115288703129) (lf 1008889885857480728) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 7822338316140471222316) (lf 1827037) (lf 1827037))) (node (node (lf 42334217805837) (lf 3506487) (lf 747674506507845644) (lf 42334217805837)) (node (lf 57727649128485) (lf 1135006073083625524) (lf 114362363281476) (lf 57727649128485)) (node (lf 1564847) (lf 900805692213231644) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 7896107283534492270646) (lf 1892581) (lf 1892581))) (node (node (lf 14161207443) (lf 3285391) (lf 96766553096206) (lf 14161207443)) (node (lf 131403519221931) (lf 810731499300257808) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455614601) (lf 1134993975837786142) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 738675560569667598) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 31337759301641) (lf 810737553325326360) (lf 8781478923887937257494) (lf 31337759301641)) (node (lf 134702322573461) (lf 819754091852234768) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535388905489) (lf 864786790262095912) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023667) (lf 882802294390292528) (lf 2023667) (lf 2023667)))) (node (node (node (lf 4764917767) (lf 3522841) (lf 6493992579054663139336) (lf 4764917767)) (node (lf 1400995) (lf 100059182333987) (lf 7674638259462424887334) (lf 1400995)) (node (lf 1564861) (lf 6715425574329711493144) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 7084369475098456277038) (lf 6241820749) (lf 6241820749))) (node (node (lf 1171471) (lf 3293509) (lf 8707655913298387664908) (lf 1171471)) (node (lf 11611234443) (lf 918839882200670272) (lf 130855843250256) (lf 11611234443)) (node (lf 614467) (lf 6715398554930970476572) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 9298077853035035983936) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321931657349) (lf 3506557) (lf 135249460641806) (lf 86321931657349)) (node (lf 26941189365777) (lf 900805692213133328) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758980235) (lf 8264925058224903012382) (lf 13758980235) (lf 13758980235)) (node (lf 7449960495) (lf 891797948303196180) (lf 7449960495) (lf 7449960495))) (node (node (lf 101165338640532) (lf 1008895936929988632) (lf 891803990382395424) (lf 101165338640532)) (node (lf 1499191) (lf 918839882200645648) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 963870381587218472) (lf 14430150867) (lf 14430150867)) (node (lf 16577798329) (lf 13154607172) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 22541666230281) (lf 3227941) (lf 7674638242969750470664) (lf 22541666230281)) (node (lf 1026919682161262724) (lf 878307491996762156) (lf 9003074048749571244070) (lf 1026919682161262724)) (node (lf 4094074925) (lf 7896071238244798824472) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 8265096203806836424750) (lf 1826911) (lf 1826911))) (node (node (lf 783713206178758790) (lf 3391829) (lf 6051207674188580175886) (lf 783713206178758790)) (node (lf 97318390292621) (lf 918844288233209928) (lf 97318390292621) (lf 97318390292621)) (node (lf 125908377247941) (lf 7896026204447548293148) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 9298167931624653324364) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 17044108140563) (lf 107213926793232) (lf 9002749779680795328532) (lf 17044108140563)) (node (lf 3288670225) (lf 1008893184392282128) (lf 3288670225) (lf 3288670225)) (node (lf 130305886822541) (lf 9297978755151535980574) (lf 130305886822541) (lf 130305886822541)) (node (lf 860209) (lf 90170355646496) (lf 860209) (lf 860209))) (node (node (lf 85837127663781805736280084) (lf 819740898585133084) (lf 12348489760) (lf 85837127663781805736280084)) (node (lf 135802102669479) (lf 1135030259721961488) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 1008918473160097832) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104597409980) (lf 15838961772) (lf 139104597409980) (lf 139104597409980)))))) (node (node (node (node (node (lf 1106053) (lf 16577847487) (lf 1071984265065775208) (lf 1106053)) (node (lf 990878240020267148) (lf 918820090991370268) (lf 13153894432) (lf 990878240020267148)) (node (lf 135801968320663) (lf 6641530511643681980440) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 1135024762163740712) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 7674674271766769500168) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 1008900880973979692) (lf 9002839867066505691184) (lf 56628003282983)) (node (lf 8389107741) (lf 7822338305145354944536) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 7527091336166825705524) (lf 6376054815) (lf 6376054815))) (node (node (lf 18143082831881) (lf 3359063) (lf 82472901722126) (lf 18143082831881)) (node (lf 97318390243469) (lf 963882476215304227) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670170696942895236) (lf 7822284264148849655836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 96767426125872) (lf 7986798631) (lf 7986798631))) (node (node (lf 47830836371475) (lf 100066497314832) (lf 101165002326036) (lf 47830836371475)) (node (lf 105564995961004) (lf 100059182333968) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854107422429315212) (lf 8265006123018195828766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 107762541953056) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 872488965) (lf 3350935) (lf 78074452492296) (lf 872488965)) (node (lf 8191210140077751713934) (lf 878300893987373086) (lf 91270471270436) (lf 8191210140077751713934)) (node (lf 31339638497305) (lf 7895918115857467949080) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108007568553853078) (lf 8264961094718503436332) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 13624254603) (lf 3522863) (lf 6789041407241773760524) (lf 13624254603)) (node (lf 31338833174565) (lf 1135002774548742190) (lf 107764488110136) (lf 31338833174565)) (node (lf 4228309039) (lf 7379409283991684235292) (lf 4228309039) (lf 4228309039)) (node (lf 15101313244) (lf 9298077846437966217268) (lf 15101313244) (lf 15101313244))) (node (node (lf 82208726765350394861289480) (lf 3473761) (lf 6493992582353198022670) (lf 82208726765350394861289480)) (node (lf 61026184060943) (lf 1135024764781297750) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874311) (lf 9298167905236374257692) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 792718755963994124) (lf 15638241481) (lf 15638241481))) (node (node (lf 7895918115861830975622) (lf 138549404860432) (lf 7305649325995941199894) (lf 7895918115861830975622)) (node (lf 64324987412501) (lf 1008900880973791248) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 9298167906335885885470) (lf 1712209) (lf 1712209)) (node (lf 16980549845) (lf 792724797103849499) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 11074183301) (lf 3375377) (lf 747672307484590088) (lf 11074183301)) (node (lf 53330676293661) (lf 1008893184392585246) (lf 114360215797796) (lf 53330676293661)) (node (lf 516157) (lf 7527046284777389129752) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 9298113870836938735660) (lf 1827019) (lf 1827019))) (node (node (lf 112711552835723) (lf 3391803) (lf 1044912086343483404) (lf 112711552835723)) (node (lf 57728186064937) (lf 864791188510081078) (lf 134153572876356) (lf 57728186064937)) (node (lf 4362543137) (lf 1134992876326158364) (lf 4362543137) (lf 4362543137)) (node (lf 1925351) (lf 8265105215404137693238) (lf 1925351) (lf 1925351))) (node (node (lf 29139004465171) (lf 3277173) (lf 8560117990604973473806) (lf 29139004465171)) (node (lf 131403384971431) (lf 954846689523597328) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035209) (lf 7822194193255813709854) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590605) (lf 891797947900542990) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84626873552489231146975240) (lf 864774695835664408) (lf 129752439291926) (lf 84626873552489231146975240)) (node (lf 134702591025301) (lf 963869282075574288) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436416017) (lf 1135002771930857512) (lf 5436416017) (lf 5436416017)) (node (lf 2023607) (lf 1044931880975925296) (lf 2023607) (lf 2023607)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 8707601867903835865096) (lf 13355786375)) (node (lf 29140078338053) (lf 123151745089571) (lf 7674674288259443916838) (lf 29140078338053)) (node (lf 1564843) (lf 8264952076524132401176) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 9297978763947629002798) (lf 8389369885) (lf 8389369885))) (node (node (lf 2080514063) (lf 3375437) (lf 8707745985290935238668) (lf 2080514063)) (node (lf 1417261) (lf 963875884313002048) (lf 134156391448686) (lf 1417261)) (node (lf 1728707) (lf 8264925057125391384604) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 9298122889031309770816) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136316053) (lf 107212584452112) (lf 738671705165398036) (lf 117110136316053)) (node (lf 35737416622097) (lf 1134992876326060048) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551661581) (lf 7527082316872943042590) (lf 59928551661581) (lf 59928551661581)) (node (lf 909421) (lf 85222217744406) (lf 909421) (lf 909421))) (node (node (lf 237595) (lf 734173611149213724) (lf 1098969576328445984) (lf 237595)) (node (lf 65424633159703) (lf 1008916274136809488) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 954868679756480552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135256306679992) (lf 13288824902) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1597573) (lf 15973728446) (lf 630578716770140168) (lf 1597573)) (node (lf 1302559) (lf 963856087936163868) (lf 1044943972181000224) (lf 1302559)) (node (lf 9076626847213796245654) (lf 7526974227183351070744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 7527055302971760164908) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 110511187370119) (lf 3457321) (lf 107761266884616) (lf 110511187370119)) (node (lf 88858040197222780681601030) (lf 1135001672419401772) (lf 7674737344151785357360) (lf 88858040197222780681601030)) (node (lf 16980123837) (lf 7896161310237346398232) (lf 16980123837) (lf 16980123837)) (node (lf 15101321375) (lf 7379562419573154644020) (lf 15101321375) (lf 15101321375))) (node (node (lf 44532435656719) (lf 3490135) (lf 747675606019473422) (lf 44532435656719)) (node (lf 130304007577741) (lf 1135019264605519907) (lf 130304007577741) (lf 130304007577741)) (node (lf 98531217821732469624815622) (lf 7527172387765978988572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 738675560167014408) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615582834835) (lf 107215269134352) (lf 127553281785876) (lf 100615582834835)) (node (lf 3691421747) (lf 116553870016528) (lf 3691421747) (lf 3691421747)) (node (lf 7449747471) (lf 7896107270340352737310) (lf 7449747471) (lf 7449747471)) (node (lf 16577880243) (lf 262171) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 6051198663690790535176) (lf 2483134469)) (node (lf 53328528793629) (lf 864777994370547742) (lf 6789194542823244169252) (lf 53328528793629)) (node (lf 11511056563710483300376) (lf 810731499300388888) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 761931) (lf 7822284272944942678060) (lf 761931) (lf 761931))) (node (node (lf 1155085) (lf 3473717) (lf 6124985642184786214924) (lf 1155085)) (node (lf 26940786663433) (lf 864790088998453300) (lf 127555697705016) (lf 26940786663433)) (node (lf 12953575599) (lf 8264852999531353325596) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 9298167918430513791028) (lf 843877) (lf 843877))) (node (node (lf 82209907429036952849055752) (lf 3309923) (lf 8560027918612425900046) (lf 82209907429036952849055752)) (node (lf 91276186993368266130636814) (lf 1135030259721961539) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535120437257) (lf 819741997224230942) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 936825696562053132) (lf 16040943819) (lf 16040943819))) (node (node (lf 7896026205551422750854) (lf 702645109250031640) (lf 6494001593950499291158) (lf 7896026205551422750854)) (node (lf 93089501971846011145191444) (lf 864786790262095888) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 918828887084204072) (lf 6510223433) (lf 6510223433)) (node (lf 16443416757) (lf 891803996086911014) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1006706695) (lf 3490065) (lf 891787497707929608) (lf 1006706695)) (node (lf 53330676293649) (lf 1135014319085289502) (lf 134151425392676) (lf 53330676293649)) (node (lf 516147) (lf 6641611576436974796824) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 6715425586424339398702) (lf 1663131) (lf 1663131))) (node (node (lf 112711552966797) (lf 3375425) (lf 6789140486433576091660) (lf 112711552966797)) (node (lf 89464347826477860678565896) (lf 963877534855512118) (lf 8707800060372300988486) (lf 89464347826477860678565896)) (node (lf 869299194305118384) (lf 7084324429206577840156) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 7822320312737077985344) (lf 1990891) (lf 1990891))) (node (node (lf 46732801155093) (lf 3187075) (lf 108861181181966) (lf 46732801155093)) (node (lf 7010555477762724118670) (lf 711654505045000208) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044945627757707400) (lf 6641611579735509680158) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413930598604) (lf 10403037198) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10330428900450345582600) (lf 918817891968114712) (lf 828752495148040224) (lf 10330428900450345582600)) (node (lf 134702322458773) (lf 900819985864507408) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027423944) (lf 918833285130780712) (lf 14027423944) (lf 14027423944)) (node (lf 16577880279) (lf 936849885817864248) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 7674593206973476683784) (lf 11208417415)) (node (lf 88255274414891845003001860) (lf 138549404860456) (lf 107763280150566) (lf 88255274414891845003001860)) (node (lf 1400987) (lf 7527091320773662916632) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 8265006131814288850990) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938911371) (lf 3490125) (lf 8560226075896518934540) (lf 96217938911371)) (node (lf 59926403915789) (lf 1008911876090257472) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681079912863791333380) (lf 7527082315773431414812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 9298122893429356281928) (lf 15638241445) (lf 15638241445))) (node (node (lf 6641530511650192507012) (lf 89620801110032) (lf 9932374036) (lf 6641530511650192507012)) (node (lf 26941055115281) (lf 810734797835190288) (lf 26941055115281) (lf 26941055115281)) (node (lf 100344827939109294114947084) (lf 9297969747952281223198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909393) (lf 792718756635082774) (lf 909393) (lf 909393))) (node (node (lf 1302683) (lf 107212853018652) (lf 936845484885409824) (lf 1302683)) (node (lf 93696104703966975552176150) (lf 1008918473160097808) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308438262509879364) (lf 918844280247222312) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007731) (lf 13959299099) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1597575) (lf 8389402689) (lf 76974940848136) (lf 1597575)) (node (lf 86441664369572614550798358) (lf 1134996726765027356) (lf 15570108448) (lf 86441664369572614550798358)) (node (lf 35737953558581) (lf 9297861658262689251352) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248573974) (lf 7084360466799689891884) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 109960357789828) (lf 3440941) (lf 127552476479496) (lf 109960357789828)) (node (lf 100617059360903) (lf 900815587817930787) (lf 127555160834096) (lf 100617059360903)) (node (lf 12684992669) (lf 9298122867041077215256) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 8265006135112823734324) (lf 1843297) (lf 1843297))) (node (node (lf 44531361882121) (lf 3440987) (lf 936826793187606542) (lf 44531361882121)) (node (lf 8707709976289488486564) (lf 963886874261880899) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 963880284776317062) (lf 7896125283639350624284) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 10402988040) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171548823) (lf 116553870237712) (lf 747680004065984534) (lf 118208171548823)) (node (lf 12282388627) (lf 783720896249823248) (lf 12282388627) (lf 12282388627)) (node (lf 6375923727) (lf 7896125284738862252062) (lf 6375923727) (lf 6375923727)) (node (lf 68727329169461) (lf 747687708499165220) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 9002677715489687502856) (lf 4630814725)) (node (lf 35736342749201) (lf 918821190502998046) (lf 9002803831672416895012) (lf 35736342749201)) (node (lf 106115288719513) (lf 918817891967893528) (lf 106115288719513) (lf 106115288719513)) (node (lf 680011) (lf 7527172396562072010796) (lf 680011) (lf 680011))) (node (node (lf 24740957921293) (lf 3408183) (lf 675616912067182604) (lf 24740957921293)) (node (lf 57727112241161) (lf 963869282075697204) (lf 135252279214136) (lf 57727112241161)) (node (lf 12819292319) (lf 810733698323644444) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 7896071254737473241142) (lf 843843) (lf 843843))) (node (node (lf 10134659219) (lf 3309929) (lf 7674593210272011567118) (lf 10134659219)) (node (lf 91277957943850287122137102) (lf 83565568262160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595147973) (lf 954849988058611742) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501005) (lf 698139315632504846) (lf 8389501005) (lf 8389501005))) (node (node (lf 31337759301653) (lf 89620398538776) (lf 8707655918795945803798) (lf 31337759301653)) (node (lf 101716973740197) (lf 963865983540641808) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223377) (lf 1135001672419213352) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 1071947981182058534) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543626759) (lf 3408153) (lf 1062924286098145288) (lf 1543626759)) (node (lf 352291) (lf 95668450738216) (lf 9003074047650059616292) (lf 352291)) (node (lf 417835) (lf 7895990173451506008088) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 7896017207143898185774) (lf 6510321741) (lf 6510321741))) (node (node (lf 918828892453707914) (lf 3547567) (lf 7674638245168773726220) (lf 918828892453707914)) (node (lf 7181033515) (lf 1135007169977540662) (lf 134153707094086) (lf 7181033515)) (node (lf 106115490054320) (lf 8264916049926136627228) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990819) (lf 7822338327135587500096) (lf 1990819) (lf 1990819))) (node (node (lf 117108257235091) (lf 3416479) (lf 9076734911060837531662) (lf 117108257235091)) (node (lf 1450033) (lf 810733698323546128) (lf 1450033) (lf 1450033)) (node (lf 7181279307) (lf 7527055295275178770462) (lf 7181279307) (lf 7181279307)) (node (lf 9298226494919463764140) (lf 738675560972320788) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094446217) (lf 963859940656201752) (lf 1062939679260966944) (lf 101715094446217)) (node (lf 9002839869819446395028) (lf 1008906378532012048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 864791188308672552) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 891820488761327684) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1122313) (lf 3277089) (lf 9002758780282980319240) (lf 1122313)) (node (lf 810742502000967812) (lf 819749701120606252) (lf 129753513033766) (lf 810742502000967812)) (node (lf 4362575917) (lf 7379562404179991855128) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 7896125293534955274286) (lf 16980353229) (lf 16980353229))) (node (node (lf 95667109314694) (lf 3457359) (lf 8707908114877520871436) (lf 95667109314694)) (node (lf 90673421238059478307651596) (lf 1135012667535679552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713432342661) (lf 7084369465202851627036) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 9298113888429124780108) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230220957683957892) (lf 13086556176) (lf 6493992585651732906004) (lf 7822230220957683957892)) (node (lf 3288702993) (lf 918821190502694928) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 7822239229252087496734) (lf 114912724033677) (lf 114912724033677)) (node (lf 893009) (lf 10403102742) (lf 893009) (lf 893009))) (node (node (lf 18143888187405) (lf 878297595318222876) (lf 1071953475719790624) (lf 18143888187405)) (node (lf 135802102669491) (lf 1135023662652096528) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262509764628) (lf 1135017065582231592) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389566557) (lf 1098992668690514000) (lf 8389566557) (lf 8389566557))))) (node (node (node (node (lf 1335443) (lf 3195139) (lf 6124958618387998687240) (lf 1335443)) (node (lf 855771350710796430) (lf 107212987236382) (lf 1071984262045827104) (lf 855771350710796430)) (node (lf 35737953558553) (lf 7084261376612771282968) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951430) (lf 9297969755648862617644) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 1138699) (lf 3408175) (lf 9003074032256896827400) (lf 1138699)) (node (lf 1035923583015338118) (lf 918841538044854318) (lf 8707908134668730171440) (lf 1035923583015338118)) (node (lf 1564735) (lf 6420178592157042720796) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 9298059832039456702516) (lf 6510223393) (lf 6510223393))) (node (node (lf 26940249612297) (lf 3318163) (lf 1071934784021987342) (lf 26940249612297)) (node (lf 8707709976289488437388) (lf 1135023662652096579) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 8265096193911231774748) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 698140415009931276) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532435) (lf 117660831105040) (lf 936831191234117654) (lf 118208171532435)) (node (lf 31339638579237) (lf 900814488306286608) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920481182422974478) (lf 8265096195010743402526) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16980549875) (lf 891802896575283236) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 6789077433839769534472) (lf 13221568645)) (node (lf 35736342732825) (lf 963859941058854942) (lf 8707691955289546227748) (lf 35736342732825)) (node (lf 12953526453) (lf 1134990677302902808) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 7896125292435443646508) (lf 1810643) (lf 1810643))) (node (node (lf 80999653353768227677749252) (lf 3522871) (lf 792710503452639244) (lf 80999653353768227677749252)) (node (lf 31338833158153) (lf 1135006070465912884) (lf 8560226106682844512324) (lf 31338833158153)) (node (lf 1564831) (lf 918820090991149084) (lf 1564831) (lf 1564831)) (node (lf 1925349) (lf 9298059833138968330294) (lf 1925349) (lf 1925349))) (node (node (lf 14161436819) (lf 3375473) (lf 8707655914397899292686) (lf 14161436819)) (node (lf 105015240155303) (lf 819738698689216528) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147913) (lf 6641602572536254922782) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016824868412175078228012) (lf 747682759824424974) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 18143619751945) (lf 819744752580083736) (lf 107762206408726) (lf 18143619751945)) (node (lf 103916265447589) (lf 864790088797028368) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223437) (lf 918829986595848232) (lf 6510223437) (lf 6510223437)) (node (lf 16577880279) (lf 891809493645049904) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 6789140484234552836104) (lf 4765048839)) (node (lf 1466531) (lf 100066497314856) (lf 96768163708966) (lf 1466531)) (node (lf 1548467) (lf 7084360455804573614104) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 7527091332868290822190) (lf 8389369941) (lf 8389369941))) (node (node (lf 25839664226315) (lf 3342661) (lf 7674674273965792755724) (lf 25839664226315)) (node (lf 15772000427) (lf 918841539252813888) (lf 134154378182736) (lf 15772000427)) (node (lf 680003) (lf 7084333436405832597532) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 7896161332227578953792) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339658901) (lf 3539325) (lf 6789077440436839301140) (lf 99516339658901)) (node (lf 3288719405) (lf 918820090991050768) (lf 3288719405) (lf 3288719405)) (node (lf 1053954476615417994) (lf 9297942726354516951070) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909359) (lf 936833944576983060) (lf 909359) (lf 909359))) (node (node (lf 828746454143238280) (lf 1008889885857701912) (lf 936839987327189024) (lf 828746454143238280)) (node (lf 31339772796967) (lf 954868679756480528) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309199059) (lf 1008906378532012072) (lf 16309199059) (lf 16309199059)) (node (lf 16443580601) (lf 1044942876092203076) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 40133852274697) (lf 3260709) (lf 96766150443016) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 918841537910636588) (lf 7674674293757002055728) (lf 8412526040113556504708)) (node (lf 4094074909) (lf 8265006119719660945432) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 9298122879135705120814) (lf 6510338135) (lf 6510338135))) (node (node (lf 9346855575561) (lf 3424597) (lf 6124994650483552600078) (lf 9346855575561)) (node (lf 130304007577771) (lf 1135017068199903304) (lf 130304007577771) (lf 130304007577771)) (node (lf 117111747289221) (lf 8264961085922410414108) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 9298167936022699835476) (lf 7047274567) (lf 7047274567))) (node (node (lf 30238650343447) (lf 95668450738192) (lf 91269397528596) (lf 30238650343447)) (node (lf 4362477585) (lf 1134993975837704208) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132676) (lf 7379562407478526738462) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047094321) (lf 91269867290656) (lf 7047094321) (lf 7047094321))) (node (node (lf 85837127663781805736280076) (lf 864776894657355804) (lf 1044936275599491104) (lf 85837127663781805736280076)) (node (lf 135802102669463) (lf 5829873772398985314328) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 1135019264605519912) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104597278908) (lf 15973179502) (lf 139104597278908) (lf 139104597278908)))))) (node (node (node (node (node (lf 1138821) (lf 16510730462) (lf 1099005862830047336) (lf 1138821)) (node (lf 990895282651873428) (lf 918841536836894748) (lf 1044942872669356064) (lf 990895282651873428)) (node (lf 7010591510958326464662) (lf 6715317487938654404632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1135030259721961512) (lf 1761367) (lf 1761367))) (node (node (lf 79791760605869319544422404) (lf 3326247) (lf 101164197019656) (lf 79791760605869319544422404)) (node (lf 30239321546759) (lf 1008913530458210348) (lf 9076626843361478115376) (lf 30239321546759)) (node (lf 12953559221) (lf 7896125281440327368728) (lf 12953559221) (lf 12953559221)) (node (lf 778271) (lf 7822239241346715402292) (lf 778271) (lf 778271))) (node (node (lf 26939175854089) (lf 3408215) (lf 8707538820807587446798) (lf 26939175854089)) (node (lf 130304007577765) (lf 963882476215304259) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172895966150788) (lf 7896071240443822080028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 130852286586990) (lf 6912794663) (lf 6912794663))) (node (node (lf 47832446984211) (lf 107214597963792) (lf 107762072190996) (lf 47832446984211)) (node (lf 12886352046) (lf 105557411561488) (lf 12886352046) (lf 12886352046)) (node (lf 8707854109071898083468) (lf 9298023791147809767454) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 108856349032475) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 8707502788712033533960) (lf 1409359877)) (node (lf 18144022470681) (lf 819744752982736926) (lf 8560036937906308562980) (lf 18144022470681)) (node (lf 35737953443865) (lf 8264852997332330070040) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798001593970114710) (lf 9297978762848117375020) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 11476787339) (lf 3375413) (lf 78074720927756) (lf 11476787339)) (node (lf 22542605918217) (lf 1135002771931029550) (lf 108863999754296) (lf 22542605918217)) (node (lf 4228309023) (lf 7526983236581629083676) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 8265096207105371308084) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 82209907356971112272592904) (lf 3490145) (lf 6789140487533087719438) (lf 82209907356971112272592904)) (node (lf 25841409253391) (lf 1135024762163740739) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453641) (lf 774706000279437342) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 882790748511567884) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7896026205551489900690) (lf 138546787147792) (lf 90170020102166) (lf 7896026205551489900690)) (node (lf 31339638464533) (lf 1135001672419213328) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 783720896249823272) (lf 6510223437) (lf 6510223437)) (node (lf 16980549813) (lf 792724804284579878) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13221666949) (lf 3408145) (lf 792708304429383688) (lf 13221666949)) (node (lf 35736342700049) (lf 1008913529518686238) (lf 127554355527716) (lf 35736342700049)) (node (lf 499763) (lf 7895981166252251250712) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 8265105209906579554348) (lf 1826971) (lf 1826971))) (node (node (lf 95118293049477) (lf 3473723) (lf 1062926485121400844) (lf 95118293049477)) (node (lf 57727649128457) (lf 878307492667850806) (lf 135253084520516) (lf 57727649128457)) (node (lf 96716463925156082222497824) (lf 6420241642551826022428) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990887) (lf 9298122883533751631926) (lf 1990887) (lf 1990887))) (node (node (lf 46731190509587) (lf 3252619) (lf 8707691943194918322190) (lf 46731190509587)) (node (lf 131403384971407) (lf 963853888912556048) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249747652) (lf 7895981169550786134046) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 936826793187565582) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330320810210796666888) (lf 900809545872900120) (lf 134150485868566) (lf 10330320810210796666888)) (node (lf 103915996881045) (lf 1008905279020367888) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223377) (lf 819754091852234792) (lf 6510223377) (lf 6510223377)) (node (lf 16577781975) (lf 1071953478740197424) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10134610055) (lf 3522845) (lf 9002749773083725561864) (lf 10134610055)) (node (lf 55528894341157) (lf 123156241842216) (lf 101166210285606) (lf 55528894341157)) (node (lf 1564827) (lf 9297969744653746339864) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 7527136368864564609070) (lf 15101305045) (lf 15101305045))) (node (node (lf 3154255887) (lf 3391821) (lf 108861046964236) (lf 3154255887)) (node (lf 26941055082509) (lf 963875879145463872) (lf 8781713156148537688168) (lf 26941055082509)) (node (lf 1613893) (lf 9297942725255005323292) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 9298167925027583557696) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339626117) (lf 89620666875920) (lf 747678904554356756) (lf 99516339626117)) (node (lf 4362477615) (lf 86864103194640) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947140) (lf 7822230222052832739358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909417) (lf 738675561106538518) (lf 909417) (lf 909417))) (node (node (lf 253979) (lf 711654507528044572) (lf 828759092217905184) (lf 253979)) (node (lf 93694038668630720082395158) (lf 1135017065582231568) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 963875879145439272) (lf 1744981) (lf 1744981)) (node (lf 16510681272) (lf 1044943975603830854) (lf 16510681272) (lf 16510681272))))) (node (node (node (node (lf 1138823) (lf 135255903944894) (lf 6493884492663606050824) (lf 1138823)) (node (lf 18144022421519) (lf 1008895937198424092) (lf 13959299104) (lf 18144022421519)) (node (lf 9076653869361651826838) (lf 7822122132363240767512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672326) (lf 8264925065921484406828) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 110511187370117) (lf 3244331) (lf 108860778528776) (lf 110511187370117)) (node (lf 88859811120685952419553314) (lf 1135014320024813612) (lf 108863462883376) (lf 88859811120685952419553314)) (node (lf 12685058221) (lf 8265096191712208519192) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 7527136372163099492404) (lf 1827031) (lf 1827031))) (node (node (lf 44533509398543) (lf 3539287) (lf 792711602964267022) (lf 44533509398543)) (node (lf 103915460010125) (lf 1135019267223158860) (lf 103915460010125) (lf 103915460010125)) (node (lf 118210990497927) (lf 8265042150715703230492) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 747682759421771784) (lf 15638257831) (lf 15638257831))) (node (node (lf 118207768879251) (lf 112155286855696) (lf 129752305074196) (lf 118207768879251)) (node (lf 12282405043) (lf 117653515862032) (lf 12282405043) (lf 12282405043)) (node (lf 7449698375) (lf 8265042151815214858270) (lf 7449698375) (lf 7449698375)) (node (lf 16309182643) (lf 1269792) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 6789068426640514777096) (lf 4630618117)) (node (lf 18144022437905) (lf 878307491057238046) (lf 96768029491236) (lf 18144022437905)) (node (lf 106115288719541) (lf 819738698689347608) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007709) (lf 7896071249239915102252) (lf 1007709) (lf 1007709))) (node (node (lf 15944059559947) (lf 3506485) (lf 7674512144379207122956) (lf 15944059559947)) (node (lf 57727649128487) (lf 878307492533633076) (lf 129754720993336) (lf 57727649128487)) (node (lf 12953575583) (lf 9297870667660967264284) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 7379562420672666271798) (lf 942181) (lf 942181))) (node (node (lf 1543675923) (lf 3178857) (lf 8781388847497343172622) (lf 1543675923)) (node (lf 91277957943850287122169894) (lf 1135030264486920288) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259970569) (lf 864777994169024542) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 10403020812) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253401) (lf 734173610880778264) (lf 6789149499130388987926) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 900815587817930768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 663625) (lf 954857684640038952) (lf 663625) (lf 663625)) (node (lf 139104664461493) (lf 936839992360697894) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1543577607) (lf 3522833) (lf 936823494652723208) (lf 1543577607)) (node (lf 87045020344130017658339344) (lf 94568939094056) (lf 135250937036836) (lf 87045020344130017658339344)) (node (lf 516139) (lf 6715398552731947221016) (lf 516139) (lf 516139)) (node (lf 999920077649821850) (lf 7084360467899201519662) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 774704907278172292) (lf 3408193) (lf 8707601870102859120652) (lf 774704907278172292)) (node (lf 1400875) (lf 1008906383028650038) (lf 127556637229126) (lf 1400875)) (node (lf 106115624304824) (lf 7527046286976412385308) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 7896107289032050409536) (lf 1925315) (lf 1925315))) (node (node (lf 46732801187861) (lf 3219847) (lf 114358739402766) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 85764591550480) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044949476249747592) (lf 6715398556030482104350) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598572) (lf 1044920335231418382) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84122774184073) (lf 918841536568459288) (lf 891802890870751264) (lf 84122774184073)) (node (lf 6936804533563976614036) (lf 918834384642424848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15034097868) (lf 954862082686615592) (lf 15034097868) (lf 15034097868)) (node (lf 16577880247) (lf 12349300792) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355901063) (lf 3473695) (lf 91268592222216) (lf 13355901063)) (node (lf 99517413499013) (lf 138551552344104) (lf 108862791794726) (lf 99517413499013)) (node (lf 855787295240175770) (lf 7896026202248525037592) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14832804045) (lf 9298023799943902789678) (lf 14832804045) (lf 14832804045))) (node (node (lf 96217938911367) (lf 3539277) (lf 9002947933666353479692) (lf 96217938911367)) (node (lf 90671650296583557193433100) (lf 1008913531800387648) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115941660810297348) (lf 7896017197248293535772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 9298167929425630068808) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822122132367603810436) (lf 86865915133968) (lf 1062930883167911956) (lf 7822122132367603810436)) (node (lf 3288703017) (lf 819741997224149008) (lf 3288703017) (lf 3288703017)) (node (lf 100344827939109294114897932) (lf 7084369466302363254814) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909361) (lf 828747553654112278) (lf 909361) (lf 909361))) (node (node (lf 1269907) (lf 774708756574732316) (lf 11811553312) (lf 1269907)) (node (lf 93696104730989123407757334) (lf 1135019264605519888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544200348022960848916) (lf 954873077803057192) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007723) (lf 13959913552) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1204363) (lf 794689) (lf 8707493781512778776584) (lf 1204363)) (node (lf 86441664369572614550798350) (lf 1134992876326379548) (lf 15838576672) (lf 86441664369572614550798350)) (node (lf 31339772813353) (lf 711652306692849688) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038389123694614) (lf 7527082324569524437036) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 900803497552822404) (lf 3457325) (lf 129751499767816) (lf 900803497552822404)) (node (lf 127005875364007) (lf 900815593925050414) (lf 129754184122416) (lf 127005875364007)) (node (lf 16980091053) (lf 9298167903037351002136) (lf 16980091053) (lf 16980091053)) (node (lf 6510338081) (lf 9298023803242437673012) (lf 6510338081) (lf 6510338081))) (node (node (lf 26940249612301) (lf 3473755) (lf 9529720846) (lf 26940249612301)) (node (lf 8707655931444491223180) (lf 1008922871206674499) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035937878814244998) (lf 8265060165114212745244) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 1044920334828765192) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615582834823) (lf 116561319460880) (lf 792716001010778134) (lf 100615582834823)) (node (lf 16308953267) (lf 810742494416699408) (lf 16308953267) (lf 16308953267)) (node (lf 7449665551) (lf 8265060166213724373022) (lf 7449665551) (lf 7449665551)) (node (lf 13724936101522781798452) (lf 792723704772952100) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 675614713043927048) (lf 9463472261)) (node (lf 53328528793617) (lf 918841536971112478) (lf 7305739405685070168100) (lf 53328528793617)) (node (lf 12953526455) (lf 954846689523728408) (lf 12953526455) (lf 12953526455)) (node (lf 1007699) (lf 8265042159511796252716) (lf 1007699) (lf 1007699))) (node (node (lf 42333143965709) (lf 3424567) (lf 6051207673089068548108) (lf 42333143965709)) (node (lf 31339370061861) (lf 1008905283517022260) (lf 8707908139066776682552) (lf 31339370061861)) (node (lf 1564855) (lf 819740897712603164) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 8265006136212335362102) (lf 942187) (lf 942187))) (node (node (lf 12013707411) (lf 3342697) (lf 6789194530728616263694) (lf 12013707411)) (node (lf 97318524510375) (lf 774702701744422928) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 963857187447570462) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389500973) (lf 698140415144149006) (lf 8389500973) (lf 8389500973))) (node (node (lf 18143619768329) (lf 107212584583192) (lf 101165136543766) (lf 18143619768329)) (node (lf 101716973740181) (lf 1008901980485435408) (lf 101716973740181) (lf 101716973740181)) (node (lf 663569) (lf 810743593928343592) (lf 663569) (lf 663569)) (node (lf 1684411689229533238) (lf 1107976778201088038) (lf 1684411689229533238) (lf 1684411689229533238)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 1098953083653980168) (lf 2617368583)) (node (lf 1351843) (lf 107214061027368) (lf 6789194543922755797030) (lf 1351843)) (node (lf 1007659) (lf 8264925054926368129048) (lf 1007659) (lf 1007659)) (node (lf 8389402717) (lf 8264952088618760306734) (lf 8389402717) (lf 8389402717))) (node (node (lf 7527046286980775231620) (lf 3178821) (lf 96766418878476) (lf 7527046286980775231620)) (node (lf 90068884478223274941366282) (lf 900827140743299136) (lf 127557308317776) (lf 90068884478223274941366282)) (node (lf 565315) (lf 9297933718055750565916) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 7896125303430559924288) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516339626131) (lf 3441021) (lf 127552879132686) (lf 99516339626131)) (node (lf 26941189365801) (lf 819740897712504848) (lf 26941189365801) (lf 26941189365801)) (node (lf 614411) (lf 7822203200455068467230) (lf 614411) (lf 614411)) (node (lf 1135037413527748780) (lf 747682760227078164) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 828746454143238280) (lf 963853888912908312) (lf 792724797103849504) (lf 828746454143238280)) (node (lf 9002857884217955877012) (lf 1135007169977434128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 918834384642424872) (lf 5839167571) (lf 5839167571)) (node (lf 16577896681) (lf 936856485035114564) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13745036271621) (lf 3178789) (lf 6789194527430081380360) (lf 13745036271621)) (node (lf 1026919682631049378) (lf 864785697394393132) (lf 134151559610406) (lf 1026919682631049378)) (node (lf 4362575901) (lf 7527136356769936703512) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 8265060175009817395246) (lf 14832738461) (lf 14832738461))) (node (node (lf 95668115988618) (lf 3539279) (lf 5534689832924518449166) (lf 95668115988618)) (node (lf 90673421238059478307602444) (lf 1135014321366990912) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 125908377215173) (lf 7527091322972686172188) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 8265105227498765598796) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822230220957885309060) (lf 94568939094032) (lf 90169885884436) (lf 7822230220957885309060)) (node (lf 35737416572945) (lf 954849988058529808) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306960662733) (lf 7896026205547059920926) (lf 130306960662733) (lf 130306960662733)) (node (lf 892977) (lf 1044920335768289302) (lf 892977) (lf 892977))) (node (node (lf 85835946946058649289785356) (lf 810737553593761820) (lf 1107982273275625504) (lf 85835946946058649289785356)) (node (lf 135802505339063) (lf 1008923970718318608) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470319253) (lf 954875276826345512) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852565098911132447113276) (lf 1107999867945271376) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 6493893499862860808200) (lf 1597587)) (node (lf 999886538786652302) (lf 774708756708950046) (lf 6494001601647080685604) (lf 999886538786652302)) (node (lf 31339772715033) (lf 7379409281792660979736) (lf 31339772715033) (lf 31339772715033)) (node (lf 999917328870719638) (lf 7084369473998944649260) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 1006739467) (lf 3440943) (lf 639588115048153100) (lf 1006739467)) (node (lf 1035927981061849222) (lf 954870335063883822) (lf 8781695110963702595632) (lf 1035927981061849222)) (node (lf 4362592311) (lf 6641539521041959993372) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600452128) (lf 7822338320538517733428) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 44532435656713) (lf 3375457) (lf 1098956382188863502) (lf 44532435656713)) (node (lf 1433647) (lf 1135023667417153620) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 9298113862040845713436) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047028777) (lf 85221546655756) (lf 7047028777) (lf 7047028777))) (node (node (lf 100615985488007) (lf 123156241842192) (lf 10066591766) (lf 100615985488007)) (node (lf 31339638579221) (lf 918828887084204048) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920488879407054862) (lf 9298113863140357341214) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662549) (lf 11007123492) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000375941) (lf 3260685) (lf 82472499068936) (lf 10000375941)) (node (lf 53328528777241) (lf 963857187447791646) (lf 107763145932836) (lf 53328528777241)) (node (lf 12416622745) (lf 6641602569237720039448) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 8265060173910305767468) (lf 1810635) (lf 1810635))) (node (node (lf 81000834017446539126980612) (lf 3211577) (lf 828739301008474124) (lf 81000834017446539126980612)) (node (lf 57728185999397) (lf 1135014320561684532) (lf 127556503011396) (lf 57728185999397)) (node (lf 1581121) (lf 954848888546983964) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 7822338321638029361206) (lf 1990885) (lf 1990885))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 8781442890692871716878) (lf 7748434236364146507923)) (node (lf 97318524477583) (lf 864774695634010128) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 7084324430306089467934) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639757) (lf 792718756098211854) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31338296188949) (lf 819738699561877528) (lf 108861718052886) (lf 31338296188949)) (node (lf 103916265447573) (lf 900818886352863248) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395921) (lf 954858784151683112) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880247) (lf 936845489918836784) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 7305649318299359805448) (lf 9597689991)) (node (lf 1351717) (lf 105564055535656) (lf 8560081975002093977638) (lf 1351717)) (node (lf 1548459) (lf 7379508360984463310872) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 7822239238048180518958) (lf 6241820701) (lf 6241820701))) (node (node (lf 1140973579) (lf 3162439) (lf 8707691942095406694412) (lf 1140973579)) (node (lf 11745452171) (lf 954868685058244672) (lf 130857722298476) (lf 11745452171)) (node (lf 1614019) (lf 7527055294175667142684) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 8265096213702441074752) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108525703317) (lf 3383707) (lf 82473304375316) (lf 117108525703317)) (node (lf 35737416622121) (lf 954848888546885648) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679437) (lf 6715425577628246376478) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 10403086356) (lf 16040943791) (lf 16040943791))) (node (node (lf 101165338640520) (lf 1008913529116033048) (lf 11140382752) (lf 101165338640520)) (node (lf 31339772698647) (lf 963875879145439248) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 1135007169977434152) (lf 14295916691) (lf 14295916691)) (node (lf 16510779624) (lf 1071964473856475204) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 40134926016521) (lf 3309861) (lf 8560081958509419560968) (lf 40134926016521)) (node (lf 1368103) (lf 954857689941966892) (lf 101166881374256) (lf 1368103)) (node (lf 8389107765) (lf 9298023787849274884120) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 9298167915131978907694) (lf 794719) (lf 794719))) (node (node (lf 18143082831885) (lf 3473749) (lf 6493929531958414721038) (lf 18143082831885)) (node (lf 95119232770189) (lf 1135017070347386952) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412670172896167502018) (lf 9297978754052024352796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 9298167937122211463254) (lf 7047274535) (lf 7047274535))) (node (node (lf 47830836387863) (lf 107214061027344) (lf 9002758786880050085908) (lf 47830836387863)) (node (lf 106114751783085) (lf 94560953106448) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 7527136360068471586846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 663601) (lf 96760244731931) (lf 663601) (lf 663601))) (node (node (lf 85837127663780156267462668) (lf 864780749122306076) (lf 1062950674377408544) (lf 85837127663780156267462668)) (node (lf 100617327796375) (lf 702645107438092312) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 1008922871206674472) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104060407996) (lf 16375513115) (lf 139104060407996) (lf 139104060407996)))))))
set_option maxRecDepth 524288 in
private def p39926 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be413e54318146033aa17d42f138608d44d7542f845e091c515542d8966101aa15c1350349509e2db9426a853239c4aa88f2a84f039c3ae9150a84b12bc26754238172345a49bc8cb126d508605180f0a83f028c069541da67211bc3c68398a83731241178d48a66307b4998864ea83303d416d80a30635505e26f86670cd2141a9d5c81118fd1aae9d594168d531aac31d86a8916f252c45b5417a82e304c1148c26a82f08bc11d8caca82b5054a0b824d046e3072a0bd415184e08d463e5415845e09241238d84841307ac10453a7a74e093412482431811504e34686a2a8235044123823504822ff2a08d411181208a460e5411845e08ec651540f81460342a06c1f103d60342a05c5dd0f21502605180f2a80f0edc0b6540584b60b6c010540396662cc41168b48a80312b426553ff863e1d8a9fec0130dad4fee1a08762a7f321f44a2c93b12894fde1c7846ea7eb11842368312a7e7096438a86d6a7e34c2c41753cb80be4f2a9f7c08510f321e49f6c94f10614fae5a7822d16cd4fa600893e7802e03ca9f2c2d906994f8e4ab88fd929623f29f0c22b16cd13b626b84ec91bf253446f53dfa7be4f848f082a323a54f8615d82af23914f7e8e591f10552475a9eec6410c9a15fa135c25104d54f6e088811f023a43529ecc1bd036e070c8ae53d7966608ac59f53d5869a1d8a9e9cb47167a062459953d19f223d840de81b11e2e01847bb53cf89ae1b7429584eca79b1d8c16c846e8f0f1e1c3274031874e1b7c018826ca7970b6405380f08f631ec43fe53c9826a05ba9e3c4bd0441036634984bd1019035606a800701b14c4625a9310a78b1a3c3ea880aa787079c253817d04294f060f384a901d2085a9dfc4b1277b1eec405422183da08829ddc4b10d16202c388848d0cd61ffc39484d48adf1a2c9db456b8ad618b42b753b98ce21e9440053b7896220329dac68503ce08bc0bf82132767184c9d8c82710d94ebe1248243275b204460a53ab8492090c11b8bfca753325c4098c7ca74f4e9c609824118f94e9e11d82471a114e9633a87fe89ab1ff43ff878502ef1bbc36b417182e200240bb44d384ae00ec37b83c304f5026e26a845b09a5026604d800501314e7e0238500903f20c440ec003103e207299ec72d0ab947ae052857101a5444e0379112a3b71eec40586430f21466e1bf933ca32b248c42bc94b10ad444e270861b0e2e146a14cc4bb101d03e63768726809f013c0288053009a044408991952226466c8f591db00960cfc12c939f0e321c5414c840301f1086e36f826a81f303e410d880ea73f012c8cbc259053946560898111009e0144026804b09c24e7c7b290f9232a465c19f871b01f2146c9af8691096a08829d1c25927454e8612c871b05394e7e0888051009a4e7c8ef804b222e4d7c38d84e101f2068428d539fa73e0444028804d2742477a9d1c3f9053d4e8619f9116a73f044c08891eea73b10e43f3539b896e20229ccc2590e1e0a729cbc39708dd22fe9c388bea72b04d40d448c1927623029c9c25905314e4626f8257009200829c7c53511014e367a8864ea7174e1c49853898df2012428148db923a236a9c3c94f10f14e1620a8c2ca70714e4440c70d26fd209609b846e867b209444040ab83e202aa19bc33d066e11ba9c0c0a901e514562708514a6ff138428b53758e261c6c1a7536989c24dd2434d36910d14df62cd937b905221ba9bcc6f30ea14dde49c895085430a8438a8719101d4dd638d8516a6e71c6414f537184b20a829b7c13503454db62e486a2a5e719b4979536b892a081a478c8f126d3257c48f536782d20564010416382aa058c01042078ce6081a9b2c66f0bf94d8e270851aa6c3138438d851aa6ab07ac9aa535f84b21c6c150535d8916134241ec94710794d6e24684d0a6a707ac9a9493992be23c2458c947127120b641688b0a6b3253c46c53578e360a7a486c91f120b257c48248f5909a2482414c82911e9224e4aa8892921324a44864827904e24229a5c1eb26954d5633b9353891608229a8c8db123a21fa97ac67725e94d3e455894b10c14d2e33c934aa69b07b40f880f2a697126410453498e521d3a9a3c8ab1296255a9a2c827116e0faa9a1c2d9069d4d06978895aa67f01ec82349419052250299ec48909954cee0648208a673096c12e846e909f18b4427859f105a23da46bc2d90631220e441894d11ad4cde24b874b10014cd602f8095000e03ca989c49f26254cce414884b0251217e467884d92aa217a415c82b1099088e0778222a66304ec110532f8762233c454c95511514cb627184e50c9d4cae241866525dd4ca62eb8612a64f1cdc17a5325871e4c8e16c848f08dd4c860f2866503f54c7e0a081c8a5f718a497d531d89224c6e0ae92e8a633123c1c38318a62f0824102849102e54c56199845507d54c4e1c683eaa62307b40c98220a61f1bd4282530d90ee4c2e4a68882a61302b4094492b81c6443a07bc0f7001e03e2452c82d1149206e40d892b0d7122864a188a09137257c44d5307826a0082982c1ed04454c0e2ed85fe92a725544a95301919a4bfe4af886890e324a443852fd88ba102297dc62d0b3d4be624384caa5ef123c18a52f583d60334979c49504114bc64158864a5df079405a81fd25db04a4975c85f12aa211a103c1eb02be081a974c1eb040d) (ReplayFast.packedGroup 6 0x492aa6fc8c710b9537625684cea9b71c4c9b154d9897a535e3499304a8cf00bca3354d58b16491275dc6e109dd3636a6a8d8d02fa3aeaa6ac18102fe35c2a69d12d0ef24912a68d2450b161de492154cf89720872a66c48b25d1532e257821ca9835304895524f8c1a493aa60d4bd29824912a64c06301294c5e98b923b24420abc91654c78d5a13b2a62c0632625530e346821ea983162c92054bf8bf24c3aa5ec0650a29255603289548ab7156c05554bb9f3a193aa5cc823110952c62b184eca9331b9c393533ba676442c08190b880af015c19086ff0521494e3be877124a5523697e84cca8cf158c9e747858fd21e143f3545b8de2140aa2ac0610129501e3469304a77719b4102533b821a046485053278c8617fa98bd31724620aac913531785660b1490f531386824bbe38a91969a1f1b74a1b495f8452343a28cc71b0a31255638685188f0f4cb43c3494f8e2252624a6c05128a920d62948834929707ac98b494789024bba150c2590541250e24193269277137ca58492d806e0242494c05f0121249e026948c923b0144a33491b89be516a471c05d11c51c0e26c8702923304dca03421b84a2086a0d5c1c30355245e9dd856e83f707940fd421183ce084210bc1e7042d245633b933a8fef1fac3fb426984a209a2136c25104d907f60f281fc83ff07940ff41f783ca07da0fcc1e503f113ae26b84ea91ab1054989421983ce086210ac1e70429084e0f38212851b094c146450d89b21432148c25305210a3e129828e844712e411148bd91aa22f2439c8d510e5219e46a886690b7235442d48c592522312489c929124d2406494890091db24a44764823923a208a420c91d108123ae4a188ea911b250c446484b9286212a455c94b1155222e4a5888a911f2554447482192aa2082473c95511cd231e4af88c68267257c09948b392be22ca43ac93b10e90b5e4a382d69077253c41d4819929a206235cc92d0d7118e648d86389223245431c48c9922e18e2463c9110c71231648c8638911f244c31c445991921162428c8c708b12086462845885af223c16b413390a204ca001c8210005206640c80029047208c00154b78d9a1d3aa3bc1eb28ed52d63369412a8a71384a29543384ae50ca99ec4e326794f0634393c080630afc018539f89be4e7a8cdc4ad23354e8e03693a2a9671c3c07c52f383d64bca09fc1ef027d0b8e12d82e28537096414d455d89c61572101c1eb040508160f58204841707ac105427d84ae09f213dc25704f509de12b827684f3095c13c450189be1402283c4df0a0d14662708518873309741cc45e589ca179213ac25704e9087e0f6821e844b07b4112421d83da0872281c4df0a0513fe26f84fea6e701b49b954898e2e5222a34c06d28d10bf612d82fca78b12dc9e2535f80e24d7a9c4c4df27114cde33a9336a96315d428154af8316008218ec3bb08dd0a760318259067e0a7218bc31708be0c72a56c53726fd52ae0329362a953019404a451b89c2146aa53c017019d529603294a38e264dfaa50c7290e990fde37883f6a64b12cc992486590ca116449488c89197018c49b48879196221aa4fc1a9002e03d2a4ec68f0531526e38887290dad526626f875f28b5525e0489495800e03d29b9c259080a4dca1fdc25907f61c6414d47578cee1d5a49bc259126d524e49088fb92aa23ea42fc85f098d1e1e3c3864f02761792a48c07126c113be26b84ee8527094c14942fd8e560bf2a47c0fd01094d5e12c93568c4b094c312535787f24d5aa46c6ff28cd51b603593628db71b6ca1b49378e3251b241bc937106d522e386851d26fd5226270806f0c36146228bc70d09c2019428b54878e121c9a215c4c10855210e4a68842a90b1a2c35348c392be230c22c546784a60ab4a3354838dce0222a40c6cd0ec551fe270870d0a7a145aa3ec25926ad18163e5840c8c03180431e8604a8f700e404854798f96188a282c4df0a0951de3398204a8d71af43b143f789be010ca3b43bf877e0edc23743f587ea0fdc17d54618d921b2c01048e389b20f94381946b28c2238a29ac4e10dce010c29a94778af6140a17ec33905fa029c17154758336077aa39c72928e31eec36b546f8a6a1c9a14fc259053d146e3e5851a8117005c06b40898e521d42000c0890002022aa36c3fb053d4e56394876283a307449ca53ed909a21aa46cc2e108dd1ee69f688d88f6f08040ba46b38f721acc3db546b84a61c1c14954698e1e4e8aa33c3210521519625e869304410bee18482fb08dd518e9ac88e0a8c32474442545f8c8a15f2312c3230521188e31186430c4951760389368a8b71e1437a86d6a61f137c987405987ca0162381c7030c1a143241ad43700a624d4043840f923a20d2206c40d08c6103aa2cc037283d00c6128803080b3094c02c5457801200140d1545584a60ac414893f1010d016637f80590525144e2708512a8a701ac28b43d98f861f140d343d587b211741ea54518cce513e34486a2a6af01c49ab544d832a1a44310544b8c76512625b880aa88f00dc048800f01a551168fd81ab838245b20d3c1ab0022069aa21c7c52735510612b804104e950fe2128417084231a20dad16d23f606d48cf543d826a05b2a1dc6670d451d5e00b80c3262d1d4e3ab86bd0ea550e64ac88979286225aa1bc6fd0e4150d61688332a867)) (q (ReplayFast.packedGroup 6 0x550c6524a3391324bc40ff4a3194622dcc6c74a31ab5e35f45198a31122d2dcead78d7d091a12c42678441183e09245b956238ce21234aca562185a20d7417a561f8e7619843fb561d89321ffab0dc499040d58664558894ab5f56bc40b8d8eac2f172c9225605828217baafec5530ad956de37780889b130a54a1643f59b120fd4adb8d8f049a2dcaadbc3f51b1256be34586a50cd6204c6c8536b8e521bbc3a64d8987ea36246528d7d091212c42678b730476110460f4d8987ea35f41fa8d89183e2dcc12495b71b1d36266c48d91091257546054d8988824bd46c4936b1b16196cb028d630f2a11fcad7895711561224afe81411a6255ac6b8838d082e0ec2afec4892bf95816244843b02ba57f60f0820303b600dca2a55afab5e1fda1fac3f52c0a57ccb0195fcac2b154c4635613871e0f4ab00c7a52c0158464098d10ac1f1bc428248c5918a256ab02c22b046a5814b064903905a240ab06c23504722f92b05c66b1a2158264188082ac0f19acafb560596b6580e33695f6ac03125c33587fcabff154c2b355fd9a0208a45ec55fb90223b4aafcc1650bfd57de34586a4abeb1cd42b355f39da208dc5ec55f184320facaf7c8b710d957b638a829aabd719b497455e980d20d42af3c5df027d5796153925eabc7110426555bb8d0e56eaaf0c4b10d16133c3ec880a87eb57741fa55df89625762aeec4b12bb71224aecc441099d575e25884892baa13424afc95f046e08b45ad495f92be2f92aead34b0cf20c343ff55d382ba0f4aae8c4892b270dfcac955cf8bb6187aae6c95711560ecaae5c28107d15726335958cab8f154c2cf55b980d20082605c44101352d062e686a887eb1224adc95c1168208a411b8c0b190207acab8866d25d21224258868b05f6202c267878d026e0edc1fa8398ab8b320411b8b40ab87302c1148b40ab831224ad055bf866a56f645088b8ab7703a410c536f80de4dbaadcc22f044e2d6c1198be52b6f19b497a868b0b9a1a9aadad37b0b3d56ce2558437099556c63469310ab5f1cd46c44851871a0a0442888a1065d56ae25595aaab5b12ac24695ab886e133aad4c7170a25569e0a481faab4b11a418a55a38996119418a55a189621342318c6310ad9567e3459584ab3b05ac974559b887a026aaccc7a70ff9565e47e85ecab2b1e943fe5593895a1342ac8c66d2999563e1c688c2ab1b1a24352558baafe15a2ac4c47b0cb602ecac3c14f03fd561633386a4ab071c3c14d5581914a23da0e2d57b038955fe4758862aafb2564475856caaf7213442a545b808e516aabcd20503ea461a97cc4ab085e4be2abbc04504e955d621b809aaae71bb413b55718cda4d4aab7c66d041155b60378514aad712ac21a84ceaad3212c437550f8dca543aab3c1cf2855559659c80e91665255629e8954917f1b8c1d488be81030134083808090f30704a86887900014c1e0339306aac71c1c1485561aa1e044c9f7555f826e0e629b8c06926e15576014811327de54daaadd3710692068407d5559913a0ccaaabc33311422142aaac03f01a5554e25e86931015554623d838d2a9f12941688821113a0d74199554d8d16202aaa5c06b294503e638480f89d7717ac75d55498b3e551e41488c8a5df01a49775545881e24d437f8720aa87122c2674329813e0a34075818310390a4e36f80290dfe0134418882f270e4c2c10d826d124e161c149838d08f60c9c19495419186224417a53ffa7fe0a42a40c6c7290154fe37b8276a8df1baca37552f8df254baa92c0452a4954f63c483988f6f00fc3db43cd808a1bdc1e6827aaa77241c307553980861402a9bc6df2a1d54d637c80490a0d0296052933c85c71cbc17154d1871e5342a99c02b010d523e012804d291d54c61e1827aaa5f0124282493b8a6624eaa96c6dd2a5552fe02394be9277010c49d552b89de13b432d95298bae549e2b688eb119118963808624aa4b1bb4a91c3c104f55486380891c8dc70ea4371551f8abe547637284eca8a71c34a2955178e02009407e95168dc71b8c13654b18dca52c2a8dc5590e6154661c7840a917f22fc2145517865602149f88290a8a714e4a2955158e1a1c9aa89c5390e4d544617c846eaa1f00b4173826aaa1b00cc1d3826caa1723f448848758dee09ea05ec0350a4202f41364841871e12cc205483f8c76188241cc6bb04f11ac624788d6849f0634a02412f8dda09e205ed387126250da02ac20f013e0b9c016805504a204bc0fa80bd107220fc4208843103221d443f80eb0d62093c1af826aaa13190c3514031874e00c445f842caa0f1c3c376829f232e09ec9928278aa0b1be413d550388ca0c6241ec83d0005540601e8541012953fe37c8278a9fb01840e98090a9f700ec13a54f980c2073c048547f80ca51faa7bc03d0a860252a7ac15d092219dc97454f3868603d22c3c6ff056a0a422c0c5810c7e161a9b8c3490e2a4dc2977c34925dd493e92791a6a9e31e7436b54ef8abe1d32a76c89710a153ae38c9196a8170e5ca0554e985c21b5aa73c6ef0fd153963d687ab0a0d538e2fc8506a9c31b143a654d5895e1342a69c7092729530632185fc8ed344aca6a94c10ed214f492054d1896e11ba897c30d07051da6a69876929a144b633587f88ed3019492294e1225a1da4a6d912e87e70fcc0d454e180ca49142c693630e26) (q (ReplayFast.packedGroup 6 0x7bc230846d1e320c4c9c8969b0dce1474a8a96da885711842368f1906261f34233842b0a3a52cc9ccc34f2d1910aea2981f103de11842368f1906264e44b6387cd1f86119c7c7968d069e1c3c14f83db2dde10ac0298fe48857192c32085fb1fb61c3c9cc8833118220c49ac90012dd65494b5e8fcf035e0b0c21556ef8e1e0a7c0f7864708ce11ac32581ed0fba1f5c1e6840b0c3a07840d256c7804a00ac7935399823a021404182c3036e3dd49d18fce9e333f0c78c96c70f9a11b423393992ddb4d341a853998f9a3f0cb469399172a0dbc5c05399a7325a3ab75cebb1ebd3c663e68f190ede3f0ab73c46108d61c3cab99687053e1e9c022843307a55b863b78f188f9b5a6c39487cd2dce5b82b74c029004a3c82b73c6e70e9e118432384670c825b963fe87d71015543e15c950eadc3402c7fc56df801a1b5a3e6d69b201611b423083132dc21ca437996df03e207bc9c8825703da5b8c3e6854d07ea3e423e6c71109c24d8c3e686d6adc35b84b71c64708ce202ab70d69b0e52118423683130de607c40f793910c8211ac32581ed0fb61f5c2fd96e104f60f4cb5e81df0f861f140d656e18e12095c0069470adbf07c40f793910a3a528cb6ecf152db73f6c2918fe4adb302ec5ca56d78ed63f7ab6ac76b1ff95b4e0268f4cada31dac7f456cf9e4e5b0637896c0ad9b0c7cb4656cb8efa1dac7f956c98242044c79556c7823a044c78f56c5820e044c78d5537857654dab61c04728795b062b98088a0171dec7e14fb7a0161c543888fb6a017402c38c8fb4ad7f014c28656bd83de07ac022816ead771ca49f956b985523e5ab5bc4df09c21532b5ac6f12d555ace394880cad631b143a856af8dba1b7c7dd80491f2d5ab61378312ad5715cc28156a98afe1d42a30c1ef03e25182b53cf3f0b2e3f1ab52c5971e7d5a7eb4f8fbcad47151439356a19f7a16247df569f9f7e162c79f569bad363f0ab4ec11b0ac62e7a02ac1b100a95a6e3bb8ffaad33027c08080bead2f3f942938feead2b07c40f69693869203eaa2bc1f51f210fe61fc9456ad2303ec9c6568fad1e0c941908fb4ad1f193432386410c963cf4191938cad1b07c40f680faad173eac1908f42ad0f07bc0f89686a7ab11b423393d4ad134fc4042568784f2095c3608020ad0b5a1415d82af1f295a167d082a31f655a0e0bf82128f6319c424987b0a59709349655681878609dab3fc0bb03f955fe2d38655017607f4abf966eacfb1bc437785faacf722dc46856798e5a193ab3bc25b04b20d32b3ac6592b4d59ce9a5803f2c7d59c6122824b166159be32a95fcacdb0db403d812cacd71964121965cacd312d40c9821caccf1a440ca821eaccb166cb31c8291215598634881950441597e25a819f04390bde32486450c410bce17b844905e5597624080b503f95966965960d96b208b45b852cb848608dc65152bd93fe090c4c45093a57a424c29192caabe719cc3d29658a7c719743ca87f727c63632abec66d0d4936362eb85f090a31984abe961e87eb0fd44288d8d2c1a57cab0ec6792c3958fe33c963eacb719e4b2cc4990ff9595e0ae83d4acab1bbc3a796538d9a1ecab21c6792c85594622a83b2ac9f12ecb1dc7c30d1e202aa3bc15f28ed35c62488d709b1b0fd4428963b1b1958462eb88c69b1b0fd4b0196108fab1f546c6564d82be17f2b25c66d2b195846b0396111a015926345964789762032b22c66d2639590e0ae963eac8319aca42563f89324ba2b1ec499269615e49d2563b845208ac5ec563989625602b1ac66b0ffd257e38c829a922f1e541d843f5922e21441fa962f12be122cb1a56378e665892b1ac4412bb258ce04d9631895a0e0ab17d5f70d5258b633485ccabc3123433595e10ff958aeb10833311362242b05c66d2c1558a62569627891a5762b12c48d0ffd57361aa8c0aab8b12b4ae1c48b2bb156be34486a50c7a1882ac0c4870876133a7b4c0692725363e1ae82d10e7202ec17a4d8d8336102a6b8c15d040531ae379827898bf03a45e6c3332b02167a5dfc4812b121e54433895d2c3d2ebe1aa84d096b7121c267491790a2245c1178b5b17112e76652833296b70fd44288917045e2e741b78851122e08bc5ad848b2b56317c5e6848b041235c49748141015a107c0be89c718d62ebc5df8d8b895a354e21e84ce98d7129c168828118d6354a6b8c7330e6e1ffc5f34d5381d20cb2635c89d113e224c45b9621088e0f9a62fc233045e19b45f24c4380da4e4a48bcb5b10a20fd448b95c4938f11ec4e34917891619b4ab892e9015a05046198c431aa656ac635836f122e320c24189c718be358e21e89c98962133a4e3c38d082e09841d6961905ed245e4e489c7122d354e39987370ffe320a5adcb5b10a1350637982769a631f144054b5bab8608bc1138b5a994b21c44514c1f891656aa5b9d347075d28c6333958c90a30fd45188d912b5e35f45b98851095a20446c78437087a11043458d63183e202cac287d90f860f646c58d8d0f2a471a428cd4109061fac6a982d106ba12c44088d8f086e10f4220868b0ade35c46b18d31183e202c3ac84a505020fec3e183d910a236347b44b73946236441fa8d410e6e120cad78d7d1a6212c45b98811099e363c24584870d1632946b1880b2b0a09843e28d8b1ae21e540a7838d2b9a1fda5b9c4b10cca) (ReplayFast.packedGroup 6 0x4d347a7969b08da07bc23381f103da3e443dc81f51ec200e4a308021272a28741a6820f044e0a7c7bb89b70336559a3dcc3f91e6202c47e1846d03de11840f581f113da008401d83131f420b9c658432387f23cc40588fc32d360c8c9a6846d08ce0d441fc90052d1a4e847a785971fcd0c8e8028fdd08da07bc23386410c9607c47d9834f06461ee4b4282ab0de600ec13d8fd10042134c1e090070c063d842f58a9e8f7307bc0f581f11966295c01080391f2207d47b043f987f202c4b4d864708ce1b9c2a287270e1236da215c5e702965af47ae43f988560fe438a864708ce34c414f45638ed63cca1fccafb1f860fe47f9876b1fe10fe6058842b04b252ccb4d81ef03e23c64379803b04f65184010829f09c24be474c83f90ac61ee21fcc4e107f13a66270864d0c8215fc0f581ed140e28dc56e822b1d313c667e180b108562bec793864d0c820964a59857f08da11841898f192d3a544c7ef43f987f23f52793c2e528ce494c793546780765a1a9f1cf3105ce3e82929cf1905ce494a793cf2b05ce491254eca9d1e4d3e4e387949895f711b4233842b0e1e2bea74ccf8b1a1b3e242c48f92953705349f149cf8072076a215d34d0855220632686470c82192c79482e7297510ae230846d139e0c4c21580b11f865a6c233834d1d322204b4794d313e60b9c538953710fe236c54d94672d152a6e08d8977296529c67a783211f6527ce7ca83211e7522067e18e9908ce11b41a68d0d08c2273c18980b103d622043658a7113e60b9c05d8f9d153652b49ee488188563f0c74c811b08ce11b41a68d0d08c2273c18980b1296652c428e8881172a0b9c7cd852b1f41220632686470c82192c5c0888128dd52ce0f781f109be00f401054b188563f0c74c811b08da343423089cf062602c432681eb0c8e1904325857f27325a14a58853d28df51bc7d654b1ad0a193432386410c962204a59946f854652ea74cc46708da0d344e7842b1f863c8c78d8f210546043c1908b809a1b10ac9a68d0d08da4d343268e9908c2273c189842b01623f0c320946f0afe38d4a2b82e72d3951be233846d069a046c0f781f1007a518401086d112fa1d8cb4754578b163cea9cccb4f171602ec5bf4f5b88da119c9cc4f198efa3cc274cc46108da273c189969b0c9a190426f86c10d9e5aa254ec2e71f35273e21580b11f865a6c326846d03de119c32081f104ae4e4401d857f28c200844e7934d069a343454e93952d1d2a7654e85631c6b162c7a14d0d8b163c6a4e7c4e1016211840f5846703da3ca47ea8563140e28dc7c481f5044e08ac7ad89cf15ba07542654a5184ae00ec010442b9e563f0c21581171f151f360f581ed143e27bc11389b889eb07bc0f88a4f14a20082215d34d1f5e3cac0588fc308da07bc230846703e20d347a4832112fe25f4010803b062649141738b94816311b423381f103da10ac27a883d1fc21f347f980b1069e03ec2cb8f4881633f0c215900b09ea02c438787cd08da119c57dd6ed232d2be69a6834c8f731ee4794483d8efe3f0a3dcc5891e6513ae326846d0c8e119c320864b03e207b41a7969087f316247ef40b18c9a07bc0f5864103e207b47988f171fe23f9c01296c90a4e136402985a90f720b9c7d08257272215fc2a58fdd1a1a2be457d80b1004201147b084eb1062021404182ad058606bc0d98fb307f23f42275d359103a051c27547b99e623c5c7f88fe72d9216a40298527004a19340f781eb0c8207c441e8fa104ae4e442bf854b1fba343471a8afb004201141378f611d3205240a780830f7213aa41ec5a900a6149c01282b9010a20c441d9699269a3d3a27ac42b20163f0ca378ff109ea1dc480244f59f8610ac805946f1e2e5b247f88f3103e207bc2708f1904b20084011864d03d6190427a857f1fba158c41e8fa1008a3d84a2b8b5c907b14b4a58950e89eb5a6c394900b28de3cc40f881ef09c23c6412c802108563f0c23684610de24e441898fa104a20b9c3a880471ec23c5cb648f31004607ac2af84f509fa552c7a78ba116a225e4026809f2d32051c41e546f9e3210acb4d946f2ddd5bd63ce8790a8df1b9c270872927e61c6c326864108d6192ca3e946f0f7e15fc3c8879d0e995bce12c96ccade33f6c2968feeaddf3f0c215877f0ede3fcab75c3f51f095b863ed86209e333c6478a56cd8dce11ac32587290dae1f743ed87909e333f0c78c82ad1f614e3e04293f10c493c667978f1929164e3aa89c7711fad4e3e7e1842b2d923c64386969b0dce1384326846d08c219049c7857f2a261ca43a8874d0626095c36b96c58f3a1ff2a89c0251f620144042882f261618947fe54b1a6a252c2a59cfaf1f563e542b182e71c694e3e9c78f198856402c7e1846d03de11840f88f311e2e3fc47d98113055a3c647ee939106263e841738b7e9e3301441568113004a158c2968085106220bc9ac930b09da1ab448e82912d9a3d3a215d00b08563f0c3e6876f200936fe1618fd087f30fe47bb442b8f9a3f0cb7087cd08ce191c2158db78e16203a215d4b31f8610acb62846d0f9a119c1a881f103de118478c831327225b1c12b969b0dce07ac320864b2a26465cb4796eb004209bc02285fd2a4a0ab40288cb31b6e02146df882f029e4c2c7b195211e695baeb478a57055a54967da8fad2a2b165c79e54b383e2)))) (q (q (ReplayFast.packedGroup 6 0x18c1a685191ede3ee47a08fa90216083c1908b6a8a330fe414e846b08ce3df4031840700be00147c784610996146457d81ed041e3d5c4f8810d021652c47df4f5796e2106c5b74afb9e7a0aac79f49ed8de60c4413c43f980aa00dc1fc946128ce3e3c233829d08c2132c0f781f113da008412c8afb1ead4e8680593a10b2e3fca4f6cf8f08ce0a7423084cb2d3227b2b4fd69f045608e4509569f940608b4577569983d607b4b4c4f7d9f1e07bc0f8806100aa00dca33969f1eae0964a59802109c23df4a588546ad3f018402a803707f251847c78467053a11842658afb95f61c9ab4eca2f13d209145234afb83de07ac323864103e207b42a286a30f72583c9e880212d22291a28ccf6b05560a947b694571ecd134e7d082a51f6510ae21582bf05663e52215cf9905523ea214ec6470c9607b414e81d30856134c12c89372966188457d969d0a3213d41fa8f8ead3b09640f781eb03e207b4047946100420a7c21a8f8f13da5a66b488a2f048227a2b48c229046a280ab07c1eb03da4b2c3dc54b18af2503257dc70f0d6b10e414f44d3853a074c323864b09a61ad4b7089548d6b10ac26984e10d6a2bea9e8c1eb03da267c9c8ca0f0452290a7c8c7d90c413df60f6809507ea00f427a44d388564d34323846709a63c663ed880a89a710ac14e84d3011e2becb46946700a92bee7c88f9e89a70a7457d81d30c8e192c30f842b03de07c40f683f509ea02c49c88f910ed110ae14e81ed011a018c2158afb09a60fd257dcf191efa515c7bd44d3853a023402f806300ca10ac00281d50c82192ca5884f527a2583c26985fe88572bec3ed84670c8e203a14ec42b053a5a6402f806300ca01847b58f6d1e6e3dc41579690ad330a744968054a8cf0c44a33429da8ae3e7c14e842b00be018c03280611e6e3dac7b882a92d233ddc57d85971ef10a762159685053a4f140f786470c9607b40d18f7705523dac49b947d0c4d0a760f781ed034a3ddc1548f6b298a3de49b08f71053a4e4c19f9690853b53147bc8f712d320a74b4856999ee23de40f881ed052e03c4b48c5971e6d5a163ed96e2a8af00ecb4653d7a8224f5a215c42b0072191c32086a51f1e515ca0153d7a7ae2cc2a2bc1b11ebd500e0f681eb0d56500a215c42b01210fe60f781f107f13f4623086410ea61d4437787fc9a1b07bc0f886cf0da20082215c6471fa224a4b4c806500c610ac0bc846d08ce190432581ed27a22bec1a9861f0d460e0c7d8830d1a1a3cac7a48ff31f1603fca2b4d0d80ca3434236846700c60d4c03281eb03da1aacb42858b20155a160f68f451fd2515e195969ca7a3515c9e896850b165a447d656859e9e0aa479e54578c8e1934320864b248a515ca5d4f919ff20aa47d84f7d9efa0aa47c853d19f5e0aa47f84fd188565a6404881790c8e192c02f806300ca3d5c57d87db0c4e1da47e882a31f5e4e8479e4fd19f7e4e8479f4f57ad0a3f14b5c8fa688575a64236846703da1bcc269827b2d1a09e41e0831113e2015402f8063069a10ac9e88fd12aca3c647ab81b11eb15a76ab28b6b02fe2ed27e8cfd11e7d5a6e3888762a7a3190432585430bfe583a215c31100aa017c032846708da018c1a689f10782134c0f586410c96180cb4d93d115f65a3c5a98bb3167251bc21553d1ad36015402f846708da018c1a689f103da3f44ab28f579e324f440d882af1ead5a6e02a805f00ca5a7ab4cc099012215140318fb12d325a347fc82af1f855a667cf82a91ff15a467f382a91f395a361838c6aaa631bdca9853f1863e4fc22cac05300560214418882f0b2a16449ac88df2a565afa9f8d30b05210a36012948f013e060e0c1882e81030ab419081bb07be02049f8828cad172e5c05d8bc0ad0f11b423081eb03e2034406a80410629596601b8094a7df07bc0f8825900e20082793c6e5006a4fbc1354a51868603da07dc33f01f51ad60f781f114a1060e129884326160a4414680eb0d6a060c40c40fb83e207b403480fa8f7307ac0f68f2703d607b43dc554b96f6089c5b155379f7e3fcc3128faeaa273f142948fbca96302c403284f4a95b14bc7ed546fa0164e862c692538b163fa2805c64d0c8e19043258f49271a16247a250079e7a3ed42c68fae9fa33d3c1578f3c9e4f3c9c5a6823916c53c9e122822b16f53c667c08f91055e3df2788cf111f4e0b1c7d94f11855a0ad47e24f0981d2349a74cc2c31f512bee00980150e125b3254fc713272915862b088c6943b1ca438a846708d61b9cb7993f30f7e102a4fac7c30c3927c64f8805513ea3c9408880ff1e22017c79f49f5823a045c0858f0900be3c6a4f8c0551f023c7c08081131e72017c78549ed83d607b44b58971045626324dbd34d1e711ee6b2c8be089eb3f6c7fc85211fc90fe636086c300410c8e7d185971e7502c6378803d0a825aaa02ad00b01620c8ca59805486470fe47988fc308da118412b800b04b20c4c7d0968505ce13d202ac3f91e6202c47e1969b08da07bc23081eb03e20c8c9a68f4f0f723e444db89ed06263e8402a82e71ec227c401c802093db11b40f781eb08ce07c4379803b04f65184010836306f227d4501834d25f20a7a02ac1012d0a3e8438a82b700aa3f449d18f76936f4d347a7810103de118423381f103ea3d8401c802101220de40ea84cb13191ee61fc8f310162) (q (ReplayFast.packedGroup 6 0xa747f3432389aa5b8a14ec77b1f7902fe2988fe10a3a14bc14e8fd480af0c8c1468055009627c401380bf0a52015c7978025010a20bc20788df126a1b6c79f85950ed63d422cac06d1e6e3cfc3ac877d0b291b6e02a806d0b16165c2ca877b1ed91656025827f1ff61bcc009801508c219043818fb70f721b6c7fe8fdb20061ca42b985948db709fc7db80271ff63f5c7f98ff70e52246c36d8ff48f73009c687405780ae009479740579e9a14a402a804b13e2009c042882f2616119c236834d1f86009c7fd864708ce015ca9287292d36202a356c6dd09d902fe02a804b13e2009c7e28f311e9e00943808085105e4c2c05f8f7700da3ecc383891c817f3d3c798805513e20c8c146807502f201cc7fd80050e02165c802871500961bcc0098015017e0b9413c40bf9ff61ca404f8025004e11843208085106220bc41d88df017e1c0c2af90090b2b13543a64323851a015402589f1004e3fec236846703da4fd4b74832b010a20c4417938711be1ee426c8323063e0d3414a835100da16547e28fa11e623d3c7bb82512ac20b9c04f881d0d5a349c0c2850c8b2b13644f880550096009cb748085105e210c46f93f50dfa14342ca8f3b1e423d9c04f80eb030a062452d88188b2b27c402a804b004e021441788df0dfa143426c8843106209442ca8f3f1e4a3db404f881d030a03aa2cac6df004e1bf47fd81e32aba1df47808f1b0b2a5b3c79547b99fce3ef4440821b1f390cae9fa95130e023f9c298852f1fc23f54b6096d086474fd4146802703da0cac28c83230e0222047a28f091b4d1c062948ff88647009c4f8828d0656193432386410c962e0419189f100aa012cb74808510624e1c28c875d06ba086c8024519ad4e3ef2195c28d06565ba49fa8055009627c40138ffb0e525b0428c95131f8a3eec04286dd10624d6427687630abe1aec044451993e2009c5c093f513e21c02195c9f1004e07b45b38b8101d23cfc7a7877d1e910a364f88055004e11b4233807100d60d3414693f5065614645c0870186ba2dfa195c05500e20a34233806b08da0d340258005004e3fec54f87b906563ecc7ca8fa71e461c047d547b98a665ad2195c05500960cac7e390051f463ccc7ef87018a5e5572195d6e927ea015402589f10d46221420780850f720cac6d38701153a14bc9f147019f8a14bc7dd46a38e021894148832b1e7d0a36233805500d611b4038834d00de012c4f880271ff60a3454f8dbf0d463f1c7dd8fa71e7e3f14792852f2a2d1a8e0138db70d463d443b58f4e8d471a8c417930b1e22249ca9090049e233ecc786c76b1f6936fe299829c9b6f3fec28e829d143b52b47fc47b99e9e14bc7a1428d80aa27c428c828d1ff214c47f7428d80d601bc038804b004e1ee47988f771e9e3ecc538828c8f73009c025807100de01ac3be81839e923dcc7958faf0d46009404f832103051a8e000948f0d4514667e287791f7d0a762b9938881073ebc1908f48804f3fec28c829d1b6e3c4450e89ed00aa01c414e8db7143a1bcc4f68055000a09e417287b904f60f0c1e08f1100d201b402589f101060b1c7b08f311eee3d3c01381b3013e3f9c37984610c82165c2c590051fe21ca43fe874d0abe15cc05f96db10765822041c29d1b6e3c4450e89ed00aa01a4379800504f20b943dc827b07860f04036804b13e2118432095131f7a3cfc7ac8f251eda027c2cb802703663f1c0418729106220ec3fe94ef017d287650e8fc505823e5a50ec2c705723e823dcc7b905920b1c7dc47b99b7e3f1214ec6e70f72095c4f68055002a5b8c3859473053a3c54b428a1d1f8e0b0c7e94a1d853a1ee44f68f152d0a015450e80711e2601a42cb8f0c9e273ef41618fc89e1b3d041618f3e9d3310cc21f81a695f711b4233806906a20a6a50eca1d1d323e9a50ec2ad05623ee24f6c04113d91ee66db8f9f05723f0a28dc46d08ce0fecaf489368a333fec3dc96e30a320a743ed84d30fae5a340228afa8a3314647fe870f26260d0400a806d143a0a6a28ccf9301f6146cb4680411e1a001428c93dd0a723d342cb8fe48a371c3c07d8db71e2e1f6c78980710a3651f2789c64d0c8e19043258f129e2f191c2338759101d3c4e78982bd1e76165ca5d4f139e82165c7e44f0f8f8a102a786c0492d192bee14e846108d6134c1e983072ae51ee67fd829d0f723c547fc82b51f611ee67fd8afb0f725a34002864708ce24dc989880e95f70a7457d8f149b6f0a7478a4afb9ff20b047cf47b9853a3c547fc82c91f9d146618396e70ea5134e28c8f0d1e1e0a94789442b89a610ac78b46a39e3e06dc78e45198a320af41588f948a333ea41538f9889a7134c7d982a71f41134e15a82c11f2910ae78782a91e190a760f68f8f0d460fd414e8f9304b2018ca59936909e90fe60cd81da853b119c32383f928ae146414e842b09a61b9c35194871b6e5262351c51907f2515c3518fb1054a3e7a351c5191f1e191c32087b909c214ec9f786a30072023ca0181bf1ebd1ee61fc94c500c61464a2b8f8f1efa2bec7b786470c821ee47ab85450d453df614e846108ce133a7b7c1f103da0cfc0784f579eae0afc7a78fe70b2e40127abc64d0c8e19043258323864652ea57dc06304b207bc0f581f103da5044b4c808f0041146614e8fce87f33e3c14e846d08ce07b47be83f900be) (ReplayFast.packedGroup 6 0x14347fd40238046016400280551ff6015c373828d000a3eb47da8f5b2a29008e02c800500aa010c02b80271ff609fc02896db06463d6cb478023105e4c2c31282910e0e3fa2011c023010a041c7a6451b8c8e119c4064323800a0154373828d8e521c24146872900160034128c4610c820c8a0f1c05104fe041c042882f26161894929953680b3001402a80571ff601640f1870d00863f6c02196f100a2010401180271ff60944418882f26b24c2c3128fef0242146c2768f9f1ffa157c79382e52905146e0208ffb0dca14347d1425184a20212286c00b001a1b9c23086410e520c8c146c74d01961d3a02cc057000a4e0c02c825182423fba02cc057000a015402080591f62010c013828d04a23f6c7cf8fcf0dca21e2195c6e52a190a7614e8b3b02962d5214ec14f029a2cc2128c64b000a1c340068ffb0c8e0942146c00500aa00fc7af4251a8d25bcc28d862126c1078e386853929310166002948b00af3fec02b80590a3a0fdc50e40bf8abe531a02ccff900ae3fec0f581f100b2078c1288023005600a428c80bf01ae152c188924484a3078c02c805704a20a3414e850d09c24fbc0218fda853b015c02c825109c20a749f780432dae3eea14ec05700b2078c128828d004e3fec14e854b1fe61dac7df429d9f763eac14e80511f763d0c083832b0109152e378893a86573eecb47832a851b3fec28c8005281909460f1805900ae009c7fd828d04a20014025806b29623efc2a58fae84a30a3402c850d04a1152e7a481072d12249a286cffb08da119c57c8a9e84a30a3401382511f8513aea588ffa84a30a74b478251009a0cac0838084865720bc98585871e210a7606d82518ed60942146c059051a0a74038934d1e7e04147c0429d865601c4083829c865701c4b4a832a867b041c7a4432b9e9a041c7e1428d80ae016427093ef008200fc03881e3004e3fec1468f591eaa3d743b585791ec61ca4b4a8f35009a3c9c1728fd0851b009c02c84e127de015c02081e31ff60a344189359270e143475d832b004e3fec7cf900104361bbc172808886575b547e1429da69a09443b58f3e851b01c40428001009a06f4b69969504a21dac7c042518c9a191c320864b269a4e320f1c77d03c6015c02185a500ea07b47c0855107e9078e02b81e304a20cac02c84e127de009c14e828c86573fec0f581f10242033c19e935109d50a361468084853b3fec41893590efa13aa146c05105390946a06805683c7015c7fd877d065502fe4f68f9a80b3015c03a8ffb03da016405f81e3004600ac014828d0b4a152c2bd82508a9707ac0f880d706223e6c2a783f6851b158c7fd41e3804e3fec0f581f103c61df406894b1019e1434172831111ba0a34922450d8abe1ab428c42518a965baa0f1cffb004e001401f81e304a2157c28693590d5a1df428c41e3808200fc0218005015a009c32686470c82192c172850d26b24e1c10d94bb1f36078c08e8f7a8a1b16240f781ed106223840428087020e04740d78f890dfa1434303934d034a3cd40d98f368b1307c40f6805300a201347d696931e8909460f580d483c71b7426b802703c6014c37e8085105e237c28685950fda1fbc7818251103502fe0138ffb03d607c47de8053017e0cac0428831081e4d649c38935067a13ac06b96af286d13ae2af85790af63efc9e78fba867b009c7fd82e50622086c7cb432b83d607c427540bf80a63fec0f581f109d6009c7fd81eb03e202fc06894b1019e157c2bd8fbf05ca0c447dd93cf1f2e2374146c33d043502fe37e8f05015a009c0f181eb00860104b578fbb1f2e02fc06a82e5043621dc43f88df11b6143427685530d0616aca9640bf9ff615e42db8fbe80b3015c7fd8059017e3ef47e380530656008c146432b9f8e52c4b50428d8dfa3c1405680271ff6078c0f5804300823eec7cb85891f7e15e406a82e5043621dc43f88df11b614342c9858f2a5902fe7fd864d0c8e1904325810702421dac9c68ff3017e52c202cc05700b20cacb6880ad004e3fec0f181eb03e2014c37e8085106220bc9ac938711be14343b58f070db616547ef828d0af6086c17280d68b2b1a0c36e877d0b2a13b236dcf070d0602b40f1804300823f7c7d186dd2a3a1df42cac5532a55158ea0685198af215ec7eb432b9ff6008c01580290ed60a360f581f11fbe0cac7d1405980b20a3428c44eb804613aa146c069269901662368467069e01647de8fc70b2e0a3479f44eb805600a47dd8f97065715ec149c31101ad0a360f680f6817f00149a6405980b2014402b80ad004e078c3b58f07017e00140118041010a3e8c14984ea817f3feca5896ca80b33c347d3405780aa015c0348059017e3c447d340bf804e015402b806900b23fec14680bf0656165401285631e49165602a804b13e2009c042882f2616161c3ae8ffc8657015402589f11f8a3cc47d99005004a4e3a02cc28d1ff6016405fc32b0e0202fc7f3405980ae3fec394805500ce01a4146804b13e2009c2ca86db1e523eb47b88025010a20bc985858700b20c7cb4d8fea8db7009c4f8805500960a3402b806900ce3fec39485950db61dec79246db804e0094042882f2616237c7ba8ffb0e521c0c36d8587063e5a6c80146db8ef63e9a2cacfe71e623ecc7bb80250e0e238c0429009105e4fc4b4d429d8efa3e9a02bc28d00ae))) (q (ReplayFast.packedGroup 6 0x19940fe44eb81c60d9c42e8863109a4bfc44d884b119e084409484c70eda0f7c19a44599a0202dc765444d8b8204a2214c7c30fc50fbe0948845108e4bfc4738631042d0fb633b820887bb1d2c9d2433d816e07f2194c7a10dad0c96343880b100e12743ac95b5042d0c863e09470852312f410e426b88aa127c13584c684fb127c1ac82d1098e1164135c3dd06590946020831104f9078e37796ba83070fbc22683ec82f712ec07b40eb8d06175cb328610817f00a436f8834811700fc100808b0f6d02c609b953c813f011ca71408380c204d40e781a881034074151901a80b3449489882a7203d0156113823316c501363e195a88047008c78a8291004e3fec0f781eb03e2013428e808100aa52c4a0680cf04d6157c2bd82e502f6020c12c8021269a01644ba4083810201540f69409010201541488ffb04d6013428e940d0af605ec0f881eb019e0b942af94b1004e11b40f78467069a016404189f312fa25fc0104083804e013428e8ffb0522020402a94b104d650342af857b03e207ac06782e502f609440c1853d03c63f7202cc0bf03060162040c04d0a3a0a440138ffb0c8e192c0328063011a017c030861f010627c4040940d04d615ec12887688107119c236834d03da2e0459a8b67171e05fc0588f6c809b3f0c013809f00aa27c4233806308da017c1a68b81009a01947fd8a7101062e22058cf6b06423cda041c4f50162020c2928fe4809b027c02a80271ff6152c0758065009903ae02a805f08ce018c236834d2d1e03aa04fc2911ff6191c32594b104d60fdc192946100ca018c02f80610c3e1da412884f50e12027a128c1f103d6033c172940d0abe009c0c18250864b0a44192809483071b940c14325852250347fd81f103d6033c3a194b100ca018c02f93d5013d0a4e0be8f648523001401b805484d707ac0f88311019d09462ca8fd483c71df47eb4183806a13b20bdcf971f7600d4286408381063efa087c70700ba4c2c9ff40eb93e22e0204fc09f0c9a191c320864b1fe63fa42c5938c813f11b4233834f013d02fe7eb810f1e850166922810f1e75015e01a86e504d501367de8fc700be5a92025c1ef03e2295452b802080473fec011804d0096015cb6d80592d2d027e0f680f728de402c2cb8fe0810352c44f8404b809a14747e1802300ae3fec236864708ce192c270870d27de027c02a806f00d60d3428c968f0096144c80386211ffa119c236834d13e211ac3ed8407175602042c68f7307be3f2a040cf3707be3d02025c4e100464fbc7d880571f860134011809f00aa01bc0358ffb05261c3428e8f4d0096191c32580810fb6188428940819eea02047e7409f809a14747fd83f700ae027ca2996f0813f3fec270802327de015c2368467069a14647e1876f1ff901367e180231ff6015c013846d03de119c0f8804d0526027c27093ef0a72514c1a68a9f2d1e2a5c010804b00de52c4233846d069a5a3c54a8a9913e20214418882f2616210c3b7864d0c8e19043258f331f6a4e341948f78813f3fec02b8023009a0a4c02c81e31f861b9c0138fd509d601544f880150026012c0428831105e4d64985809f00d23eb43128fe90e521c243b18251063e1d3405f8290813f191c0f186410c9a192c7fd80570046013402c8fd509d63ca47e1829313e2009c02a804b010a20c49c3950f297620cc460882f10864c2c26b86e708da119c7a28587013e3fa41a886a3064a3eb4075870f04f601b457d8a5307363dc41ed8433103a3f240bd8428809b3f0c0f1804d0efe3f82026c563269a138401193ef030601440268f3c8307119c270802327de11b41a68fc303e207bc2b1802104ae34340c180571ff614d438680270ec60cf22b1c18300ae3fec29a84e100464fbc7e1802708da119c025806b069a14644f6833c8a331c349ca433d867a14643b88fd72a6e00acb44451983d607c47d18fdf00523c9c04282e51062035c9ac951e8307009c0118fc303c601544f8883d009600547f093ef00de01ac0c141e383c6009479781e300523e7c7fd80570046078c149802b0a1201d40f581f103da0c4406b857b0b1e3e12149c029005607ac0f880592d8e3e6c2bc829283c7008c7fd8563296214642b185091f86009c0f193a103da164e03494088b1f15241fa41e388da119c0f6834f01ee1424805946f03c63eba28cc5631f863fec02b86e7004e1ca4384858f0e9a1d3c2bc82e50622164c7fd857b0af21c243948053004e1d8c18f851906920cf479385959c6a3f5a19ec121067914667fd857b0af2157c02980270b2a04847d785192ac6220ca8e459580a60214793882f1f564c2cab1459380a649140908085105e4c2c2c587631e760c7c1a495631f29163e7fd8563004607ac0f880d10e96033a2c4c01527f9094639482508ac73fec02b80230ac6161e02a80130dce1c2400a87290dae11ac32585870f221e843ce827b27ea1d3a2c3c0130dce1c2400a94728ac7009c7e185631ffa165c7a6456380a627c4042882f261601540348ffd0c4a3ec22a5c013002a1b9c39487090dae191c23393bc8a1b009c7fd81eb03e20344067855f05ca0c447cb86e509db13b49a8826a80b314fcb5a40239f86001402b846d08ce008c38780590a1a0d448cb450d800a01540f694088647091411c8bfc851b08b4604405980ae008c387800500aa) (q (ReplayFast.packedGroup 6 0xda4253875d278221bc45083351fe30a046f443938d264c441c94d0d9a1a0c821c9cff101b21d845758aef03da12f499183930ebe3fd636b8d0d8f5634327d1c0ef1f453fce137816107a93fc673680e7070e3d5213cc38f03d612440ae88dd079e1bdc3e98279053201047e74b8981c612a45c44fefa2223da48ec4feb912e218a13ec8711142233413e4fe981ee3cdc8884fe79fba35c27f2ca5b19f93f86137940e9fbf031c0104fdda60a028c7994fd7a5061fcc9424fd580da465a7e9c69326213f4698280a71e65055e0ab816700412a766cb868715393f3e31d820a9f97218c05b8832953b2a746cb4fc9953a35226dfc6610e7636fa7e3c07b20a93f1625084a31ab53f0e509832085430a8403494d69f7f1d746ad4fbd8d7651aa54cc2d115313eee1e983d12d7a11ba7dcc28124ad3ede1be91e69f6b1d2452b4fb385023ebe20d92569f5b123c1c784b71f5711bc16e87629f53554c3e28f2688db11a422f846d1ec1324e2db812a984f324c0c48c2689e71534279854e9f4f11a422f83d09f4703b40104fa184424cc40d44ec598e23b140bf8d789f3f03946a4479187261e427cec34929ad3e6e1e883d3008a09e2543ca83150e1b5a7ccc7371c7d3e5e1c987a123b511ae24784bb1ef20c84235825707a13e563e1949c9f270e440104f8f81ca34e27c4cad1083629aa7c2c74904e21c943d58a569efb1eac3f04f79891e4c8c99c83930dad3dde1658a9e9eeb0a048984b9da78212a45ce4f7386b60b4424186610e7602e450e889911da36da1f1c32d07c60842419c8eb1b6d1d5e33b820a8e0719dc248870310664ba4111875702ae00827b8c37706e236ca7b7c34f1eb20d423e9c4bb0fa61f3c7b04f6da422491415491dc9ed7443488582a922313d9e02185509ec74ba4aaa82089ec34ce4a74846e9ebf03946bc4f5d8946127c6bc4f5b86ca0dc47074e638942398a54ec4a315393d66034829e9eaf0824974803f283d3d567368de906c2443c6f48e6d1d6e3da47a8c28106c2475a7a7c0e522293d3693087f324c53d26885911905820aa480c8ebb2219398e24f8e629e8b045485e4f439e4e3cea7a0cd1d067a3bca79fcdc3278234e279ec46f26720b7436b4f3b81ee3cea789c48f1e253cee8878f3781ce03946ad4f359bf60cf46614f3384424c1403380f49e63370c6fd8e030aa6039c2d586830b3d3cbe98084c69e57123c1da95109e53010c2834f278d2612f4aa98221260a1f0c033949e9e4b005c0d44f2386ee0d946e142cb90260b2a790c78b0dad3c762bc85ce9113017c14842cb9bd20dec1658e3107121cdc8f987531bd20dec2db88891a1202d48f68579217922262488677041215e48f642cb887e31f46f4807b06f610cc75b82cb11120e1c73682811e13411c75d91d6911337a4399802706f62bac57784bb26460e4c1db85b71112342478087430e921b5c781c3210ec22022780c5b71db2173c05b91ed061a4302444c4bb091e22242e785790cee3c72446c5512956151a444c203061a47b2165c43f18fa37a403d837b08663adc209888d070e39b41408f010ee61cd41658ed911123c244268f031a113c0684092611d77018c9c9488d891e10fc63e8de900f60dec20984bb05b216dc7808d091e423c0c431884b111a04b43b980ad1ff63aea781c4850cca1ab40fd8f031dbd2236425888d025a0b34056825f06353c0625d8f011e433b642e7873524253c7624781eb04160edc99144f389e6173a134d30d04d13c6e0728687042d3c5eaa9969b01b13c4e18a8f11876a11ba787c693097a203a786c73723e53c262478677019a082c1e083169e0f0a64782c7610dad3c0e0a087ad14a53c0616c848f03d6033475dd3231c6b0ed418d46db8ce61b6a6dfc0b91b6f16acafe4a1d8e762872693c0e31711343e16e951a9a1b1fa43f1872506412a7e54f8eac97131a1410b4afb81b64c1257cc75f2a352a7e4098e94953b039410b4a9b8eb2036254cc0e706652a5e2488702952b0624342821494e305943004a5b8cca597252bc4f30df5294e2788600852f1b5c3e4829708111f263df87c90dad287605c82f493e723b444c497f913623324bac49125d124ee05c966c924f1204abf46e580da556a05ec6e501791d5e0038756923b19f49944055845e01523eac4b70fa9246e23f8a9a922b169cb3748e3847e59d2470c24d2ce1237e342968291bb1244ae948db892e57521f9c47d2b4d07a609c83f2826707a409942d784aa0b5a442c4810ee114e6249853889db121427648838dee5a02440c6952c1d21fe02e956290f312344e4484380663aea41ec0612acd20ee241961e8e0719ccace405b80b61c0a41ac4af280d20ce0f58914844707b411143bb8916081a128c6f304a102c61dd80b0813f1bd404f481d809253fa40dc48d2c691ee602494328eff12c49db949b10151df625796608ee3198cb3f476b8cc6217cb3f47078d1a1a92380d38907ee0c4a37ec2092ce6034a36dd2e90412028c9b346ad8cba052c24281fa8d471a2ca24464d88ea0dc426346258cbe597219ec6630679165e25a838f032610c47874595a76608522c7c2172ad204aa2c6c68502fe08522c5c375128d161e31d86430ac71eb4afc454b832612d420345398f4e1fea29ac48d0a3312bcaec450d869e0d4405195b889eb123cad283d089db) (ReplayFast.packedGroup 6 0x203e25d8289087e203c3d58ff32719203e25d81ed01b20f8e3b0875f1ef104be21f8813025e0e3c1f187d58f4e124c1f7c7c528961ff21f1ce7f096e1f543e2836509423bfc2058409032609fc6d280e3171221bc450833506231d64a21412f825e0574b1f812f02ba124473188131d9239fc1b283111c9611d416883452766369407183e3108a224409487752c410d1605680b9041619dc77d4311902639fc1b28ec902ba1244731843f0eae401477d93b31b4a038c40787330e9a1b1439483110f5a3bf41f780ad041618ec4068463079e0c1c70393cf05363eba188c15d0922595c1a283111f9d203e409815d09221d5c77d8e7f06ca4ecc6d280e30b823b24731843f101e1eb477e88dd015a04a41f7884510961d9497f889b11a60ccc10883350892407246ec49104164c6431d8a9c901f2cbc59588dd1fe611a41c89319070e381c9e780c10836008492b8069226d0d1676488dd2cae118c183880f1c0e257c1a24a9da00a2cbc5958ec908d2119416e83cf06420be44078e072bda0d169e78fae84fb1ccc17a412f84fa124c3d3843f0a721ff433a8345070a04bc275d4830fd104be7ad843f0f4e124c29c87fd0c7619d42758161101a47d423183d10ece04bc8f844eb87aa0f4c37984632d661d421a2c27d0f4e124c3fe86750ca2190431d863d0a7210fc7f987470e820df41a2814109d62a8c54e8ad19426283c19088070fc21e4438486d6953b11dc0fd885d25fe2a72551c31101a20f4400c801b08c60c8440544eb82820364aa984bd29ae1c443dd933901b61b5c5098b0b08ee4fc40fd43458a721d043a387a709261ff431d83d507a6095c183846310160c844af8aa315a23e247dc8a6a84fb398c4098ec91a4a39fc23b836528a6392c05a82d1070a09f40b293f51dfa218c275865f112e369417a84bd29ae1dd406d894684fb204c7318d251cfe514c72582d1016a0d9423b81e51d9210fca2a8da51f06038c1a283e304fa21baa2ace7f06ca11dca2a5453902639fc1b28d2508ee3b247319453015a515c3e984eb28aa3692a2bcd25087e51546d280e3068a21bc425812500ea0782a2ac0d92aa61d643e18eff01ce16dc3418129108a211c49c884d0b3e18b40fe54539cc6204c7648d2508ee2cbc59594550fa6217497f8a9901b2554ca29871128d551564098e7f06ca349423b8b2f165610fc80294531b4a0d1497f88cd098e106c703545381b2554c19082dd0e524c623e9c14102ca07ec32f8efc868b038c108817903b509e61c781eb092212cc237932502ba10c41e788dd0dee2cbc3e98409068a09e2a24c5b728913bde2e08ef6a8933c6c072900287df170432d83ee87c74bfc07183e30c66085aa19c0e50b1550360138f1f198602dc6fd5403a7da0cf2279c4f31b854ffe99684d4a7fb12ec3b0834f0e323c3a9fac14102ca07ec0fb865f016a390a9f9c5cf0b6e47e242fc85f06794fc62e093ef816e4bb2804d00902511d6e16a875b06654f8e2db8128a7bb039484f4f499e92560c8864a9d81ee3cdc54e80b7213d2a6678d8da492ff392c54c897f0c994f5623b833c953339fc54c8e4aa79f381c1408e7ea77b18f430f53b3897a1a4c7f353a180be019c0ec538f8f561fa29c6cfa329ad143e0cc850f0c454da64669367a5fe3c6a7e4cd490d0e3f229b0c4a31e354d4612f83d4a66709747c9531d891e12e46b8931b0182031c31d822305120082986c5b723d94a1e23183cea50b194498e525385ba11ba908c48f04e21eac1e843e383ce4bfc44d83e3118506460c894aea413017c04a4757819a1d5a88cccad01c6339280ec3df098d406e2859208a01712f4804c0db29ad401e247846f079e09bca02500584e21eac1ea5003a66621ba7fac5b1128d3f967078a5b19c9349e7f28e24943b062caf3494d81ee443a279cd391712380a1c9c1e128aa076a03cc81315de3ddc54f80791c620dd439b84f3071e12dc1c98e6d129a1d7c3e28f9708121f9c39293f2929b204c54f8f77288613ca1c9c38f0faa3b8c168839310d622745c48d8501b2152c0c9875904fe0a4406d8330900712a410b44f395d62bbc75b84f30976200c3b0875f1f2e3fd2401ceb709e612ec4048eb709e612ec03c8e310e6e0dd43da80d91b0a129c7ca8ee30d0a062410a886b10da0e4c45b82cf08aa0fc413f8389069d13ce03c8e310e6e0dd4736838505a212941c9886b113a13cc40195531b09200e25280e304220cb41f283df250d13ce03c8e3106ea1cdc73682d1072622742798759100a200c19980db01c64c146c244f386ea1cdc73682d1072621ac06c87c31b0a349c7714393890621344498a5b05ea287468480ad1db212440ae875680f30e4c6c28079071e12dc27993250c8e1f1414c84090692039479c44f3871e1f547718685096e39b41b480e30952085c43788a10f8a102413f875d066901e61c98d851d6e129c80184bb00f21d643b0875f129a37a434380e50b6e085c43788290b4214245758aef06f6163c03a84f30e4a3e5c36b44f38fca13cc194494d8ebe2bac5778d0c80f3400c25d83930a3a20240d78078851307bc1c8932280f336140728eb7094e1a1c10b886d116e16dc3da84bb063e37a41bd858f00f2591c323868f26463b8c1c5818907e20fac144894ca0073adc1c98d851fee39b2800c32d1ffb11541f84ff781c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4c6c282cb279610cc76885d11d6e171434384a71e3621bc414859f0aa63b647d694af1f160f8a789c0fb05b2531c1a6934313e20a3c8fb8aeb15de4fc424781ed01de16dc9fe82cb07c60a24789937f1da2174413886e70de23e8c189803721261c7c6f454c793e247dc9f8828f07360d546f4880f1b0a52ec2198eb728e7129c591d4df1e3527c614791f715de03ec16c93f1298e4d0c1a6875901b651cc6c293cb00ce1a1c2db8b231d6e129c78d886b10de2134414859f0aa63b6497a8d09295e13b41f180ad13e151ce07d82d9298e0d349a1828f23ee2bac577848f03da03bc07683e3051209c47d18315062600fc3779472a98f47dc14794c728ce3adaa63d1f7051e203c6c28de906aa4fc41cd84a7298d537e437884b1925203e07d81ed264a03ec14791f7101d531e78d886f109652ec649c0e5192552ee03f807b1da201e463e480f85122bac577880f0dc94cfe247892d267d04960728124a3ef10f48fb54af800a003c2478271062a0c4c3a480d0a7970b6424780f3269a502400d831304e20f8a99fd6ad012147de8cd80fa96470e3c20340fb851e03ec591843d267e2c8ca57843323ed4cfe7368de906c23614071848f1eaa3e04887838f086211bc63e93cb267d52be14794af1cda2c8c07d94bb08663d4475b54bb851e52bc6f4488980c22222a59c95d0fed52be21e8b22a93f0884033930482cf123c0b380c70405525e048892d0072080aa45c03f062d51ce24783d507a609bc7c94f498502107c92b4b23851e03ec127cf49091e132c7368aef1bd20d848f38f81200e0e3c237824f08161c648cb80692cbe443c0718d84849f479c803838f00da465c38791f1057e0b248e5904704de093c591500784fe0a6c784870f059247c27a4c48f099639b424784cb15de37a41b08f5123ce3e048eb8eb705620e3c203904700c22c8c0c6900681f7525ca39828f087a10cc6f48e6d04fe4e4c7b4806d043a361407180fb1e563d22a39d497086652bca4b828f087a39b475b8281087e31f403d904528e63614a4f80e3221951cea3994fd00c2001c004948b035152c603d8281208952bea4b828f087a37a242cc84b10b152b638c8069232d52ae03d841f2091527e02f8091000e03c2092c4ed25d60492a4ed49d057a0ac48e4549da08a0a94821549ba9360acc1589052a93747841649044838b12140e29320a92f0e1c24784ce87730ee4237548f91662172a0cd3952831522e3488f32a8e7087402f94969647123c0308b23012151c615f91c8964709bc591546f8502107c83540fb81f63ce2a35d5530f8a0a827fbcff71d6d519e1c794618f8a1022a2bc759101951562f29678a8a701840d453f1851e3b9c21e93f0a7eb00dc18953f1851e3b9c24789c8a79f56fcae5538da64a0a240f8802313e2008439980cb2d0d401e247846f200e0584a02535fabda257c404531d80c653aa98ac351069a1c54900c063053d47de9c98f6900da08727efc0c11fbd407686b907d01fa44ea804c00f01a11c8628e8720851f12fc14748539166214a1f1c4bb07c53fa63e295529f7305e41484faf8e861b5a7d6c48f0eae03341e083129f1312e499149df93be109c5354f438132411a783c0c706253bf60be83ea990305e41104b1992be4d7c9c9806d0c45252603d807d1be50a3e1be812f051e4ea4219894909760a244098e0700f616dc58c86932aa6088411187c303512c667ae8da516170394343858e929304bc1c38f42851f04bc58584bb05120a3c99287c50c8e202a147d3a909762c6414791e71292202c40492010d1e0d0c1a081a7222247648cc83e51ebd2c8e01c83ce96172c2c1c784b70f8a510c40584090c8e1c547d64b0b825e4ea45858b19883a204c7644b0b825e3c9c7f44949a7520f6440991991d9205f46d24887910e109c20e8ddc910f31c420d8c3a8e0b01ec03f8c808dcb12ec349822304424c140d483431f291ace1a08408851f12ec18f86930446088498281a901da181c7ca87c30dca0d0c8fb91d723ce0f84359870518e225242138887051d0a8634984bd05412b4620e8ec895474f3c76449b78d260364aa98221260a1d643da817901b64c5242fc0d929ae1d6406d83329067124cacc447588ee11d466a47d388ee217a2eec449098d13ae0ca81da88d71eb40b283d48653401419483d484f320cc431412f825e09e424987a7087e14e43fe863b0cea591c27587a709261ff433a863b2c8e173c25d880b0f861d7c3b086510c7a14e4b2d87b1087e3fcc3a38aa308d62b4458c8b231616079423b85b70bae02dc19e85530d063cb4a6f4279825e10fc40984bb0fa60e3c13c87c51a4a102c23b81970326369470384a31e3603941bb886b0bba26dc99247d390261f4c77e85b71c9653d477d87530b9e1ce49094efd8fa6057424888131d92127c5978b2b025e1d5c98e8efb1b4a3c6c07285530b561a1c1be886f109620a4094859f015a1d64105863b2c8d1f4e4098ec9093e04bc25d8d2508ee1f4c7258371016a1774423886b1e36369454ec5b72011177672580b5165e2cac21f884d11264fd419e86252cba3bec77e86510f5a161c30085ff07aa1be42ee825f05e60bbc39982cf15f20c8478348dd8ec20a623e9c8131a4a11dc764849f025e2cbc595843f0b6e0df44078da51e361a1c072886b0b1e213403a87d303c1) (q (ReplayFast.packedGroup 6 0x1a49908f41065a3b9c71883850e6e50e4a8683851cda51ac7f48f491bd15436a7a875323e550e699080691c6239b41688f411b0a038c9ff4f5b89060bd4a1c87f69e833d6c7a08e6caa0f1e9cb2d54ff85a24ffa407c685101d53a633087350fed3e6e1e886f31f353f9605c873b05e539ee03d8e06865b01a47f2832d092639eca748ce519aa0d6c3fe867501aa345c05c94ee9e830d941ad8e309cf739eca74832d09263f9403487b10ff61ff4399867501aa3d047188e3f1eb602dca77c385217953a6034832d092612c41c184cca96703548634e7b80d2383c05a832d09263f943d887fb0ffa39ec39986510cea189413c8e769e83120405a835b05a23d049e5cfeb05e90cb61968d2529c64d464098d08865b3f9403481e5279612fc09784771eb653bc25094ff1c9648c464b82d126a2226c1c28f8323ce230c20e838b1d9253a422d94b3065953fe40993caa9df204c73f53cb80d2538c9e554eb80ce068a9a8c48110ba22440fb935105dd53a624083d107a6097c0a0938d03ed4d460a09350a9c7121c4e453cb9dce39b49e58e30a9bf1a0c49c8905298f167c7fac6350c253f963d393211fca34244098d249fcb1e9c990879300d23fd41c28fe506d2479ca59910f297602d485e9431007e00dc8b4904703824ea2a5dce311026392aa59c0db01c653646c294af90263692a10d421000a50c27fac069073604bc7738e6d1c6219941ad80791da2039c7fa54ab8b8a04b2a2bc86110ae071a9e5c0b505a20da49e541a18d220684112540d8b6e251a9ffc75d17394ff625492ff1136085c199867b28ad4fd62d589469e8312043128f40a7e33cdc9f1432da8ce09fc196481f903e021a9e5ca5b10c6225c4a1538d9fd60bba9bfc2bf24bd3f9673f8ce51c1e3f9433284850e6e4cfe43394b2a64301a41c1809aa463392c05a8d24a0b341ac82c82bf20e148466a480b51959424e0f288649eab02d4781c863112e0bca644cc8906b60d846d94c899b860db470749f182f20722372c693265917862d5824e8b2b1a142ca439190c6212c127c0e7025101a64f88069049e424c2f08f550e661d2c1868387281a0e441db84bb26450e4603489f12126093c2f08f55070e1ccc3a5830d281a0c1c3d387410e8e123c1eb825d08c60e445098f031ef10e46034824f13e2424c2f08f550e960c34183843f0f4e123c1eb839106aa484423b86e5119e21343d88c888dcb01a44f89093049e17847aa83870e661d2c186940d264a0d54209843f0f4e484426386e51eb948466f48c7d1a123b6403d85c10cc602dc096900d2422430442380990a82180442681410f791786247963f078a1782908cde918fa342476f8ed900f6052c2e080b70f7a47de975812c839b55ec0e64fb78cbe3eda644c4771912197c7a0509393e240268f7900786fa0dec6f44fbb925a3e7601b90089eab14e40344f019cda039c7aa4301860248c4af2907e86033e7415a82c1243d093e03489f1049e401c780830100d21e9c99b93f2991311dc7a081fb067a052c64445e18cf24d2c18688008603178444383011bd117863d382d9091e0e3c25983d11f760c1c9dc430198fa0c042f04f019e02093a82dc4a70b1d0c066f4848f264a190418080269e0301a43d3933713e2590c0978d0906aa123c78087faa00f093c4f883869fdf197c23b8fb7829607ea4efc2a923b10bfe18283ce849f01a4247824f05fe4c94320802306031ccc3d3880085ff093c17f89df1f6e27c41808de918fa52ac75b4fb785b24cfc02f80630699277e4f8812f00d2277c99b8ed91bd20dec2e08fad8b9e47b24efc7a700d10c064438fb685ff12ec127c9f100d2123c7918fef049e479c7c0812f13be3eb499c838f0f4e11bc929921107a20f4c18087c904de0bfc9dc840b26964f22180c48f08de0c041e84ff7aaa60364349871127fd3fbe4f88f2300d2118c23391e71f5a3fbc3d787b1091e1e9c29c965b07a20f4c3a0825704de05bc9e4801f00221f243f0950708193fbe4f88f2323ce3eb425a812f1cda3614071894c9f5b3eb409788869f5b3c8c6f48e6d1d6e401c7a84f499d6e3d2463e4f239e4637a41b08e6c93e310f44f84f9da0b60aa48344f07891e09bc7834f8b891e09bc9fa4f4f81fa42fa3d7c48f0f5e1d1c3fd49f1813601a424784cf08c627c2789c2811fdd27c624787a70a720c1c1e847bd816e07e2147c645018202aa034c06909760a3a3c8c48506791c6616182c7055a49a2147c28f00d212c473684bd1b0a12dc7fb45e1883e3ada16bc30723c50a66242932081f717843de87a10f21000e16b800280d34fc4147839b01f647dc4f882990e323ddc789843300d23ada789ced10b8a0d242e894d71e9e3612034c41304fe0b641a880d91f2a01a46c28ee3094e036c3428189042e21b445b83e707164d349914719853227c414791f715d62bbc07d8719052a4e3238cd1f7051e4fc407d89f11e2636145778eb7094e1c643ac834901ca1a1c2db8f1b10d621bc42688290b3e154c76c92f51a1212149908f39028240141f1471981f627c414c82d910121c647b74f139f3a0362407c5d70b290a6614791f701f637a44f8834127e20e6c4078d8529763e547718f13264a191c3e282989e273adc25383550d0a0624a6f821493e30a3c8fb8aef01f60b649f889f1298e4d0c1a6875901b6) (ReplayFast.packedGroup 6 0x50361a18384a6c3127c3264fb9902639b21a3c1ed097a1a4ca6c80d92c760884a4f81a9027211bc053c347014d0e7642e88631186225c22a839d05dd3c0e0348cc31c0e36cc6e8866508fa597442688cf1e06104c7dc8d3926c2560c6f484a3098d4d867dc8f031c0e36cc69c8cc30cca597442e92ff2a5610dc6ee5093902637a27dccdb31c0e330c33294d901b6547ca064f039c0e330c3328db32cba217497f8f031a723ee49b08de89f733c0c69c8e071b66026c1aa8cc30cca5974431889710ba4bfc05a96789e0701a46e88f032b0637a41c491e7082a108c6ee8fd318753c0e7038cc30cca36ccb2e886712ba218c44b885d116602d40348dd108fa026c1aa90931fd2250c39b8ddd089e11543fb8f0307523ee2849cfe9212559e64a1844f1e353cfe97f8f3eaccb1bccb324041862a0104b3bc6ed04f559d607285b70252211442392ff11263c6c22782ee9093222c42456718f8a510c1a48408acdf1cdc7815665807609eab2fc07b066b05240e24331866a113c19847158f8a1c54a2156359e6e03dc89b47158812102c38a8197232d3ee6aa980d90f6a0d0c7dc83eaac13582446a4917829e245ab0fc7a90f3e2a62b07d2830ee64a02af4c6652bd15826b3d84c6abf31ea43f455ef88fa197c0a781faabd30fcc52d8c48abcf00e40b64a95894e2a52aeac7e30fd213ecae9c7c10e4d56fe0c583989eab325c0a495b903ed3c0e05a8f0314b5349e0348e8919fa3894693873704c23d52a82c0492a0956e643088ab075950ae37387e8a6d3062434283eb2bde085299fc8ab10d94cae39b8f42a12701a46e88db31b86381c6ee8cc3071a0b442418a5b094a1fac84952fb80be03d2875d0eb1d12108475b50eb882e106c74a501ba69e0ec27cdc009002202427c0c7a90dad3d0e3328485267e13b273dc319062a010443a49df8032002c068407993be47f2034c0791cf64d2c03488330cea544c782c5cf0b6e430273dc0792a0e01e4034952501a91e6e25687998926354a357c79b0d5e1e6254cc75f1e09252683d877920fd164e002816e885f453c87580fd21210d3e0728a46868b0d442c9834e865b003c00280d28597006c00680ce825f00dca644079865a01a421781ed00f22cac5978e4b06ea16dc1a28ee701b204bc34994d90eb20d0c06d91ed0b9e1c0c9188d25033f4bec0944079833e0cb421784b90d2608841a282cb00f225222cbd4d909723e042684345887a067e196842f0d26088c0cf95b91dce04bc64b80691c96381c73d8427209224b404890bf007248c42488344833f204caf38f9b085e0cb425c94d901b656e42cb80692b060e3c0cf8a9907123d0a7cdc42f065a12e403495b92b061a4c11080792b7d3e061a180d8953334242db932a80f30cb421784b90736598409780791dc63b442e8956d0b6e406a2bbc867121d10be2bb842f1dce04bc6d284a300d2392c1b88a9910de212c73d8c929b134da4263442f865a121c256842f0aee36940348ec92b7210ec73d8d8928e515de2bb95d31f0210c416589489f035754ae9832d0aee01a4ac184b3071e0e248f387c528ce102c14a942a9e873e0419680690922525c46c8f9b208e3d0c8f9542ba7524f140d2942b001245a404881c1208d5756ae980692b060e6c09780791da217142e8838923d9574e19685770966121c217c42f099d3d0e39b950e8aef574c2bb82cb2baa2526034958307360e244a48f42abab10fc2bb55d3887a15deadc857718fb204c75b4577ab7257a4aea84912bce01a4adc95832ba60cb425d963b034e54ac43588e7102631f40be95550b6e36fc39b80ad233a3b648d0857704115756af395b92ba65754af4c8131b09579eadc80692bcb204c71855d5894e54ac43592ff109a233452d8c131a12107432655d3ab7201a41cd812f00f238c475b8d851da2560c39b85c52ba63424a7a87530ba6484aae9c0b52aa956fe443838923cd221e4438eb718fa107c6f455b9865a55a624394dc9f3755a47cd55a785be030c2ad55a5893e131aacec6ed0dd20f52ac1cf712ace38c26d0c18102fa3682abfc85710d94bee422894712724beaabdc4f126c93626725836d1c0d067e0cf8d88a51b1744285928caad31bbc3a7556786da37a2ab1c25b04b20d3aab0d5ef07cd55760799676aab70e3c3d587a1052d555607285b7200654aaa9bc6c50e9d54b6784806d069954ae2538f1aaa4300fc02083d4aa3f0dec1ba8db29e130d441a68c898e2a0a7a196c32d086601a46448f092a420e14a8f934b217a544ca92c67510655486784849300d25436258946b87061342784d46b00d20e04034946b2a1a0cb4644839b1e11410e82990450552410aa8fd46b00d20e040348c891e761a4ca8ec4bd1fb93dde00280f49e1325248238f0901323ddc55149499cf63ddc38289491875545e06a95132179545633a87fcaa273d2466a80b71c7d0b8e0038090814f029c1714e7b9cf6325aa88c92d006e003c067550f989201ec6d9550d80d204bc1c08f00a8d710f419654238cf207acb0e8ff70e520362990c675274a1cfc7fb4f49816a508a049c8890125398e2f1864e9a6321b44bfc85703910cb6196950700d24c847a083851e763fa47a48d31264204bc0348f41070a3cec06c875912fd34c64098f4895a312dc698497f9cc6325c568897ea8730f3c37b83d29e93))) (q (ReplayFast.packedGroup 6 0x3352b5ccc9704763492b5acce50476315ab59ccfd047631c23abc4950ead3c4e07184171e255abe1bd82612cdd0b36130837b00f61094166503b812240eab56c0b723ee0cf2a35c8db14d1347668e946b182534760a48d1cad574dec6d95631ac62133a44ad53f1a821fea445c0ad2695212645682cf112e0bc2415c7cb03490b3642482f3112a2264445882b059a1de4b3648498ee61dd416688492cd93d5602e80691a4a392c77392311d9209841c684171eaa110485f944123993d5623e8f54a9e31234ad954d5871a323a7ccc30d04153cd623983b0840b03241024efd861a0e1277dc20b115253c22ddc5bb025937fe0a68d8c94cb21b445b8a6490430b4423d882094d3122ca6a4a65871a106477e43e988fe1fda1eed63f2ce605ca1d1c89310420e8c178419f833e3bec39c8e4a833f1cd47cc405d9bfe37a402e8d390946330c23b819f1e3621ac4268f351e82061e4098e0680bb0f742db8dff200e37a4661847714ca01a46e88a6909760c7c06c95531fd258ec3ac87b51bba380c24f838d082a1a0cb0484c702f2061c46688d3052224e4459884b01b616841f4812b02520094057805ca61b173c986568d80d25a32b54c47308ee33c2a01d4031e355a9e24b96c4ad4b11cc7ae8da52d265a6678d955d882a3cba849c01900265572791cb2f2232370e24b846e87bb5a646ff8de91b86128466180691ba211f4791819f2126381c24b83dd1e6a217442692ff119e13cc26393c5082a3772849cdff21255a8613d8316ad33554c3da8693097a37fc6f48dc30942330c0348dd108fa3c8c7f48ddd1902582620a96089e7f19bc2c28f3f0b055a5e3b391f0ad2b3ee473f569398fa3b22b47c3130e521bcc3a64c8f88fa323ab46cf1b1ad5323e64795eead1316dc2e79114ad0f038c79c56858032004c0785683898e2334459889b097a26da3e4c7410e8e1f227fbc4bd03da4ce47fb87feacf754f4b10c017002203d279fc4f10ba137fe0cf95d1033e1224034962107ba37fc6618dd11bf611f433180b703fa3cfc42e4dffac42067c034967b0ce237fc6618dd11b8657bc42e88b31fd23774252838d2aa61ed4258963b0a6a380c61d81812d0310641f5567b891212c40f693392c4a3fde3a08ff6ac4359ec6618e070cca067c24480691ba212c4b1d84cf09e611044359621187559fe24495aaacf7370c7f48ddd094a01a46e88ddd1986381c332819f091212c4349822102f20e34aa987b5099e104c22083eb187622d4b10c84d07e5563e252958eabc711f40a495b907e556561be84c6a69f11f4af7934f122d544e3c785e3073153c60a083aca9db0e5c20443af871a0ebaa10cda5152a3bfa281c5fd0bfe1ea428153f199e213b475651198da6007c1cc501b802e00240684fc588320eb2226c36908993efe3ac8db29a3b053468e4f41892e0f721c8c477016e0cf42e083909e0719c4aca4e77895e578a6d9c5530b56167a647c14f20352ebe01b80d0953b0e54205419f833e36ca54dc7b511a9193626c805c834305fc0e4419f8342330c05a819f1a7237a425195832891067e66180b5034237a4ac180691ba2067c25c8fe91bba127c20a864d11a6212c54e494d87420c82448c0692aaa35aa1d0c6750741217e2e790c08c4b03946c2445581ca237a13ec0d9068653620d0ccc303423c0c69c80b50902547c22a844f01ca16dc2c581290ca2211cb12889304f911560d0951f153634e20d0cf03033e068405a84811bf63cd4331873904f107de0a28132834312b42468baf00d2374424686750ffa02d424081a10c4a07dc0a485350f4a323a0d0c48d0cea1ff49d28733016a120443188611096225c45588fd05ea11543c984ad0a6a1e9461d8dff0b6e052432f8d8d02520ec470180db083206846ee419f9e06067c707885f1a92038c1b48e7719aa22441c2894c9cef01a470d8cd508fa544c71f833d0b824bb2448c48d00d2386c33a87fd278221ac42695ef0f4a390a1cec48d0ff9067e1ce819f10be356c73684a319ca02d47a0944887431d143d187f8873b067c42f8f41070a0e7488c894c873f19d49d287fd0e7e1d14a78439d9e823e0c7bf82d100d202d485e9421221e038c6b58d851f8a0e84467864d073a0e7a0cfc85f06ea59ec05a84811e06123442f8069033e35ac72b80e305a212c49fe967f112258820cfc19f10be02d42408f03091a3efc2278e7705ea226441593f09f7f356c54dc0b52891067e42f8f37016a2a6c2548fbf0b6e067a54dcf3705a253b454d886b0eb23efc9db867b042d217e42f8db2acbb1d742cf555988ba102a7f5c7a50ff12a6e16894ed2ab1217e7f58f4100d2217c6788ce51a120b44250965d0c9a2334a6c889b01b62a6c199565d882a3fa467e485f80d2374442f8dc2a9db02d442683a10c5e597242fcfeb1e82217a1cfc0b509020794b2e81f70c5e0e7a42fc85f094212947f48eb690bf03643ac82d1016a217cb2e862f07422274805833290bf0b4425e885d1136217a1cfc3a7073e53b417754a7807e529c3db439d88f60e72a35c149029e323a7f5cf03091a12bca354771ac423fac3b84e778e661ce49d28e76acff1ccc39c93a51d450e8624081e5109a224c41081f707420bbaa5cc4a32891017602e94b910fd59ee6568ce5223253faa46c4ab0f8a5232b3cc27f01b60d324bfc97f10c1) (q (ReplayFast.packedGroup 6 0x536406c93a70d264c449b884bd0442554cac181250afa1f6c0e9843f0602510413b87450742173a2bec17703c6330c6bc8475274e1a4c98884bd01b2560c092857d1286124c29c88910e524de24a1ccc321d63504ab9960e8afb35e4a6c80d9274e1a4c9889371097a088464b857d09261e9c29c83d51122073ca4183008afb15f487588ed84c248b23a2d3db129115fe7d1969a8afb33c41208e9488eb09f41c241e382ee560c09280690712078c2be9517074209dc8e5805d00d243acac187451c623f2423a8f5d1e5d15f602e817700d2078c87583892b060494aa980d90e2215f402e80692a2e479c1d087db04ee4f7a2bec4bd1eb2535a0f1c1e302ee01741c495831fd2545c034812507422b4421c82770cf6472c165826119e23a546b580b529710b2eac18e311a9216dc7cf950f0946163a0f1c1771fd2560c02e838923ce0494a8b867500d20e843e28ad1288609dc32291cb1e760af415f82a50ec2411c8f891d70e4e150c2a2857d0afe1f8c165879d03c522460f69339264105de09284b111da05dcb1386aa82ef12c4092848d02ee13423a2c05d04c222420bbc94300ba0dec47684b1024a05dc6a48e2528e6589ca87417780ba0e0c4a18069024a123444a837b11da12c444882611ef64ce43a2880910160cec3b0875f0c7611bcb1287fd22321e240bb4745824a1234258806900ba2254476837b128622441308f7b2672253485c8f49016a4e9439f87451f852536092848d096201a444a8f7b26720b2c06a93a50e7e2532448c06919e23a2405a8890950f129c20b838d26d1250e2588125091a134421b805d070601a4092848d112a23b425887c52736202ca25876106821d7c1a186472c4a1ff420493390dde1e245438a99148e284c1658ab9016a098407290a091db12c4092848d116a1342359c139104104963599583071223b46bc806900ba049472592311d5a42f41308c64824b1accaf286b30712560c4768d7926a20174092894318fa02d4b3782611121250e6bc805d00d210e48f389431a121084678494380d2296cb37886304c20af44258c931ad523b63598ce5195a0494359955301b2250c21f81250d66554c06c8ce512861a4c25e949f2622598464b87110712560c476875f26c64d441208aef15d63b8c2db8d0d251a3b42661cde90482330a672c0d92aa61acc0928069128712f434981ed29b24c4411080a70316250a656cd2504823b9a64bce31048233524accaef15d63e8a476c737090635e406c94d901b61d64ac19351048202d475b88ed1cd9250e24d941c90431e341cc46b3824a12c435995811042250cb6448ed85a21294b1548218962049435988211a4a392c918837504523694aa980d90d2653643da87592622088406d8ec902f218bc73f889984fa302a317c38d08fa079416884a50666555c44e889f0c5e213444988b703fe0bbc1d383ea90431acc092889910425b3a44cd51f09620494359958112865b1c39b8261088258ec04d84cf0706117444c8cad1a420394476880906820d0c2048cfd082e449c6a0914691db1a143da87c519fa0e3420b84a7031257c244cc47f0452199405a82f31132225c97888ed12b207fcac38dbf0fee05046ce8d970f26294caea860092870494410c8b518151ace092806900ba0dec3598e1b1d5a33c452d80b510ba218c97f88970882250c04d844f116a5a32359c05d06f601a43598d251c9648c423e8261104242f4632d4412395208672588b52cea3692359c125088204944108c0b0962133c22e805d116a0e0c7cf8d4906f658ec72386b300ba0e0c45a837b22222944b3888091a4e1ed4624c38d1827129c9b448b584fa0e0a410c05d06f601a42588821099e026c609845d07061ace20b8d2728861f1435948218882049609284bf274e01a402e88132752392c91882cd1d5904960928ee7274e3424718806900ba5abc74a412590421aac034805d06f622d470d8ead19e235ac63280b500f6049245ac6ab00ba22d47259231059a325a45ac6ab00ba0dec25888b500f631246728cd51a9257a49758c9299cb01741bd96af195a10dca398d2698931aac02e88b500f6109403490492a2242fc908963b18263354723817f2cbd304e39b826123fe35048e648218962554c06c869329b2527c11088212d725af41ba96c125de304c2cb827d090e026c1fe963b0fb606a4004827501220c02609d6bd09621a4c110817929b2036cb5a83831826134424396be98270dd424187eb01b21d64aa987b505a23fa4b59838d094a555c19981e5113e304c45b9680904312c43498221293e536406c955300d20174977882104fa026c1fe963b0fb606a49ef800904e92086a6c80d900ba4bbc1bd806909621a4c11095530f6a0e0c04d91d708260ff455188211a4e3d4472b48b580ba304cb578c48904301741bd8f550fd6349c1c68ce5094a0a04ae58fa5116a213441095e919a9339602e8ce52d5e383ab69cf0307b9561e23e9586ada336dca148db2ab0f197cac356cf99aa08a46a456cd870629a2b65c6710bf5081633b815b040935e66bc8241046a32b26bccd090452361217fc15d05fe35c267eccfd045235e2b64cd6b045233c2b63ccc3045234e2b62cd6b045e31926adcc3b045e34e262bcd5b045e315a638cd79045e31c2b60cc3b0476330ab5fcc65047633c2b5ecc490476) (ReplayFast.packedGroup 6 0x2a8e24a86791f325872523c0f71e6e0d1a4acca47046a2bba1a3d2f52d1107466d08c26827301743498b2f03a229a448c84bd044253640f58139068e12440ae8d71087e4ce40518191006e07823c6d0eb1bba374420a8de8868f0174aa980d9097a53643498759165e07445349007123204e4110818b04e60d1c24a8fe902f2036c3da878d0ebe067c102857f12b2227e4098b2a8f1b5a4c803878d110e5a54198889f116e060c87584c51bd1221eb498aa31f72204c7f8478dad26401c78088130f190d1e0f5933908de1cbc57c80a6827312f4b1d8fe900ba1a4c59781d114d2401c110949f03d6250c19f8139026a221c248834708de4c8c7e84887910e110c83b91e7230206f49d44b2f897a07ac24c93392845067e3a9819f0b9e16dc94941d183a2078a57cc57f1427031c0ad8202928712f47f4963b03510bee24a81eb027204d417d8202916b5884410478d9d5a39fc77384a108e65822359c72f0635100677188131dfd09ce20086b283a3554c06c8711097a1a4c02e81eb09165094a6c949f04fa049445a8f2b28310496aa9848b284a12f4349822107fa527ca6c80d903d61acc23780a705f6080cb1d81d080bb049402e878d274e35e44a1894d1426330c803869326220364a6c93712aa61c4425e8221293e1eec57c80071e6609cc54c4af983161c440c88fa30afe501405193950d7a4c64b50427384e62be418087db0e4a5264a4581e095f309cc2c48037062e1bbca154ab9a7b6404c08b907a94271e3402e81e31af12536507824115d5250e509824115dd1e3602e81250962122426795d109a20d543c6493785020cc4ade8182907b1e540a790348f1b104c21b8441087a5afcb5996b50d565b041c684a50502554c06c94d90f6a1d6406d93ce8afb3d04986405d8afa0174804478980ce4f9c0d642e380be0b8c0794747a17a411c07e910e8e63001c7bb458983a608822bec05d2b8204921a2d09305b21fc418a83130e661d1c3a08345004e1d842378f230dae1e343c4880b0c761ff2208c007000a03ca1a7c37b26be3cdc07b8058867f3e6ca29433780760242078c017002203c2184d32d1e42193a183c589003603c20f1c27d070d01761aa8069024a078c1c382d9097658ec41e841304fa0cdc40588090c76191c1a1875f0ec20c2402e8303060e11bc3ff96931572095c3c4833e80bb0c240f1838709760cdc40483430682202c31d883d04fa58ec1aa8125069e017424b87fc80bb01740f18387107a09f419b84bb10120d04034830908860d54b1d834308265a4c2be910d2242442c1f282a721f2074c80c434f8826017403481250fba25347b58f410e610c260f1838709760cdc40487610ebe0d0440586470c7620f413e963b024a0b6421c834f06120c0c183846f0ffe0e5c19f87df0dda250a19fd5310dee5b7a184c05d03c60e1c25d833710120d04405863b107a049418484971e821ff43ee894c8613078c1c384bb2c7620f413e833710120d0421c834f0ec21d7c1a18309067e0e5c8ed434f84ba007400981a508210cfe02e8705024a0d3c3928942861301740f18387107a09f421c870509760cdc40487610ebe0d0c1a0880b0c8e191431d86432c76049416c87dd129a0c241cb82fb08de0c2c2c185850a8224dc821430980ba1f744a6838705b20d54034833f06160c2479f85850dea1eca19fc46f26720cfa382c0990e0a17442db904e92871b5c48ccb2f10262bba1a7c94d12863dac7da834f0dad0cfe02e80690fba25344a18f6b0c4a0cfc18d87490dae1ecc00689192af50cfe3c9838b0826017403480ad01962464abd87b30dea22342d2833f108e04b449bc07b27510cfe42688a927e2347479a433783c601741c3883d04fa049416c80690f8a1eec3ec87db067e125c7a087fb126e173c2db8307066e3db219fc83d0fb21eec3e281e3070e09f420984bb2c76049416c835500d20cfc1818307126e5a4c55ccab90afb15f43124ab9a236447c3f98744926f12ec1a196470c8e11bc9f48398867f20f43ed87d90f8a078c02e838704fa104c25d963b06aa01a4092833f066e3dac398c6251ebe15f6b548f5d098e233497f881328410cde03481e3107a1f1422187c10f760e1c25d812506824e8c46589372c8e076400880050c8a191c1cc8175066e0bec1858f3f0b9e16dc782904f01fa445219fc7c10f7612ec16c8069067e0d0cb2386450c8e253455c89432d6e3ed42be830b0e620c842c4801901e515f63e087bb0f8a12ec16c93390afa0c841868af8928717444a14ab98f821eec3e2933500be3ed4a0480f30afa006400d830b0e620c824a6c5cf128716dc7b6483d80ba078c1c384bb06aa01a409289432aa620241a083430ebe1d843b490eb27e644447a08745102618923b4c80b0c76190caa9963b00d21024206825d08ba0e5c4a6883d1e821ffc9f985cf0b6e0c1c3b482a523b925364a48305129a526c37686d7001a09ea4a6d1111e9e41224a4d49d23f520f6030883d0fce1f8ca7b86e90bfa1eca4a1c05d03c60e1c25d963b06aa01a409287b50f8a43ac13e93f31e825a4c3a288131d2a3b8c6248d848e8b01a475696a51dcd15f699c846f063644643a48fae83c7078c092837f1e6e03dc88b44758e8e1e8c3fd41e3824a0dfc7f481e308823c9a0f1c12502ef12244e4412582ee078c6618d7908ea)))) (q (q (ReplayFast.packedGroup 6 0x347a69cceb9152a3b92693d21523be0acc8fd4d21909a2212191d2c925ae14a4848428d86460a341918c1d047e328a191c24b06450a36119828c9a3b1bc479447cf896e1f3ca764d09820e04048064cf1a22247e408190be998721a410a4cad817202d46534c7d807648221dec3bd1e2131966328cad18fa0aa41609058995b319416482b320b131f682e82b5244131966328c7d054a0af482c4c7da4d20a9c8444c65a476489c158906298af315c63282a9058241ba632d061056a489262bd247212a0a9c93948e18d2a23849d38b59047e2cfa08dc11b2182044c827411b823604848064aa3a3da3d148234a9f953e495c92f82c920d12a7e54f907f056641da54fc2b505624a02535d2cb2c1a091411c8b4c92b30a948e54715816e3332382c7150e09246632b86551db5221e97f93c28f1b12440f593391f2611ba382c78d0e0a221c6d4478d9c1636ec1b68bac8e2b1e3438a48eda4ba0f7c8d94891894a572a443c35706b62e1a428c695282a2144119824b16e121465998239167d1f268d9907d0366460a38ac715172a0dac5c0478d86e20d941bb8da68ee319f43074769801e3c923a2c73b0906214238ac35906be2dfa382c36106ae2e6a312d5ef27da2a522bec011000a05d208fc4a903ce047a279c68503120862200c79f1f010d3e25e8890868f19c47f5434581761ce43b84329a39a55cc8fe432783da2be41124305acb656dcb0e42ff8dde1d420bdc26106de45d209cc6412c6e009a092c12514d1047e97f88b31186084419383e680bb04e4086811f00d2505421f8345023e04e40868069282a0174a7a85cf0b6e590c80382ff24fa131420086252c7605ec89c42ff823e04e40868069282a0174248931b0c7605746b88959070e0e2417f83052c8e09743af876106510d1608f805d092204e40868069282a074698d863b15a1047e0869007027201740cf84b709760e1c3c6963501ee3cdc22181d12c3a58fc08f81d5203d074609c819f09763cdc07b810d200e0e1c25b9695068a0744af6875d227d0d161c390071e75074602e819f08b604e40869415040e32b425d8387096e11940e892f509e639ec17dc6ef2ca61d320e8c139021a32b462b819f09760e1c25b845b200e01746618d2504c2221c90f419f821a401c09c805d033e12540e8941518ae4bd41a390eb05f616dc2e7963b080211d4b39827b068a0d3a200d69318ca10046c28625031244e43c491b089e7401c63288871dce3b7c3ca926285f7043409c81d1068e067c02e849503d60e1c46d82d91a4211bcb1d92f50b9e16dc24a9415040e32b4b49840118ca36143128cf1031254f417d9102868f15f409c810d03a22564a0a805d03d6067c24a93390f8a10e4a2584f325d205441a3457d833e01740e8849502720434a0a895903d64ce41c382d908de0e541a3c4950f8a10e4a258c711fbe08220e8c10d200e074402e857d033d074609c810d03a201740cf849503d60e1c69082d908de1c140869007027201743a288130c4a0d1a382d65b01622a8a0e8c05d033e043480381d10afb4bd498644f3a8861f1402e819f092a0434803813901ee3cdc38a8c7d0fce11a439187e3272a39ea0e8c05d033e236c086838728861d843af8ad10c861f14a25805d03d6067c24a82d908de0e5c1ca81d1267213cc21c870504124ba448c80c702e61b5c3d484f70bf513ce086838728861d843af8341027229443e2819f0ed20742165c4a31b1107460cf810d200e04e402e8de91a72374423984a303a25a646ee41d19bd229ac0f5849526724f140e884f3102621bc70388292c3a3d043e4939b0eb23cc20e8cde914d64ce416c846f1026510c1cb8e0708ea2a620cfc10d200e04e402e8389153e12640e8941518ae32b46618261033e081413a922e83a3017454f8499021a0e248038139030e074487588ed033e0814a5d874504ea204c8e582611d290746165805d027204348038389153e12640c384391e764ea4849807b03a2411ca7d91ca8597017409c810d200e0e2454f8499030e11743e29443059610242be92ef221d061e0c38de8953f0434803805d153e34941c48139195a315c6618261245d330e71882351a9132b674a82351ad50d3e08690070272017407b8f37069e58d49af913103aa58fc4434c71832e0a542064c579bd208d469c4a9f821a401c523c38923dd23b622191e68afb18946618f9f084223b2165d53f2ae61f820e8c10d200e04e41c48f3b15a2510c33d8761059615f41308a9e821b017424584b11aa612c402e848b09a232b468e84b100ba122c09c81eb1a4204341bf92f5148e3cdc9af85b70b9e44d42208d5b18e20a0462b410d80ba07ac09c848b096234746908cad1a4a1104b1d81a703a234246ad96c52836098487d80ff020a043485b9039248a0264a2385790a8a46ac3b991a89a1343e468491929a4b5104abb82029a4303dc528833927d250744044d1d886e32b2686d619075934266618f9f04c23e3a67ec6e70dde1f82678c6251dce3b7c3ca9152823f3cdc79d934b023e3c7489c41d183a23b12532c4a714c933963739348821f043c4174cc381ca35aa656c05d184f122c4e44307ad0a0c1c36b457d8272505402e95070afa309a64bc067034931f62e885b72271319611a94ae984f596c3d2867909320f7400b801f073e3d8a57cc27308dd) (q (ReplayFast.packedGroup 6 0x320c0a981612472020c0c4857f1b21304e0c09239010746dc9b9808324ce0a9c8434bd99d7a14e474143f5825e1b9c37687250fb61f5c61988131d1a37843da87c50f863abc7678417071a0fd45ec837b03c63f5a1fac3f5182635f2619c6bd0d861b041ea8141102637843e28eaf10223b443e18ecf186636bc680964518ea107c0cf4c339bc230cc1bd8bd89b5f0fd46be84a703121a147a84c339e0a2044768868b101a3abc6f083d503c63f5c20f8c7502a605842bfc57f29b11dd6334958c838719a4352419f9b5e4aba097c7db0e4a1b9c09792af0eea4aacb1785d0825f067c3eb87db0dda1b9c0e1812f1ec630cc3e28bd7082e3ebc5e44c339696107c3e28bd6833f1c94b17819e943b58b4afb419f8e3a1f5c3ed87250dda1b9c0e1812f033e171450e837b1866174461bd24525b24a44152876524e2531496d4c338ba23e3a50ec7db0e4a174495549cf828218020cfcf6317ce0dec0cf8c331bde38e474e8261245a105c194c7c51d79067e7b18be7186e3a740cf8099190601ec212904907ea08ec50e8d10833f3d8c61b8e9d17ce067c71c848906fe273ca1295ab1ce236447898ebc833f3d8c61b8e9d17ce0b941308383095a570c68880b5065237c485c90cd04860fd420b819f2b623af2194cf63186e3a7413082e51bda077c39c93731dd23e047778243293a0ca27dad2490eca492a7c7d24521220af49554e038d3a49126e5cdcb054a36aa324c6490c7e17ea6fdd425013612241c14df19a1259626f7c4871e0a13326f6c1df26e637b4832908b054a41ca6f6cded057a0ac49144deda47a0a9c9354cbb85860af491949cfa84a0fd2086c10d17d904be0e186e70dda1c943ed87d7025e32ec04c876d9b5e37b46e5412f83861b9c37687db0fae1db44e79249255e0bcc1528f9f025e49d24e7c1c30dce1bb43ed87d71b5e372c15e82a51f3e36ac097c6eb0dce1c9409785811f0217423b6c1c30fae1b9c37687db0eda36bc6e582a51b56273c6f6c2bd1f3d372e3f9924c9b5f1fcc9594dab8fe649da4e7c7250fb64dcc4e794c88edb070c37386ed0e4a1f6c3eb9249255e0bcc15282b71f3e49d494b94c525be1db42e692d899770bcc04c8f9e85e7492415e92ae83871bac37386ed0e4a1f6c3eb871d1f1e070c7c082f28b2700442c94c338912568a179cf8f102204345c841c383860bcc39a88111be616e43e18e030b9656a428592cc85e720446fd41c383863ddc6198faf05e637346fb879525c21cdcaee8dac85e73ebc35485a51eee302c1aa8661096215bcb0184cf0eb211c42448fb51b9e32fc6d7873501761e0449f884d1126254c0ff82f3075653a2619cded1bde12c4b1c9603099e372c65d8489177e36aa0e1c1c31bda1cd47bb8def18661f0c6f84c339866246c6e58c37890e3c1426741c39eee3ee47da8c370e6a4abc90b81b9038606fc8e28f9f231e1f143e1813528a53ed62748fb49f7330d404c8b8b00fa3e7a7dad2c50fe64b027cfd0970fe642627c7c7d70dce3d8c37586ed0e4a1f6c6fa8f8f1bfa3e7c7da8f63187a37d47bb8e0109d24a9490281c3013242327dacf771c0213a495292c5247e0ea46e98faf9e0a56027bbc6671eed3e7e7b18dfd1bea172c7cf4fa58e7236d27cfc5b9248a4b6496e92bb25561ce41d484e900ae4fe43574f8f8e4a1f5c3738f630fb63e047c74f9983f23e4e47a869e9f1f2e4c6fa8e070b8617449078243184e33127c0c6692bed3dee334945f0d413dde2fd8f6d8c861a927b1c48d0ff53d7e329867d1b1a3d76a49869e9eb319b41054f558cce4c0a71ac48f08d238d27a8c29927da08527a7c3f327da16327a4c4b90d265364110818b1f453b2632c865316be3b24b11881716b13d1625d88088e1b1c342894f3d8e7e546a79dc0e92b693cde07493fe9e6311f40fd4f2b84ea09dc00286bb053d3ca621994668f7b198c3de4f278ce6593205fc2c1017d3b1623b8ec49a3b08c468e4475892e11d2279c4a709e52876245942482ab055450e4f258cce1c1a471c47d11c51436ab1850c8ed712043b5452ba11a14ac84a4f23890207f2790c19b28f13b162408ec488d710fc2354e1f910a387a68ec4a30b19200e07188029a13003c00280ce8e8f1d1c68490190226427a080d01d0202409408990a68af715ec68e4f118f5609c437d4e7f9cf6423473f90949bbb377484a82af20dd0406080810720293c16231845b07a1005e00b800901a53a2612b8e889e03123c18a8fe106313b8e24394009d93195c32c8b649d8b121471940558d2a015275bc07d03953ab682391f1056a475a54fc52f25750b161628a9e9cf739ec95f8523259d3a2612d83149cff14848474e7b8a5214bc95c4e578caa194c76a4e4ba4fe41f415e922e9c8f5484a0f4e258e66008a38cc71927d5383e32a865317d113fe9c484ff273e1bd41ea46fd8cf24d2c05186fc9bd341ec158925a9bbb0ab416392729573195c3298ee09547196432a86531a25015635580550d2a1aac599823f1699015602a822d16611c6612182371931046e240836b0ed5046608d8ab927b60464091900e8237046c55142c58e32377415782c520d5377638c9071055642226e8c0b71935368632b86590caa34626cbc6570caa2fba03cc079239935ae6b58b87048632e26b5c24d048a2d3a6adc48f1e79352632b86590ca6) (ReplayFast.packedGroup 6 0x4cb2616c0371ecd251694d860d236524be35d96b0921b05340a48cbe9163373c65a814b1859041e458890d20a2041c88b490d823a042c81248b1a27641f408291ee90fb15ec04f820a90f75a7cb4e439d8cd60e72216c4c5085921de486869e8f2f092434f45b9a61624bc2dc476d808a548a39ec9a90e6a2642355c6ab00aa552c5a446e790a250545a48be104622dea371d3a711c22d245f0823d16c51936129864c8db314bca9946b794d635e45bd8be104562d8a357d52f0b9254d22e9c7691e65172e0b7958102e9171639c873717dd16e636e8521286d145e24582028987410c16082b52391047e2518473071a131c08f88cc87eb052c4bf8fb68653090419e42f381d253fa136c4930cd65662134c4bd2b0104be258880a81171a342578220810b05f49e184191a61020e24793231f55015e52e8a5f082a2962026c051055a021201ac19f0a2e00d43eb87db0e4a1bb4373812f0116067c96892a724824b543b287770fe60ea4969928f00ae21f404c8387071223040d7833b08ea0bcc21640358e161f5c3ed86d90e4a1bb437386eb025e022c0cf804d0106015c43b887b10fa4c2c45888c1128a09a4136803506524abc9708099070e06bc18f88bf10fe0f6c900927486531f5c3ed86d90e4a1bb437386eb025e020c045819f009a015c43b930b10f622c443e88c1128a09a4194876525620e1ca62831f10fe499a194c7d70fb61b6439286ed0dce1bac09780830116067c026805710ee4c2c43d88b110fa23044a28269070e0ca418f887f0eca49dca6292e486531bb4373812f0116067c041870b0fae1f6c36c87250dd6013402b8877261621ec458887d11822514134826d075200d404c8387071206bc18f847505b222fc216887f07b648046d582f3902e374c6198e0684db3ed4a628387244a0c7c43f426984d20ca41fa82f304d90fd63bb927e86531ddc94c42f387521ddc3f986af0f2e13a435b873d05ca0bb486b8df101325874b2b8dd284d3492495792e1252e0ea4261842d035e026202bc7d70fb61b6439286ed0dce1bac097808b009a09a402b9249255e4b8401a86e280af015c136c777245d015e01a805705d249fc371929884d31f5c3ed86d90e4a1bb437386eb025e022c026838905ca11d402b9239249249343f983f51bd50136952923f25824b143b2877707524b0c944804d25720e1c1c482f305ca09a20cfc08b01061bac37386ed0e4a1af43ed87d70e16067c136908d247e4b0496287650eee00a496192890dc6013443b92b926161d8c179c31f068221fc936426d8fb61c9437386eb0106067c04586ed0fae09b4924909725c200a429192d1291247140dd88bf07b60f7ca3e927484db1f6c39286e70dd6020c0cf808b025e1bb436c87d706523e7c84c9061075200d43bb826d05e641f2194c7db0e4a1b9c3758083033e022c09786ed0db21f5c291802b009a490496a85cb0eee0ea4371928f05e721ec43e88b1128a1abc3cb84e90d6e0ca439e419fa54a421c291804d254d022e37386ed0fb61f5c045819f0eda0bcc7cf419f833e022c37386ed0fae1c2c2dc85c48b974b443f992d48b8b372c92482a524e916e603187c5053d067e3eb87db0dce067c045c5b90b96022c041812f0e4a1f0c7728be300fe0134285908e8b7331d41aa85cb0116020c09786eb0dce1bb42e285b90ba63dec77385c3186d174e39285d1025e31d41c4838705b2022c2e585c518663a5c20b87c51d7116e604585cb18ea1714041812f0dd61bb439287d71db616e41c383890ba60b647bb8c331dc23a5c274923f07524b122dcc0830b72022c2e58c750b8a0d5437386ed186d1716041812f0fb6320c5f185c52555320e0978c831db6020c39287db0a2e4a9c2e886690a1656347724c8381061c943ed855f0b9a16e49554c758b96022c09787db18ea320c93f4c758b96022c0978c7519070dec5f14c758b96022c09786e70dda1c943ed87d7245e392c94b9299054a0ea492e8e9700c613d4b2c8e3305da435a2e5c08b0b96205c354857e98671c9404c86e70dda1f6c3eb83d5091e595c0b0831b012a3e047ce4c13a39a476415390488b971c940458817143a15fe02e8bfa8a2f1c9428b43f5898a4742194c2e50711022e041812f0dd61b9c37687250fb61f5c29c834708ea0e843fc866b01160de419483f5102e15fc2108bd88aff3a8c274873907124a2a1fac3f5102e3a9a1fac42104c248f439c88171de50ca619488171c850ca619488171c7d0ca61948421102e386a194c4e90b72172c951408b811638547168e2b09d24b1495283a9247d022e0458e911daa098439c92488117022c39c8e8f1db209842e1961681174b042748e8f04c24922041c12f0dce1bb439287d707ea020c7698de12c3a14e41a384750ff60e846808e8d1d9a38a4765814f04c202ec39c91790116433a041c3f50dce1c943eb80831bea1fe433588171be5020e3eb87db0e4a1bb437383f50afe108404188172472098419484750ff219ac71b40838fae1f6c39286ed0dce0fd42bf88170842020c23a87f90cd638dc5ecc2612471020e77784210f8657dc77786672c163bac0a791851dde48e4776868b07b6020c0bc8189278e36422bfc6bd0d861b0440b87c517b2304c29c857f1be9304e74e912d1d3515fe20d87c30f8a14e41ea8f051dde3bb4345880d1826))) (q (ReplayFast.packedGroup 6 0x18ac2ca401b82fa038c87c400d8b66205c00686810056119c00f801500362634258963b034a26742058987152a4bfc48f869f1022194c4d49623132d006e34a851f0b9e16cc40b800d0056007c072801b10222bdc7a084e514f6280c1ba89468037006c00a80f3001a00ac00f84b12c760694205840d0a9227040bf91048a930624882440d93b22b340be9104881712c43e2843708161174206451f801a006c00a80f30a3e03942d9802b08ce445228fc5b3102e00340158467003e00544b2898d096258ec0d2899d02fe4672006c00d12d51396a8384992da500364b885c7005626cc258963b148219f400689e90cb23a9c5778a24881b1b3c36487c5288610dcad993fb08190036245802b136612c4b1d8a41003e00540d2800d030228a43e29443086e56cc989840c801b26cc00f800d10222934a838d7d144a05cc51d814d22bd119e23389b3049225c2233c23704662592015c02b08ce3ba443d897b131a08dc51744678dca137c40b846689bf110404d827d1bf500ae26f802b09c712c4b1344e19f2657ba015c4df1afa00ac40b8ae2805727d4015881715d100ae26f84e3102e280c23386e5106628bc5578625029e2b1c3e2843915a21f8c3c9802a89bf2b7426f84e1102e2bda270c441096227d456e8b290cfa138c50c86591af226a434f891f12424bfc4268de12cd609a42438a8f149a13345c4837f1551137e56e89f5165219f42718a190cb21a5426f84e5163e29c455f8d7909c24d940a08f931e61138656e8b131e26218c4258add1626147c57f8a6f09c2137c4d480b706f604b403a85cf0a913c4e23e833d1351138e4bd881709c5378650c95ef157d25ee25895c292d7205c517487b8d2a378443d844112d625ec12189709e0b191c992496b846e08b44c6844112d53bce4a18220839b3edc0a581cc9ddf23ac4924eeb92864f1a774c24d047225c2690cd2112411b960f686e49d4f08fc7534ed1897a58ea766d2ff15293b2e31d88329d7b3a8c9e049478cb2090c4a34db381ce36ca757c14d01093a9e34f88f511c53a8e434869e9d3b12dc21b87c52ab256ca74dc4a91e9d3a3620f8261071a578a741c149039139c694384cc94e31eb45384e438f2a45c25cec0e9173938fe2d495fc9867121c6194e398282533271bc499041538a625e96609b2348d491582ad20cd354e25e8f32990312ac2034c33895e354a577c43d16b5138e0f58add09c6139457b84671afa596c3278ae30f2658fc0a0802b80562bbc329867b1b22175c2f88c278b663d7256ec811134700ac02e89a2940f36cc49c885c932348648fd83a923a125ae613896a92f7309c4f4473d896e3ca2369c23f02963e62360c2430d3d151e0a7918688cf194431d802b15de119c57b86750ce219e456e8ae30b7a3644568867d0bae2b1c2a3869f123e4bfc4828a95145e12f4aa987b51902184a2a3ca0300562bbc121898c88cf00ac4088aee821f03cc9ee404d8c8e1a92015c02b0a8e19ac02684670c8e1184b72404d8cd630ca015c6a91f021b3c360874d0da6485c71486cf0d821d34006801b01a2151c2e685450da63fec503896b1866199c345801f00561cf4a6c89711bc2089c4c689650962172c40587db03c100ae36786c10e9a1b4c0068e29003603442a385cd0a8a281c4c8896b0d1600aca6c8de1131a12c478c809a8057147c00a801b01e603d406c8349009a25ec05d802b202d01364d495d110262632015c6cf0d92138426f90e921ca436c869802b009a0ab40874a07940e381c53e873d1c37386c088811d21b5386e8408117202d381e07f8105202d29f6813811121511cf600a801b0e79281e00a801b218e415407e8113223647cc39ec0f304fa03d2369c5470b9a15140068e290036034400a873d140e29f407980f504fa2b5c36987351c0d2b5e3bb90bc94fb38a4a6c874714fa28645898a4d016e4f7253ec7650d9e1b2439a8ad71c361d8c88e4a078e7a003400d80d114fa38dca6c8a07143208a45264e37802a006c07980f504fa1ddc86b4a7d8e7a005426f801b0222045c07f8e3701e603d413e90790aca1b4e58986d32ba229f271bc6cf0d92137c811901f0eca15948148b1315ae1d8a703c0b714312b5e53e873506fe1b4e4098adc8a8f581c28f85470da62b5a2a3c6d32c0e151c4c688131351151e36984e109be151c2e496071c0e38a60f5866d1865381e36786c10e9a003400d80d11c0e2b7457b8a030e6a02dc86390f52d221dec51781e321b5381e4098b131432090405b90c70ee6431256bcad710262bfa51bc7b30fd1281e39a8a370452281a369d5f70cce19ac70386c10da612c43f484cf090e1eca70dc0e5146d29f639a873714f9381e3548a1d0882138400a800d09be02442a64df585760a8c9394945928a4a3a6f9c6890c3d37be21d8ee29bdb12b49f24de19bc2090411589709bc325ac11a89e89b9f1a34abe4dcb897259826d7c63b25d1147e00680150a3a025428f4dab8d1e193a6bec7a509be1394b65451f9afa14742e8851e9b232ba44fac68f13e935f66be851f0a3a17343348c328a3f138426f8d91211a423c28f90909b23138426f8d910a4e14b495c4d9189c2137c95d8523259135f627084df2db935e62e389a89a03052c8b64cbf897208824fac4e109ca27d2641c0b72b1531d64758566986f121c2684c338d16) (q (ReplayFast.packedGroup 6 0x259c3328f4f094e1a8c4c24c8184b209746404d79871a4d3a678c4bb0ec5304e4098a1496032b0c4098ad294e7052c0a689f694ab1a140bf8d78896b079c34384b4948f002c00c80cf1e82277a4acd24f248124ae495822b046a259a495c9ff04522622302c19b0c0912d62a99526880f19ac38343ed896211ba1c0c5c90d51040e0f584992671034e39b8aba802b040c00a80d3149e10dc53b8377148d034e527800b003220ac06780d31f3212d41c440d38016006406780d3149e09640098257293a2c044968a7729ea108453940158206096c12e825707da256400a90b91e3e42fc1c08a5f095612d423789eb091a121c5368a5907524caa1c0c10307da005412c825d097e0dc41c090bc802b25641f682590016097400c80cf080e005425a8381870212cca3044b583d633c200ad1e706e2297c2558014880f002c00c80cf03d625641f686cb0d86096c00986d504ba095c5808a5f06e2304c8e58407096a24ac2598a250f1a080452c83a722d112d6005825b0026006425a81930f1a26d42118a58880f096412e8407285a12d4495ca552d0a24ac50d4c13801600640678389160312acaa1495987da040c005801906da20ac06781eb12b233c41c4495992b23e62415c25904ae42e485d82a5217d0fb621b83ed14be0dc452343ed886e0db452341038da21b0c12b80ad020620ac05c8b011f1e0fb49a5848b07021d3c1734b0189662c047f4909285db442c176911a9603040c41580b907123e3c24583ec9057040c527440990561022175c73713c10b9e17591d505ce47ca175c2ed05d6472a1f6c0ad1f1e0fb45304ab195621e5458041038206304a678c4ab09164ce2609cd8906da47bc6c48cf11e160964005801304ba095c6094cf19b1233c4785cf0b086a0e22785c0b90016004c0488389095613247ce807b1e164ce27cec0ad1ef64d544e54d898016004c7ce8fa3143e33c46c48091137201ec785838909563eae26493389b130d54218843514e629dc25184731b113e8e12c800b0026097412b8fa31827304c2a580909f4712d40f6933909920e227cec37b23dd3e6612c8257239a476415191e682070964005801304ba095c209949d0122152c005801304ae0964a4e8095015a00647cc800b0026095c12c949d012a006415282bf23c215148ee810301e644324acc25904ae25648eb4f99a3920acc8e98545248a03cc99d4cf1815a0964005801304ae006403c8c13012a15140798cf09f1f293c05a89ea9ef726ac05a89b89ef30e34b4049a9882a31221cac41529a90d4625982d906a207ac24a846f072a0e5c4d480c1018e00827bbc5a92b8d3d9e51794d88b8b17145cf8735174d3d861bd812c9eab003c00280d09e9305947aa43d3871e10c41e94f3dab0a1eca79dc7eb0cba223a797c4b9280d281e503833c9e531a0c2d88f198a1616821b2c2e11e79093e1b2824e9aa71a4c6a94f138f821d847a2400d89720032779c20f22913ba62eb96149d5b13544054e71891619b4ab78e7125d11b6e982949f0db5178e2f1819d0c4139c60458aff10690e8e1d183e89bdb02d49e5966a93530b641a688d713520c4a6f0c68b025d35f62ff96c30bf5088e3468222801b1a34a03800d04410bfe33c961d2cb61ffc17f4d798462128c698cd310429356e345866b101613544064d019e764f02407c17f101d330e6528330997729244098a2a965301744cf4b1f811e02340104b138ffa18ec320880b26720c8236cc6dd00a20ad4aa286d895ff028c01f800c830f061c40b88111bd52bde335868d09324ba4ab79673280e0884051800c8fff125cb5384750ffe1d0436b44d58e221ffc39484d48d471f143514ae98e125262571c7290e261b5a3dcc5810f72491256ec2290f212b363e2939c958f08fc6804abf846e2a62557c5d70cfa1842554d3272b092a663408cc30d3d00360069306951f00347a44a7b801a356a537c00d26651e36006878c82af00340ab4401801a10020c8c00d03210e7e006839e949b0034aad4a41801a2a6251dc00d2c3d1c0e0068702945f00347d143e3801a0f8a514c00d1ef128960068f6088db003423646db801a1b6a286c00d0a190c860068320852f003414b477f801a1dfa0b1c00d02c52866006940489ab003426a46d7801a1b5a010c00d0041280e2438e7093eb1a3c3e18806817b0e9c05e49e9807a14024ecc9d90e6e1cd470b49d99d4a1ce470e470f8e1e48020fcc14b03f111a6234845f079d067e385819f0e4d27064e09199209206cc8b549c1a7b240bc0d8903c9163243445849b3921a45948b883a922d526a600686f32d751f3e00687cf15310b1e75682c720a60ab48f042c7858e0abc8224841886221024d1c60d2415267625a819308625462474c8fd11d1003600689a2932f1a2c403498d8d264eda4c3c37b00f604aa233c4b108cd25c62408fb6856f0adc919923d0586419215bc2b721160ae494142b799760adc84046e583d211ba15dd3170dca0adc15d82a324d11b9637282a526fd25ae2a2809492cb58c404d49278962202243dd627088258ca372d25705524a02367c6872d564f02364d6ab1e3515267978d1c8a3f19fc75344e586da098486544cb81ca251a1a2c4810689119e24684cc80571ce4493401f86fe37b200ac48b09950036006802b097a1a4c00f80151de5103632c8ea68817) (ReplayFast.packedGroup 6 0x121c02b82a3090e122c17346a793d608fc4da44d380ae302c173c4d305ce27da269c6a7003a002c0b6825709a6276c5338a0f029205ea353c9ef150608fc4dc42afa44a0abc92344d389a608fc4088a1489a720444f042e7956e08fc4dd42a385ce1b4436184d30d4e1b44361825905461d3c8f144d384ae1b44361874f23a90b9e2458487149e29b452c89eb00160074173816d136a05248b642e78da21b0c12b84410e9e47fc8ea82e709a51a9e3a791f289a70ea47a1440984b609742448e891c4a11ba0dbc74b092e3a220dac6c30daa06d43d981b703c2102402b84d3135629cc0d5916c89a7053c26986a7205651144da46a78356276c121896089a7096412b894909a606ac4ed822d048a26bc4e1842b895e28220dbc1b508121b0c36a87b30f26015c12c825b04ba095c3ee883d0d4e2704261842b121a0f6c221848d08de12bc0db89af045a276a486c9d1047e243421b8ace93a3276c4de8245086e270a4e0c83d14ce2b1c4da46a780ae06d43c984090fba20f44d58a730d4e27aa41ec25904ae20f462b89ea907b10e4209825904ae053c4e88c8f09860e3452e440980ae096412b89f7156e10243ee8ac71376110452c8aab048a130a204c057156e078456389ba836b015c41e8409036a27044e886a713692826246933893a3274435389eb048a3e424e8c441141e2bac120899e938327040f089da9383270412181e112c1272e36586c30e4d27060f089aa836b20f40da81e1107a06d42048057088227044e589f7156e091455549cb8d8609640058257029e283c4e589d10bd6315c91f85050a7e380a4e8c2572499272e1d59099054e49da4b3c2b9054641d2204c83d12ce10220dac1b51375259e4e0825723a209644b391e5054e415a4e0ca59029e27aa4b3c259075629648ef82a720a1102602b825904ae45948b39171081226d45338a59075245ac40b8f90921b2434125823f13fd2436507823d15d520f653986a700ae299c56389ea8d4f095c41e86a7206120f612c917c8d4f0a9c8bb4409a2ca0a9c81541b5829e26aa02bc05713661b0c36a96072b3e1ecc204800b003a05cc0da89bb13a226d44f0879504b2095c3538669299a26ac41e814f22f60a9c8bf46a793c21b44361825904ae1d344e5873524f64954153909c8813002c0098090836b015c4d981b52b3e002c00e81730016004c048896b036d06ae0d59087037e40c20d5c1ab037a46120dbc1b1002600742048437034506c60d881b7037a457a0d8d031036240fa204c013003a10240d193d9138206e481f41b5803a015c00589b31902122c0b686a72c0e1b4436186d5036a1a3479e95850d4a19a43aa8b1b121a26ec4d589d1029e29fa486ca63156628240a48a7e836b26cc02b81b5086e10220dac6a7001600644d98c810916033c00e805702da004c12b81a3121a13240da89bb12c23dec85c90ab074e42fa486c01d0026015c0d189b30d4e002c00c8c810916033c048890d12ce03cc3a3490d9366026c00e8057001605b412c82570d125634518863d0c421f6c9ef8a59136a24348b64c8193662b7e12d95f70c820fb612e83ec8d4f1a9c4d984892c0e2ac67c089df8da21b0c12d825713be26063a6831a92cf015cb03898112c2259c4b649b380ae581c6408cbb2b3e270c5798aab0d86002c00e86d50f6605cc4d98ade94ff45bc8b8879515621cec53f4cf18292282265dc8132c0e252c4d24b1bac0e2aec02b89e1163605348b64c81ac06320402b9607197633c440989fe99e308f4113896b145532ee579823d1429320602b89c32c06015c4d5822b12d626ba4d9c14d1c85252e4d986a78d1619b4ac681eb00ae002c00e86d52b0a1a9c0b9894b0bca4ba424a91eb0c9d26ce4d9805712d5298e539916c9367015ca0889b294c31b443658a629367015c53086a30d16561436186d52c0e1ecc00e800b02da095c4da8a59088626ca530c05704b2002c009825701221a8c4b58443282225224b5c013003a1a347754057ac0e3c2c02b960312d611046408a6103a61a2c9e382590026095c00c80f312563dac0728cba94c332044b584412c06015c78596070da21b0c12c800b04ae00642618a6112561c1c334874d01a2078c18b4c8192d61b4436587db0d16298e4058cf1100d24ae4958f9d145525aeafb86a92c0e1b0c00580130daa199c64087b303c225ac3f44a6180ae3c2c12c825707123e641be830093231b2c36182590016004c12b80950e4e130e261904323c20a9c8e9405780ae580c4f5405794b2581c5368f0b00ae3e4452f89910452286ca1287071e4a12243348a63149e2efc530499180ae3e4452c96070d861b5412b868b1e7a264202bca592c0e29b478584bf04821a2c351958514ba015c6bc8a629f6b128c11a8f1a9f5f1b4436192f5092a1d347444fa3949208d4a394f9d848227927ccd60715e63c2c36886c30016006453b874f06ea1cdc7fd8f991456373c4ff80cf093602d486d933909720e127ccca770e6e580c703ca77001600644ff80cf125602d48634a7d9c0e29f27c8c44114bd3c2eb038f0b0d961b0c36a898908821aa47c896a30fd21a2c79e4f919e16262422081e12bee3206005801d19013c2eb038d8990262692640c6670cda05d24ccc6670bb63e44981440984b2004c00e825d09561024640498581ca4f8a4b3c9a51332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c00980190e9e2a2c4958a49046e005456984a701e6095ca2480e505d924ae0f683ed29b2122c06d8947142920ae6198056819f033c00d899f009620ac50a823b0452278452484af106a24ac1a1856e9257576c1c140cf819e20ae0f5848b07d9033e00d804b142a267c005801914da26444958a8b019e0e0c05a84ad1e3e3eac415492b8036267c02586d10d96004c00c848906fe277c55285c90ec603d4a13401b929626944cf804b0016096c0098019102620445948057091e0ba44958a472c8a1e34a17801a948f015c2478ab092570ba4515800b04b6004c00c84bb0f1a4ce49a6892b01ca287a4a5c9a5133e002c12d801300320e145238a4d09761e344a54a4d9486267a523c9a5070a012c4cf8a47034a290a523c6c30da21d3c53b87371c0e09f45154a43902201724d2c9a5090e204402b8b28943f3ce499c49a5933e204456f805c933f012c4d28a1f14862624408899f087a015a521c04b1b11287e02589a5143e204c4c44a1fa9c6012c4d280571022267a0ddc1bb20a1257e19e966b1c81200633a8800907357b44af8806880709bc53743ff88060ffc23742df84ae008416f8a191072465a507c01707b928266d782208a6f00f429b94a88be3197c0a785f093ef00d4afc49ef8cc2154c31c4843801200140d4405b80b6518c42142018402529a4b3c43312cd26ae2da89aa93d7012c7d741f98cbe07e24f2c1ed1f110bce1ae82f28c0b10e430249db807253e22f1c6910bc5040e0818af693a308f47f7432988ee0ca2236c46508d9270e3a18d0e937314eca5249b7894a26da4d9d49f1f411c0ea7a870293271294800426b888e09aa14bc4b3052d259e2598a4c922f121448b494d892e3fda4a4c4372919243624684b10d333ab49db43f78f4a12640af93b914a618041fb82e68c5312c4b1d45958d2a061c34d86990ca6195c7008659198a18ac314862d0b2a2e4a39ec35b121916561dd8c3d0b2a34ec54b81248b2b12c4b1d8e0502fe16546ef94430eb203942cf937b04251656258963b1c0a129c54a859510de1ed441488090eb203942cf471994be27ac1228a6687db096c1f6401b9312270c5488013003a12dc1748ac303465a1400d8a2a8d4f12ec23745cb95e6205c59596030e7910ae4738e3e836b0dcc52741398946557454a410f8d1e1a9a025c04b021e04e4025800b00260074b1188790962264c21e84410b9602440da41398272012c087c98912ee205c4cf404b821e040c25e8977021e4d2c59480ad0206012c4a484bb0b8e26e20dbc415071a3cd2087c04b0e322534005801904b626cc08784b904ba07b42378497019e1c640258977085606dc13e90bd102e259a087c719102e043a4e0c7a7266d043e0258a2b13fe25dc21580130032291c4b3810e93671c644bb804b085627044e889ff0b8e259c4d949d1902e1c624e0c013003203d4a6c494d902e27fa38cc977165110ae4a6824d2579102638c93908097012c09cc4b10205012e215848d12ee012c256933902721c649e84139809610240058019019e123425693391e3e04e47c74409895a0dfc204404b92ee2ca4258804a8e33090c11b89e48097123499c842b2d0a002c009813900961c64b438a1a937702dc48649b9902e26ce5488a2b06d224324d5c35b01ce251a4c0c47d0679259e05a80b714ee3d0456c42a38b824fbc9ea41b7801600641aa8967054606dc068497784da015a4b3c25b04ae0d544b382a3092e0c4a4b3c25b04ae12341898096885707b42154949929228ac4b6824d148525264a48239046e26224a4caeb046a267a486c16d01c6400a41ec0e90eba16a48a847cd8cd6504a39ec1a516550a1e0a484250389000e1408287000506960d286890d4f1f0c530404d8c8201320d2c8131826069412089a4834b12fc4d98b2518260964353848f05d229240d287cd10ba4bfc54a873d15a51f36587866308ee1b44361825b04ae07f40568980834b1a9c24782e91492128c5928c1308ee096c009801d134a0df43e689e1034a34740bf92ff1eca2334a6884c7083a2b4a3e6c37d0cd20ba434586cb0026097412b86a3087e2b4c35083d1079e3e8c9b18a610b921f5ca5f8e7b15f91a9e5458373164a1a2c609800b002600643518ad303862c3c06b88850176217497f8a9514920364a6c94f32179134e334941288771a049e142e983da0ba21f2c4a3093e289a175c4911eb10ba625e933885cf19e471b42a385460df41b98976854726241ba8a76812f12c404b4293a26245041f290fe82db1a0411b880281a708b4af7409784b6097404b848d08de1904b1b8022812f096412b82a3107a026c14984d1090e122c60580970fba015c06986a6812f096412b80570d4e025c069c2e727bd025e009800b012e05b412b84d30a860ba417580d30c0229cc67842938136096c009801d04ba243421d92f9090e26e453a846f03da1f3450f81a3052505b6005801d03aa05b2486ca8b00ae2044541483d8546134404d848b090e24346058057107a1a9c527483d84b2095c41e87dd1bba0c02353c01d001605b412b89eb14b226d453381490d4e0ba2486c90d18161fcc55d8a1502922782486c00b003a302c0b6890d0fe62a2a486c25904ae1fcc55d8a6d04c245d48b982ad20590ba68b482e922c90a8e011933918160a8a41ecd9112ce498c15390828547) (q (ReplayFast.packedGroup 6 0x136442c489fac7a5902025c04b003613f42fe482b83122a549d886108207040cb174217842e292a006c49525e6030497480c70019085e07282168fff14f4a9d47cfa8ca26cc3b4933c8eff542c2f7477d8d0a1b5c9d88d1c8dfb03a410b459d89760bb2269d60525d1040e37e84d30b9216943be877f131e040c40989a6820712f426b84d909b619ac4a680d9020625e43ac896901761ce42b588e51272402c2ce477f8dfa1a343bf87cd8cd61a923bfc77d09a617243bf881316211dfe3be84d30b4a1dfc4099603142d1e36336849525e60e7c97446fd89a617242d2877d0dfa25bc51a878d1026292a3c6c6fd0efa1dfc4f384d709b2136c24c961d05da1ccc25d8a2101ce1d742ce88f311ce159c32d8f031471134e37e878d09a6590452594b5142d134e3c686fd09a6590452544d38f1a1bf43ff87cd0efa1e343e784d316211ffe4b787cd134d1f3e2e0877e8f1b204c3bec6a90f1a1df42b787590f9e20ac20389a70cca20d406d84d709b2136c2d285c90ffe263a42cc53d120e18423e7c78d0efa1f3c415c77d0dfa25ba3e7c25d12d11e364c5877d8d5217242d286fd0f1a1f3c2b787590b92169437e84d909b620ac51a8b1104ba20d43f58a0501b60794332859d11e6213429e8683160e1df451889cd160608ec356482b8ade1d6425885a50dfa135c26c84db1056198c05b856911ca24e42ce859901b61a0c41a963b147d20ae2b787590b4a1bf4415960313cd20ae26b84d909b6097441a8a1701b619843ffc7350b3a50a42b347cf8f1a135c26c84db15ea2b6c51686610e6a159c472893929b2036c2cd86831da22b9a3c6c68b09ae136426d866b2bc22b6c5168b2f097a03644a68a010eb229e433187390ace239449c8afb0b391dfe26b84db0652198c641421789b2136c343937d042d1bf6b0386fc8eab17042b4474f89b2136c2d5859a8e332714570961b14011c0e34281e709ba136c79d89070dad1bf638187190d520e042d286870e9e2b6cb0186fc8e9f1fac0f384d709ba136c33088c711ca57d238cc8130e051c2e334936c8e071a2c38586a90d0e079c26e84d909b6169438189a701ca166c47988f7111e21cc2298f1a8e17194435247038d4a19b44d38229142d1bf637e86650cc2281237ec7eb03ce137426d88c91052136426d85990eb215ba36dd59712211b5e26e84d902fe184236ac5a50d5117d624393f68be717cc31585f4855f37d415746d181020892365c06917f51b0e03d81cb10b204b234cc0b71006038c1b490028b970fcca478f788a7b136c26e888e89ab126437e400b8962123433a800a881310f4b118170808b0114b3b4401892a08221f6c70b006a5a8a005c00b0d310f96005890c873f002c57f435180162c7a190c00b15c50c2600584d4860f002c3ff42ff80160bfa006c00b00190bb60058d5a85d3002c1a842b980163d9a14bc00b0db509760058e7084b7002c3e7425980162a3a12bc00b0611055e0058156836b002c2004191801606420b1c00b073d043e005896681af002c52040cf801628ea04bc00b0e0502060058a2e80b7002c190405780160a5a026c00b0efd012e00581628043002c4a7401d80161b5a00dc00b004100665ed8b5d04562dd200ac63b0441002e02580150b96002a009c081055a0ae4891400b8036002c02d801d012e1b2c36186d504ba015c25d836f009a29ec53b400b80b6006c02b83070016096c009801909761e3202dc01d012e016c1bb835f12f9016e00e809706c62a4200ec10f003a104c067801b00ae10fc219805b13aa28f45928acb15ca08c423c8687094e131c98093c280b70074067801b00ae3a6402d8433087e104c0a080d707ca06d412b8479098e233446892ff10ae09644d78a270302072212cca951a3a26f212bca4914aa27820dac01b00ae033c00e843f0369035e0098097002a0964005825714562b0c0c491a3235a0a9c81d401d819e035c00d801504b2004c00e86a3035a23b458040d7802a49fa067c01b00b6002c00e868d019e56146e7816e819f1a3400a805704ae1b44361825b05da59143528669019e1d3497b405b8036016c009801d00ae0ba421f84331286068a067c0150da21b0c00580190eaa035c0678a770812436a174c057012e005412c825d04ae0aec1e783d508b61f5caa6405b80b6025c12b8259002a0c0415d800b0026006c02b843f0121016e04b801504b2095c8c1922f24ba46cc15382a520fa49fc4e587dd0a3a150c29e929925124a3c02d87db253506d6a17898912c208c44b641a58cda513a04bc04b14da005412d8257034a299c40a8a5f012e122418a873300460fb20d2ca6d05d2005436886c30e32297c0d289eb149e06d43a78f0c8e3300542e5d5c1012d0ba617485cb14be20ac50d82310e3120ae2e58a5f05d20bb44b5471985da26d22e5c2e91056005450d8973045e302c4da42e994ce0ba450d823712e50ba653385cb14be1c641748499102a29b22e5c1ed002a025c24483ec88132bcc39d8ad8860f25dc0d242ed92ee015cb2281a4827311cc09c411b8ffa19d43a840f38842046a00dc01b113e2baa067ca7713fe02ec56c401b902e204457940158036012c2e580cf0036267c02586d10d961b0c36a84b1002a12241bf83ed05d22a940f58307149210240718a1e802b006c025899f019e2cac2e383550da2) (ReplayFast.packedGroup 6 0x204450b415f802a085c0af8a00842f00540818a110ca61df45054203802a057e08188171421005610a8103042e005410189a102be586c1b8415f82062c2426e84d902be24e448286830e9e184406d80e501ce05e452294cf1541057e33c84d709b6239447c815f07ee1d520afc10309ae13740a0815f0bde2c5a101c215042e005414b963f040619f400a84d709ba13640a0815f06e22c0c2f788f911f62414490861102f216d434f824d046e2b6c51a946b09aa532a14bc215042e080c33e8015035e135c26d85bf0caa58fc0a0815f269602b42b488c911ce248434f824d046e0bf438c4203802a263c2d3963f0282057c4ca888b1191005600a897b08a20a5c1dd881515b616fc26981e7145a080c29ec7b501b21d6447444d38cfa1fac29e87ff12421ed434f8237040511464bd8015020625321fbc103015a02e410584951509080e40a95531459005608184d709ba13644d38b11165a16fc33e8655040605040af8b1d0bde232447c88fb015a02e44828921151a184434f849502f2093411b820915ea0054525420382062cb432a867d0b7e135c26d83f70a2e2bd4126869f1242239c2b480b9151a125410143f782062cb432a867d0b7e135c26e84d909b602b42b488e511ce241449086110d3e05e4126823715ea17cc52543bb8206195c3308b0886e3040c1b88b170cb62c221b8c6530caa2c0a10bc21507ee24ac4088216852f20544c5421786e2083414b83bb1256269c57a8237094616d410b4371852e0dc40aa8a4a86e30a5c1dd892b02aa2054516415582be081c1028154852f24ac33e829706e211444b794f5102a04944c54451925619f414b83710cee114451c8205102a2b849a980c303225192228c92b0cfa0a5c1b886570cfa19dc26b84dd09b2136ca7a8205102a134c2288aad117a288a228c67d08a21e5434e8fff09ae13644838fed1fc614cc7ec490789ae4c3c7ec44d38cae134c7c6845089a7135c26e8aad299a05042f785b51eb90dc633b8a4b163a269ca7a92f5040a2af454684d315aa241c57a824d06e210549b088cd097a096444d88b3136e2a9a483c2050ca619dc26b84dd09b2136c45ed4cd26a6050406185ef032216d447c94cb1272036c2cd44d38ca6135c26e84d909b659a406d85b50b3623cc41488fb124a17bc34f8141049a533457a429792560a5c58e84d3134d20ae26e84d91055134e11b865303ce19f445e845309a64d9c48f48bd8ca619f426e84db111e1dfe49084d2852f079c33e86770fd6195c42c818929ea1fac40a877f091655aca668ac902820a5a3bfcae108a22ab20aad47708ba030c0aa81910036116c9d0821c8db712e4040821c88a31fac26b84dd09b619743ca86da87ef0854081890d2cb61e4c26b84dd0cfa25ec1fb84510ca617b447d8921102e262c2e3869f165e08dc51644d38b6a1a7a228c81715c10bf629a8a38852f135c26e84db0ca61dfa10ac103042a27744d682970ca6195c4e995f313c50a5e08189dd0cfa137426c84db052e1ed43b8890705fa278c3f5888f03ce26c440a860f13890bf624c810313ba136426e82970f6a1dc448388fb09ae596c3c985ed1e06274a14bc29713c6040c4ee867d09ba136459789b105fa12c425b89c5137e08e441542fd965e26c408189dd10121d6422882fd046e258a228c1030b66277217ec4d909b61664478869e852f040c40889dc842b0a5c10a84d302fe0bf440b817928ca28b217ec17902fe0bf200ac4af00290bf6a328966826f29a4257848b03d65874a3582fd070611bc09b8080842b0a5c26988bd08a2085430789679472588c4b0c811149522f6269829708a208544b088bc84d709ac1f548bd89ae22f4b1f88172cb62b842fc9204917b136426e867d0c22243c45e8967102a2c745258a970d262b44aa98abd15362b524b3c67d15ea1fac32b8f8d10b12586124824b1315114610a8a0b08a2253e40b8a0088a3279c3be8450929719c41f244518d26136426e867d0c22243c45e96231fd204bc50b89fb0f6a1fac3ff84511ef230cc4fc477d8cae252a36bc6930015085626c84dd0cfa1844487885b10e6079c3be8233042a114c42c86510cae1b5c5058a011297588c50b46d78466084c11980e5131653340a081c9082621e44d3429789a6040c5088b17052e2914342817f0dae243c43989a1045e0394109429782061a4c25e829709322cb44a5894d90262bb24a5c48b095e0a5a495c103121917ce25780152999134e2f9810309a6168c522824912dd183e619812489a717cc26981031422194c33e85f313ce135c26e84d92aa61ed43b88907104e23ec49185ef0d3e05344fc860f142e124c1a785a71409183e08188111421134e269892b0b46040c4088a448b4703643ac95530f6a137426c84db0d06183c48588292016168a495ca4b02062cb432984d709ba1364aa987b50ee2241c47d85ef029a2af4619881715e91c0e140818289a7135c26e867909321c0c33e8653184e134a488c9210b661a7a381c103165e29122f9c10309ba136c0f3868502fe1b5c3818907121e209c47d88730be6085422989110ca6243602e89a08be7040c26b823314222cb4b1f81412cb61e4c2f948c989ae137426d88c891db58b435248e989ba136426d86830b32598c30747ff89ba13643ff48d1844e1632464c65b0ad223a42f7485989ba))) (q (ReplayFast.packedGroup 6 0x70c02e8811086917ce24f8d76886b10d42f6c8171dc910d621a84e380ba070a21ac1c309a610d426e95d1038620442f6848b0d02325472485c71c0a138c42292ff278656ac76345edaba2204429ecd231c9219642e3943289c759b449d80ad26aa3be226ec8111b45134e11b8249184910d60e18811192a368c73e86810b8e0a5c702439f82fa2a621b8c3611ee90a5e07184a900f60d842c741c386e2134c0e1946529b20e7c5b0960717ee0a5c1228bde852f134c14b8b470a6a070a14bc1c309a60dc411f8b2f16c1070e0e1829717bd070e0e184d3086a0d54257848906fe2e3c5da84dd106a022c06d81790ade37843ac87b5099e104c27144dd89ba2fda271c3fd126e2f4a26ec81117f1070e21a81c3070a134c13e843483872fe45d184d310222fdc346825d2b0a2d846198bf1178a2efc0e18bea89a72de41b884d30a7a2f7a269c4dd09c6134a26ecbf909a617b45ef84b12bb613722f6cb7906e214f611c822b17ee580c5b044dd9746134c26e897b16c113762698371096256045e28b79045a2fdc34595852bee2fc43348bbf17d5134e5bc8371168e089c5b082332c062fda21ac4352c0e134a26dc4b91e5e08840c58080886b2fe421a881317bd10d660595a1090e570421a8b61168e2f140a48ba309a60dc41138b7901161a34ac2809b02e210dc5c7884304ea05ea269c37117ee134c5ef8239048a2de45b0946529b220545fc839fac7e0e7c9a5416782ce35c4051819089a712c4269935d16c1134e1b88bf7047e302c5a34435891656821ddc6870b450bb624b82ec86e30eec5ef837108690eee21a868b077655f45b043bb89b62ed41dd95d117450eee26d8bb5086a57845fc856f0d462f4c345873709ba0cec1a18b8f106a009c5bc868709a62f141c68417269e0eea269c4350d462f4c2538de10f6a12c4243963908de134c5a3838b10da107c0be934489bb10d4af08bf90cca12c43518bd3181630dc5a38bc51d1a2e3a26dc4352bc22fe46f084b10d462f4c345831f09b612245c7935f0502272421e87d92b0a2f148f2879517e1136e21a86a317a6129418f8ba305a20e0c21a95e117f2121433281e50fd612c43518bd318162d1c61b8bc5071a21941f9443597ee14f425884db17f210d424b84dd176a0dfc26844dd97ee136c5fc84350cfe3d045f584dd0b7a3b245b0831f0b462de406c95530a6a13545a38ea71789168e3ae80e9278215ee9bd8f76886b2fdc5d1853d09b62fe426e8b6117ee2e3c015836f17d619d441984351789137626d8bf917ee2cbcb2d961d0cf22de4377868109ba2e8c7a0874117d6205c32a85bd17be12c4183805b10121d8475e8bb489bb2fdc26e853d902e2f7a26ec4db17f22fdc5978b790d025874b2d86ef09323c0ca83879d12f62fc45e28b4705e605345da808501ae510c5e944db90222fda26cca652785135e21f900487c71ebc1f184d58e224e5429c44d389621a8caec8bd327862d1a228c1592af510d6246847d2c4658943fe8bf10e662e3c3c9814f2bde09844318861112e22acb2882f087ef0dfc21e8ee2877756145f84371ac0e0a5e4098bf88407035c06c41038e2e0fda00ac0151256040c11f8245045a080c51689b10962589c4b04203925600540818245045a10d4121823f0d3a554c06c87b50eb2080c14b88e915cd0a5e3ac87b5052e14d44b1429791d22c9a101c8111255040e1dd81030c5258ec21a849d0976135437e8a92820724ac40883bb002a080c2588103052e588c58a8371106614e421e87a71f2e18ec33a804d0de62c1c23a83d50b7a2a040a080bb1191040e1dd892b102224ac2d9820308a20054495865909a61a7c3da891f0206249a101c20308a20054495865915ce28b426a882b0d3e2b1448f9443020724e4081420388a2554c3da820315ce134c26ac5b31255080e22885a30405134e00a892b0cb2137426c88770ee1080e00a892b0cb20a5c29a86d72c46275c5838b150b7a052c34f94930405114633f892a886b18a47688a2c87ef4d8c889806b05210e5e1cb96f48777205c4954371962a2ad449580152bde053c43088fd04050bfe497939485fb08ac9e0421781ae3d1210ac9f52c3a1c4c064c49913ea058c39482fe818706649a580c30192006a101c4d709ba194c2f7415f874e47ea081c75902bd005610180150206085410b829710222c843148aec852f2c9c3148af4842f204c0818817165908560818217052e596cb0e84991e0608542bd934a842f1264781821702060fdc17e865306e22c841dd8aec85fb126478183f72cb61e4c08184d709ba17b447c893905fa27d4314875915da19fc0af42fdacb61e4c26e84d709323c0c1fb85ed11f624845978103164216cc17e43f796062c5457083bb8d1e002a17eca3f0d02266c11b869e842f126433c810309ae137426d855f2c3a596c78187330f2621f41b882151642085c58a4297902e2c8210bc5ed0b7a31d447f42158f3a1bbc26b84d913ea0c8495c4203820628444a780150c5228320afc4d909b616cc2cc401582060054508815f0d3a085c4f3853d2aa5057e00a82150406280410b89e7095e0a5c00a821713ce057c0818a110cfa13643f594652aa605e48898f8710b1085e00a8203140212c40f3815f0206284433e8215042e27ec0c488590fd60a5eb138a16842f040c508843510f2) (q (ReplayFast.packedGroup 6 0x24c2c1881f025120ae1149402903f070cb01882310261a8c75a8d07090a360c11484a7280651cc76b8381103e3b3a411c4bb2a9a59243af805b006a0964081962f09f2023c2a64819985a503a094c8130b061a2c40c81c31a0e04a411486a51b0619a425e955301b23b5c3e080b70e6a4e547ee90f2825339ac2c186a31d6a070c0948ed70cd20e043838ecf1b0651cc40fc07f1bcd04a633280b70e6a170409487af2016360a40cd6030b051ffe24a8a128efb0dfc6f7477186fe070c97a85c71f59172e07287ae8af715ec2e5476399f633bc20b8cc08dfb0a0419889930eb21ed449346cf81ca039c6ac46c9a7da59aa28bc4411bf509e613c80b9016e334a13cce3d016a34520b3d465031612bc349949f29b23f4c0f6827902ce28647ee846f0a2e557c41086c70d9a17763b18f0e8b07290c0e145698b8e3bda1c8c7350e6e38f213cc15b018e145a108c58b109e2612049c0911f02024c0e182791dca0df40498c95038609e477282471df202441c88da30946084473e826b8d16591c3ac80e50d0e1b22108c0930722368c64a81c304f23b9477c809101c6128c1238569096e3b1c20e817d04d608443da886f25fe265c45088cd0eb217722b4c68b01c6091c40687590d9d09ae251841d02fa0844437886d25fe228445b88cd04d50e460498c95038609e477282471df202441c887711a460ca405b866310c6212c47585831dda12e43469553101a040c3af85c10aa604b42b4805b00ea139c01a854c8723024c64a81c304f23b941238ef91cfa1dc41c88d2284f3024c77c8c950122070c3be82790dfa368c3ff8d23016e198c2b787590eee039434396d0900750a46db47ff838602440498c950efa09e43ff8e7d06c2381237ec1c30122024c64a877d04f20d5425784d1091239241b68e0484f3024c77c809103861bf413c8da28fff024c77c8c950122070cab895d1065a24b472487530e723f1c70242798ade580c3ac82791a451bf60498ef90122070c12e88351a46036c33186fd2ba24fd472446fd81263be4048825d1a4639f437e83451c911bf6048808b106a12bc04984890dfa133a3bec23b045e348c12e8da284f302dc0728279088a51222f9c845108e4ff442684490679024e4098092802b128c2f9400d8cda0032001c01500051d6e00a881e8d73005440c45cb802a1ae22bdc01510450cce7b98cd2812702447c080928287218c42589848127024c643814318f602440e187350af6304405b86610d1636dc477886715ba309461995d1066515ee256848b2ae25644aa195d12b5613440568141087a30e46238c6f06aa271c6314333ab0a318c6238bbf1919050e049809118f63e0462a81c306d2580c6088665190e02dc39a85c10252309434688350116036c0bc856f1bc22b4461981430eb21ed46378c630c5e311a0a1c489011620d434681c31822321c05b8c5518665614ad58c63191a05c463787691086053c0688c391ed20a048564129816e08a409440938efa024c0a18f81012109e63438a068287050c0e1857b04761994048833304f236543458de115a21ed476084a702fa16dc07285cb0b161ffa13cc27903850cce04881c30d1a20d40458c332b0a574441580b7016a38f20a1c57b0122216400a81c304761a2c2b78ad10eb2200c5828e751b2a3b041b484a901c605f4108886b10de21344508a5b09da0a6419883330eb602bc0598143000637e2401c68b15a2070c11d8791016e217443192ff1096200c6ac836910f9200e343880290fb17846ac480390064f0c730485981221a34257808b15a2174a415c171047620ac3a980d5218e42ac0a489d890571224ad588431252503c0b8900d215601ec45847ff9c7a0fdc75047fd8d0e039450345bb8cba1e541f4457b8122070c2bd8f811a2915ee3458ad119f615bc3ac85bb195608bc34380e50af654aa2ddcc332b0a33bc68d847f083205341c6879507624d1ca74458380fa16ea049c1c30efa341c11d80910126360c34586a32b0a1a1c75a8edd038f129c0be812b82963d42049c0910efa341c2c181c30b6e09e476b823b01b2554c3af805b006a0e04767807d025602b4276886310961ff43bb83750ef638bc3a480cb0126426a095c1c3047604ac7178a5b016a0dd4431884b0ff904ae0e1807d2aa603643af805b006a08ec3a487ff0532218c430884b10ae04ac1488179038d04ae06d80ef068604ac18b87770ef60cdc84d47ff8282052474989e51c6a40122c1c5831a0d1ff603e94aa8b07070c735836904f23b5c334823b0d460364aa98eb50eb21c44b4d939501ce16dc39687af015a160c2e48ecf00fa04ac422889b06620a046f347afa5da13b213cc23b0cca1e4405b873504f11df6b0180908c630dec6f3412981c604a4422884725fe239c31888028ee3373c04844e38cca0fca048c09109c51d5604095a68bbb17741994091902202423a7c289264a06a2048c0910bd910d61c68890812302442714125a4a60c9cb1083988123204421a8091038632542e3867f0e323aac092840d1a451c66349812f277e036406b8035087a4e3a048c4350c1e39f47f48ec70d2604bc3da8c951a46024475588e308320e3442e88b311223812048cfe905423b1c73e81c3192a10f4702807b28de222419f8091292a0a4237ece7d192a070c21b8ec7067e3da4a588e04886b) (ReplayFast.packedGroup 6 0x1b42348c1990eb509960608264833b1a4425c93050442067404047718ca619546c9476385020f9a128ced10d2a094431486b684a3593c128475b831e006a367cb4b04662df2128c62904a1100650c846e84a33b4442882510d9e3b4411c881508022df2367c2511da2214420084d390222f8a200c7ff08010946768823725ea09346bf85bf1aa21a5440883691b0e236c1284401ac7e4d2c0a880c10036066410ac7c3042a188a1eec0c1015618fc200430d882a2e12149c7ff2cce065431185e3289a01ac31e801b01461002135c0b72aa909462e79290826f00540e186951e8215a42e782511fd204da128c0570386574436780f7222904de02b84b1002a12340f685ed0d26554c06c93bf0bf21354397812481e303c400a80571816236c43d40f1802a19e402b9353026e070cb1195072c4a0f7407880170af21aa402e85c709a6483a078c13700ae005424695ab034e19e49a996252a0e0944b1f96230eb60f74b2d81c32ba20c34078809b0fba1f64a4b826b27260c0469b8dc11bb6038c149475b802200140b941c1838204b210bc679042d04de02b80150a6a005402b96730cf25334b119507026e0f7409a94ca80af015c318d607002918be24b8f028bf311d402d426780b63d1202bc1c300ae0172132c0c70035015e00a81c300ae08dc12682431b062cbc683412984ca099c2bd4057902e070c00a812900ae16d468386590c5e38bc2c5802b01ca3b5c2fc8d828c5f341c00a81c30bda3d046c18ed70667173c07280b72182207c88a4057902e341c7358057135638ba02bce6b1a0e015c1998f4101b2554c76b875909aa3a4c33f80e708fa281a2fcc0d92aa60e842c145ed88ea03642c195528b97013c3ad4129902e04a210bc5a3097612640f59507042e596cb0e879d0f4624bc06b8a25288602c41cc801705cd085e24c965b0742058c3ce82168b4711d418396a7042f035c3e08f448253005459784990386360c340965b2c3a1e743d182171c5e0bcc73580d728863d1475a87c102c63b5c09485858172555210bcf410e823b5c02d85a3042e39aa2c1c7bb01ad14f624c95071e0605ca228c5df08a114660a681c88a2f02e439c82f489fb1d74a1a413b8f1604ec2f243e180f610940e543339cd6341c6c183331e823b5a1c8c67f01ce0bf63ae8f7682530dd40944015802a0d540498c0b002a070c1be8630851f27dc02d426b86d20dec6e0424f89720b6424a87ff04221b6c0408191051e4c12108c18b02a22822094c37d1c5d015e1b4837d1cd5005602b82fd1dca005472481c3049e348c05a81290ade1d642db826b1b4608a434380e5042109ae02b81c3012600547248129049e348c17e8ee5072215bc3ac80b505a209ac1f08da304522e721f0d6391d5637843da856f0eb2022cad881790c5e3b1a17ec1c300ae093c6918241002a392405a82fd2972368a17ec0570386024c00a8e490252093c69182fd0723208c73e42fd84820d141c8424fac0604a602b8eff0386171c00a8e490252348c32c82430b1614f406d824e8253024c4bd812884d7036c071824fa9b2368a00ac0932bba00520b3c281066100862448518802b015c77281670386093c00a8241046a348c0068da2802b12ec0b380570126070cb018d2308ee5924aa6875f0f8a208c02d8ec7002a368c01a826b1e3651cc77c92ff0702233477695a9098e39ec20980210fd1093e02b8e7d0386059c772824f1b46038c11a84a12c06348c23b86a31d8e03dca248f370eba0bf405682cf10de4bfc45088cd0662131c1f0841522b6456475587c1272a4c62127d46529b21e3469182410e0e1aa433485a51df20ca405b88631096093a1c8cf811df107f623e81fc866708dc2df89ba82cf04a4244959300ae3bfc0e1816725ea348c32c85c71cfa0ccc6d1868102da4bfc48f86c08667024c28b812980ae04a20b3c0571dfe070c0498ef90252059c6d18237066639f43be8eab0722348c05b814313010e4602b8eff0386059c6d1823701263be409483330ee239f2199c681046e171c34c897b1a45059e0498057025212240b3837f1ced059e02b809303863be40948e051dfe39f40b38d23048602dc3498fd329b23b1c7b482812a3a42ea0b3c0930912059a094c5ed1dfd015e427812907220ccc2c185cb10b2015a14cc6bf296d080603081ac80af19a425684850cca07cc04986a90882302caec86a50b92560422e845f0c86191443e87932a7e0a640568d090af237c40ef81e1028204d410081ff035a1ea43cf886700ae2574362951b0fee1c9c1a08c650e6e36c214cc793090a199404981c3111613f42fe858502821ccc3fb895b25e20a640ff82290ec513f627e85f90725222eb2a8585261e52fc444c03d03c121f63f187e907da067a42cc129072212b4aed80928ffb08a43fe481f9eaa50222e5c84f02520e4425683330b06024c0e186a908821694ac081f3233609e43459585103e08a42e5484f8126160c411839187223e042c14763816a351a1c8c1290b060ccc3b1809303e6070c258868b2c725764ac2848901aa09e43a9881f04520e44863481f9b2a366c6b48bbf1a8d1d8e28b80928667160c7c0858302520ccc2568093038611048cd95c32b02334c06a82790ea6345439d90df0d461d8a199c5831f02160c0498129038612c4b018ce31a2a576424483328253)))) (q (q (ReplayFast.packedGroup 6 0x53467c48e3881a0fd474345a78caa029447185a7125e19f442c8a0f0b7a204434f8d0b1a4238ca507c0a511c6169c49786550d0205fc2de88111532342c25484a7081a39bc75c8e9713d73c14568492f90223b92471c81113d5169e4718753014a005433e86550b4e2684408892e8b4f00542d3817f0cfa195434f8a9912421114253884d1022283c19e8885174d283e66b8cff0e721f14a2192e3136b1d6430448e38d2a1aac05280150cfa1954b3f88bf136a26844088d6d11c632ba4dac67d0caa05fc2d38a990d3e12a4253881119fe26d41fb8e64941b23ec6ff497f829225fa505c84d11f607e2504c4872b5528160da87de8c13079c33e86550aa6169c34f8a99123e114c49c860893b327646504a01830205fc6b749ff8cfe19546c18e6b13f7169c75e46c38302107c361492f925e352a4fccff50ad927de3ca8dfe93e319f434f840d12462f246e98e8b13df215c2f749eb847e08cc65749e78f5a1fa24f1c7b11a89278634984bd1fa1277e222833c8da320447194169830205fc5b74159828205a40ac81c902f21b42372c693097a527ca3294d903da12344c68879014e1b924d8c655123e26c497f8cab087633ea3b1c4a50ec5277624787a70a7211d43a08b1293b307e46ba444b882621e20fcc1e50bae3edc0fc814b08951d8e20f87628bdf06044ea4561816e3d82225c5ef089615824ebc14d1ebd068611981a0936f4f0c75a46098b32182446349b1924226dc4d849d580f6107c0e5499f933e344a4e9c3f312e23a7a4c4c989199d273611f824916b9146620c8518939709845a740a5ac9e02924e2c0d510bd05ce24c8679269659ccb1f8f0302e525beb11879912dd26fe5a680bb16d120be5ab80b919951ae635c882e937b1cd465749bb84661a0475749b7923e248497f884d27860fcc4428e12936b247c49092ff109a4f0c1f98e8a93670fcc4428e1c936321344d7c3f3110a34f2052c629014926b61ae82d10952154c3ae8c5e934f30141218b3a934b08b460a46d38cfe1b4a4d0c5a71f25267e6768eaf19ed266e6578d4b13562df24ccc41f0e0525864b08da093130fcc70b4961ac462a8a49dc0b91ba124be4428cae925b121423f8c9e91ff1cd439c8c4a91d31cd439c8d4a9193232405b80b9198d2326b6c8b528eaf16d44c445f5892a1d5a28bca1911fd12ae11b893a878f0dd428b42a384820a8a14bc22f052d0ee63f589ee80b31a244cc4013802601620d5c1ab12c1063e1e383b88187063c0614409895617d20ddc441081106e60dc81ba8f7f11cc474413792ee04da1cbc7bf072d22fe2438d6280bf017c496425586fe3b8a001c2550005047e20a811e8e7b08dc39e48b18cce2aa2360c4811bd9189e0d788b08a3f0afc45f439f8cb21b02192c2271d3500c615f803084a3089c7a7409783d6025a064c5b5168502962d9881701923b440528e6718a2354432a93c51cb6129c1cf40c9902e032207dc67f0d3d032606480a51da21a3c3e18859064a092a064c0c909520294768899b278a58ec22d8f031cae03ec1cf8eb081f71f0c347832481933b446bf80a5133603ecb0e80c904a224ba07dc655194603ec28f8d6081f758ec22d8f031b02052c4fa87c30d1e19543d380fb0a7220cc31e83451a7e11d433f94d306421a7c3f086271246104c464499b98ee1a3c60e87c30649265605d8b9a932722141f98e149323387c67a45e181720d6c2f0498f902239ba125c8111db502964c7823904963b440528813185105ce419801702e5263e76880a5275608cc42cc8111b0d14f69bb8f76814b1a3c4fa8ed1051a19e49a5963f2ce6029442c853c93170dd471549898b4e2f6a4bec113209125be507934a8db314bc36c4907920e36aa410c96f058d0be617c827128391006410840092f3383cb118d9692ef18a4128476d96da57bc5a64701a7121c0418a47578eae03343b649738aea1bea174d0a502264082156c489055a0c4a14ac37f003e0a54174496f866e4f7a369c6590da525b631e863b0c3d25ae01e80390bf90b0e03080652b9d0abe157922f24ba0aa494a42ad88ca1342020c04106310aae1568de905860aaa4b4d27f252a0acc92e496783c2027c2a647c78f8e00d4393407980f2259c159947092cf474c15291e092c70a046614961a88a41424aec6bb29c1192e3258906929f45b490c894d8bd64812412c1ef104924ee3408ea302d924de3c28a3685570aac836492b8c7a1d249b7861c8edb0c4c3b6890d86321bcc1894907aa2611ba47fc01b04ca02aa47cc36922710f7616d83dc91d311fc23e8d0a917b2dcc1f44251917a236c7a08251102e2f6c768964f16e20eec5d643258aa603a419248db902e134a45ec2511da2593c40b88bc9193215c4f848bd81ee21f488b488b81ee445443ec0e501ce3542039c08d00e5195e32b86591a1521ee32c86531a090666310861d0332528a23cc47908ee2d9242cc1ef1cc5213e27c854c8e971d2c88b483f853a2d7c5a2814917851d2e07e90c28d4f0b643534581819a1d2c2c04823892a006c132815b04150c36411830d1705208e210841b17750ab68429265055a49f235ec6bb0d7e1af41cc93cc8abb1cb4054855c8f5319e43e383068f3f3c84a2e86048e9318f441f47438e921d0c00e478bacee54142a6477d8fbe0f143f3475b8e461c9400e46d18972) (q (ReplayFast.packedGroup 6 0x1f3a1f9d57f0bdd0f861f0957f08a9068604489cd0112029417383ef088a0fcc1258447097a554c3da88170cb23ac40c081a11d1e1ec44ee8ed51c5624742bb8970888f02241738445102e022432c80a507de0fcc2df8eb10ada35fa222c8171a050fce568867b04961f5440b84471d1d0fbe40b8ed68497205c12543e58ba651920d0c3f310c2215c39581a11d610b9e04480a50c06112c349955307ca252c3da865107de34545ae867d1fd2171c43b82e687df180c225869307ca19444a5898d091a12c404480a51fd215a40e093bf07de1e9c29c843d186e01343798fa707aa20940b78007000a210ca79829087df19f422283ee8ad30294044860308961a4c4a58695026e070c2b48ef104f21b4a225c603091a12c404480a508963454653867d0f32588cad5899e8897180c43c84b10112029432c8437034e169c33e87992c46112a2d3c1370386365476080d504f205f485a444b8b7e1ef42d3872b1aca129c2258d308c0722fc3a88695014a02446d080891fd2182438184190302180a14ac2950d3d1d4645f8695014a02446d0808910a616fc3a880890e06214e0448695014a024433e967f0b66173c3a98609081a484c338cd190e6e333a301c6030ce11ef67428dd719ee109430147518ce21824395c4190c051c0e4088ec28ce3204468c460990223a92301c97f07e517b64f7892285cf33dc1738d128b7f06040bf8d728b4f05240a58e9e8adb129c2b3c5b31531158642989d489bb0a3442e44d5979e02d471043ef93a62622044c81701110b9e0c0932883f3108c23984c68343108c74140898112068459782e68343068404480a505ce135447085bd0caa554c3da81f9199a341c7f487390cfa33d434f8181123e2484491890511ce215c99486131a0a18d42ea87b10ce21e942b38ceb09ce106498f860283f316f432a83ef0cfa1a7c48f8921109a23ec4c9888503f21ec471644d585ce0224139c1ed092e17b425e80d92aa6519426a969b04e6494a223c5b3081911164268910878f204468542e781120684aa987b501b21d64052892f0cfa195446d94d928ca16fc3cb80db02f20a56a6f891e834302940d0808903821b92146c9052651070606c95530e221a4c24684af03da3fa44ee85f90bda4e5416e92531ec659ec19341a18112183c0d0823f049220445b241a1811212bc32a80a52aa61ed42de88110342005433e869f123e248448288e71fd207045b28cff19ae02e40c0873913f1070632a867d0d3e24944258921109a247c459888513662e9c7138c3712be1ef405b818106aa111422381c0834320442de95530f6a195434a80910cfa1a7c48f8921124a248c4598905109a239c42588571fd2068414681810bde184c6628635067a1ef405b856d088a111c3bb81c183820faa146cddf19fe01ec2b041a18cfa1a7c48f88b316ca2f5c5c989f10302107c1fb87031771022604481a1051a214404481a1051a596c3c984990caa029414a8d830b7a19f434f95071e0624846b08a0d1b010a5604481a1051a5874b2d86ef0e6612640f58655014a1a0414a87510e561ca42de83c702fe1a7c54c891f1242127448288e7101211bc3da86130c6a15b405682e7288602c21e3c4992a0e3c0ca218e931dba26ec75a42958d0202240d0828d2cb61e4c33c8655014a16f431795070b4627fc34f817f12422a6447d84a91cd237fc727428d8962575c4b741a18112195405281a1125e216433e817f046616f4408869f1532247c25484a7127224147378eb90f8a510c3ac875f0ec2154c3048599123a142c7708ed3140a033ca05875a83430684119824910222df20d0c0a50342137440882950ea623a460f81a7051a35ea14ac6550cfa16f434f892310ae2494425891f12722df469d89870bde036c6bd829507223572146c1812341068632a80a50d0216f440880f102fe1a7c54c891f1242113c22284a9094e4bfc44981a1183e389c1e38bd68343068422a8bd68343237c06d829508aa2ee2044c0a50b4e022414681a11342238c65149a18caa1a042de89a11a0e05fc34f8a991242129c42689910f8a510c4da921a934316f4340865507de05fc34f8a991242129c42689910faa264a1f7c02b1c5d06862d38089051a195405281a11946360c2de867d0d3e18bc48f8921141636020d0c655014a079c34085bd0342341c0bf862f0d3e2a64682891f08a63ba20d0c681034205fc34f840d1532248424e8445109a3edc4ee862f1d210686340869f081a247c74992ff0faa26da044c6950d56195405281a107de16f44718cab0cfa588c044869f1952328448f89230bae060448288570c2614643da8c9f1d9604ba471c5bd0caa238c33e869f123e248442688fb135e22140fc89e291c700ac6a343ef814a068432a81e70d020fbc0bf85bd0d3e2a6448f8921088a114c253884d2c4602244718ee919f1238e4428fb71c450fbe05281a1096216f404487990d0219544d8869e8113123456883ef288618ec3d180892c4907264d08884834312c443c84130342238c2de89dd0caa19f434f892310ae248447d884d123e18bcb3f89d9030207245078c9f029a32a2507c6550cfa1a7c49088fb109a247c20681f91acd238e65585bd13ba35a433f840c834321e420984b10caa1a0409b817f0b7a1a7c54c8923088a129c42b81a12cfe277431788e319d2) (ReplayFast.packedGroup 6 0x19be25495ba809719bc02543a38eba0e8a3c1d2451a821ee23b5d3950d764d221d1c73705a250d41d1889c8ea30624ab084f2896f12dc3e284390e8b063454e4549871a0a0454a81892ac10e8e23f87eb12a60e8a22ec2310a9104fe22e813e8e7f002400281ac814f029c57c46e18dc20a9639f82bf054a49e239fd251056648a2370d2b7247a0aa493542c98dc21cfc15982c920e51cfe93c82b121350af639f8745057a0afc84d4745a1160b0495b473fa47a494416490648dc34adc84582b524d514ae29590908c8f52047de87b28a3719d4b1242838c82191c141851a8d8b210ca1e45e980da077a2d7c4811b1d15ee2ed8d7c889318ac3084309aaa603643dd969b061251521d0c0db2aad0d962d78f1886130e8478187a5068e117422d91db0e7e016c00e88090e121f7a16acca52869058e25d83a104ce058c22e82d501ae0d9400e42d58f3a476a133c6c50ec2099a142c423265e07e2141c30910150866ac4814f2b7104c62a985e8805f0d8c3ae85a90aa61cd433087eb03ce1a1c2548f77179a23cc47b844905a60b544738953111e21cc4528e3f2bfe53a410c8331005e1b843c1813105060a142bd470390ce561a376c5a92bfd1b4eabb94fb03c1111e25d84468d4f03a417e45f982a6058400d45a3a8861f1421c856b819e1f8a223c5a30c76591c405875f0bf10fa606b9646872f2b443e294430872190c31d87610ebe0e5c00e87a319fa1fe216bd4830fbd05ce1b9876a8127024c16b817304bb18a412e42ed81ce039460c425d84ba2d0c1769603181a08a47928c2085db097464295e119162d0c6f09603181a08a461088bf18c205c43ca814f0ba609f4ae8809b0ea631143ec873723210976acf95e107d20bb439a868d095e527c045825d0ade37849df89432036174cae8827d01ae1d4c09690db006a1dec87a42ed84ba30cc34684af293e022c41a8b4b19223054633865b0ade2b4405b87692b0e218ca7988eb2b820bb21f4c0152c06111c2b5868b1bc22b449df88bf0bae1cd41ec86a707d22ff460386d303ce1a1407283b9094e21cc10c46a782e24f4c41f86a7009a45821f4c65b0452306c05b879507d24d04ac346d397fa062460346a782e24f4c59d883f22c21e5437791628cf71a0caa4456b969630a41148c14888f308c5a28229181d0bb647f8e3e82e70b5c0498173088e15ac63b84bd05da204c645456b85ae024c0b984470ad62cfc2e0868d29b2519425e8ed10f1a0bb4ac28057181231fc63c81e50cc602dc3f587350bae154c34195268ad7024c16b8173088e5364a3296070f1a204c2b545d38d1a519425e86a31da2174a2f4c6832c2115ae60a82411695111eb0193d682e70b5c0498173088e17a46208b3f06ea31dc05c87350fe21d4ca6c946500ce15ac628827d21b6005c4a145e99026111e2038c7f1696090460a86a3088d05ce0b985e9102631da2f4c2d702e619843f887eb11fe19ec6208c1d0906079cb018c090176154c2d486871c7e549c3a288ef0f26219c0ff81410bd222c463c467b902605ce049867b02e64f5a33dcc7f185208d45a543a5874a5502304c5a90d0e26b2301c47d105515b61bb856c8be717cc20d93848be730bc2108c5a8943199c2ff435f89420d7c2b6459d90e60ee22b6c41b098d15ae6208f73167d130e05d938d1109113633187390c050f8e06c955303da0f8a049c09305ad0ff61fe876f2d2d0ff68fa877b24390fee24b859c8127581c04982d780ba2d22049c56d07fa024c3a982d7188a1cdcb0186a30c5230346368c87168602d452d844d10ba3b3461042d78ada024c3a983fd0e6a580c06a90c7025b04b405c80b7180104b659880bb166d024e049812d18421a34257949f011620d424484d10ade1a8c31482d6825b2d0c2b795d10d4618a43ac8c5318da321c61a836901c61a9a049c3fd2c06024cae884890ade12c43458de10eb217ccae084cf07f604b45fe88350116527c7f48ed105af1da4a79412d86aa170439a8791016e218c3d7884b11d6250406d812d0ad61e04a0380750e3a1b6460b82d7098517ce34584b116622ccc7f488bf2b0a133c59e8b3b168a104c6bc4093aba215bc25887590c1219ec2f9836901c61a8c3148c0701262ffc353c963152919ee60187910d4618a442e8c4f1d9a3152304cde10f6a15bc3ac820d167212a435186290c122cf49e98b3510de21b41b18281114222dc7fe832e8c131a8c3148b3d152a070a226c25d29650ff66458b4b2c06305405b83fd01aa1d4c47f90c687fb322c5a59603182a02dc6f084b10912574462c83690be630a441a808b01b605e4267844d07fa211461e8c73113622cc37e45f381c60da405b85f30899180e44280bb10c623ac71f456da752180c4098c770cc21cd43518b3f0ada30742238c091f961e422b6cb3f0b821a8c634856d2c921d642a9952b0d0e0394ada4603a75231fc3018c290d46111c60a847718e6127c6458b4b06fa0ca442688cf098e106c61e460398fe4ea46458b4b07763ed434380e518b221bcb2488291f7d169e37683d6888f0364768866d088d15de0f584950d4d15b61dd8c508ad31f0c4cb444b8342022412585690e06112c45f86088897092c307844b08764bfc48f886d10ae05f434084190b661a7c0e5897900f616522b4c0890496307c0d0444b90223662223c693097a))) (q (ReplayFast.packedGroup 6 0x2a5cb2788111016205c49784531dc1170e21984910736362c1a243ef8ace1f3c21e8a090c5203c40d383ef0302170c4088d3a8b87107c8db4433887600741cd83450b861c64405964f102e20441e38e330cae24bc2d984bb1f2e1a040bf84531dc21a7c54c87ad1242129c4268eb9101210cc3e2944302821f84ace80d68e33121c6c545c3917e1f3a21dc39b068a1e9c3cd95252cb600ae0d0881718ee31040158c0887e70fcc21d454b89024f2c791439f9a462a5467f40a58a960e7a00ec01d10a20e6c1a2827d0d2a1c641cd834529b200740d080c9014a03bc06d85cf0b8500761cd834529b21c6413e86952a4a0e6c1a280ef097203643af87612aa63e5c1a4801d006a20840c34851aa0e30cc428471987361c641a248518896202a101c7ab040520969ba946c8a4f149c967410f91b2043a2fac2d90be92026240865903f51d3e61a8bff089a30aa064c5bd0191170e1cd8345097207b4a3291ed0e9e170c06a90c1025a0de463b45c38b862ffa3fdd2c70c1a46f22e1cb350a7e30aa2cec59d0cdd159e4088c2885db0bb4ab24345917e0d121f7c8111af50d161f7824500160d1440587cf0952205c3e7817f0b86195c2b345c38f9e2a5c3fd4345868a0fbc33e800b0b86541c7a087b10faa2a8c2d9869f123e4bfc40b8c1d152a31a22e1c3452a0e27040d0434587de09140058345101620243e784a902fe1634435884d102e1f3c22583c70cae3b140fd8a991f6e050440a87ad14a620442e18ed2902b204477048099012202e40b93aa90131f3c54b881702fe12a43fdcab90acd1f3e40b8858868b0914a8395250342205c6048c77068a31021f7c8bf07dd1ef61798cd68f730d6ca1a47b396fa090c657477f8b86483a269cc29047e32ba1f7c2450016205c269892f1b06541ca928d0707de08b41dd44d3902e1dfc05287b90f66092c1dd823709a51ece052843f0f651ee621f88590f671e9c214477faa4a205c42c878f0efd1e6611683c68f1f2144a7a8a6a89a72144535964309a51dfe4bb952510220bcc719449b81d200ba122c2450936205c7278441102221e472c44fd83122a62122c49b001613f445f82450d9b08e411b8bac848b091440a8d5089fb22fc27e46c19772588c5d944fd90221b0424d84fd0d8f123c21f87a70ff611d43a0805b0fc51b063608705070a13f4419867501aa42f446484451c1a02d45d846c1aa0e13f640b8e6e848b091411c822d1cde590c66e42459aa2357412284fc8ca719643298ce089fb590c64e449b89fa126c3bf44558466115224dc4fd0d8231340058d4d2c46394c3148e5508a7175c0bf865304661a040f385b30d3e2a6448f892108a64bfc482888f0936237a360c4fd102e393a27ec8bf09f91156363845489fb205c36084fc8d8f21a407d45ed86e6331a005c817001617b43638e4f0a6a1dfa363c2690d8e0f8c4c746c7975a4ecc66e82430d8e399c05b80d50e0a53ba363c2690d8117b600588170d8e31342f6881700161b1c366877f90223962366c00b102e1b1c36b8e4e8d8f1b1c61984fc8d8f30cc360d525131d17b60448e508a9723d4b3544fd98a20224733435d86ba13f2218c8111ba50c2634981ed0611049640b8090818f2044633409190223a5a005c0c7102e002c048812500422ef2092c0910016031c0109553102e1a547f487bb14863a5c24b81248123002c063881701222ef429a81d68123002c063881708620244a6c853501b60da434a85b514860c644a38e1c8a7f196412186c68863205c34a96cd14862cbc74b42ff99d6196412185c72016162a16ec78f07310a8605b80b51c2d002e063881700160bfc1508b3b03423d040eb42a18016031c40b8695054231740e08a4318cd0a8617f869303423d0415081370cfa1a5456885c7148633cc6e98e8b0bda0e7a092c693097a07b478b82dd0249024670a89ab19d5002e34980c7102e0bfc0488b3b177a068400581d790222f22048c817018e0bfc0488c3f13563012048c0c7102e0bfc15084bd2c761a4c34a81a103ae002c04883190862290c70e44318cb219f4b35884d0efd0c664088cf283af031c1b4881705fe0a843498ad1097a58ec70a8ceb070a075c05a94d928ca2b5c421943085ff1a543078b2f177a290c74b42ab8a164b22150c9a7047e09245aa40c79f5209a417f88171f52031c1f188da818f0f8c21882a10b6a031c0b28695087e1eb453884d7070e061c06c95530fd21c4439385430a7e0aaa063c43f018e0f8c46d83e31572123c34a83c7048616d407380fb124a212c06c8f1705ba1ca41c3818706320d8c98442ff9f5209a47d4881705fd10c61c78431032626742a594ad05210bfe34984bd1fce0bfc26988110d811b1e2e3858a8b2312942c846c19a1626ac719459186b60b4433f80e70b6a50d45e688a30c5a1e622add6211285126e2c88aae8927154ca9443098cea0c22053c49b014d0d3e4f9891485ff124c25e87a713ba1fec06c834f05fd0b6e16d855a8bcb588414845dd965e06820aac813179102a6a32818b29b238a434981ed0cee05546a980a90c9e179436386cd0f7617720ebc2d10d81031e0ae8d7112ea031c060863b0322087c97d81d68f5f03ec4788f288f33244c07d4791a9ea391c6b840fb8b6a03ea3c6d1bb2bda46ba22ec4a308b9029e0f684bd01b2554ca6c80a728c9) (q (ReplayFast.packedGroup 6 0x19f41cd80c501ca03ec48f92ff159a55cc417821302f22562062c5c704a614fc722407380961a545218629002a01cc06281af0252335c1798ce6825303942e3867d0cb2162c7088a891c4e05b425483690a923cdcaaa875d0f5e21ac2c782d3109a00940a28f30818b266c6ae40858ebe033c14787e280e7510c566870907063a747ea894880972044042804b12f64bd4aeb8bef01122d2a025c0850912204431481c309620e6c02a95a106aa0dfc02596231e8216cc039967f030501ce764867d16ee3e4c3b6404b9d92204433e8b7d16ca2ee45c983250a922d2c5eb84b728862b4407b85b301d21d6432193c10776094c4378bef17ea228441480c506620d942d0804b04fe2f9c284819700e5021640884b1010a0154245897b09a20e0c10b86ce80ab0154b1387a0810b204431481c30cfa0a2c4bd8129042e2df45a5817f05b6114c5fa835b17ae129c54a84d9010a21b43da8141104e249c22480cf14a62f9a1adc43728861f142b54291870653c2145c62903860e6c34a8ec902520a2c246962302c616cc2e78895248a1784148825313962d42148cba104c22e32145c1291d92204431481c316fa2d942d9825317ea03845a585a301222f5a129c67d1f26034a094c811025207de246950c82532df45d382f31771038633e840c81bb12941c6847d03ca59ac05a82d106b62174431958f1136225c31b87ed0fde1ee419782ef01b60374070825305160a44094817903ed17be3ae85908a7f039429f44fd88fa0e6c12f9505139e13f214ac38d03020a522f0cb6904c22d9a2ecc09119b5060e33f81c303062d4c5ab8549169d060e0c186c10c4a2eaa0c1c1830a9218945c645618ffa39721b8c0e706e112ce3f387e90dee016a14ac5610ec5072e3ab81ca8393337470581c91ccd072e43d867f0d3e2484492884d109612cc66685e11a05060e5b78611179d037e7108a07199501de07d8295123e248c06f88b3120a215c0c186130c2a17bc0e585d900ee19322c3c67d1cde31fc75c80e7094a16d40c088688abb1e6466e4435882e10d2261c4732b49113e3668b6b049a35421b5c55d0c9d057e8e8815f22d903ce1b580f304c2113c26144fdab723cc210cc47b04c2086211fc9510b75024625384fc803b202c048823f003911ae43d867d19461b6c34f4239902e21ec40884bb0cfa181c3e7809104723e5c21f85b30d3e247c97f8d3928861f14420875f01ae05e47be875b0b310fa625d8a7108d63e5c2c386f907d1072632c81c8911f159c3958d7a911b138477042d7888e058c16b8f44873f05fc0d0867d0c0e33fc1cf8085094e136443681410f6a209c4938449019e294c68847bd8ace312c1798c5884673fa4b3f88110466339c3de8cae8e5708fc3954877902235b2439c81119ce3164119872a89a7134c40888510e5630f42a48c288e57196439544d3902231cc67f88731af508ce11989a509a521466628caf0a9233fa3ccc38d082e214444845af8d4e4dec337434f817616bc39c834e8a93105c2a447199022205c38c46d1902e1b422d6c8170b590f1e40b83c6847308e43cc48738cb20c92434c8511ef1214e87381f5231508661c68417043115262548548843f13dc446421d8a2a55b4035821c8323064410f472b83021caa14ac67d0529214645c88bb10522424a6341038206554a417ccd719e609846624821999a33ac1308cb88db7247c49092ff109a2a5436d4809836e4cfc54a47198e3238ca31ac24b0112202a2d6c8111d71112633e85ad0a16112454c46118caa27ea2ccc8590b662044188c67d0c0e3b4c28586350c5a18ac308890b121e20a44398599062234e231ac67d15321a7c253891f1d7224e448294430c221d6431a85988ea3114c40a42338466134a372c7c3033227d221dc38d082e1b92116c22d08750fce11b83f28dcb129c3a841c7844e071a2afc1b122d90d96341836489871204261425d8abe097234cc5350dc917763438d008b97170434c446190164ea2225c1af0bb90b9e0d782e685bb19744fb40c98192024a151c37d05450a0e230828285b706bc225401d835e007209ec13d05b9031606282da8113157c04441a1835e0682012c0250b951f8631d892a8d3308a434c47b3905e33da3d0c7b3046e08b45b2479b846e08b45aa43af88f609841d744218842105469647559ada098469d43af882e0eba3a2c7191b0d1ca65ee80b51c590aae2d682aa8e330bcc73744b3896638b4af78e14896722144048ed5029e3a3a00dc43918e212cc3a2801a8db7264475843aba15e0eac87746c9819e03620c9c1932b7d081606c8f170e520d1a0c5cce70dae337209fccff2c4633d2054c0a9040a04fc0c58755032104fe25c86db044205441088643027d17b61b385ec82c3058404781e08b874d5ca34854c89ab4a146a4443b8d922e221f7cee503123ae21e9c49f1af50f2e0ae849103d60e3c259810f07a50cb649d8cad1a85005e6b894f5002e0cb40d642038f42080a18ec3cb06390d1605b84d484cf00741f7839b068a574440584bb13b900761f7839b068a27ac1cd834507de10ec00e8977034e099a21dc4470895099e1f78f4108761a5400e813707360d1446d87cf09763e5c0bf8f65030e01ec81b80991f0a099c06b89c3145110ee1f7839b2ba20d12219c62b27690fbe21d801d07360d1421983ef0b86) (ReplayFast.packedGroup 6 0x1efc09b867d11b6205c2e3881100b6029e32c888c80e707b424a949f0ffe0844200405b808a263c32c805501b21d64aa987c1004a04dc33e88db0d2a3c5c9ca872d01ce281c1258f3f015a02c41b0818680ab009409b867d12ee011446d839b0f9e012c40b85c71022016c2bb8055027a34e41f792ff123e1a7c1888919157213c4793405b808a012c40b881111b6171c3e78025026e25dc1e3865704a620542d185ad07de129c55f4055892a07ac16c84bb28862b443e28439096e4e5c638863b0c8a035c1328823121a0d0c055404b808a205c4c788db0f9e171c3ae80c4804b011446d839b0d2a1b4401285c706ea01540228817004a3fa44088eb9071a236c368837501b21d6423d8385131e129416894d91f06012a02ac0a7015209f47d6404b9efe0e82012c04511b60e6c3e78681102e171c40880250b5a129c025964f00ae34e41f7886f01ca20a403987b51e8a1d642cf862d157d012e38c87ce804b205c4088af111b61b441ba85c70f9e1a040d793c5288610e43a280570eb2168c0728ab90f5e1a7c48f892525fe24e44258acd0426167c4c28c932ae606142ab8075004a0e2472540458c52011402581c10d31012e02d80451fd2183c314801500964ebc02a405b808a03643ac95531fd2183c25884bf0d2a012c02d8489026e070402a8a432ba2171c34980c90342038467f818b052a3312064c7b5073631cc62c8c3d06d2129414084351172228419782cf0662036c193405b8096011434993bf01b2183c1cd869500b6035c069848d2c461b5c3d181710896035406485cf112a49141d5812d0e9e098462240d3808a016c0258fe90c1e18a434a80150cfa01542e38a4301a606840708cff030203746a48d1f0f2e465428c40dd9fd2290c3078cff0c5200540c08cd72aa6036434993bf01ae00d41cd86c901ba1bcc6628143015a0b320a1c82f0f06174452986c5234d037627d86fb2882192479f40d38b8e30540528c4a80b7011431486990096011406c87591fd2183c31484bf0d2a005402a85c71486016c0d080e119fe335c2c8818a80b731cc62c93ad01ba312a02ac81116ca2d2c3958bd68097137c022c4b100960114245897b00aa08dc12484d10ace085caeb838280ab18a402280f112f6012c34a80d30b8e01540d381432c46085c33c965b2c3a3d0423a96a701ee1e4c3a085cf00b6249c190818305da02244eb80e71ce5060e8aa91030c1a452a0a1c629008a25ec02a81a700961a5452185c701a603c4258814323360dfc2fa82db0b9e31cc61e8c2903120dec8d84143a6be03dc0a18d5d1af6159c14a8d3a828703940a18189028a43f461e828118b1034e314804501e225ec02580550306085cb2d80d32c39065e0738d5681a71e743d18629034e0e0c06984670fb2249c190894483070154314804501e225ec245804b07361a5452181831af6159c6a58d3b071a0b6c0c0841908f61d544ea82cd0cee21540568efa8307171c4bd848b02860e3454a886b1152051461e8c4b06da105c1308a872aaa11ec1d687b5015a05047e7812e828b062425383f30b2a2a620a1cc731bbe05fc1f0413f82da038c25482d481a70da41ba837b1b4d01ce253818908162afa02acc1f008b012c2588695008a290c02a404580961a540398489026e56841aa837f008a3d0417385b301ee173cb3f80d308820bb488a40d392c2588c069813f193a328464c841701ce450a09fc96109560512069c67d03ca034c09f8d4f1aaa355c69489810aa6175c20b88671f9a18e209fc47d027e039c0589143016e105c699413f9ae6039c3ae8a0681a719f412980d31ce609ac72f40d38b963afc2a48df6808b01cc24495a106fe04dc022967f09a621cc4088e64808b01cc34a84892b420dfc09b804b088201140698a43027d034e258837f26be11041aa813700961a5452180d31aba35ec69d84170502357407b80e72265034e2e384410cfa18a41cd80f701ca050c73280d31b89050e2e386590955034e20b843b0312416c15382b52202449c8a2873f2ced01161aa869528861d642e38a43008a339c65780c58bba18b42554045a8861f141cd8659018a35740738044818b19643e2944307360394022c0b1015a011432387e2808b1f145689443159a1f8ca698709008a1acc0da40b1a5da07f2022c63b0c86541402285fc80e7012c314869500e61234b1195a106aa02c4ad6838302c6258417380d50b66173c860832d025a034c60640b18d2a01cc24695a106aa12c41419623009618a41cd8441018a3c4c1cb816312c203542d985cf112a4914058832d04f2034c3d984a703122afa058d0dd074e0ea485790ef0f461e740588a2481a7060c12980d304f2050a0c1c53f1c7609ac7114145ac46194c2ec40c583ee01ce02586290d2a005403980c50252290c0a28c15195e114c1cf8d1e828b1a5452185c7111e038429f8c4a825312c421b94430f8a55d4ad5834125f9031634a80730c52005402585c714860314094813f90a2339a094c88f01c231641168c4a818b012c34a8a430b8e01cc3148015046603843de40738c52005433e804b0d2a171c5218073025205142e3813f1a9203140488cfe827f110425f8085124e1ed40c1853f027e2a1c66241839c4e2a1c6da41298b8e110433e862928861f142d18c7129b604a40a2ccaf014a352a094cd490f8a))))) (q (q (q (ReplayFast.packedGroup 6 0x2442e380a92a4a0354062844519460dd405c800b01b253641a185cf21a9031604880a905ca549406a80770b8e1a5412180b510bd02a603b80450112009417f8d60812301dc022808910b20f1c76880d300ad01de02280890d2a236c0648b711d922d64a9287b10a720f8c76881e517b62f743998b9b01aa015c33f85bd0b9e02ec7968492808b16cc40b80a900ee08dc133843f008a0834044869501221f54a8387b10f4e1b1c21480d500ae173c23590c1016a029a048c077046e02a413380450112246406280dd2c9e0f2c048805681bb00942558244818b0114044824b00ee08dc106869506660f1a054c817011200940928077046e011410680551d1e111c10b8e150172031203bc045041a022446d80c92a0e29ac13386c700ed011640b80dd041a02a413380892a4a236c012804509224bd433b815d0da2082c056873d048a593c1f483cb00ae1354048c0910b59011606e820d0152099c044952511b600941e38657008a1b4409b84ab048a0fa411c404581ba0224a9288db004a02d439e82452c9e011402b40dd841a0224012812502c6032411b881700a903260448025102e2ef2062c695046e0b944e240b183ce1672054c78f011322fc0128089016203147a085c712ee02a434a9623088e07043b8824501ee19fc2e78d671ad2359407385530722175c7a380c79e96551a062c0b1091202a401288770b2e002a058c0b1011202a40128629018a085c0b185b50342031c29a8c3f18c6011460240c79a7a35a40228c9e818b18a405880890152009400582451a7a35a42e38045193e25ec1488c1b1abe09242f740b1811202a40128877018a18a430780dd00290226054802516da02c4005853502c60222054c0c7019202a47a0820d004a1a54223824501ee16d42e780e301c258741b49139225e4d2a070c0c7004a032405485b5088e09147a089610955032607080c9095a02a4063848d004a085c0b185b509a206841aa8c3f09963012070c0a9091a03242568441099a0d54ae180c7046e0094ad681630b6a03846648e1304d6385a070c237099633a42c28cec819307dc05440c78152123401280c90f362d54ad080c7048a0dfc0b18b97089a2f02063c0250f36031c5cb8f4107762f02064c0250152588c5e18629038625ec2298b3a818f00943cd82f28153031c2449593004a031c21880b1048a0d840718629002a05b443788a110da22dc054967f0191031e0588237004a18a400a80c501c2031c07d82450b6a051409480c9804a032207dc0250c52005406280e1018e02c4340816d01c60da497f813f123e1d6449385b50f6a10cc3cb40e181620094314801512f6037618c80d38b6a0112064c8111d15031601288111c3902c601281d68113009459d8089178102a60c486fc814f1c5471540a58caa245477780fa80b702d4272404b882a130a022c67d014900ae0748bb8804b1a5402280250056012cb278447042e058c02b8a6b11c2173c06a955301b25194a6c827d0f6a1eec3ac817901b6035c01a87a300b604640e987e880b71a7440b8b9b16b22f6ca6f87390176239448a404b8056012c126869d004a011434a805b165e19e424c961d0412113c07b887d1dfa3c7447c405b8056012c121824d0d3a1a5c0228a6b19ba554c7688fe928ca039c3ae87b500ae33d40bc855d1ad5012e40b802b004a01141cd8bad0d3a1a6c34a804b12ee125c3178f4100ae2f742e78bdb0bae016c59786792c3a082407b8b710e6602b40748f4b0969016e4408a6b11c2554c25e8f1728ca1eec0c9925280972eb434e86951736012c59786790932587410480f716e23c74074805a80972eb45358b5900e60d3c5ed402b902e0114012804b088e085c0b180770d2a173c2d980d50056554c06c87bb01ae00d4053827d23d9029e1ba877b1316333405b90ec80570114012804b088e085c0b1964f00ae01dc34a85cf0b66035478984bb218200ac1cb80a70f4a0d1c78182d708be1dfc1c48f6f0f761164a41821f01ad029e196846b068a18943944077902e2e6c5ac844d17b5012e40b8025008a0e6c02580551da2015c7f48b2f097a0364aa9869303da3c5c102872f00e601dc24b8dc3116a0c9a03bc67d03960722039c0d91e2e1cb4aa987c1272a0814768869303da19d418487f90f0e179202ac6950b8e015202dc3850e0a44e202ac0f710fa222c2e78f41070a1c14887404b804a01145d6867f0b66012c5b88b2f040a2d6476484e117b9012e1dd82f317b63d045cd4025808a0e6c34a88db004a08dc12482430f9e202c1e386932aa6036425e8fe929b202a4039940d04961d4c3688739252e0db40c34025902e015418f8695008a0094230804b1da2015c33e80d90eb2554c3da8fe90d2618d446d85b501c20f1c4088eb90302106402d862b1572184c364890f10b63adc0ac8a532bf5016e0c0867d00ed015640b8045004a012c768805701b21d64aa987b51fd2236c408858680970114012804b2c9e205c3e7869508c2015c0bf863511b6166422a80e50ea2195c88b8451192e467a012c04511b60e6c34a802512ee04dc33e80550d26554c06c84bd1fd21f043dd8073078e196402d80d7020600d440b85c71022029c75c86c9071a0214209858909fa02c4155854f2bf502c62e785d10e86295a02dc0450736009402a86932aa612f47f48073078e) (q (ReplayFast.packedGroup 6 0x6641c0868b0e3a016c06f8d291aba35546a8837b0b821cd4330856f2afa1d6464e8781016e10ac49f40df8016016c01780410d461c8c392819905360e0434580df0ade3784abe86290eb21ed400a818b1b7a337c1bd822928e62a1c03d8e512c72024a0c5c0e50d0a5aac27940df81ee0e1c6dd887d1cce39bc1bd91310b821cd489c913d0a8a534c80f880705621f6c89b405b805e010435187230e4a066414d838106d2580c02d80df0ade378431487590fb600540c58c991a6634ec33280b701ce1a0c7bb87351005062e0058629002a15bc3ac84b11bc203dc351828106e20e0c24480e3abb2024c1ec8181083e1e3206fc0f7070e34bc43e8f7480b7580c01780410d461c8c392819905360e0407180f700b6378431487b5002a1a14279818910de21b441488270b6e3fd4b2e405b81c60da41c391310502378c6f58cb9090a1d743fe402fac061c941c0804103321a8c0178e5b1cca336c2b78de1090a1d643ed85611bf6353a017c04107021c9438e805b033203dc35180e701be12c475c8d6f158237540178eb081bf002c073875d0b6e0da40cc86a30d1658ec406801529421a0c0c581cb1bae33dc6b98ec3045219942c58297090a037caed80928397039c3ae85b706d23ddc49c893d0f021cd467f85cb1af5062e1c38eb91d621cd489e405b86d20664351868b2aa612f406c87db294237ec1c38eb919ea3f747588735016e436a020c6a30702204c02d960700823b0cb01818b19fd0106b01960700b6204c1c08041198a37f40c5c0e705450106005960700b61c940cc837d097e0e1c351872305360e041408fb30fb6265caa6955308b611940e594a10316010418a8f55203610fc19b83c103461f2404941cb81aa4344196823523ad07060798cb1017232f2079c0b5016e36b202dc8130e4a066435183810e46070402d8db91cca397413681b50392393470480f319b5016eb01805a83931a2c0da965b060a1f5c403405b8e4a066440981c106fa12fc1c383810e46072413681b504ee016c6de8da7089a32ca02dc0d5093e106c02d8cdf19b2331c46484e480b711dc26388cf109a0cf4728805b1c19072624f8dc519ce39e420d87d283830904b03960319cd06660cc81a0836b19ac18341a1897655320ccc5832c91065e0058be117aa10545e34193a3ce25f485f418b88b6540a0c3c5532a8e3dda063c18925fe22cc06341858d0607942eb8917105a0ee20c1c8131de905b64098d9e82bb204c657415baada1454a5e857d03b1056603594da82a3268c90d4143801605140a180c3802e03c400d80c281a7005c078966701a659820a2c01701e2592c05440c393ea08540618304827f15d4a9c413780163dc2060c52b01824b5c29692be818314c454f4091801638c4ab38be0803725ec00b80f10f86005c07881370036093c16c87ff092a085c34784bb1f2a192c0cc86210a1e1a4404883dc80371ffc24a87cb0336006c3a480c1041104de00b80f1026e1ea4b25805d8016017209bc01701e20a4c07b801701e20a4c3ff849507ba1a4431182f70e924ba409f850f0016005c07892f50b9a513c09b805d80ba051209bc7ff002e03c424a820725ea140409b409185b2125400b80f103d612ec7ca93e928124e043af8a510692024448686050e9a19dc483414580162f840a1c81317f504fe0ad81510a2d04de09f85d1294616040548136827f19e42888306826f002c5db8bed107a2dea096c3671771005eb018016824b1a3426d41198af225ca07dc2350271029639b89c6802f0294ae2801681c336fc4f98fe4814b031440980a4818f13ccb3c83e68163417c9049128814b002c2bf8217002f580c00580c712f6005c9d980a501c1005e054800b014a046407080fb0c0e2dec5f08bd5031202c45d2835900162e943f883850e6e53d400b8753236902c60058b7b03121a1424892f517da081c5f985d7016103eeb2180fa82330294070849103a103ee0058da50d9603ec0058ee72c863a5207dc23517f50386005805d178d037639b87351c75034e22d8f56814b02946e780dd1026034a06ec0a51b9e02a406e40878a3a021a06ec0dd0cda1c1c05240dd801602945978bfa814b0294409960301a7002c02e800b12f62f82052c0a52c06002c2bf40a5814a580c064c00b018f01745db40a5ac06002c05280c700ba2dea063c00b0152031c5ea8189071a1054b1f965b02821e4c337933f1e69031e1b384bf2696587477e80f71e3a03a43ae9139227e443c3bc843929a6131494040a980160172052c97b00160294054889f018902a64bd80a8818b002c02e8be08153002c052961b2c0e002c07b86831b0a3b645f08e6d1dbe173c0f380e50b56154c2eb865b018e0bf2052d6031dcd025e16c848f13ca100c1894091892a099446b408990262f5a03bc19716ed01565be80e71ab900ae072802a808b182c2cd402589460f4a00ec0e916a5002e40b80450112009400e800b165e541c6b0400b803a01140448025024a216400586930406025c31a843f049e1e44a6c401d811201dc048801d0152549429c873300aa111c7158ccd014e090c0524055803a01dc0448025001629ac02a40a9803a02440228089004a358470a8447001500760488045011200940928859078e1b44005820309720074144843f1fe60ae2048c077008a0224012869505ca) (ReplayFast.packedGroup 6 0x3d42103c49f0ad907f628995a90e26265a0fcc66d002e093a087d58502e102160fc8085193607f4087883501b6578466b856f0eb23b4445f8f250702334c6648cd1199e11fc3ca94e90d0614f20fcd62f03f9043e0878ccc825f127c20e82472b29043e0428c9b03fa101c0974085810a335cb0381fc810b02144098ccc810b021460081fd03f2333c3458de12bc258e43da8cd719921cd4087866719a218a456885bb19a6332c4a8868503120a320fcc1fd0cd2043eafb81fc810b043c666862919a602145a8410f83fa1a2c568810f1996334cb278cc70bda047c664826d025f204c66b411f82fa08c4025811f119a18cc443411b8846053452a410f83fa1a2c5688ccb094e1a141188d1d25fe23344098cd704da332426c81f90f6a06842f6408583fa1a2c5688ccb0d0a08bc9e1886d104e0624097856f09621ed499484d919a2332421e8c37010a0e0a06bd2010bd20a7a064c0a9019206ec08d81d7048a009c12e80d72c520744103841f021e08ca06bc0d70191043e2568487071e043c1e840d784ba075c12281bb023612b41bf82050396035c12d8b5b0411096e1308425082e074411985a3288608541a08795054a096c374925481af55a4104837f082e08cc06b944284bb0dfc10281d70376046c12e8bd90411035e14c80d719ca539a12ec48703765372122c37f040a1ccc06387370a36072a0ddc37f099202a410281bb0e66031c39b93a5039506ee1bf80a9040a132408d8355048a10f40dd424d890228cc17a41bb8152075c256820908f609843c98027082610dc22087d9014a08cc0e881eb071a0ebc0a488ad115e225c48082f1059e09340e5962303761e74237821522ca0e6432f8dff0d56178c0e1424d8cca22f2122c37f015208140eb84c906aa10f41048437088208cc05281d108f609840f58245029222bc4e392f10176085ca8a81cb09c6165c355411b86fe12b41aa82650992220c05481d704ba009c12f8d410de631ac1de800506720cec170811b0499097e2568f63039610f4102848303ae009c12f827504ee349410480090d7e07ac21b8441073208cc0e8846f1092091212ec73304b90996054837f2ad254fca7d95731a82075c12e82c90682510c795425d840a031c39b81cb091a2002126c4ad05320934236835308120a7a129c5c12d59093eac681c281fb29f482a90c701fa446a126c6bb2a6d081e104842503ad04364748d430e6e3662063c5c51036085c39c8204814b02940e582090466031c11684ad269602b4b1f81410cf258949ad87332ba2075c1aa89c70409031e0eb80a503964d2c056963f028208cc104838d082e031caeb8204818f11ec168835704c2343417740a58466082424580a503a2006c1038205042a1e5406387370b75031e4ab88ab075e075a052c2330412093410a86731c7212c431480f1014a2394453824d042a19cc20c847f071a0ec41d687f50fe64d4c0568e3f03ae043413092f504090296307820b049a0854339841902fa11fc3f5838d094e079c97f88c30cde0b3c11680c72ba24d4ca668355040a075c05681410149093620c847f0fe20e3432e814d0f2a0ec445789011b1a18a400a424b8d263cca124d2f50dc509161c681491f89090e40981ca8473011c28342378a8a1732095c543007a1412049c68502fe04aa005c00b01250436005810c80d3002c034423380162f52116c00b176d087e0058be0842f002c5f6421580162fca108c00b1b39082e0058b7a8413002c5e3420580162e92101c00b187507f60058cd483ef002c68b41eb80162d8a0ebc00b172107460058b488397002c5fd41c980162f920dac7b50341063e68580b71db5062e8c6917d055245da0b3c48508fe2d52079d2ad0552499a071c2d92d1e235a06fcf552cb1016e5f1822f045231fc0a28d0a80831a1c2d7402f8fa22372009c0410e4a066401795530fb637ec1c387d701b2534c8968f170e5e12f46e781ed00260e0434586a92b0a53642e985450e6258840f08175031e3c042e282b680831c940cc802f2aa61f6c6fd87d701b2534c89680131726204c5c3402fac06581c00986a30e461c940cc829b07020664351802f01be010402d8b4f16ce2e4c40983bb170e089caee825c80b71a8c0718b7d16de0a04409805b16e1038e351804101ee038c140805b070e0d8c074913081c7260c24d8bd681bf06645c08bb901be204c5d640df83322ee45d8873516d61a8c5d5856f1bc218a4258848929421f6c00a95d903122ce41ec841f2371016e00586a30ade378431484b109121d643ed80e30029010607b8b8b179e2dd414083630eba03a48988331070e228c314887109e60052017c7530706171401780411716016c5e740418082016c5bf860916cd016e140836324c101065b78609173100be06a838317022ec45ca88c906de436a009c6a30e461c940cc829b07020104017826d036a19acaf0964103920e2438280d504ee151402d887d01ee4494851801301e6208202dd55301b21f5ca6987f8805f010435187230e4a066414d8381005e016c6e795531da203643eb87db002a1d64a508dfb070e037c0b38de31db60da41408f4c82cf039c3418db3031623dc65c88a506f6059a0c5c0b70cc6039c3418db311e623dc47388a51b6e0da439a8331050237aa06fc3871b76399c737837b0e6a4a5a02dc0410e4a))) (q (ReplayFast.packedGroup 6 0x32203fc07f01910a7e29480c88537148c064423d8a42032210fd375043d072e11e81ca818f1ccc063418f831e2f8a0fec0f903f904ee30c813a82571bac095402f8d1e00ba136c26d01490a5618182f884f3108c20e8dc684ef17cc13b8c3080ab015cb118014805700ac02a415582aa2ef207cc0a52c9e15a407c87c314625634354825b0e9201bc9c187df2b92191a07cc0a50d1e1f0c3518ed101f21df400982790d4206fc37287e084f31f0c07c877d00261dd42e640f98eea1f0c314964f2c76118c22d838708ca15a41368279052a1f7c3f387ab01f2528497b8704852b004c38487270f56169a13cd63b08ca116c231964f0ad209b4351868f04f20f5c1e787ab0fba528441c92f7252e0abc0fb4279ac76116c23185690f8603e4a1c82790fcd03e61e187df002603e2144d5f701490a165af822b17b90a065e5822b16ad09d66bf82291a0509ce1208235137a329a034c06900b905460a8919e84d3172402e41a385b21224256846e826b004c4ed8269026a15340e885c9013d04d609a911300de1f9c2208437087a09cc0d18f2502e109a63f48441086e10f413482738c1e592c60f81a684d305c436286670af5093607280e71a5101f603e80c8848b16c406441978ea6065c08690c68393505ca2741bb83760722074d41101d22dc41138b58848707840d5800a82e707640b940c18182154406442338cd6029210fd49128da0d3210ac0350dd21f8a105c50b019105f6253817d048908260a4814b1c3107462a782810191050e03794da823739fc06440a581520172039c4e90191017605288bf00ba01cca8380a580e60824052821f028611cc0e8824304161b9c251824d2cb658fc3c98141023608cc1c68809050a015cb278288823701cc126965b0486082c052821f0286074410493c503861e9408d8214849b029402e4243814a01745978072814b01cc60f80a4845b13747db42178bae19ea102c4a7105507ae2219048819358bc06441d78296515c7db41b38f5a06ca0e5c181083a0fd20e4cb55051633b20ddc2a12d15065e19689bf16e905ee1458d13016a38ea0b9c1b10015058e20f8e80825308ac5b240e9846208f45a640c981520722036c06d19124dcc7a28c4281731fac2a988c510750296052807381d201cc05c802100e603a4139805c817302e4119807301d207ac0e880c9043e1b8c23b849f083a04a411683672d0504a6223805c819301cc24480e9095e02e434986290b2e0f9205ccfe901d101ce0748fe903d6081424080e903ca08cc05c8209071a01cc257812903961fac314946529b2036406d87592a9e08b4064889903a2210c362814904ea05ec0eb4129891a4d6c26781bb070501ce05c8233040a03a40f5821f032e127c40981cb025205cc10b816300e504a6119821f040a02e440981cb041203a4371849f1c525194a6c81c302f2036caa980d90d061ed43ac88d511722284414835d1eee08b40b18216817308cc1218129117e1b8c07481eb040a22fc10f8e29038653641b981e50d060934a9287b1106614e410b80b90b9e036410a86510e6616a42a9940d0bae3f04a93424d917e0172121c49d093e129410f80c9186d04a60f5820501d204a40e88269043e204c0e59525089a085a094c1eb040a120407481ed03ca12f409482172a4a072c3f5866510261cdc10f8487186e03641aa80c9063e0b442a580ad0ed63c5c2ac872f1e7e11bc10a838b10ca1ab2094c205089a07aa074c0e9042e090c09483bb041504a61058243095207ac07482170cc604a40f286b7117e577c220820908e21234244809b039608141aa87eb01761cec168824d074a3d6a121c0e9042e04a410581eb045a090c14a86b68487090c220919b089a0812121c21f053608cc1cb82428537087c14d886b152a593c02b429b909a22144098205088e072a074c20b01d21adc10f829b040a3d0402e429b90260bcc0e58163045903a6094820b03d6079422084b11816133cac0887906aa03242448209039612a407482050cca0e8a14cd5ef268216ea14ac0c9181504a610581eb0d560a5410b82990cca04a40e8820b053618a445f81c304a2082214cc1cb02c63d0411682f304090a5609481d10d56082c0f58663052a072c14c81c30b1a09444358209109a22fc3d880c513a2085214cc6ab0416593c1dd822c852b0a6414a429b8fe2017214cc62905310a5614a8129841612a425384a3045a08cc094821e852b082c0e881c30cc61634128886b0412213414a8885045a08141fb82999026087a14ac20b03a2070c2c6886f10521a143534137a8ca019ca6c4091826e0242141c1e5016e1c0c1dc428186460a04141908e84d709ac2df8ec08527199c148d4c12b090a3e39c867083ef07dc7d28dfc83ef1cdc39a8dac817302e410b80bb03d502e605c80b503ed029e14580a7016a340a146c81316c90a2e05b80b901090a261168367043d0a0e2929094850314c4293427f8026574c4cb42798026521a0dfc63d2a1103ce03c818b037e03cc91c42778be650fc62e4239aa6a0f5c378823884d716fc0be8d9484cf099c213841f1d61099e6f1841d1bad06ce3f1819f0fd106c60d881b284cb06e48cf41b38abe41440d9919e8127089c049425f8d764d8a12ecca319ba32e44fe849b1a05096e344861d049f18f4ac64175887e05d2122c149044e) (q (ReplayFast.packedGroup 6 0x15c34684b90442049479780ed0446048c08b810b06aa0dd41bd8cb91b521a0c16c8097091e09bc7c5804301960c546f187330cc638fc2a988e512723ddc2cd875904164d0c2e18160840707c41bd8cb91b920aa46e5837b00ae031408b84071bd63c940ce85d72b0e1e5443088fd0be107c61be82b903ab0dec69741d39bb20ddc759419d86fa0dec6f2416d802602920adc5c9015209a207ac0a32812067407a413b81ee03d4033808a81133c940444127a36e4a9c30692b481cf06040738d4e80ff01fc03e820281c308ec1178ca6819303240938d808193038424480c92bbe308a064c2110192580c65440c996ee34d403d80e106f608ec0648d9f04da3d046b38d9308fa094a064cb77047634d403d81af06f6084424282531bc21a8c07c83d91b2635d46cd83810302032404c819f2081038669a8b7706f608446a280e1184601ec0ad8d9f0906580c09d8ca91b2608ec129415b96ee0dec108826d1036359c399815b19525644ab88c1f028202b44e38d7482b708ec05a82cc82772ddc1bd82112c061a8c07c8381195235d46cd8245047602d436140e19a8a34d45bb837b042211044b2848d090e367c6b382612bee19a40708d92824f084440996071b3d0226a3280d92aa6536409d836a80b31dec3bb90f480ab34ac5c18dcd196a08a405b40458882000e05281d303e2000ca6182a72411000e0f880a5008a00f40018f810a01000e00180a503a6075402c94bd00aa02240a84045814a07541498003008a02940e981d5024e056c4a787d92b5e015a0adcd811b3657240b64127800607c409380ff087e07e4303815a83e3011400181f9014a074c0ea807501be015c0f883810d52150429d829302a21f6490c825d04c632a45bb8d9308ee0df41294263929a45b212ec68d278d07c621f946516e2328c6978d6106f611f412983811afd07be0f881ef06a1065e06a8196824f029409385450d51049e00180a503a61f6c12e86a50e922554093425d8d121c340934045814a1aa4052868b008a23b405242138fb6049e0a8805681ff4854905823d240902263ec88b0808b03fc02b800303f20294b03868b008a02241468b5881130224093415d90262fba044c4770946104c4098b9306f2131c46692ff152a10e404441278e162f6c5f187352b0a2f7421f829917790116052868b0e1603fc02b8685000607e403a8045024e02dc6f180e50b6e0dec82d84391d61049e20980a503f2000c07f8057008a0df423b82ca808b581c3428075008a128c093837701ca1b542c7412790263312022c68b0e16581c65c8d031a161fac330837b0b821a140f380e50aa6324c42292ff1272231c022821281ff02940e980de816f02dc07285ab024e211442392ff109a277c78d40df8d121aa4352853b2779000e07c81f9054a000c15580a501be03fcb03815d194503fe02b9607046a09d42e081e700b61fac330959f04ba0bb4b2480e50aa61d6410b40df83f2000c0528b592c0e0a3204ec2d51931000e06f808d05560a940fc80a503aa0bd4001809d05620a4a04ec2af050a0904114809d087e358204ec6830bae090411482832c0e361a001c2a500060a44052400383f20aac07f8baf013a035405682a505ea02940e981d5082608ac1678439087e0a045de82af094e0b9434281890006567c142400388fa0e3433181e5029e561c2eb8f5310ba218445988c7118604cc45583e70aaa0eb4131800281ff037c04680a501fe0ac6a8086a881ff07e415280a503aa03fc149828485232dc4b0381b790262df207fc1f9054a0aac17a80a501fe08a40db8439050106de115960700b608a4209843f01f22ef402b838d030903fe07f81d505220ac421f90b1054a2db45b885e703f20aac17a80a50aca581c5be82d30b76255c45581b708722dba158c2a505e20a460fc82a505560bd40ea8241016e10fc6b0814f216103fe0ea82e681bf0aac15281f903aa037c0328095007a00dc07f82f505220a1403982e6855f03e402b40ff81be019404a80a501fe199c4b585db297903fe0fc82a503a60aac06f82ed00ca025401b803d055e0b6c07f8ca6855f0b6c5a640df85560a940fc80a503a6075416480df052227a417082b105e60bb4157801905ae2d32157c2af046a0b5c13a42af994e01cc1f6824f055e015a179c2f5050a01cc17980b721c10bce8c3814f05e208ac21f8bbc85e3053c21f8b6c85630bc417982f500e60a16158828516ed0ac611482b085eb0064120827485e746240fa90e285e34afc176807316ba0bbe13a8235194d0bb66828ca9046a2d7a127c689049d0b86155829103f2037c15281d303aa10fc4f482e105da2d346538ca901ff01cc87080ff266a4522176c853047a0b9eabc90e085c327a416d82290456214c1428bbd047a151a16dc9e905b6006416b828485b727a411a82751a0a0b5e03991bd266a3bca16acb4f046a32e2167c22904562e1a148c0a503aa199c14880a50cce0aac0ea803d1eda0b3a169c2d304822db45bb879516f90b4e64f8caf0f2a32a2167c6670a050b2635480a4849f093c30f42b9846a08a415bc37b19710ac61208d80855f1fec95c42ab9f0202920fcc0a5028a07e2154c2a9170e0d8c5d642a986f60da46dd42a783a60294346822109721cc4a6142a583a65192151c51d09dd000628e800081931c7c06442a18a5e) (ReplayFast.packedGroup 6 0x2f0c435886d0282199c4268953116e22145cb873529d21e4c5c185ff004e266409e81a301d9022645f81f3004212c402e95e10d16006422095d92b0a12245e18ba1018e1d4c06a80bb21be105c5c6402181f2070c34284a7117e017425895e107b600642eb80210126002caec8489018e1d4c258805d2bb212242208c0b0ade3784388866303ca1b4c06b8383033200d43f486e10f2602e45bf4021894e22fc07c81c309620174af080190cc62f24128800b2bb212245d382191725004e21e868b0f5a50ec3f480130b99006600c8bc1004222fc5ed402180322f04136815c803301740508bef2bc200845ba8bdb0032002c11880a117de022402e86a301f22f3c0e180f5189206d45d8401997b602845f7839b00422dd402e80c316ba006435180f9179e070c312813917d20dccb008b9e814303bc005847f0fd600845ba81e700ba1a2c35180f92c062f3c0e18b5d071a129c0c486850cca204c5ed84b11bc25764ac287b509122fa45cf80c70f2a175c0a787f712a2255c4ad88b3120a04cc46188c711564bc41f8861701420b441d983af2b0e00b432640ef80422dd402e86a301f22f3c0e1868502fa580c5ae402180ba00843518bce804303fc5e08021001610641c680ef17b6183c5ae805d080e2fbc346958501f22fa431882dd1206245a07fc0ef18662f6a010c0ef00422f6a044cbdb0846022207ac367023e02261368bc08043017404480f500422e7a07ac05d097a598400b8b5d03ca2fbc24287eb2b622f3ca0380db02ba2f6c2b796390eb22f041c688992a9e2ec2077c15d00ba0226335868d03da0222076cb53177205f45d440cd97de2d9405d8ba68037591400d40cb84164a3a054c1c300be069c0b8883f02d2458a051d603014902661bc82a8812f08ec1238d0281231a8c0524085932e06847de4081ab3e029203fc28f010901ce68f814900d73aa40a58cf280d308240424067846a2a5202fc0a51f02002a01fd5e10149008e41b8086801b008c08c82c9014a17240058203015200fc123823b045e0adc006819e807f0d54054820305b200fc0928106807f0294054820305b204641aa80690886123c01f8313076a0f044f282eb00fd00fe1648023014a17241aa81190016080c05482d900d2110c02f80670146123c0d883c1076e0f1401f92f701a2055c54b806b0472093c109854c80cf03e4033406980460b2405280a9040604642e4800b06aa01cc040807f01de03b404b805f00d2503a040c073014a02a410182d902320d540068f0727d253ac49491fb02320b2401180a50b920994005407f8592008c0b080a480e704640b191fa80d300fc0d54067834e019c0f489e4804701cc0118069001601f404c8245212101ce2e6806980e60264011808100fe0244124806903d50206065808101ea080c05482d900e60264011835525ea50440c98443091e1ac4189857307860f04300894f0339032e0658023010203d410180a9013203342ba9409282201ac091810a81970204090820300e6026401180cb019a50440899018819702a4101835505d217d4a0887468103080c05482d900e6026401183550d1a045c07680ef0102032c07f4117897254b4112408181520d5410180730132008c07680ef010203fe04b84430326047408b9010810302a404080f509721a343348571266103d6334948480e7008c1be807306f630c2039c07d00e602641aa816b040603fc0dc8107019603d4033903e82d705ac1be802300e60dec6ea807d0826026402b8181207e210c10192f5279206aa0b5c02302c6104c04c81b280e70df40118163082602641aa80730f5a0dec0b5938907aa516c27a820282d7002c03e860102d632e411d905080e7008c005807d04ce0df40b18413013213fc03981d3083e37920b1c27702c60ddc13c416384ee058c6ea84191b91058ea1f81628133008c04c419f86fa075208cc0a500460e0405280092b9a051408c41618b9204661bd80a904060df41fd80c4804757340a2800903e2046401180fe80e701cc84641198012573499a8121222d031665c8d2f1bd637546f184850409008e0a28009018a207c06280090822031400480a502c2502400880f704220514a188067059215e43b0875f0d160d2c1aa857105b219a40d0819f0046193c12b821d091e0c3c08c87d903ba17dc3db421d862a09c435e402386aa1ddc01142118012051406294312812004407b82d906aa12ec2864161806e4822062d5cd028a03146f8835501520b64092c4bb2629031606295cd001204861be80e503a9031605295cd028a0314089c12106aa080c054914f02264524150812322ad0316062901882270b642ba87011eaa116c78440c5ab9a0312078d0e1047a439a00bc01701e1042e08581128087010c2ba940e8227412c829823d2099002600495cd015103fe07f90510226430a07fc11d022e4052054c37d055100260548f2f01da12e43469661024a088cad8814506aa302c2038009043a03fc0918c7d0e1e00dc0b0820386f60dd41be8da882c34d0c57483168247067c0d040ff86aa302c0628047000628740e8400986aa302c06280090e160d4400980ff26c651f4412895d058e0b6406a81c103ee431a07fc00906a2153427c8198808f03fc02388888217042c903829b2419042e14f82a1240503161be8145055207c406282031b96)))) (q (q (ReplayFast.packedGroup 6 0x4dac3d58088807300e440980a4807308d44098060805b48548fd814d0fd20f348e882bf010207e40998793007e066404887ab025a01540628415084204ac05b8cb6801f0aac09c4003807e51940fc804700620a2408582330c7e0e1c001800f00ae0b240ed803900fe00b4046853b0a8a03dc03c809d263a02a43a982bb02a617e450c89ed015501fe01f800303b60b24144811d04661904007807f00ad011e144811d0466190401f8003001e015c16481db008e01fe4dc807907da3ef4b4d88050e5e1fa418e8936808f003c01f800305920e1c02b804707da0ff203cc03f070e0544093894509820aa2007c00f029e14244b640478fce25540a8403f8592030c60580f900fe005c0228121032600fc1449639139253144dc83ed021612242e680d50ea6023c2a0838329f6096418f8135021a07dc0238078826b1b840e090f521d2439486985b910fd030e60580f900fe005c02282c90242064c01f8289117e0204a6283ed02161fa449b80df00420bec37b86e1169d01fe2208135018603e403f416792ce1fa209ac44102cd030e220821503c2077c09a80c281df03543a981f701de0704879416783c204d40ef414d82e601140ed40cd8372005205ac0cd029a0a2c05a8d18829b03341458e40827f26545ac407f8fce1fa4ad4807f017104b61868bcb170e105c5de412b997a37346eb83951bed047e6fe8cc51a76180c6e940ff83824e6207ec1a5002d01ae3f9806a81e3069c0be81a881d7082c07540e9940205fc0c088131af501a6035873700d1037e01080190e6a2d92039cfbd024101ae035839b029a01ca03bc0e500ed0076010801c8187521c0f540b181fa0d0c70d4037806e503c0619458813b037c04e80b081bf037c04e929c81bf02743b792e681631dec3b392a081431bcc3778167055a1d4a04ec7650eee1dcc94f4097812e0062031d29520fa0a7c9474031813a00c4031409581d24f5a03fd4bf03c1018e1678d2e80c332bc6c38d9908ee0df41208252808f1714114807e8067047c0858116805b042c2e6400f805a003c164402d823e0184032813e801f0114016808f0072076c00780330e3a4a9c30d87e6806700cc30d87c7255100ce3f3947f03f9003e022802d0072076c007861b28fe1f9a018c24127c1003e00783ed03f9003e022803909d600dc096808f0076003c02392cf01e206bc8c5924103ea0afc04e84bf006100b604a853b0a8a00b4967800f257206bc02281cf254e025436e920b231600cc031926f0dfe0acc050832b24821c84498893326b2230415185eb25aa21d41cd842c81431b740504063833600f69b98c891e8a3aea016c0df0129003e08f800f01fe0b0ca80400f807a003c37c81630391003e095811f0a6e00f40228075005a490c91b91cf04221e7c0079209012a02c4348819100c64694911820f056606fa016c02d0a6e011495341bf87be34b209fc2050c7a045a016c12b0a6e00f40d792cf0426462c0e78205237e06fc2a09501027e4c3c03190e725aa00b49374213807a01140a0839304231504164400f800e003c04a405b80b6361a104c1f70382436a00ec01d169904a62d485b7003100b601683df0a3d02960948b7c8027004c052401b80360292042c0850149037e06f80a4840b37cc052413b8276029209ac1350149080e25080a483fb096c05241f38c6202920d2c1a50149043e08780a483e307f405241eb84fe02920e4c1c9014906fe0df80a48333066405241a1834202920f3c40701490756abe80a483a750ec05241bd932e02920dcc7cd014906d638580a4836744b4052419fac9202920cecf490149064e6f080a482fb088c0524177870202920b5cf2f0149022e04580a482cf0e7405241638d5e02920b0c8350149057679280a482af5914052414fab1a02920a4d585014904e65a080a48267581c052412da7760292092d4170149048ea0980a4824315bc052411f8d12029208ec6670149046e34580a482331a3405241178d4a0292089c66d0149042e33480a481ff514405240f5a42e06f484b40ef80422d3a076c07f04761712063d1bd238e17ac8af40c3814a1254af540b98a9a046a054c2bb2cca0b12050d38b0e41026e8fb84ec81270df4096405d80320bd4177402180ba567c010809301362eec5e880190142002c0548bd70e6a246c07c81c28153578402e40a18042024c04d8bbb17a2017400c8441014257845eb40a1977e05dc5cc409b8d460172049ca0904da0174619802117a22f5c5b796390016089c356885d120a378407c87b5038605a43429328811324dc37082bd0d764802010c3db03e6006402e95e10962378407c81c3117e008404485e701262df45b68bbf0f2a053c5b484892bb22d9c00583d902e202a421281810fb24572049c5e700ba578426f829d02e2024cae080c70ea6463a049c27d0ba5022601088bf00ba15bc3ac84b12bc2079404487eb01262f0c064883501b6026c00595d9113212245d995511741026e45f802100ba024c064868b07b615bc41a93710962527c04580f903e606bc0b888430ed253cc04d94fd171a03e42b781591bc21aa412187db0b9a1e2c62b4093ab3e0172044c05d17ea3c945be402180ba578401080892b3e2fd2044c02101f2070c0c48685094e22fc02e8de10f6a57841ed80190cc607cc0b380890016089c12888d11ea2) (q (ReplayFast.packedGroup 6 0x64c3dd8023086e003c07c801f00e601343ec82c90a8200fc17181d5087a05c40d381b50016031c02480770039012687b910900d6441a00fc11b0046064c46587d90592003c2a08545007e0b8c0da843d003e1d4ca7d86fb0331010e3a990ab01da42ca014c11b007e008c21e81d5107e003c0da800b0c4e01ec0b881b92ba21d4c03480288047046c0a48022807700540c0816902fe328434180e71af624b450340238236010c3f387e9001e06d40ea803f0046164c04f947b01721c5c07c93628047008c0d580430fd200ec3d580490266191c090403b823600ec01f800f036a07547dd80490266010c3c28937090e280c2348383009a0c6a01dc0430fd200ec37b88bf04f5012602187e9004606ac02486f70236466c0998043001e06d4011809103aa012435d920101e603ba024c4ad0266010c5778936808705b4007403d8006077a01bc5fb0c02177c03795e6805303d48194023807e017a00bc03f070e026401740138592169400c80a3002603e4011809700ba5364005800901b205642e6816d03c6005c00080b920fe010c08890d88047004c07c81f30122028c00c80231026340c7588485006e060401e807d03ae0204014403d806e004c04880a30046204c7588d0301f207cc341803d1afe02040e38ed4807b004c07c81f30146008c409868302da024475880370302340c24280190b4a07b406c9553097a1c443da822d0052003468182671bc601ec19a81c501363a3c0a080ad014e279c3d680830c0238d427b94a0806f028c00980231026006400580371afe00242e6816d03c600048f840378016028c00980231026340c0488eb101f207cc00c820d0d0a06242538f51028217340b6803706f62c8c03a803d1d1e10fc0ee87e90fce1cfc88994e5017100f60488eb1150e15243da81a11ccd00de4098de2804703e40f9809100323b6c68c8ec308ee0df424f8023001600dc6cc80fb00ce3a9443592ff109a233410385cd001610fc0488ec3161a00640b689e71dea5554591865f016602bc02781fb010e051c35c403780323b6c1be80910b4a0364a6c93710b9a05b40f18dfd002e0b1a011c0911d86127c00c837d1a3211dc07c81f30b4a1074097818108ba23344698d991166212c0f680d92aa612f438887b51ef20fac752838b010602d4720966d1bf9004e01f800b0146006404880f9006e008c13580e1007a004c07c81f30d0a0244029804900a233da029c43d2b360e0c0cc85cd0e4a4e3a009c0f903e61a14048803f001600642d2801319ee32f40248297087a095466f401381f207cc34281930f6a024401f800b00321694242822d00a210f400982551bee0a5c7394051807e002c00c80491d0a375c03d82868093064c3da803f001600642d284a709b2373403d837b161500f600c803f0016038404880f904d6329c6b984851a6601ec20f8287039a359400980c8804703e40488121007e002c05180190116058409b89430ed2406cb1094f303325744050802301da3e6c0584037807e002c05180191a3208ec01b8d990116058409b80232ba2156a01bc0911d8603e40f981930f6a00fc0058685094e13644078ea500263bd2014c1831da9008e05180d500521d4c863876521922b5c00c8023032e29449ee402381aa00a43a990c715ae046408b827d00460e12014c019016a204c053828900471d4c00c803f001618ec089811d01aa008c90b8671029645b445f810e80471d4c77a817b01ba431a000c71d035e00bc019803d006e014402980fd0182018c024922f06021b7c01480010046015a000c01900022d3c418840f270e24d40384049aa0a012440e86f92a6a10fca72848f024a05940ce85630bbe584c02d81dc80e31b7c014872104361bfc17280bb01aa4342031c033012251f202bd25b02120454898881921a1014e017803300a601440d780570db2497202bc051006e00cc299802f00a607e401f9259056a03e4081803123d1014ea3e80710e36524435a947480a300bc83e403d82ee00de0f8803280471bfc02880230e4100ce017871d017207e401b843f2a0a00ca01bc02f0e3a018c0e8815b02cd00ce917802f0e3a018c0e8815b035e41f494782c10052014c0438831270e086c17280d501fe435a017c079002f011403f803f006607bc046808f0006015c8f79295005e005c01b8fd3031a00c44b482bf080a48bc16f87e507fe0f2443a4037805e005c03f91ef00660114948815b011e00fc01e89690062096401b80d91f7a04cca6c89e129424a5c78081f6806f00cc047802f002e00fc037807f00ae47bc022803d12d200c412c929102b604b40448fbd0266536413d94a1006e0c5c1044089807e00bc00b807f23de011401e896901b200c201ec0030066023401e402f80ae0114037803f07f200bc0ab8145025900be022806f07f213ac03f91ef007e00c44b48b19005e035a02bc04524fd00ce0448033297a00fc065805681131734948407f807e01fc02b803300f208dc948407f80fe181c4aa80ca80ff151416440798b4a0b22037c1cf000501866958d2d1932012c467884d065257bc69984f10191016e03781ad0246097c092402d979606245b84003800600b401cc119197d00b601f81f9000601d4164800f02b61514022802d023604cc0a4803900b607e401f803100ba1cd4023c19f0ebe1fa40cc80910966) (ReplayFast.packedGroup 5 0x9cc00c402d90fa0062014c42f0031009e08380188047040400c4021820a006200fc0e50031007600c8009011e00bc12c83868037006483e811121ad006609980a3002a006c00e8bad01f2070c04882ab0032007c5b8802d0081007e040801b002a2d645f187eb01f203643ac81c300362f7415580190cc6079409485532016085a00ec11b0556006400a801b17c61cd45ac801d01f2070c25d819f0342066416c8035003e02b401080e3043e123c5de802717ba04740e980230b9a13dc01b80b8804f1fac33181e5026208fa010c1a1033200d400a801b003a0b640cf84bb17c6121415580190e6a1fac33181e501f2070c0488341170e009c014936b06161bcc3f4846f08260e2c0108bdd026206144728951177a1bb4a7483bf0bd6062a010c6f1004218041df813c805306840cc8035002a006c00e80f9038600a40408bdc80530aac00c87350fd6198c0f28015003604c447289510dda16ec2738f111779007e07c81c3002a006c34182ab0032154c09484850e6a1fac33181e51c7e549c47785d50bae219c5ee81ff00460504101401d802a006c155801917361ce400f80a3003a035409987530712436a00fc0150e0a06840cc803501460aac00d801d01aa04cc3a980588037046c0dc82ab003200a40058043041a006c409803f16ca127c0f2866301022fd400f81c30bae04a42a98683007a024c5dc875d29b2036c5e68457030d00f608d82ab0032204c2a981290052002c0218081003e070c5fa816b04b232fc06d817901d605b40478103109e066200fc2ab0036372cb338195007a58843988175003d006e089801b01a5010e051828d036e0aac00c866308f200a400584bf0456204c04880f917ae070c54a886b25fe213446681fb110a05045d3804302aa135c0cc8b9306be2ee2021ca9525fe23344d4804b0f6a068404940299026046c014814917e900a608d804310262b4407c8bd70052070a021c0a3051900fe5be8fd317ad00f60ca803c807705fc073402988ee072a011c0cf033d008608e967c803f000c0ec401d814e04fc00c4015823600fc0ea8023001e10dc21e81b5001603e400a81ed02c2022c257815d03ce527c087876910860cfc0f4813b01a200a40d18043003a0a2c009401d8236008c00781b5002a079c0b08437007e03e40458769027607b4257949f03d2068c0ea800b087a043c42180d102ba0cfc0148043016a06ec066802101be246c5af40158236052408d803f03aa008c21e817101f210dc0d3800f036a002c0d8811b0372046c07c803f0046003c0da800b087a10dc0ea80150026007c0908759003a06040b4817f007608ec650401d8236))) (q (ReplayFast.packedGroup 4 0x3c0b68091002a0124303807504020114037901b0102035c3f484b30dde1eac00b80471a4e00bc0218735031d005e018815f00a9000e04882ab002a005c001800b026600aa001c00f02da008400180b88043028c003819f0332003c0b680910556005427b95350de21bd416481b30fd2150421f800d003e0d0400e8c571f3e00ec012803c803f00cc94a401d802a0244007800703321bd4006816d0fd210fc15586f1036613dca9a81af0146067c5288341003a315c010803b003e00fa00bc0a3000e0664007816d055604a48e091c3237e00b40d7801709ee058c2a091a7017e40fa00bc00f02da02e4022806f002d00b600a8095233d005e007816d2386001c0cf875f096646dc8d382bf002d00ae0748048802f470c8df91bd236e457c05e91a6800f0204007816d0556005c05c802b01b212f47de8507000e092a015c2c9001e05b400b80b902c6005407b802d035e0074099802a803b45348ab912b017e409200bc091003a012c07b8015002e0e1c00680352275012e00e802d851203dc00a8233022600ac04a9116803b003c00a801d1f5100ae01588130059012600a82ae808743cc3b990f0808303e404881a680331d2c00c403f80c2006201ec11f0031003600680188013002400c403b818a006201bc03b003100d61268018805f) (q (ReplayFast.packedGroup 3 0x1600180490c0e1aec9b1806528da5244007816d055604a400281af03f23d540148533000e3fe47ed8f150db23ec2003c0150006012430386bb28da4d8c03282ab000a07e47aa8023071212ec00880852922040c007816d01220a5462b803100324142002c2ab0092181c35d936300ca00140088081014605bc0b94003801e001c00180090556028c04880490c0e00e4078827d2036005419f800d003647ba004c16d001209f400f4003800e028c00180170266004a00bc0910092181c00187890082028c0038199001e05b41558015017213dca9a806d004e315c00e803120a1004e15580130082067c3af8f130332) (ReplayFast.packedGroup 2 0x180010092181c0a191130379000600a8091001a012430380030206003c0b682ab000a066407b8387252a46cc89d8001006e002a002c01501220034024860700065244081800f02da1aeca36936300ca00141c3929524ba44ec83e82b50069)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39926 : (runProg 6 (evenMask 217) (s39926,get4 s39926 0) p39926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h39 h44 h56 h64 h72 h80 h84 h103 h108 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3209 u125 125),(R (R Z6642 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z714,Z4147,(R Z7442 u80 80),Z714⟩,⟨Z1402,Z4906,Z1402,Z1402⟩,⟨(R Z2186 u108 108),(R Z5401 u84 84),(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨Z162,Z3496,Z6824,Z162⟩,⟨Z941,Z4347,Z7637,Z941⟩,⟨(R u29 Z1508 29),Z5016,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z5587,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z356,Z3713,Z7057,Z356⟩,⟨Z1128,Z4594,Z1128,Z1128⟩,⟨Z1760,Z5138,Z1760,Z1760⟩,⟨(R u49 Z2588 49),Z5879,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z522,(R Z3998 u72 72),Z7227,Z522⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4785 u72 72) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1973,Z5261,Z1973,Z1973⟩,⟨(R u56 Z2863 56),(R Z6302 u80 80),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,Z6737,(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z4199,Z7490,(R Z773 u80 80)⟩,⟨Z1424,Z4928,Z1424,Z1424⟩,⟨(R Z2238 u108 108),Z5445,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u1 Z213 1),Z3540,Z6887,(R u1 Z213 1)⟩,⟨Z988,Z4403,Z7678,Z988⟩,⟨(R u29 Z1555 29),Z5061,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5619,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z372,Z3759,(R Z7080 u80 80),Z372⟩,⟨Z1154,Z4675,Z1154,Z1154⟩,⟨Z1821,Z5178,Z1821,Z1821⟩,⟨(R Z2652 u60 60),Z6046,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z557,(R Z4031 u72 72),(R Z7302 u80 80),Z557⟩,⟨Z1315,(R Z4806 u72 72),Z1315,Z1315⟩,⟨(R u39 Z2002 39),Z5298,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2976 124),Z6378,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,Z6773,(R u65 Z67 65)⟩,⟨Z791,Z4232,(R (R Z7532 u44 44) u108 108),Z791⟩,⟨(R u124 Z1458 124),Z4955,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2317 109),Z5479,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z281,Z3585,(R Z6938 u80 80),Z281⟩,⟨Z1005,Z4469,(R (R Z7749 u44 44) u108 108),Z1005⟩,⟨Z1623,(R Z5082 u84 84),Z1623,Z1623⟩,⟨(R u113 Z2509 113),Z5674,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z459,Z3829,Z7116,Z459⟩,⟨Z1181,(R Z4741 u72 72),Z1181,Z1181⟩,⟨Z1857,Z5212,Z1857,Z1857⟩,⟨Z2769,Z6126,Z2769,Z2769⟩⟩,⟨⟨Z579,Z4076,(R (R Z7370 u44 44) u108 108),Z579⟩,⟨Z1347,(R Z4829 u72 72),Z1347,Z1347⟩,⟨(R u56 Z2046 56),(R Z5334 u84 84),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u127 (R u124 Z3030 124) 127),Z6463,(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,(R (R Z6799 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z894,(R Z4278 u84 84),Z7573,Z894⟩,⟨(R u93 Z1487 93),Z4982,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),Z5526,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z306,Z3644,(R (R Z6994 u44 44) u108 108),Z306⟩,⟨(R u93 Z1083 93),Z4527,(R (R Z7824 u44 44) u108 108),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5108,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z5736,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z499,(R Z3974 u72 72),Z7183,Z499⟩,⟨Z1207,(R Z4762 u72 72),Z1207,Z1207⟩,⟨Z1931,Z5236,Z1931,Z1931⟩,⟨(R u127 Z2831 127),Z6210,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4114,(R Z7417 u80 80),(R (R Z617 u80 80) u108 108)⟩,⟨Z1369,(R Z4854 u72 72),Z1369,Z1369⟩,⟨(R u109 Z2121 109),(R Z5363 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6570,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6666,(R u65 Z21 65)⟩,⟨(R Z721 u80 80),Z4162,(R Z7453 u80 80),(R Z721 u80 80)⟩,⟨Z1408,Z4910,Z1408,Z1408⟩,⟨Z2203,Z5419,Z2203,Z2203⟩⟩,⟨⟨Z166,Z3509,Z6833,Z166⟩,⟨Z945,Z4361,(R (R Z7645 u44 44) u108 108),Z945⟩,⟨(R u93 Z1528 93),Z5024,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z5593,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z360,Z3719,Z7065,Z360⟩,⟨Z1135,Z4603,Z1135,Z1135⟩,⟨Z1765,Z5143,Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z5954,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z531,(R Z4006 u72 72),Z7251,Z531⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z4789 u72 72) u84 84),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z1983 39),Z5268,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2928 113),(R Z6314 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,Z6744,(R u1 Z38 1)⟩,⟨Z779,Z4208,Z7496,Z779⟩,⟨(R Z1437 u60 60),Z4935,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2297 45),Z5454,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3564,Z6896,(R u65 Z233 65)⟩,⟨Z993,Z4416,Z7699,Z993⟩,⟨(R u29 Z1567 29),Z5066,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z5636,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z377,Z3763,Z7086,Z377⟩,⟨Z1165,Z4688,Z1165,Z1165⟩,⟨Z1828,(R Z5194 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z6066,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z562,(R Z4044 u72 72),Z7314,Z562⟩,⟨Z1322,(R Z4813 u72 72),Z1322,Z1322⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z5316 u84 84),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2986 124),Z6406,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3394,(R Z6782 u80 80),(R u65 Z71 65)⟩,⟨Z795,Z4246,(R (R Z7547 u44 44) u108 108),Z795⟩,⟨(R u29 Z1470 29),Z4961,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),Z5497,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z291,Z3595,(R Z6942 u80 80),Z291⟩,⟨Z1009,Z4487,(R (R Z7769 u44 44) u108 108),Z1009⟩,⟨Z1643,Z5089,Z1643,Z1643⟩,⟨(R u113 Z2513 113),Z5700,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z471,Z3857,(R (R Z7130 u44 44) u108 108),Z471⟩,⟨Z1193,(R Z4746 u72 72),Z1193,Z1193⟩,⟨(R Z1866 u108 108),Z5217,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2779,Z6138,Z2779,Z2779⟩⟩,⟨⟨(R Z588 u44 44),Z4084,(R Z7398 u80 80),(R Z588 u44 44)⟩,⟨Z1351,(R Z4836 u72 72),Z1351,Z1351⟩,⟨Z2067,(R Z5341 u84 84),Z2067,Z2067⟩,⟨(R u124 Z3034 124),Z6498,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z6806,(R u65 Z126 65)⟩,⟨Z905,(R Z4295 u84 84),Z7582,Z905⟩,⟨(R u93 Z1493 93),Z4991,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z5535,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u39 Z320 39),Z3674,Z7004,(R u39 Z320 39)⟩,⟨Z1108,Z4532,Z1108,Z1108⟩,⟨Z1723,Z5115,Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z5759,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z503,(R Z3979 u72 72),(R Z7190 u80 80),Z503⟩,⟨(R u56 Z1211 56),(R Z4769 u72 72),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1946,Z5241,Z1946,Z1946⟩,⟨(R u56 Z2846 56),Z6241,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4124,(R Z7424 u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1382,(R Z4869 u72 72),Z1382,Z1382⟩,⟨Z2146,(R Z5368 u84 84),Z2146,Z2146⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6586,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u56 Z3278 56) 64),Z6720,(R u65 Z25 65)⟩,⟨Z745,Z4171,(R Z7462 u80 80),Z745⟩,⟨Z1412,Z4915,Z1412,Z1412⟩,⟨(R Z2211 u44 44),Z5429,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3527,(R (R Z6856 u44 44) u108 108),(R (R Z188 u72 72) u84 84)⟩,⟨Z959,Z4378,(R (R Z7660 u44 44) u108 108),Z959⟩,⟨(R u93 Z1532 93),Z5040,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z5601,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z364,Z3733,(R Z7071 u80 80),Z364⟩,⟨Z1140,Z4615,Z1140,Z1140⟩,⟨Z1811,Z5155,Z1811,Z1811⟩,⟨(R u113 Z2612 113),Z5982,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z543,(R Z4016 u72 72),Z7284,Z543⟩,⟨(R u93 Z1286 93),(R (R Z4794 u72 72) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1990 39),Z5275,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z2942 u125 125),(R Z6326 u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,(R (R Z6757 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z783,Z4214,Z7506,Z783⟩,⟨Z1442,(R Z4941 u84 84),Z1442,Z1442⟩,⟨(R u45 Z2303 45),Z5459,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z255,Z3570,(R (R Z6910 u44 44) u108 108),Z255⟩,⟨Z997,Z4434,(R (R Z7714 u44 44) u108 108),Z997⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5073 u84 84),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2493 49),Z5654,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3794,Z7095,(R u1 Z421 1)⟩,⟨Z1171,(R Z4733 u72 72),Z1171,Z1171⟩,⟨Z1837,(R Z5198 u84 84),Z1837,Z1837⟩,⟨(R Z2731 u125 125),Z6078,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z566,Z4055,Z7335,Z566⟩,⟨Z1330,(R Z4817 u72 72),Z1330,Z1330⟩,⟨(R u39 Z2037 39),(R Z5321 u84 84),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2991,(R (R Z6422 u44 44) u108 108),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3401,(R (R (R Z6786 u44 44) u80 80) u108 108),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4256 u84 84),Z7552,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1475 29),Z4968,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2329,Z5512,Z2329,Z2329⟩⟩,⟨⟨(R Z295 u72 72),Z3616,Z6959,(R Z295 u72 72)⟩,⟨(R u29 Z1044 29),Z4496,(R (R Z7777 u44 44) u108 108),(R u29 Z1044 29)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5095,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2517 113),Z5712,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z486,Z3873,Z7148,Z486⟩,⟨Z1198,(R Z4753 u72 72),Z1198,Z1198⟩,⟨(R Z1870 u108 108),Z5224,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2783 u120 120),Z6154,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z594,Z4094,(R (R (R Z7404 u44 44) u80 80) u108 108),Z594⟩,⟨Z1355,(R Z4842 u72 72),Z1355,Z1355⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5347 u84 84),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u127 Z3042 127),Z6510,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,Z6812,(R u65 Z130 65)⟩,⟨Z927,Z4314,(R (R Z7605 u44 44) u108 108),Z927⟩,⟨Z1500,Z4997,Z1500,Z1500⟩,⟨(R u109 Z2361 109),Z5549,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3680,(R (R Z7016 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1117,Z4545,Z1117,Z1117⟩,⟨Z1749,Z5122,Z1749,Z1749⟩,⟨(R u113 Z2554 113),Z5796,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z508,(R Z3984 u72 72),(R Z7199 u80 80),Z508⟩,⟨Z1215,(R Z4773 u72 72),Z1215,Z1215⟩,⟨Z1954,Z5248,Z1954,Z1954⟩,⟨(R u56 Z2850 56),Z6258,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4132,(R Z7428 u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1386,(R Z4883 u72 72),Z1386,Z1386⟩,⟨(R Z2159 u44 44),(R Z5376 u84 84),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3158,Z6606,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3317,(R Z6733 u80 80),(R u65 Z29 65)⟩,⟨Z750,Z4184,(R (R (R Z7471 u44 44) u80 80) u108 108),Z750⟩,⟨Z1416,Z4923,Z1416,Z1416⟩,⟨Z2231,Z5436,Z2231,Z2231⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3533,(R (R Z6866 u44 44) u108 108),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z983 u84 84),Z4383,(R (R Z7670 u44 44) u108 108),(R Z983 u84 84)⟩,⟨(R u93 Z1536 93),(R Z5057 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u64 Z2449 64),Z5608,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z368,Z3739,(R Z7076 u80 80),Z368⟩,⟨Z1145,Z4656,Z1145,Z1145⟩,⟨Z1815,Z5163,Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6014,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z547,(R Z4026 u72 72),(R Z7296 u80 80),Z547⟩,⟨Z1304,(R Z4801 u72 72),Z1304,Z1304⟩,⟨(R u39 Z1998 39),Z5283,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2969 u60 60),Z6358,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,Z6765,(R u65 Z63 65)⟩,⟨Z787,Z4227,(R (R Z7515 u44 44) u108 108),Z787⟩,⟨(R u124 Z1449 124),(R Z4946 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2312 45),Z5471,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z263,Z3577,(R Z6932 u80 80),Z263⟩,⟨Z1001,Z4452,(R (R Z7734 u44 44) u108 108),Z1001⟩,⟨(R u93 Z1593 93),(R Z5077 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z5661,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3813,Z7110,(R u65 Z446 65)⟩,⟨Z1177,(R Z4737 u72 72),Z1177,Z1177⟩,⟨Z1850,(R Z5203 u84 84),Z1850,Z1850⟩,⟨(R u56 Z2750 56),(R Z6110 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z571,Z4062,Z7348,Z571⟩,⟨Z1341,(R Z4824 u72 72),Z1341,Z1341⟩,⟨(R u56 Z2042 56),(R Z5328 u84 84),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3024 u60 60) u63 63),Z6450,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3436,Z6793,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4262 u84 84),Z7568,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1483 29),Z4977,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),Z5519,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3633,Z6976,(R Z299 u72 72)⟩,⟨(R u93 Z1070 93),Z4518,(R (R Z7798 u44 44) u108 108),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5102,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z5720,Z2522,Z2522⟩⟩,⟨⟨Z492,Z3877,(R (R Z7154 u44 44) u108 108),Z492⟩,⟨Z1203,(R Z4757 u72 72),Z1203,Z1203⟩,⟨(R u109 Z1905 109),Z5229,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z6186,Z2787,Z2787⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4100,(R Z7412 u80 80),(R (R Z613 u80 80) u108 108)⟩,⟨Z1359,(R Z4849 u72 72),Z1359,Z1359⟩,⟨(R u45 Z2096 45),(R Z5356 u84 84),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3082 124),(R (R Z6541 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨Z153,Z3489,Z6819,Z153⟩,⟨(R Z932 u84 84),Z4327,Z7618,(R Z932 u84 84)⟩,⟨(R u29 Z1504 29),Z5005,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z5557,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3707,(R Z7053 u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1122,Z4553,Z1122,Z1122⟩,⟨Z1754,Z5131,Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z5805,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z512,(R Z3991 u72 72),Z7210,Z512⟩,⟨(R u56 Z1219 56),(R Z4778 u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1966,Z5253,Z1966,Z1966⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6278,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z693,Z4139,(R Z7436 u80 80),Z693⟩,⟨Z1394,(R Z4892 u72 72),Z1394,Z1394⟩,⟨Z2182,(R Z5384 u84 84),Z2182,Z2182⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z6630 u44 44) u108 108),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3254 127),(R (R Z6646 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R Z718 u80 80),Z4148,(R Z7444 u80 80),(R Z718 u80 80)⟩,⟨Z1403,Z4907,Z1403,Z1403⟩,⟨Z2187,(R Z5403 u84 84),Z2187,Z2187⟩⟩,⟨⟨Z163,Z3498,Z6826,Z163⟩,⟨Z942,Z4350,Z7638,Z942⟩,⟨(R u29 Z1509 29),Z5019,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5588,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z357,Z3715,Z7060,Z357⟩,⟨Z1132,Z4595,Z1132,Z1132⟩,⟨Z1761,Z5139,Z1761,Z1761⟩,⟨(R u49 Z2589 49),Z5899,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z524,(R Z4001 u72 72),(R (R Z7231 u44 44) u108 108),Z524⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z4786 u72 72) u84 84),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1974,Z5262,Z1974,Z1974⟩,⟨(R u49 Z2901 49),(R Z6303 u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨Z35,Z3325,Z6738,Z35⟩,⟨(R Z774 u80 80),Z4203,Z7492,(R Z774 u80 80)⟩,⟨Z1425,Z4930,Z1425,Z1425⟩,⟨(R Z2239 u108 108),Z5447,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3542,Z6889,(R u65 Z221 65)⟩,⟨Z990,Z4404,Z7689,Z990⟩,⟨(R u29 Z1556 29),Z5062,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5620,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z373,Z3760,Z7082,Z373⟩,⟨Z1155,Z4676,Z1155,Z1155⟩,⟨Z1822,Z5181,Z1822,Z1822⟩,⟨(R u124 Z2662 124),Z6050,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z559,(R Z4032 u72 72),Z7308,Z559⟩,⟨Z1316,(R Z4807 u72 72),Z1316,Z1316⟩,⟨(R u39 Z2003 39),Z5301,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2983 124),Z6386,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,(R Z6779 u80 80),(R u65 Z68 65)⟩,⟨Z792,Z4234,Z7533,Z792⟩,⟨(R Z1460 u84 84),Z4956,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2318 109),Z5489,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z282,Z3589,(R (R (R Z6939 u44 44) u80 80) u108 108),Z282⟩,⟨Z1006,Z4470,(R (R Z7750 u44 44) u108 108),Z1006⟩,⟨(R u64 Z1624 64),(R Z5083 u84 84),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2510 113),Z5678,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z460,Z3830,Z7120,Z460⟩,⟨Z1184,(R Z4742 u72 72),Z1184,Z1184⟩,⟨Z1860,Z5213,Z1860,Z1860⟩,⟨Z2770,Z6130,Z2770,Z2770⟩⟩,⟨⟨Z582,Z4078,(R (R Z7377 u44 44) u108 108),Z582⟩,⟨Z1348,(R Z4831 u72 72),Z1348,Z1348⟩,⟨(R u56 Z2047 56),(R Z5335 u84 84),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 (R u124 Z3031 124) 127),(R (R Z6466 u44 44) u108 108),(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,Z6800,(R u65 Z117 65)⟩,⟨Z897,(R Z4286 u84 84),Z7575,Z897⟩,⟨(R u93 Z1489 93),Z4985,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),Z5527,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z308,Z3649,Z6995,Z308⟩,⟨Z1091,Z4528,(R (R Z7825 u44 44) u108 108),Z1091⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5109,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z5738,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z500,(R Z3975 u72 72),Z7185,Z500⟩,⟨(R u56 Z1208 56),(R Z4763 u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1937,Z5237,Z1937,Z1937⟩,⟨(R (R Z2836 u103 103) u120 120),Z6218,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z618,Z4115,(R Z7418 u80 80),Z618⟩,⟨Z1374,(R Z4857 u72 72),Z1374,Z1374⟩,⟨(R u109 Z2122 109),(R Z5364 u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R Z6573 u44 44) u108 108),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6694,(R u65 Z22 65)⟩,⟨Z722,Z4163,(R (R (R Z7454 u44 44) u80 80) u108 108),Z722⟩,⟨Z1409,Z4911,Z1409,Z1409⟩,⟨Z2204,Z5420,Z2204,Z2204⟩⟩,⟨⟨Z167,Z3510,Z6834,Z167⟩,⟨Z954,Z4362,Z7647,Z954⟩,⟨(R u93 Z1529 93),Z5027,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z5596,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z361,Z3721,(R Z7068 u80 80),Z361⟩,⟨Z1136,Z4604,Z1136,Z1136⟩,⟨(R u39 Z1770 39),Z5146,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2603 113),(R Z5970 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z539,(R Z4007 u72 72),(R (R Z7258 u44 44) u108 108),Z539⟩,⟨Z1254,(R (R Z4790 u72 72) u84 84),Z1254,Z1254⟩,⟨(R u39 Z1984 39),Z5270,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2933 113),(R Z6318 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,(R Z6749 u80 80),(R u1 Z39 1)⟩,⟨Z780,Z4210,Z7498,Z780⟩,⟨(R Z1438 u60 60),(R Z4937 u84 84),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2298 45),Z5455,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z244,Z3566,(R Z6902 u80 80),Z244⟩,⟨Z994,Z4426,(R (R Z7705 u44 44) u108 108),Z994⟩,⟨(R u93 Z1580 93),Z5067,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z5641,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z378,Z3765,(R (R Z7088 u44 44) u108 108),Z378⟩,⟨Z1167,Z4702,Z1167,Z1167⟩,⟨Z1830,(R Z5195 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z6070,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z563,Z4050,Z7315,Z563⟩,⟨Z1327,(R Z4814 u72 72),Z1327,Z1327⟩,⟨(R u39 Z2034 39),(R Z5317 u84 84),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2987 124),Z6410,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z88,Z3395,(R Z6783 u80 80),Z88⟩,⟨Z796,Z4247,(R (R Z7548 u44 44) u108 108),Z796⟩,⟨(R u29 Z1472 29),Z4964,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),Z5501,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z292,Z3613,Z6947,Z292⟩,⟨Z1014,Z4490,Z7770,Z1014⟩,⟨(R Z1653 u80 80),Z5090,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2514 113),Z5708,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z472,Z3861,Z7137,Z472⟩,⟨Z1194,(R Z4749 u72 72),Z1194,Z1194⟩,⟨Z1867,Z5220,Z1867,Z1867⟩,⟨Z2780,Z6139,Z2780,Z2780⟩⟩,⟨⟨(R Z590 u44 44),Z4086,(R Z7399 u80 80),(R Z590 u44 44)⟩,⟨Z1352,(R Z4838 u72 72),Z1352,Z1352⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5342 u84 84),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3035 124),Z6502,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,Z6807,(R u65 Z127 65)⟩,⟨Z906,(R Z4296 u84 84),Z7583,Z906⟩,⟨(R u93 Z1494 93),Z4992,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z5536,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z321,Z3675,(R (R Z7009 u44 44) u108 108),Z321⟩,⟨Z1111,Z4534,Z1111,Z1111⟩,⟨Z1734,Z5116,Z1734,Z1734⟩,⟨(R u113 Z2551 113),Z5772,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z504,(R Z3980 u72 72),(R Z7191 u80 80),Z504⟩,⟨Z1212,(R Z4770 u72 72),Z1212,Z1212⟩,⟨Z1947,Z5242,Z1947,Z1947⟩,⟨(R u56 Z2847 56),Z6242,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4126 u84 84),(R Z7425 u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1383,(R Z4870 u72 72),Z1383,Z1383⟩,⟨Z2156,(R Z5371 u84 84),Z2156,Z2156⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6594,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u56 Z3279 56) 64),Z6723,(R u65 Z26 65)⟩,⟨Z746,Z4172,(R Z7463 u80 80),Z746⟩,⟨Z1413,Z4916,Z1413,Z1413⟩,⟨(R Z2212 u44 44),Z5431,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R Z189 u72 72),Z3528,Z6857,(R Z189 u72 72)⟩,⟨Z960,Z4379,Z7662,Z960⟩,⟨(R u93 Z1533 93),Z5042,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z5602,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z365,Z3735,(R Z7073 u80 80),Z365⟩,⟨Z1142,Z4616,Z1142,Z1142⟩,⟨(R Z1812 u103 103),Z5158,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),Z5986,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z544,(R Z4022 u72 72),(R Z7293 u80 80),Z544⟩,⟨(R u93 Z1287 93),(R (R Z4797 u72 72) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1994 39),Z5278,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2946,(R Z6334 u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3355,Z6759,(R u1 Z44 1)⟩,⟨Z784,Z4216,Z7507,Z784⟩,⟨(R u124 Z1443 124),(R Z4942 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2304 45),Z5462,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z258,Z3572,Z6912,Z258⟩,⟨Z998,Z4442,(R (R Z7715 u44 44) u108 108),Z998⟩,⟨(R u93 Z1590 93),(R Z5074 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z5656,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z429,Z3797,Z7096,Z429⟩,⟨Z1172,(R Z4734 u72 72),Z1172,Z1172⟩,⟨Z1845,(R Z5199 u84 84),Z1845,Z1845⟩,⟨Z2734,Z6086,Z2734,Z2734⟩⟩,⟨⟨Z567,Z4056,(R (R Z7336 u44 44) u108 108),Z567⟩,⟨Z1332,(R Z4819 u72 72),Z1332,Z1332⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z5322 u84 84),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2997,Z6426,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3432,(R Z6787 u80 80),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4257 u84 84),Z7553,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1476 29),Z4970,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2330 45),Z5514,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3617,Z6966,(R Z296 u72 72)⟩,⟨(R u29 Z1056 29),Z4506,(R (R Z7778 u44 44) u108 108),(R u29 Z1056 29)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5096,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),Z5715,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z488,Z3874,Z7149,Z488⟩,⟨Z1200,(R Z4754 u72 72),Z1200,Z1200⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5225,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2784 u120 120),Z6171,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z599,Z4095,(R Z7405 u80 80),Z599⟩,⟨Z1356,(R Z4843 u72 72),Z1356,Z1356⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5350 u84 84),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u127 Z3043 127),Z6518,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨Z139,Z3467,Z6813,Z139⟩,⟨Z928,Z4318,(R (R Z7612 u44 44) u108 108),Z928⟩,⟨(R u29 Z1501 29),Z5000,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z5552,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3682,(R (R Z7017 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1118,Z4546,Z1118,Z1118⟩,⟨Z1750,Z5125,Z1750,Z1750⟩,⟨(R u113 Z2555 113),Z5797,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z509,(R (R Z3986 u72 72) u84 84),Z7202,Z509⟩,⟨(R u56 Z1216 56),(R Z4774 u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1962,Z5249,Z1962,Z1962⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6262,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z671,Z4134,(R Z7429 u80 80),Z671⟩,⟨Z1389,(R Z4884 u72 72),Z1389,Z1389⟩,⟨(R Z2160 u44 44),(R Z5377 u84 84),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u64 Z3169 64),Z6614,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3318,Z6734,(R u65 Z30 65)⟩,⟨Z768,(R Z4190 u84 84),(R (R (R Z7472 u44 44) u80 80) u108 108),Z768⟩,⟨Z1418,Z4924,Z1418,Z1418⟩,⟨Z2235,Z5438,Z2235,Z2235⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3536,Z6869,(R (R Z193 u72 72) u84 84)⟩,⟨(R Z984 u84 84),Z4386,(R (R Z7671 u44 44) u108 108),(R Z984 u84 84)⟩,⟨Z1552,Z5058,Z1552,Z1552⟩,⟨(R u64 Z2451 64),Z5612,(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨Z369,Z3741,(R Z7077 u80 80),Z369⟩,⟨Z1146,Z4666,Z1146,Z1146⟩,⟨(R Z1817 u103 103),Z5172,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z6030,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z548,(R Z4027 u72 72),(R Z7298 u80 80),Z548⟩,⟨Z1307,(R Z4802 u72 72),Z1307,Z1307⟩,⟨(R u39 Z1999 39),Z5292,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2972 u60 60),Z6362,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,Z6767,(R u65 Z64 65)⟩,⟨Z788,Z4228,Z7516,Z788⟩,⟨Z1451,(R Z4947 u84 84),Z1451,Z1451⟩,⟨(R u109 Z2313 109),Z5474,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z267,Z3578,(R Z6933 u80 80),Z267⟩,⟨Z1002,Z4462,(R (R Z7741 u44 44) u108 108),Z1002⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5078 u84 84),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2506 113),Z5666,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R (R Z7111 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1178,(R Z4738 u72 72),Z1178,Z1178⟩,⟨Z1851,(R Z5206 u84 84),Z1851,Z1851⟩,⟨Z2754,Z6114,Z2754,Z2754⟩⟩,⟨⟨Z573,Z4070,Z7349,Z573⟩,⟨Z1343,(R Z4826 u72 72),Z1343,Z1343⟩,⟨Z2043,(R Z5329 u84 84),Z2043,Z2043⟩,⟨(R u127 (R u124 Z3026 124) 127),Z6454,(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3439,Z6794,(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4265 u84 84),Z7570,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1484 93),Z4979,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z5521,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z300,Z3639,Z6977,Z300⟩,⟨(R u93 Z1076 93),Z4519,(R (R Z7799 u44 44) u108 108),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5103,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z5723,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z496,Z3878,(R (R Z7156 u44 44) u108 108),Z496⟩,⟨Z1204,(R Z4758 u72 72),Z1204,Z1204⟩,⟨(R u109 Z1906 109),Z5230,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2791 56),Z6198,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4102,(R Z7414 u80 80),(R (R Z614 u80 80) u108 108)⟩,⟨Z1360,(R Z4850 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2110 109),(R Z5357 u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3087 124),(R (R Z6542 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨Z158,Z3491,Z6821,Z158⟩,⟨(R Z933 u84 84),Z4328,Z7624,(R Z933 u84 84)⟩,⟨(R u29 Z1505 29),Z5006,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z5567,Z2382,Z2382⟩⟩,⟨⟨(R Z352 u103 103),Z3708,Z7054,(R Z352 u103 103)⟩,⟨Z1124,Z4556,Z1124,Z1124⟩,⟨Z1755,Z5132,Z1755,Z1755⟩,⟨Z2574,Z5809,Z2574,Z2574⟩⟩,⟨⟨Z513,(R Z3992 u72 72),Z7212,Z513⟩,⟨(R u56 Z1220 56),(R Z4779 u72 72),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1969,Z5256,Z1969,Z1969⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6294 u80 80),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z694,Z4143,(R (R (R Z7437 u44 44) u80 80) u108 108),Z694⟩,⟨Z1395,(R Z4896 u72 72),Z1395,Z1395⟩,⟨(R Z2183 u108 108),(R Z5385 u84 84),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z6634 u44 44) u108 108),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3255 127),Z6658,(R u65 Z19 65)⟩,⟨(R Z719 u80 80),Z4155,(R (R (R Z7446 u44 44) u80 80) u108 108),(R Z719 u80 80)⟩,⟨Z1406,Z4908,Z1406,Z1406⟩,⟨(R Z2188 u108 108),(R Z5406 u84 84),(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z164,Z3505,Z6831,Z164⟩,⟨Z943,Z4351,Z7640,Z943⟩,⟨(R u29 Z1510 29),Z5022,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),Z5589,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z358,Z3716,(R (R Z7061 u44 44) u108 108),Z358⟩,⟨Z1133,Z4597,Z1133,Z1133⟩,⟨Z1762,Z5141,Z1762,Z1762⟩,⟨(R u49 Z2590 49),Z5907,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z525,(R Z4002 u72 72),(R (R Z7241 u44 44) u108 108),Z525⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4787 u72 72) u84 84),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1975,Z5263,Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z6310 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,(R (R Z6741 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z776,Z4204,(R (R Z7494 u44 44) u108 108),Z776⟩,⟨Z1427,Z4931,Z1427,Z1427⟩,⟨(R Z2240 u108 108),Z5449,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3543,Z6890,(R u65 Z227 65)⟩,⟨Z991,Z4414,(R (R Z7690 u44 44) u108 108),Z991⟩,⟨(R u29 Z1564 29),Z5063,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z5623,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z374,Z3761,Z7083,Z374⟩,⟨Z1158,Z4686,Z1158,Z1158⟩,⟨Z1824,Z5185,Z1824,Z1824⟩,⟨(R u124 Z2668 124),Z6054,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z560,(R Z4042 u72 72),Z7311,Z560⟩,⟨Z1317,(R Z4808 u72 72),Z1317,Z1317⟩,⟨Z2030,Z5305,Z2030,Z2030⟩,⟨(R u124 Z2984 124),Z6401,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3392,(R Z6780 u80 80),(R u65 Z69 65)⟩,⟨Z793,Z4235,(R (R Z7539 u44 44) u108 108),Z793⟩,⟨(R u29 Z1468 29),Z4957,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z5492,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z283,Z3591,(R Z6940 u80 80),Z283⟩,⟨Z1007,Z4471,(R (R Z7751 u44 44) u108 108),Z1007⟩,⟨(R u64 Z1625 64),(R Z5086 u84 84),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2511 113),Z5693,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z465,Z3847,Z7122,Z465⟩,⟨Z1187,(R Z4744 u72 72),Z1187,Z1187⟩,⟨Z1863,Z5215,Z1863,Z1863⟩,⟨Z2777,Z6134,Z2777,Z2777⟩⟩,⟨⟨Z586,Z4079,(R (R Z7378 u44 44) u108 108),Z586⟩,⟨Z1349,(R Z4832 u72 72),Z1349,Z1349⟩,⟨(R u56 Z2049 56),(R Z5338 u84 84),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u127 (R u124 Z3032 124) 127),Z6470,(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,Z6801,(R u65 Z118 65)⟩,⟨Z900,(R Z4293 u84 84),Z7580,Z900⟩,⟨(R u93 Z1490 93),Z4986,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),Z5530,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u39 Z309 39),Z3671,Z6996,(R u39 Z309 39)⟩,⟨Z1095,Z4530,(R (R Z7827 u44 44) u108 108),Z1095⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5110,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z5741,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z501,(R Z3976 u72 72),(R Z7188 u80 80),Z501⟩,⟨Z1209,(R Z4766 u72 72),Z1209,Z1209⟩,⟨Z1943,Z5238,Z1943,Z1943⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6234 u80 80),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4122,(R Z7420 u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1380,(R Z4863 u72 72),Z1380,Z1380⟩,⟨Z2133,(R Z5366 u84 84),Z2133,Z2133⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z6574 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z6716 u80 80),(R u65 Z23 65)⟩,⟨Z724,Z4167,(R Z7455 u80 80),Z724⟩,⟨Z1410,Z4912,Z1410,Z1410⟩,⟨Z2209,Z5422,Z2209,Z2209⟩⟩,⟨⟨Z176,Z3512,(R (R Z6841 u44 44) u108 108),Z176⟩,⟨Z957,Z4363,Z7652,Z957⟩,⟨(R u93 Z1530 93),Z5036,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2412 109),Z5598,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z362,Z3722,(R Z7069 u80 80),Z362⟩,⟨Z1137,Z4613,Z1137,Z1137⟩,⟨Z1789,Z5148,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z5974,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z541,(R Z4008 u72 72),(R (R Z7272 u44 44) u108 108),Z541⟩,⟨(R u29 Z1255 29),(R (R Z4792 u72 72) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1987 39),Z5271,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2934 113),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3339,Z6750,(R u1 Z41 1)⟩,⟨Z781,Z4211,Z7501,Z781⟩,⟨(R Z1439 u60 60),(R Z4939 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2299 45),Z5457,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z247,Z3568,Z6904,Z247⟩,⟨Z995,Z4427,(R (R Z7712 u44 44) u108 108),Z995⟩,⟨(R u93 Z1581 93),Z5068,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z5645,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z379,Z3773,Z7089,Z379⟩,⟨Z1169,Z4703,Z1169,Z1169⟩,⟨Z1831,(R Z5196 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2719 113),Z6071,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z564,Z4051,Z7320,Z564⟩,⟨Z1328,(R Z4815 u72 72),Z1328,Z1328⟩,⟨(R u39 Z2035 39),(R Z5318 u84 84),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2988 124),Z6414,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3397,(R Z6784 u80 80),(R u1 Z89 1)⟩,⟨Z797,Z4248,(R (R Z7549 u44 44) u108 108),Z797⟩,⟨(R u29 Z1473 29),Z4966,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z5509,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z293,Z3614,Z6948,Z293⟩,⟨Z1015,Z4492,Z7771,Z1015⟩,⟨(R Z1654 u128 128),Z5091,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2515 113),Z5710,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z475,Z3866,(R (R Z7138 u44 44) u108 108),Z475⟩,⟨Z1195,(R Z4751 u72 72),Z1195,Z1195⟩,⟨(R Z1868 u108 108),Z5222,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2781 u120 120),(R (R Z6142 u44 44) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z591 u44 44),Z4087,(R Z7400 u80 80),(R Z591 u44 44)⟩,⟨Z1353,(R Z4839 u72 72),Z1353,Z1353⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5343 u84 84),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u127 Z3037 127),Z6503,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,Z6810,(R u65 Z128 65)⟩,⟨Z907,(R Z4306 u84 84),(R (R Z7590 u44 44) u108 108),Z907⟩,⟨(R u93 Z1496 93),Z4993,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z5537,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z340,Z3677,Z7010,Z340⟩,⟨Z1114,Z4535,Z1114,Z1114⟩,⟨Z1735,Z5118,Z1735,Z1735⟩,⟨(R u113 Z2552 113),Z5777,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z506,(R Z3982 u72 72),(R (R (R Z7195 u44 44) u80 80) u108 108),Z506⟩,⟨Z1213,(R Z4771 u72 72),Z1213,Z1213⟩,⟨Z1948,Z5245,Z1948,Z1948⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6246,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4128 u84 84),(R Z7426 u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1384,(R Z4871 u72 72),Z1384,Z1384⟩,⟨(R Z2157 u44 44),(R Z5373 u84 84),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6601 u44 44) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3280 64),(R (R Z6724 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z747,Z4182,(R (R (R Z7468 u44 44) u80 80) u108 108),Z747⟩,⟨Z1414,Z4919,Z1414,Z1414⟩,⟨(R Z2214 u44 44),Z5432,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3530,(R (R Z6863 u44 44) u108 108),(R (R Z190 u72 72) u84 84)⟩,⟨Z979,Z4381,(R (R Z7667 u44 44) u108 108),Z979⟩,⟨(R u93 Z1534 93),Z5045,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z5603,Z2435,Z2435⟩⟩,⟨⟨Z366,Z3737,(R Z7074 u80 80),Z366⟩,⟨Z1143,Z4651,Z1143,Z1143⟩,⟨(R Z1813 u103 103),Z5159,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z6002 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z545,(R Z4023 u72 72),(R Z7294 u80 80),Z545⟩,⟨(R u93 Z1292 93),(R Z4799 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1995 39),Z5279,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2965,Z6350,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,Z6761,(R u1 Z45 1)⟩,⟨Z785,Z4219,Z7509,Z785⟩,⟨Z1445,(R Z4943 u84 84),Z1445,Z1445⟩,⟨(R u45 Z2306 45),Z5464,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z261,Z3574,(R Z6917 u80 80),Z261⟩,⟨Z999,Z4447,(R (R Z7716 u44 44) u108 108),Z999⟩,⟨(R u93 Z1591 93),(R Z5075 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),Z5657,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,Z7099,(R u65 Z434 65)⟩,⟨Z1173,(R (R Z4735 u72 72) u84 84),Z1173,Z1173⟩,⟨Z1847,(R Z5201 u84 84),Z1847,Z1847⟩,⟨(R u56 Z2748 56),Z6102,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z568,(R Z4058 u84 84),Z7338,Z568⟩,⟨Z1335,(R Z4820 u72 72),Z1335,Z1335⟩,⟨(R u39 Z2039 39),(R Z5325 u84 84),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2999,Z6434,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3433,(R Z6788 u80 80),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4258 u84 84),Z7558,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1477 29),Z4973,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z5515,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3620,Z6974,(R Z297 u72 72)⟩,⟨(R u29 Z1057 29),Z4507,(R (R Z7779 u44 44) u108 108),(R u29 Z1057 29)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5097,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2519 113),Z5718,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z489,Z3875,Z7150,Z489⟩,⟨Z1201,(R Z4755 u72 72),Z1201,Z1201⟩,⟨(R u45 Z1879 45),Z5226,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2785,Z6178,Z2785,Z2785⟩⟩,⟨⟨Z605,Z4098,(R Z7406 u80 80),Z605⟩,⟨Z1357,(R Z4844 u72 72),Z1357,Z1357⟩,⟨Z2083,(R Z5352 u84 84),Z2083,Z2083⟩,⟨(R u127 Z3044 127),Z6534,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨Z141,Z3472,Z6815,Z141⟩,⟨(R Z930 u84 84),Z4322,(R (R Z7613 u44 44) u108 108),(R Z930 u84 84)⟩,⟨(R u29 Z1502 29),Z5002,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z5553,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3684,Z7022,(R (R Z349 u72 72) u103 103)⟩,⟨Z1119,Z4547,Z1119,Z1119⟩,⟨Z1751,Z5127,Z1751,Z1751⟩,⟨(R u113 Z2556 113),Z5800,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z510,(R (R Z3988 u72 72) u84 84),Z7203,Z510⟩,⟨(R u56 Z1217 56),(R Z4775 u72 72),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1963,Z5251,Z1963,Z1963⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (R Z6266 u44 44) u108 108),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z682,Z4136,(R Z7430 u80 80),Z682⟩,⟨Z1390,(R Z4887 u72 72),Z1390,Z1390⟩,⟨(R Z2162 u44 44),(R Z5380 u84 84),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u64 Z3170 64),Z6618,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3319,Z6735,(R u65 Z31 65)⟩,⟨(R Z771 u80 80),(R Z4192 u84 84),(R Z7475 u80 80),(R Z771 u80 80)⟩,⟨Z1419,Z4926,Z1419,Z1419⟩,⟨(R Z2236 u108 108),Z5441,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z194,Z3538,Z6875,Z194⟩,⟨(R Z985 u84 84),Z4388,Z7673,(R Z985 u84 84)⟩,⟨Z1553,Z5059,Z1553,Z1553⟩,⟨(R u64 Z2455 64),Z5615,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z370,Z3756,(R Z7078 u80 80),Z370⟩,⟨Z1147,Z4667,Z1147,Z1147⟩,⟨Z1818,Z5173,Z1818,Z1818⟩,⟨Z2628,Z6038,Z2628,Z2628⟩⟩,⟨⟨Z551,(R Z4028 u72 72),(R Z7299 u80 80),Z551⟩,⟨Z1309,(R Z4803 u72 72),Z1309,Z1309⟩,⟨(R u39 Z2000 39),Z5293,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u124 Z2973 124),Z6366,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,Z6768,(R u65 Z65 65)⟩,⟨Z789,Z4230,Z7517,Z789⟩,⟨(R u124 Z1452 124),(R Z4950 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2314 109),Z5475,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z268,Z3579,(R Z6934 u80 80),Z268⟩,⟨Z1003,Z4463,Z7742,Z1003⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5079 u84 84),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2507 113),Z5670,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3826,Z7113,(R u65 Z452 65)⟩,⟨Z1179,(R Z4739 u72 72),Z1179,Z1179⟩,⟨Z1854,Z5209,Z1854,Z1854⟩,⟨Z2759,Z6118,Z2759,Z2759⟩⟩,⟨⟨Z576,Z4074,(R (R Z7355 u44 44) u108 108),Z576⟩,⟨Z1344,(R Z4827 u72 72),Z1344,Z1344⟩,⟨(R u56 Z2044 56),(R Z5331 u84 84),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3028 124),Z6458,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,Z6795,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4266 u84 84),(R (R Z7571 u44 44) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1485 93),Z4980,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z5523,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z303,Z3641,Z6984,Z303⟩,⟨(R u93 Z1077 93),Z4520,(R (R Z7800 u44 44) u108 108),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5104,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z5732,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z497,Z3879,Z7177,Z497⟩,⟨(R u56 Z1205 56),(R Z4759 u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1920 u103 103),Z5233,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6202,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z615 u108 108),Z4103,(R Z7415 u80 80),(R Z615 u108 108)⟩,⟨Z1362,(R Z4852 u72 72),Z1362,Z1362⟩,⟨(R u109 Z2115 109),(R Z5358 u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3093 124),Z6546,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨Z159,Z3493,(R (R Z6822 u44 44) u108 108),Z159⟩,⟨Z934,Z4336,Z7635,Z934⟩,⟨(R u29 Z1506 29),Z5007,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z5575,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z354,Z3710,Z7055,Z354⟩,⟨Z1125,Z4582,Z1125,Z1125⟩,⟨Z1756,Z5133,Z1756,Z1756⟩,⟨(R u49 Z2578 49),Z5845,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z518,(R Z3994 u72 72),(R (R Z7220 u44 44) u108 108),Z518⟩,⟨(R u56 Z1221 56),(R Z4782 u72 72),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1971,Z5258,Z1971,Z1971⟩,⟨(R u56 Z2859 56),(R Z6298 u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z695,Z4145,(R Z7438 u80 80),Z695⟩,⟨Z1396,Z4904,Z1396,Z1396⟩,⟨(R Z2184 u108 108),(R Z5388 u84 84),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z6638 u44 44) u108 108),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6662,(R u65 Z20 65)⟩,⟨(R Z720 u80 80),Z4156,(R Z7447 u80 80),(R Z720 u80 80)⟩,⟨Z1407,Z4909,Z1407,Z1407⟩,⟨Z2189,(R Z5410 u84 84),Z2189,Z2189⟩⟩,⟨⟨Z165,Z3506,(R (R Z6832 u44 44) u108 108),Z165⟩,⟨Z944,Z4352,Z7641,Z944⟩,⟨(R u93 Z1527 93),Z5023,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5591,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z359,Z3718,Z7063,Z359⟩,⟨Z1134,Z4599,Z1134,Z1134⟩,⟨Z1763,Z5142,Z1763,Z1763⟩,⟨(R u49 Z2591 49),Z5939,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z528,(R Z4004 u72 72),(R (R Z7250 u44 44) u108 108),Z528⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4788 u72 72) u84 84),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1976,Z5266,Z1976,Z1976⟩,⟨(R u113 Z2927 113),(R Z6313 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,Z6743,(R u1 Z37 1)⟩,⟨Z778,Z4206,Z7495,Z778⟩,⟨Z1430,Z4932,Z1430,Z1430⟩,⟨Z2241,Z5452,Z2241,Z2241⟩⟩,⟨⟨(R u65 Z232 65),Z3563,(R (R Z6894 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z992,Z4415,(R (R Z7698 u44 44) u108 108),Z992⟩,⟨(R u29 Z1565 29),Z5064,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z5633,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z375,Z3762,Z7084,Z375⟩,⟨Z1160,Z4687,Z1160,Z1160⟩,⟨Z1825,(R Z5193 u84 84),Z1825,Z1825⟩,⟨(R (R Z2677 u84 84) u120 120),Z6062,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z561,(R Z4043 u72 72),(R (R Z7313 u44 44) u108 108),Z561⟩,⟨Z1321,(R Z4811 u72 72),Z1321,Z1321⟩,⟨(R u39 Z2032 39),(R Z5313 u84 84),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2985 124),Z6402,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3393,(R Z6781 u80 80),(R u65 Z70 65)⟩,⟨Z794,Z4236,(R (R Z7546 u44 44) u108 108),Z794⟩,⟨(R u29 Z1469 29),Z4960,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),Z5494,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z290,Z3594,(R Z6941 u80 80),Z290⟩,⟨Z1008,Z4472,(R (R Z7752 u44 44) u108 108),Z1008⟩,⟨Z1627,Z5088,Z1627,Z1627⟩,⟨(R u113 Z2512 113),Z5696,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z466,Z3854,Z7123,Z466⟩,⟨Z1190,(R Z4745 u72 72),Z1190,Z1190⟩,⟨(R Z1865 u108 108),Z5216,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2778,Z6137,Z2778,Z2778⟩⟩,⟨⟨(R Z587 u44 44),Z4082,(R (R Z7380 u44 44) u108 108),(R Z587 u44 44)⟩,⟨Z1350,(R Z4833 u72 72),Z1350,Z1350⟩,⟨(R u56 Z2050 56),(R Z5340 u84 84),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3033 124),Z6478,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,Z6803,(R u65 Z125 65)⟩,⟨Z901,(R Z4294 u84 84),(R (R Z7581 u44 44) u108 108),Z901⟩,⟨(R u93 Z1491 93),Z4989,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z5533,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u39 Z310 39),Z3672,(R (R Z7002 u44 44) u108 108),(R u39 Z310 39)⟩,⟨Z1107,Z4531,Z7833,Z1107⟩,⟨Z1712,Z5113,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z5745,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z502,(R Z3978 u72 72),(R Z7189 u80 80),Z502⟩,⟨(R u56 Z1210 56),(R (R Z4768 u72 72) u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1945,Z5240,Z1945,Z1945⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6238,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4123,(R Z7423 u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1381,(R Z4866 u72 72),Z1381,Z1381⟩,⟨Z2136,(R Z5367 u84 84),Z2136,Z2136⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6578,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R Z3263 u125 125) 127),Z6719,(R u65 Z24 65)⟩,⟨Z729,Z4170,(R (R (R Z7461 u44 44) u80 80) u108 108),Z729⟩,⟨Z1411,Z4914,Z1411,Z1411⟩,⟨(R Z2210 u44 44),Z5426,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨Z182,Z3521,(R (R Z6849 u44 44) u108 108),Z182⟩,⟨Z958,Z4364,(R (R Z7653 u44 44) u108 108),Z958⟩,⟨(R u93 Z1531 93),Z5037,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z5599,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z363,Z3724,(R Z7070 u80 80),Z363⟩,⟨Z1138,Z4614,Z1138,Z1138⟩,⟨Z1800,Z5152,Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z5978,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z542,(R Z4015 u72 72),(R (R Z7273 u44 44) u108 108),Z542⟩,⟨(R u93 Z1281 93),(R (R Z4793 u72 72) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1989 39),Z5272,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2939 113),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,Z6753,(R u1 Z42 1)⟩,⟨Z782,Z4212,(R (R Z7505 u44 44) u108 108),Z782⟩,⟨Z1440,(R Z4940 u84 84),Z1440,Z1440⟩,⟨(R u45 Z2300 45),Z5458,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z249,Z3569,Z6909,Z249⟩,⟨Z996,Z4428,(R (R Z7713 u44 44) u108 108),Z996⟩,⟨(R u93 Z1582 93),Z5071,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z5653,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3793,Z7091,(R u1 Z408 1)⟩,⟨Z1170,Z4704,Z1170,Z1170⟩,⟨Z1834,(R Z5197 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R (R Z6074 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z565,Z4054,Z7321,Z565⟩,⟨Z1329,(R Z4816 u72 72),Z1329,Z1329⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z5320 u84 84),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2990,Z6418,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3399,(R Z6785 u80 80),(R u1 Z90 1)⟩,⟨Z798,(R Z4254 u84 84),(R (R Z7550 u44 44) u108 108),Z798⟩,⟨(R u29 Z1474 29),Z4967,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5510,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z294 u72 72),Z3615,Z6954,(R Z294 u72 72)⟩,⟨Z1042,Z4494,(R (R Z7776 u44 44) u108 108),Z1042⟩,⟨(R (R Z1655 u80 80) u128 128),Z5093,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),Z5711,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z478,Z3868,(R (R Z7145 u44 44) u108 108),Z478⟩,⟨Z1196,(R (R Z4752 u72 72) u84 84),Z1196,Z1196⟩,⟨(R Z1869 u108 108),Z5223,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2782 u120 120),Z6146,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z593,Z4088,(R Z7402 u80 80),Z593⟩,⟨Z1354,(R Z4840 u72 72),Z1354,Z1354⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5345 u84 84),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u127 Z3038 127),(R (R Z6506 u44 44) u108 108),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,(R (R Z6811 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z926,(R Z4308 u84 84),(R (R Z7598 u44 44) u108 108),Z926⟩,⟨(R (R u93 Z1499 93) u125 125),Z4996,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2360 109),Z5540,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z343,Z3679,Z7013,Z343⟩,⟨Z1116,Z4536,Z1116,Z1116⟩,⟨Z1736,Z5121,Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z5781,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z507,(R Z3983 u72 72),(R Z7197 u80 80),Z507⟩,⟨(R u56 Z1214 56),(R Z4772 u72 72),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1950,Z5247,Z1950,Z1950⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6250,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4130,(R (R (R Z7427 u44 44) u80 80) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1385,(R Z4874 u72 72),Z1385,Z1385⟩,⟨(R Z2158 u44 44),(R Z5375 u84 84),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6602 u44 44) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 (R u56 Z3284 56) 64),Z6726,(R u65 Z28 65)⟩,⟨Z748,Z4183,(R (R (R Z7469 u44 44) u80 80) u108 108),Z748⟩,⟨Z1415,(R Z4921 u84 84),Z1415,Z1415⟩,⟨Z2215,Z5434,Z2215,Z2215⟩⟩,⟨⟨(R Z191 u84 84),Z3531,(R (R Z6864 u44 44) u108 108),(R Z191 u84 84)⟩,⟨Z980,Z4382,(R (R Z7668 u44 44) u108 108),Z980⟩,⟨(R u93 Z1535 93),Z5049,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u64 Z2445 64),Z5606,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨Z367,Z3738,(R (R (R Z7075 u44 44) u80 80) u108 108),Z367⟩,⟨Z1144,Z4655,Z1144,Z1144⟩,⟨(R Z1814 u103 103),Z5160,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),Z6006,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z546,(R Z4024 u72 72),(R Z7295 u80 80),Z546⟩,⟨(R u93 Z1293 93),(R Z4800 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1996 39),Z5280,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2968 u60 60),Z6354,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R Z6764 u80 80),(R u65 Z62 65)⟩,⟨Z786,Z4220,Z7513,Z786⟩,⟨(R u124 Z1446 124),(R Z4945 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2307 45),Z5468,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z262,Z3575,Z6918,Z262⟩,⟨Z1000,Z4450,Z7718,Z1000⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5076 u84 84),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2499 49),Z5658,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,Z7107,(R u65 Z440 65)⟩,⟨Z1175,(R Z4736 u72 72),Z1175,Z1175⟩,⟨Z1848,(R Z5202 u84 84),Z1848,Z1848⟩,⟨(R u56 Z2749 56),Z6106,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z570,(R Z4060 u84 84),(R (R Z7346 u44 44) u108 108),Z570⟩,⟨Z1336,(R Z4821 u72 72),Z1336,Z1336⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z5327 u84 84),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R (R Z3022 u60 60) u63 63),Z6442,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,(R Z6790 u80 80),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4260 u84 84),Z7567,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1481 29),Z4974,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2332 45),Z5516,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z298,Z3632,(R (R Z6975 u44 44) u108 108),Z298⟩,⟨Z1065,Z4516,(R (R Z7797 u44 44) u108 108),Z1065⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5100,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z5719,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z491,Z3876,(R (R Z7152 u44 44) u108 108),Z491⟩,⟨Z1202,(R Z4756 u72 72),Z1202,Z1202⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5228,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2786 u120 120),Z6182,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4099,(R Z7411 u80 80),(R Z612 u80 80)⟩,⟨Z1358,(R Z4847 u72 72),Z1358,Z1358⟩,⟨(R u45 Z2084 45),(R Z5354 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3080 124),Z6538,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z152,Z3488,Z6818,Z152⟩,⟨(R Z931 u84 84),Z4326,(R (R Z7615 u44 44) u108 108),(R Z931 u84 84)⟩,⟨(R u29 Z1503 29),Z5003,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z5554,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3688,Z7037,(R (R Z350 u72 72) u103 103)⟩,⟨Z1121,Z4548,Z1121,Z1121⟩,⟨Z1752,Z5129,Z1752,Z1752⟩,⟨(R u113 Z2557 113),Z5802,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z511,(R Z3990 u72 72),(R (R Z7208 u44 44) u108 108),Z511⟩,⟨Z1218,(R Z4777 u72 72),Z1218,Z1218⟩,⟨Z1964,Z5252,Z1964,Z1964⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6270,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z692,Z4138,(R Z7432 u80 80),Z692⟩,⟨Z1393,(R Z4889 u72 72),Z1393,Z1393⟩,⟨Z2172,(R Z5383 u84 84),Z2172,Z2172⟩,⟨Z3183,Z6622,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3320,Z6736,(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4194,Z7489,(R Z772 u80 80)⟩,⟨Z1421,Z4927,Z1421,Z1421⟩,⟨(R Z2237 u108 108),Z5443,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3539,(R Z6886 u80 80),(R u1 Z195 1)⟩,⟨(R Z986 u84 84),Z4396,Z7674,(R Z986 u84 84)⟩,⟨(R u29 Z1554 29),Z5060,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2457 u44 44),Z5618,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z371,Z3758,(R Z7079 u80 80),Z371⟩,⟨Z1148,Z4668,Z1148,Z1148⟩,⟨Z1819,Z5176,Z1819,Z1819⟩,⟨(R u56 Z2647 56),(R Z6042 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z555,(R Z4030 u72 72),(R (R (R Z7300 u44 44) u80 80) u108 108),Z555⟩,⟨Z1310,(R Z4804 u72 72),Z1310,Z1310⟩,⟨(R u39 Z2001 39),Z5296,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2975 124),(R (R Z6374 u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3376,(R (R Z6772 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z790,Z4231,(R (R Z7524 u44 44) u108 108),Z790⟩,⟨(R u124 Z1455 124),Z4953,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),Z5476,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z270,Z3582,(R Z6935 u80 80),Z270⟩,⟨Z1004,Z4464,(R (R Z7748 u44 44) u108 108),Z1004⟩,⟨Z1606,(R Z5081 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z5673,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z455,Z3827,Z7114,Z455⟩,⟨Z1180,(R Z4740 u72 72),Z1180,Z1180⟩,⟨Z1856,Z5211,Z1856,Z1856⟩,⟨Z2768,Z6122,Z2768,Z2768⟩⟩,⟨⟨Z577,Z4075,(R (R Z7363 u44 44) u108 108),Z577⟩,⟨Z1345,(R Z4828 u72 72),Z1345,Z1345⟩,⟨Z2045,(R Z5333 u84 84),Z2045,Z2045⟩,⟨(R u124 Z3029 124),Z6462,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,Z6797,(R u65 Z115 65)⟩,⟨Z883,(R Z4270 u84 84),Z7572,Z883⟩,⟨(R u93 Z1486 93),Z4981,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z5525,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u39 Z304 39),Z3642,Z6987,(R u39 Z304 39)⟩,⟨(R u93 Z1082 93),Z4526,(R (R Z7823 u44 44) u108 108),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5106,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z5733,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z498,Z3881,(R (R Z7181 u44 44) u108 108),Z498⟩,⟨Z1206,(R Z4761 u72 72),Z1206,Z1206⟩,⟨Z1924,Z5235,Z1924,Z1924⟩,⟨(R u127 Z2828 127),(R (R Z6206 u44 44) u108 108),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4104,(R (R (R Z7416 u44 44) u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1368,(R Z4853 u72 72),Z1368,Z1368⟩,⟨(R u109 Z2116 109),(R Z5361 u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6554,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3495,Z6823,Z160⟩,⟨Z936,Z4342,(R (R Z7636 u44 44) u108 108),Z936⟩,⟨(R u29 Z1507 29),Z5010,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5579,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z355,Z3712,Z7056,Z355⟩,⟨Z1127,Z4584,Z1127,Z1127⟩,⟨Z1759,Z5136,Z1759,Z1759⟩,⟨(R u49 Z2579 49),Z5855,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z519,(R Z3996 u72 72),Z7224,Z519⟩,⟨Z1229,(R (R Z4784 u72 72) u84 84),Z1229,Z1229⟩,⟨Z1972,Z5259,Z1972,Z1972⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6301 u80 80),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z696,Z4146,(R Z7439 u80 80),Z696⟩,⟨Z1400,(R Z4905 u84 84),Z1400,Z1400⟩,⟨(R Z2185 u108 108),(R Z5398 u84 84),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z6641 u44 44) u108 108),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39926 ok39926)
