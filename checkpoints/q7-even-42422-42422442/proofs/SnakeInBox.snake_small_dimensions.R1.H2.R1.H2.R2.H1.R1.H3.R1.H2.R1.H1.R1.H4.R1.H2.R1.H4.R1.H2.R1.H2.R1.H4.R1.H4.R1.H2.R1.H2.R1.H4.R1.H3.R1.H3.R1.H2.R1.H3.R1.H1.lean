import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s35669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1040497) (lf 882787995705966614) (lf 57349)) (node (lf 99517413499013) (lf 13087260736) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015575691422) (lf 98964502741044) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832804045) (lf 7231790284410349322248) (lf 14832804045) (lf 14832804045))) (node (node (lf 1122313) (lf 3162407) (lf 7231952430489609371686) (lf 1122313)) (node (lf 1417261) (lf 95665967710224) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 9298167929425630068808) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 9076842994153359736840) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898509) (lf 3408215) (lf 8707836089169320017990) (lf 44531361898509)) (node (lf 31339638464533) (lf 918820094346887196) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843385361) (lf 1130511268139532302) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127639757) (lf 891789697402585100) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5973155863) (lf 963856087936163868) (lf 5973155863) (lf 5973155863)) (node (lf 466997) (lf 9298059825442386935848) (lf 466997) (lf 466997)) (node (lf 9076798002144061571270) (lf 1130512371275055172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664330421) (lf 6125057704176870785044) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1597579) (lf 3219847) (lf 9076861016248450646038) (lf 1597579)) (node (lf 6715398561535624495238) (lf 112161125810252) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 963870381587300406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827031) (lf 6125057697579801018376) (lf 1827031) (lf 1827031))) (node (node (lf 109962438189188) (lf 3506479) (lf 7305793459875714990136) (lf 109962438189188)) (node (lf 15906349229) (lf 123151745286160) (lf 15906349229) (lf 15906349229)) (node (lf 1663051) (lf 1080980467258097748) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 5534689831825006821388) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 1071986461069115472) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 7822230222052832739358) (lf 134702859493557) (lf 134702859493557)) (node (lf 1744981) (lf 1130538756333289492) (lf 1744981) (lf 1744981)) (node (lf 62129856929839) (lf 9076842996352382992396) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1269899) (lf 963877533915988008) (lf 1269899) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 7896017206044386557996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288969) (lf 127553751547984) (lf 6510288969) (lf 6510288969)) (node (lf 113039213249465437307715638) (lf 8781478922788425629716) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 8560118002699601379364) (lf 10000343173)) (node (lf 89464347826474012186542088) (lf 138546921832515) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12027736550504384708614) (lf 1080973869248479296) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892581) (lf 7231952413996934955016) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3473729) (lf 8781623057767711047736) (lf 42334217805837)) (node (lf 11745452175) (lf 138546921832464) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114897932) (lf 1130511267736879112) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404841) (lf 7969669056758351577100) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 810733704834072708) (lf 3252619) (lf 9076897092324469669996) (lf 810733704834072708)) (node (lf 65424767508519) (lf 918821193858514974) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 828752501791981604) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211049) (lf 738668409583337486) (lf 7584211049) (lf 7584211049))) (node (node (lf 10551960982613777399822) (lf 98966985769012) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548349) (lf 9298077842039919706156) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 1130538761970434152) (lf 778315) (lf 778315)) (node (lf 7986815065) (lf 1107966880113098772) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2617368583) (lf 3522841) (lf 972867685371740196) (lf 2617368583)) (node (lf 128104447385737) (lf 774711497837576208) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 1135024762163740736) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315726437) (lf 7969885227341442498568) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3457353) (lf 1107993268392165444) (lf 1171471)) (node (lf 11678351528) (lf 819740898383806492) (lf 11678351528) (lf 11678351528)) (node (lf 16040845511) (lf 1130494775330652172) (lf 16040845511) (lf 16040845511)) (node (lf 16040943787) (lf 8560036924712169029644) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782145171) (lf 100060054863888) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 7896026211044618059816) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 1130512369261789222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 8560181040999756775438) (lf 16443662515) (lf 16443662515))) (node (node (lf 319523) (lf 116553870237760) (lf 319523) (lf 319523)) (node (lf 16980091037) (lf 7896107279136445759534) (lf 16980091037) (lf 16980091037)) (node (lf 1663131) (lf 7305541231908302716936) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 8707601875600417259542) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523620417) (lf 891795194960723990) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1135017070347386952) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 7822338320538517733428) (lf 614467) (lf 614467)) (node (lf 14832738461) (lf 8559955857719852957704) (lf 14832738461) (lf 14832738461))) (node (node (lf 2751537157) (lf 3309863) (lf 9002839861568947552294) (lf 2751537157)) (node (lf 11068532857727317475340) (lf 954862082686615568) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906183) (lf 7896161338824648720460) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 9076870015751124008968) (lf 1892455) (lf 1892455))) (node (node (lf 10035389073414974177288) (lf 3359067) (lf 9003056051943247773766) (lf 10035389073414974177288)) (node (lf 93089501971846011145191444) (lf 954848891365916700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716473473078755344) (lf 1130537656418992142) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507057823917) (lf 9002902897670079692812) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5973155849) (lf 89620801388574) (lf 5973155849) (lf 5973155849)) (node (lf 101717107974313) (lf 9298077839840896450600) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061472918) (lf 1130531062973005892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513849524) (lf 738671708118220820) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1089541) (lf 3449251) (lf 7231871364596804927524) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1080980469741125716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 100064014368822) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510288977) (lf 8560027915313891016712) (lf 6510288977) (lf 6510288977))) (node (node (lf 9597722763) (lf 3522869) (lf 8781532985775163473976) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 918844280247222288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 1080981566769725526) (lf 1663115) (lf 1663115)) (node (lf 16040911047) (lf 7305577262904345001996) (lf 16040911047) (lf 16040911047))) (node (node (lf 3557007381) (lf 3228009) (lf 1108019656671526992) (lf 3557007381)) (node (lf 103915996881045) (lf 900806791725056030) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632900) (lf 1130504671606538262) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194347) (lf 6051198666989325418510) (lf 16175194347) (lf 16175194347))) (node (node (lf 10478164998020038606868) (lf 810742501865848876) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548443) (lf 900814488306450476) (lf 1548443) (lf 1548443)) (node (lf 119311441764553) (lf 138005084799056) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805928259766) (lf 882786896194338836) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 11074117765) (lf 3326223) (lf 9076626836764408348708) (lf 11074117765)) (node (lf 92919941079177) (lf 810733698323546128) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 963882476215304256) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 8560117987306438590472) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049483) (lf 3178821) (lf 9076861034940148318264) (lf 95118293049483)) (node (lf 16040452263) (lf 774704902110019612) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629957) (lf 1130522262853320712) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108474212521) (lf 6125057699778824273932) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104703966975552176150) (lf 9298239963929923944478) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510330671253) (lf 891802896575283236) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722695761) (lf 8781388847497343172622) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12819095695) (lf 98966986276916) (lf 12819095695) (lf 12819095695)) (node (lf 8389140541) (lf 1008900882987483180) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 1108015261108060268) (lf 1810643) (lf 1810643)) (node (lf 958553) (lf 9003056024455457079316) (lf 958553) (lf 958553)))) (node (node (node (lf 4765048839) (lf 3473693) (lf 1098968476817162276) (lf 4765048839)) (node (lf 128105521160329) (lf 918826688060915728) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852101) (lf 123153758814272) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852630117) (lf 9076689871766028861448) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961376916589078724614) (lf 3457357) (lf 9076770969544670511172) (lf 9961376916589078724614)) (node (lf 16107536552) (lf 918820090991345692) (lf 16107536552) (lf 16107536552)) (node (lf 130856783528134) (lf 1130511268005314572) (lf 130856783528134) (lf 130856783528134)) (node (lf 68727060930667) (lf 7969822179145682452492) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 118209782145159) (lf 109964249595920) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 918826688061112360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 1130537658029604902) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 8560262105793049591822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1400995) (lf 117660831105088) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 8265105211006091182126) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 8707493781512778776584) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 7231871356900223533078) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 8389402689) (lf 9076689879462610255894) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 954875276826345507) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 8265105214304626065460) (lf 1663171) (lf 1663171)) (node (lf 8523620447) (lf 6789077433839769534472) (lf 8523620447) (lf 8523620447))) (node (node (lf 79791760605864921497911300) (lf 3375405) (lf 1044926379995037734) (lf 79791760605864921497911300)) (node (lf 11611234445) (lf 900819985864507408) (lf 11611234445) (lf 11611234445)) (node (lf 119310502109321) (lf 963882478899740748) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 6124958620587021942796) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 3539291) (lf 1044953867785797712) (lf 1204243)) (node (lf 101716973740197) (lf 1134992876461064220) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 1130511268542185492) (lf 5704933395) (lf 5704933395)) (node (lf 139104127590605) (lf 1098955282677628940) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1261056277933621256) (lf 1134993975838007326) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12416614568) (lf 963862687690440744) (lf 12416614568) (lf 12416614568)) (node (lf 5973401685) (lf 1130538759554515012) (lf 5973401685) (lf 5973401685)) (node (lf 8523800691) (lf 6789149498030877360148) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 8560036937906308562980) (lf 4630585349)) (node (lf 57727112241189) (lf 1135024762163740739) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 954863185017077814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709958095064) (lf 6789149491433807593480) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 13624270987) (lf 3506487) (lf 8781541992974418231352) (lf 13624270987)) (node (lf 34637770711055) (lf 1135019264605519888) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140365) (lf 1135039055949430896) (lf 51132727140365) (lf 51132727140365)) (node (lf 15503777959) (lf 9002677717688710758412) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 3244397) (lf 9076861052532334362712) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 1008893184392560670) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400518164) (lf 1130512368188047382) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194287) (lf 7231799294908138962958) (lf 16175194287) (lf 16175194287))) (node (node (lf 12684861589) (lf 918828892922937388) (lf 12684861589) (lf 12684861589)) (node (lf 2056383) (lf 1008900880973955116) (lf 2056383) (lf 2056383)) (node (lf 123159866687700) (lf 1130533263338471512) (lf 123159866687700) (lf 123159866687700)) (node (lf 1112522164304265398) (lf 9076680871163843870740) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221798021) (lf 3490065) (lf 8560172045895129923620) (lf 13221798021)) (node (lf 101716168335497) (lf 1134992876326060048) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 112158642372672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 7305793433487435923464) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835717) (lf 3342661) (lf 8560181070686570725444) (lf 112711552835717)) (node (lf 131403384971407) (lf 7895990175650529263644) (lf 131403384971407) (lf 131403384971407)) (node (lf 990904631520952460) (lf 1130534357481406472) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1049465172316979368) (lf 738667310071709708) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5838659603) (lf 3416479) (lf 5838659603) (lf 5838659603)) (node (lf 135802102669491) (lf 7527046293573482151976) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 972867689868099620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194349) (lf 828740402130911246) (lf 16175194349) (lf 16175194349))) (node (node (lf 15100797085) (lf 109955995140131) (lf 15100797085) (lf 15100797085)) (node (lf 4094009373) (lf 819750798149206062) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 1130538762373087342) (lf 1827027) (lf 1827027)) (node (lf 860249) (lf 9076897043945958047764) (lf 860249) (lf 860249)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 8781623046772594769956) (lf 13355786375)) (node (lf 3020251147) (lf 810742494416699408) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 8855355999663247949896) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564517) (lf 1098953083654373384) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480971) (lf 3244369) (lf 9076843027138708570180) (lf 10671480971)) (node (lf 12148170899) (lf 1080949679992602652) (lf 12148170899) (lf 12148170899)) (node (lf 130856783495310) (lf 1130531059214909452) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129722466349) (lf 9002839847275296391180) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870385950048390) (lf 774708756574732316) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558581) (lf 1080956277062369320) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881943) (lf 138001057972280) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 9076861011850404134926) (lf 8389566517) (lf 8389566517))) (node (node (lf 29140078338053) (lf 131952334995520) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309023) (lf 819754092523339828) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 6789041405042750504968) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 7231952421693516349462) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1335431) (lf 7584096321) (lf 1107967979624726550) (lf 1335431)) (node (lf 100616656707719) (lf 1008918477656555596) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412128261) (lf 1135006070600597556) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523603999) (lf 7969669054559328321544) (lf 8523603999) (lf 8523603999))) (node (node (lf 109960357789828) (lf 3506477) (lf 8707908129171172032550) (lf 109960357789828)) (node (lf 12684992677) (lf 109955995140112) (lf 12684992677) (lf 12684992677)) (node (lf 972888033719779464) (lf 1135019264740130892) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986798663) (lf 8559928838321111941132) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161191059) (lf 3514795) (lf 1062977062656868432) (lf 14161191059)) (node (lf 134702322573477) (lf 774706005782396958) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 1130531059751780372) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167084) (lf 9076770938758344933388) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 221195) (lf 900827139132686376) (lf 221195) (lf 221195)) (node (lf 516147) (lf 1134999473530830888) (lf 516147) (lf 516147)) (node (lf 5973401673) (lf 1130534361642156102) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 828743700665794580) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 7231952429390097743908) (lf 2483200005)) (node (lf 31338833158153) (lf 131952335110256) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504451858498) (lf 918844280247222336) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 827459) (lf 8560036922513145774088) (lf 827459) (lf 827459))) (node (node (lf 24740152582155) (lf 3350935) (lf 1062950674377605176) (lf 24740152582155)) (node (lf 11142328842320922066958) (lf 1008923970718318608) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344237589254090412032012) (lf 1130485978969063432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161865) (lf 6789077436038792790028) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516339626117) (lf 3285391) (lf 9076861061328427384936) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 7896107270340352737310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 1130537656955863062) (lf 134704470319301) (lf 134704470319301)) (node (lf 1974385) (lf 6125057700878335901710) (lf 1974385) (lf 1974385))) (node (node (lf 1302559) (lf 900815593925050414) (lf 1302559) (lf 1302559)) (node (lf 1400987) (lf 8265042159511796252716) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 1130533264412213352) (lf 778333) (lf 778333)) (node (lf 7986913337) (lf 9076689878363098628116) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1543577607) (lf 3408153) (lf 7969885242734605287460) (lf 1543577607)) (node (lf 11342749833) (lf 86865713807376) (lf 11342749833) (lf 11342749833)) (node (lf 57729259987013) (lf 1135023662652096576) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 8707745983091911983112) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 3260743) (lf 972885277557784644) (lf 918828891447050372)) (node (lf 11745468585) (lf 7527082315773431414812) (lf 11745468585) (lf 11745468585)) (node (lf 1062970472097415308) (lf 1130481581190922252) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040960235) (lf 8781388846397831544844) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 8264952085320225423400) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1130533259848810532) (lf 48934106488855) (lf 48934106488855)) (node (lf 1990771) (lf 9076626824669780443150) (lf 1990771) (lf 1990771))) (node (node (lf 15033680028) (lf 112161125400640) (lf 15033680028) (lf 15033680028)) (node (lf 12685058205) (lf 1008901980485582894) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 6051162634893771505672) (lf 1728715) (lf 1728715)) (node (lf 13872483031964266987576) (lf 7305649325995941199894) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 8781695104366632828964) (lf 11208417415)) (node (lf 15772000427) (lf 95661806960656) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 9298113886230101524552) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 9076770936559321677832) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222791) (lf 3424597) (lf 1062958370958999622) (lf 11745222791)) (node (lf 16308920467) (lf 900805695837372444) (lf 16308920467) (lf 16308920467)) (node (lf 44535388905489) (lf 738675560569667598) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016382146554406048989228) (lf 7969876222341210996748) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3825393685) (lf 900827138327379996) (lf 3825393685) (lf 3825393685)) (node (lf 4362543157) (lf 7822320299542938452008) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 1130534360702631992) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 675621313334919188) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88255274414894044026257412) (lf 138546787147840) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 963869282075672628) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 9076437670186895654920) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 8560117995003019984918) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 90117) (lf 1040481) (lf 8560172038198548529174) (lf 90117)) (node (lf 6641602578041397330052) (lf 918844280247222307) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 7822320306140008218676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353237) (lf 7305577260705321746440) (lf 16980353237) (lf 16980353237))) (node (node (lf 1140924423) (lf 3211559) (lf 828753596270444582) (lf 1140924423)) (node (lf 33538124849165) (lf 98960341893136) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502125765) (lf 1008916276150272072) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 8781713103371979554824) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 3424599) (lf 9002983994349209714758) (lf 44531361898505)) (node (lf 64325255864357) (lf 7896161312436369653788) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078755400) (lf 137998239399950) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127639725) (lf 7969885229540465754124) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3825377289) (lf 1134992876326379548) (lf 3825377289) (lf 3825377289)) (node (lf 4362543145) (lf 7822338313941447966760) (lf 4362543145) (lf 4362543145)) (node (lf 8191327264458147414166) (lf 107762542051396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134705544077493) (lf 6789140490831622602772) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1335443) (lf 3227907) (lf 9076870023447705403414) (lf 1335443)) (node (lf 8486322024707362447522) (lf 112158642372675) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747322053) (lf 1008906378532094006) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 6789140484234552836104) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 3391797) (lf 882806687403638840) (lf 1138699)) (node (lf 15906218125) (lf 131948912050192) (lf 15906218125) (lf 15906218125)) (node (lf 1679563) (lf 1135023662786642004) (lf 1679563) (lf 1679563)) (node (lf 15638257863) (lf 6051198665889813790732) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3342691) (lf 1099008059235991632) (lf 1220629)) (node (lf 101716973625493) (lf 9297969747952281223198) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 738675561106538518) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503584177088541573222) (lf 9076861010750892507148) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1286173) (lf 1135014319756378152) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 9297969755648862617644) (lf 1564861) (lf 1564861)) (node (lf 794713) (lf 138004279394384) (lf 794713) (lf 794713)) (node (lf 135805995245751) (lf 9002839851673342902292) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 8707691955289546227748) (lf 11074084997)) (node (lf 10920940896786378424328) (lf 138551552360572) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14430052551) (lf 1135017065582231616) (lf 14430052551) (lf 14430052551)) (node (lf 1925349) (lf 7305739390291907379208) (lf 1925349) (lf 1925349))) (node (node (lf 80999653353768227677749252) (lf 3506497) (lf 9076770962947600744504) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 6346436651858344083484) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871749) (lf 1130512367248523272) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608430249) (lf 8559964867118130970636) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 954848892909928580) (lf 3277175) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 30239992635415) (lf 9298113863140357341214) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 1130504672546062372) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 7969732108252646506510) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546511) (lf 98960543318068) (lf 10671546511) (lf 10671546511)) (node (lf 4362575925) (lf 918828890439909420) (lf 4362575925) (lf 4362575925)) (node (lf 680011) (lf 1130534364192292972) (lf 680011) (lf 680011)) (node (lf 7986815033) (lf 8560262109091584475156) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4764852231) (lf 3375389) (lf 1044925280483409956) (lf 4764852231)) (node (lf 12416524425) (lf 810740295393411088) (lf 12416524425) (lf 12416524425)) (node (lf 57730333745223) (lf 117656200593472) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852597349) (lf 8560181037701221892104) (lf 7852597349) (lf 7852597349))) (node (node (lf 25839664226315) (lf 3490121) (lf 8560262135479863541828) (lf 25839664226315)) (node (lf 131953073684648) (lf 7527091322972686172188) (lf 131953073684648) (lf 131953073684648)) (node (lf 14966907023) (lf 828739301008433164) (lf 14966907023) (lf 14966907023)) (node (lf 15772246187) (lf 7231952416195958210572) (lf 15772246187) (lf 15772246187))) (node (node (lf 100615985488007) (lf 10939269136) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 8855256902879259574312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 137999850012710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 1062927584633421838) (lf 16577880275) (lf 16577880275))) (node (node (lf 352291) (lf 116561319460928) (lf 352291) (lf 352291)) (node (lf 1135011022027194524) (lf 900815591442022446) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 9224371956932425629850) (lf 630578719991365640) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 8781388851895389683734) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1106053) (lf 1024113) (lf 8560181045397803286550) (lf 1106053)) (node (lf 8412526040113556504708) (lf 109962102554696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 7896125296833490157620) (lf 680003) (lf 680003)) (node (lf 16980353181) (lf 8707529810309797806088) (lf 16980353181) (lf 16980353181))) (node (node (lf 2751602697) (lf 3326247) (lf 9076626837863919976486) (lf 2751602697)) (node (lf 11068532865973856059404) (lf 1135006070465789968) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502125705) (lf 9298113888429124780108) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944167) (lf 9076897037348888281096) (lf 7449944167) (lf 7449944167))) (node (node (lf 1225023080250851340) (lf 3391835) (lf 9076843028238220197958) (lf 1225023080250851340)) (node (lf 93091568025198314593337380) (lf 963856090620674076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716473473078722576) (lf 738675560972320788) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 139104396091597) (lf 9076689873965052117004) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1261056275651919880) (lf 86865915412510) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12416630964) (lf 918826691416653864) (lf 12416630964) (lf 12416630964)) (node (lf 9076798001593970114710) (lf 1130533261996294212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 7969732111551181389844) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 872488965) (lf 3514795) (lf 7305658340891777351716) (lf 872488965)) (node (lf 1384489) (lf 1135023662652096579) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 900819989488533558) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 8707601867903835865096) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 3359031) (lf 9076680890955053170744) (lf 11476770955)) (node (lf 1433647) (lf 963880277192015888) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1135024762298269782) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 666609716033650700) (lf 16040911015) (lf 16040911015))) (node (node (lf 5704491029) (lf 3309929) (lf 8707908156658962727000) (lf 5704491029)) (node (lf 134702859460757) (lf 918821190502973470) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762089264516544363790356) (lf 882787994900324374) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192090799) (lf 8559955861018387841038) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10478164998020038606860) (lf 94568939257900) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056381) (lf 918828887084367916) (lf 2056381) (lf 2056381)) (node (lf 123709622509769) (lf 135250333057104) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805928128694) (lf 7969876226739257507860) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 12416524455) (lf 819740897712504848) (lf 12416524455) (lf 12416524455)) (node (lf 15503909063) (lf 1008918473160097856) (lf 15503909063) (lf 15503909063)) (node (lf 1925351) (lf 8707691939896383438856) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093899) (lf 3195205) (lf 9076870042139403075640) (lf 112710479093899)) (node (lf 12819226767) (lf 7895981168451274506268) (lf 12819226767) (lf 12819226767)) (node (lf 121509793800333) (lf 1044920334828765192) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789159081) (lf 6789140486433576091660) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 954862087519248516) (lf 3539321) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93696104730989123407757334) (lf 1080950780444147742) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 1130512369127571492) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584194641) (lf 9002749776382260445198) (lf 7584194641) (lf 7584194641))) (node (node (lf 14966841503) (lf 100066497396790) (lf 14966841503) (lf 14966841503)) (node (lf 4094074925) (lf 1080958477025542188) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 1108015258960576620) (lf 1810635) (lf 1810635)) (node (lf 958521) (lf 9076843000750429503508) (lf 958521) (lf 958521)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 1107975676206120996) (lf 9597689991)) (node (lf 8560118005452542083208) (lf 954855485616750608) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874309) (lf 1135039055815114816) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 972852292208951304) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448974183116652550) (lf 3539277) (lf 8707908145663846449220) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 954848888547180572) (lf 3691421747) (lf 3691421747)) (node (lf 122059348295822) (lf 1130512367516958732) (lf 122059348295822) (lf 122059348295822)) (node (lf 68726792478797) (lf 8560117989505461846028) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 819742003734659206) (lf 138546787147792) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 954855485616947240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 1130511270958104632) (lf 135804250415315) (lf 135804250415315)) (node (lf 2007157) (lf 9002983963562884136974) (lf 2007157) (lf 2007157))) (node (node (lf 1466531) (lf 123156241842240) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 963865986225324078) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 9076428662987640897544) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527037) (lf 7305658333195195957270) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1597573) (lf 925793) (lf 1044917583902015510) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 954875282128011340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 963869284760207412) (lf 1728707) (lf 1728707)) (node (lf 6510338079) (lf 7231799291609604079624) (lf 6510338079) (lf 6510338079))) (node (node (lf 110512261111943) (lf 3391789) (lf 1062940778772955174) (lf 110512261111943)) (node (lf 15906218155) (lf 918834384642424848) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 1008918475173527628) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986864231) (lf 6789041407241773760524) (lf 7986864231) (lf 7986864231))) (node (node (lf 1543675923) (lf 3318163) (lf 1062968266563715152) (lf 1543675923)) (node (lf 101716973740181) (lf 756691603112132638) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 137998642053140) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 1107962482066587660) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 237595) (lf 89620801896478) (lf 237595) (lf 237595)) (node (lf 516157) (lf 9298167911833444024360) (lf 516157) (lf 516157)) (node (lf 5973401685) (lf 138001997496390) (lf 5973401685) (lf 5973401685)) (node (lf 8523800663) (lf 8560036929110215540756) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 8707610890496253411364) (lf 1409392645)) (node (lf 31338833174537) (lf 117656200593475) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670170696942895236) (lf 8265105215404137693238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843877) (lf 7231871349203642138632) (lf 843877) (lf 843877))) (node (node (lf 13624500363) (lf 3359035) (lf 9076689898154307928120) (lf 13624500363)) (node (lf 61027123585063) (lf 112158642372624) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928820162573) (lf 1130480481410842632) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 9076464693983683182604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626131) (lf 3309933) (lf 9076897081329353392216) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 1080950779504230430) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530437) (lf 137998776270870) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040943791) (lf 7305586271203111387150) (lf 16040943791) (lf 16040943791))) (node (node (lf 12684861581) (lf 1008900885470511148) (lf 12684861581) (lf 12684861581)) (node (lf 1466539) (lf 1080958476085624876) (lf 1466539) (lf 1466539)) (node (lf 119311374647496) (lf 1130534362850115672) (lf 119311374647496) (lf 119311374647496)) (node (lf 974965) (lf 891794095449096212) (lf 974965) (lf 974965)))) (node (node (node (lf 7231862348606289805445) (lf 3162391) (lf 9002893903664964468772) (lf 7231862348606289805445)) (node (lf 128105521160359) (lf 85770362912784) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 963886874261880896) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 882780299124572168) (lf 1990891) (lf 1990891))) (node (node (lf 112711552966797) (lf 3162439) (lf 8707755023276515573828) (lf 112711552966797)) (node (lf 131403384938639) (lf 783712105525526556) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062962225558880396) (lf 1130537656016338952) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080992019110232232) (lf 7969732107153134878732) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3691241495) (lf 3473789) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091751) (lf 810740296198815784) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 1130522264732368932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194345) (lf 7969822180245194080270) (lf 16175194345) (lf 16175194345))) (node (node (lf 1294492) (lf 109962102112320) (lf 1294492) (lf 1294492)) (node (lf 8389107757) (lf 900815587818078254) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 1130538762775740532) (lf 1827019) (lf 1827019)) (node (lf 860217) (lf 6125057705276382412822) (lf 860217) (lf 860217)))) (node (node (node (lf 10134610055) (lf 3440927) (lf 9002983975657512042532) (lf 10134610055)) (node (lf 7181017131) (lf 94562295316496) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 9298077857433082495048) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 1107960283043332104) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222795) (lf 3342673) (lf 9076861041537218084932) (lf 11745222795)) (node (lf 16308936883) (lf 1134992876326354972) (lf 16308936883) (lf 16308936883)) (node (lf 1071978770662473870) (lf 1130533258238197772) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68726792233005) (lf 9076626823570268815372) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851398) (lf 89620667170844) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825655861) (lf 1134999473396121640) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 1130522266074546232) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 6051207677487115059220) (lf 7852433461) (lf 7852433461))) (node (node (lf 88253503491431971867082756) (lf 131948912074816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 900818886352961588) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 8559928836122088685576) (lf 8389369933) (lf 8389369933)) (node (lf 1139548160517701820) (lf 7305739397988488773654) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 8707908120375079010326) (lf 1597575)) (node (lf 127005875314855) (lf 1080976073842098252) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943860034904130) (lf 900819985864589366) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321431) (lf 8559964864919107715080) (lf 15101321431) (lf 15101321431))) (node (node (lf 900812293645844612) (lf 3522861) (lf 8781695105466144456742) (lf 900812293645844612)) (node (lf 11611185293) (lf 112155286831120) (lf 11611185293) (lf 11611185293)) (node (lf 1044945627757707400) (lf 8265105231896812109908) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986798631) (lf 8781289767206029213708) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 3162467) (lf 1071984262045827152) (lf 12013723795)) (node (lf 134702322573461) (lf 6641611579735509680158) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 1130533258775068692) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 8707908114877520871436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1286299) (lf 918826688060915747) (lf 1286299) (lf 1286299)) (node (lf 516139) (lf 7895990184446622285868) (lf 516139) (lf 516139)) (node (lf 729175) (lf 1130537660177088582) (lf 729175) (lf 729175)) (node (lf 69826975260727) (lf 7969822183543728963604) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630683653) (lf 3358987) (lf 7305739405685070168100) (lf 4630683653)) (node (lf 57728185999397) (lf 131949851967555) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027664485213765386246) (lf 954873077803057216) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 827427) (lf 8707610875103090622472) (lf 827427) (lf 827427))) (node (node (lf 24740957921293) (lf 3375425) (lf 1098979471933440056) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 117656200593424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827885064449117683724) (lf 1130493675550572552) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584161833) (lf 7231799293808627335180) (lf 7584161833) (lf 7584161833))) (node (node (lf 117108525670533) (lf 3309935) (lf 9076870068527682142312) (lf 117108525670533)) (node (lf 1499191) (lf 900806795349000222) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 1130538756467507222) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 6789140487533087719438) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551816850382935736334) (lf 900827139535339566) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056363) (lf 900814491930394668) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 1130534363923857512) (lf 761939) (lf 761939)) (node (lf 974953) (lf 1044916484390387732) (lf 974953) (lf 974953)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 8560181053094384680996) (lf 2617319431)) (node (lf 15637749925) (lf 900806791724777488) (lf 15637749925) (lf 15637749925)) (node (lf 40136939708425) (lf 116556688949312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 9002893888271801679880) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453707914) (lf 3293511) (lf 1044942872669454404) (lf 918828892453707914)) (node (lf 16174669997) (lf 7896017197248293535772) (lf 16174669997) (lf 16174669997)) (node (lf 16040681671) (lf 1130484879725854732) (lf 16040681671) (lf 16040681671)) (node (lf 15906726091) (lf 9002749775282748817420) (lf 15906726091) (lf 15906726091))) (node (node (lf 84023517546408279781031942) (lf 3383707) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 819747495453573160) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 1130537657895387172) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 882783597659455502) (lf 7986913395) (lf 7986913395))) (node (node (lf 1835166) (lf 112155286855744) (lf 1835166) (lf 1835166)) (node (lf 16980091061) (lf 1080959575597252654) (lf 16980091061) (lf 16980091061)) (node (lf 2056403) (lf 6124949611188743929864) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 738672807629848598) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355901063) (lf 3178789) (lf 9003056033251550101540) (lf 13355901063)) (node (lf 11745452171) (lf 918829986595848208) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 954873080621727816) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241445) (lf 8707908112678497615880) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745353871) (lf 3473749) (lf 1098987168514834502) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 7822338307344378200092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 1130493675953225742) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091627) (lf 8560172032700990390284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5972877333) (lf 918823944650850332) (lf 5972877333) (lf 5972877333)) (node (lf 4362543157) (lf 7896107275837910876200) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164759) (lf 1130537659237564472) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706483601589) (lf 7969669061156398088212) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99517413531813) (lf 138551552344128) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 1008905279020466228) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 5534689829625983565832) (lf 15101305037) (lf 15101305037)) (node (lf 1040509) (lf 8707691947592964833302) (lf 1040509) (lf 1040509)))))) (node (node (node (node (node (lf 155653) (lf 1040449) (lf 8707745990788493377558) (lf 155653)) (node (lf 8412526040113757855906) (lf 918844280247222339) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 9298059832039456702516) (lf 565315) (lf 565315)) (node (lf 14832803997) (lf 666607517010395144) (lf 14832803997) (lf 14832803997))) (node (node (lf 2751537159) (lf 3227943) (lf 7969822193439333613606) (lf 2751537159)) (node (lf 59926403915789) (lf 900818886352863248) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 1080973870188331080) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 9003074032256896827400) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361882121) (lf 3490135) (lf 9076770970644182138950) (lf 44531361882121)) (node (lf 64325255864341) (lf 8855392004271011168284) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396644407632368042000) (lf 1130531059349127182) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104396091621) (lf 8560181039900245147660) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5972860937) (lf 89620667678748) (lf 5972860937) (lf 5972860937)) (node (lf 532537) (lf 7896125290236420390952) (lf 532537) (lf 532537)) (node (lf 9076798002144061571222) (lf 138001863278660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980628) (lf 7231862348601457147924) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1597587) (lf 3293443) (lf 9076897045045469675542) (lf 1597587)) (node (lf 8486285992611741450374) (lf 112163273293900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 1080963973643763766) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826975) (lf 7231862342004387381256) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3424565) (lf 8560172056890246201400) (lf 1006739467)) (node (lf 103915460010125) (lf 138546787123216) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772262603) (lf 1008923972731666518) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 6124985642184786214924) (lf 15638257831) (lf 15638257831))) (node (node (lf 1946329107) (lf 3178857) (lf 1108015258624950352) (lf 1946329107)) (node (lf 134702591025317) (lf 9297978755151535980574) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 1130493676490096662) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503521126143666995246) (lf 9076897039547911536652) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10478020865789331144716) (lf 92369916510248) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548467) (lf 819749694476828716) (lf 1548467) (lf 1548467)) (node (lf 729161) (lf 138004547862608) (lf 729161) (lf 729161)) (node (lf 135805189939383) (lf 9076626827968315326484) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 8781478931584518651940) (lf 13221568645)) (node (lf 11342766245) (lf 756690501989793808) (lf 11342766245) (lf 11342766245)) (node (lf 15503794375) (lf 109959619084352) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 828737103596027912) (lf 1990885) (lf 1990885))) (node (node (lf 81000833945388945089052676) (lf 3522881) (lf 9003056044246666379320) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 7527028272577902870556) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 85221278613512) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 9002686724887965515788) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 954862087519248530) (lf 3309943) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65424633159703) (lf 954849990877544478) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 882795697320525860) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211025) (lf 8560027918612425900046) (lf 7584211025) (lf 7584211025))) (node (node (lf 12819095703) (lf 900827139937992756) (lf 12819095703) (lf 12819095703)) (node (lf 4362575917) (lf 8265105209906579554348) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608356753915930) (lf 1130537662727225452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986683961) (lf 8707908119275567382548) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 2617434119) (lf 3391773) (lf 1062939679261327396) (lf 2617434119)) (node (lf 15637881001) (lf 92363272028176) (lf 15637881001) (lf 15637881001)) (node (lf 48933166964745) (lf 1080987063388209216) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258181) (lf 8707754990291166740488) (lf 7047258181) (lf 7047258181))) (node (node (lf 17043571204103) (lf 3539273) (lf 8707836088069808390212) (lf 17043571204103)) (node (lf 16107552940) (lf 819740902544556060) (lf 16107552940) (lf 16107552940)) (node (lf 16040648847) (lf 828739305504964620) (lf 16040648847) (lf 16040648847)) (node (lf 9224444023324234301610) (lf 7305739392490930634764) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118208171532423) (lf 4496818192) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 819747499614322728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 1130531060959739942) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880243) (lf 1098956382189256718) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351843) (lf 117658683621440) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 918829989951537198) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 7969624018563054534664) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 9002749780780306956310) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138821) (lf 1024097) (lf 8707754997987748134934) (lf 1138821)) (node (lf 1368103) (lf 109959619084355) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 9298077846437966217268) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 6051207670890045292552) (lf 1826911) (lf 1826911))) (node (node (lf 4899086345) (lf 3506473) (lf 8560172046994641551398) (lf 4899086345)) (node (lf 11068532865973856010252) (lf 98964502642704) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147913) (lf 954875279644983372) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 5534662810227242549260) (lf 7986815079) (lf 7986815079))) (node (node (lf 1225023080250851336) (lf 3440987) (lf 9076861042636729712710) (lf 1225023080250851336)) (node (lf 93091568025198314593337364) (lf 1008892086894460956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1130493676355878932) (lf 1728595) (lf 1728595)) (node (lf 139104396091565) (lf 972854491232206860) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1261056277933637652) (lf 900809546275553310) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 101717040857256) (lf 8855392010868080934952) (lf 101717040857256) (lf 101717040857256)) (node (lf 1777753) (lf 1130534361507938372) (lf 1777753) (lf 1777753)) (node (lf 1135041811574325428) (lf 8560027921910960783380) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 747687703466000420) (lf 1409359877)) (node (lf 31338833174565) (lf 116556688949315) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 9298077847537477845046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321433) (lf 9002749773083725561864) (lf 15101321433) (lf 15101321433))) (node (node (lf 13624254603) (lf 3408183) (lf 891813886658396216) (lf 13624254603)) (node (lf 25841409253391) (lf 1135017065582231568) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 1080987064327864416) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 8559955859918876213260) (lf 16577781959) (lf 16577781959))) (node (node (lf 5704425477) (lf 3342697) (lf 9003056061838852423768) (lf 5704425477)) (node (lf 134702322458773) (lf 954849988058808350) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 882787998591647766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194343) (lf 6051207674188580175886) (lf 16175194343) (lf 16175194343))) (node (node (lf 85837127663780156267462668) (lf 94562496806956) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 954857684640202796) (lf 1564851) (lf 1564851)) (node (lf 123709622493385) (lf 138005219033168) (lf 123709622493385) (lf 123709622493385)) (node (lf 1112522164304265398) (lf 8560172037099036901396) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074183301) (lf 3408145) (lf 882795692287361060) (lf 11074183301)) (node (lf 11342766217) (lf 85766202163216) (lf 11342766217) (lf 11342766217)) (node (lf 14430036103) (lf 1080976068271767616) (lf 14430036103) (lf 14430036103)) (node (lf 1990887) (lf 9002839845076273135624) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 3227973) (lf 891820483728162884) (lf 95118293049477)) (node (lf 16040452239) (lf 9297933718055750565916) (lf 16040452239) (lf 16040452239)) (node (lf 130305886822541) (lf 1130531058946473992) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461640) (lf 7231862344203410636812) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 1134993975972691998) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 90170356006948) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584161873) (lf 9076536752677232869390) (lf 7584161873) (lf 7584161873))) (node (node (lf 105014031999119) (lf 1008906383028650038) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074909) (lf 1135001672554086444) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 1130538762238869612) (lf 2056413) (lf 2056413)) (node (lf 7852597337) (lf 9076861015148939018260) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 8560262117887677497380) (lf 10134560903)) (node (lf 1400875) (lf 92367432777744) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 131949851967552) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 1044909887320621064) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448981879765196806) (lf 3178833) (lf 8781695121958818873412) (lf 9961448981879765196806)) (node (lf 3557187603) (lf 963856087936139292) (lf 3557187603) (lf 3557187603)) (node (lf 130855441318030) (lf 85221547048972) (lf 130855441318030) (lf 130855441318030)) (node (lf 68726792478765) (lf 8707691942095406694412) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 963857191810515078) (lf 10939777040) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653868811560468630) (lf 963862685005905960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 1130512370469748792) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566579) (lf 9076770939857856561166) (lf 8389566579) (lf 8389566579))) (node (node (lf 1351717) (lf 123151745310784) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 1008901982499110958) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 6051171642093026263048) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703836) (lf 8560036930209727168534) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138823) (lf 925761) (lf 1062931982679932950) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 954875276826345539) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 1008905281033994292) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 7305586267904576503816) (lf 8523604055) (lf 8523604055))) (node (node (lf 110512261111941) (lf 3440941) (lf 1071947978161913894) (lf 110512261111941)) (node (lf 95119232770189) (lf 963870381587218448) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 9298239989218691383372) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927751) (lf 7231763265011608305676) (lf 7449927751) (lf 7449927751))) (node (node (lf 10134659219) (lf 3408225) (lf 1098997064119550032) (lf 10134659219)) (node (lf 134702591025331) (lf 756691607272882206) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 1130522263658627092) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 8560262104693537964044) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 253979) (lf 86869874860062) (lf 253979) (lf 253979)) (node (lf 499763) (lf 1008898683964227624) (lf 499763) (lf 499763)) (node (lf 6510288983) (lf 1130531063107223622) (lf 6510288983) (lf 6510288983)) (node (lf 8523800631) (lf 7231952420594004721684) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 9002758795676143108132) (lf 2483134469)) (node (lf 57728185999399) (lf 123153758814275) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172895966150788) (lf 1008906380545622070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876645) (lf 7305658325498614562824) (lf 876645) (lf 876645))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 972878680488017976) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 1135023662652096528) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 1130481580922486792) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 6051207673089068548108) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670547) (lf 3211631) (lf 8781713156148537688168) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 1134993975837982750) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771155) (lf 1130531059885998102) (lf 134704738771155) (lf 134704738771155)) (node (lf 16040911023) (lf 8559964868217642598414) (lf 16040911023) (lf 16040911023))) (node (node (lf 103914386137229) (lf 94568939765804) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466523) (lf 1135001672419377196) (lf 1466523) (lf 1466523)) (node (lf 123159866687688) (lf 1130537661385048152) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986913385) (lf 7969885233938512265236) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1105927) (lf 3277079) (lf 9076680879959936892964) (lf 1105927)) (node (lf 128104447402121) (lf 756691601501437968) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 1008922871206674496) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925315) (lf 7969876220142187741192) (lf 1925315) (lf 1925315))) (node (node (lf 774704907278172292) (lf 3211591) (lf 9002902928456405270596) (lf 774704907278172292)) (node (lf 131404458745999) (lf 810733699129049116) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472097464460) (lf 1107970729612066824) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080992018976014504) (lf 8560027917512914272268) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5838725143) (lf 3506557) (lf 5838725143) (lf 5838725143)) (node (lf 105015777091735) (lf 7379508369780556333096) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 1044925283906158628) (lf 1761367) (lf 1761367)) (node (lf 16175177961) (lf 8560117990604973473806) (lf 16175177961) (lf 16175177961))) (node (node (lf 15033680028) (lf 109955995164736) (lf 15033680028) (lf 15033680028)) (node (lf 8389107741) (lf 918829986595995694) (lf 8389107741) (lf 8389107741)) (node (lf 2056415) (lf 5460866824533992112136) (lf 2056415) (lf 2056415)) (node (lf 729145) (lf 6789140491931134230550) (lf 729145) (lf 729145)))) (node (node (node (lf 11208351879) (lf 3473695) (lf 9076770951952484466724) (lf 11208351879)) (node (lf 11745468587) (lf 1135001672419213328) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 918844283602698312) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906709733) (lf 8560262102494514708488) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911367) (lf 3375445) (lf 972886377069412422) (lf 96217938911367)) (node (lf 12282388627) (lf 85770363207708) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 1130537656284774412) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630988) (lf 7305793435686459179020) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7896026205551422750854) (lf 85766403784732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 92367432974376) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1130531062167699512) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329169461) (lf 6789077440436839301140) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274378863047984037892) (lf 131954482479168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 918833285130879028) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 8707502788712033533960) (lf 6241755165) (lf 6241755165)) (node (lf 9335178535360133824700) (lf 828744800177422358) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 9003056025554968707094) (lf 1204363)) (node (lf 127005875364007) (lf 1135019264605519939) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 918834384642506806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843423) (lf 8707538817509052563464) (lf 1843423) (lf 1843423))) (node (node (lf 900812293645844612) (lf 3359023) (lf 9003056034351061729318) (lf 900812293645844612)) (node (lf 15906218149) (lf 116553870213136) (lf 15906218149) (lf 15906218149)) (node (lf 1044953874296258696) (lf 963886876946251860) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 6912794663) (lf 9002650696090946486284) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 3195235) (lf 1099005860212703312) (lf 14161207443)) (node (lf 103916265447589) (lf 783713205037154334) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 1130534358286712852) (lf 16309182611) (lf 16309182611)) (node (lf 9298226494919463764140) (lf 8781695091172493295628) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302683) (lf 918841537642201128) (lf 1302683) (lf 1302683)) (node (lf 1007679) (lf 810742495222071340) (lf 1007679) (lf 1007679)) (node (lf 5973385289) (lf 1130538759688732742) (lf 5973385289) (lf 5973385289)) (node (lf 65428660084791) (lf 8560117993903508357140) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 828752496758816804) (lf 4630814725)) (node (lf 57727112224777) (lf 131954482593904) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736542807803314182) (lf 963880277192015936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843843) (lf 8781397851398063046664) (lf 843843) (lf 843843))) (node (node (lf 42333143965709) (lf 3408193) (lf 1107986671322398776) (lf 42333143965709)) (node (lf 11142328850567594819598) (lf 123153758814224) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947084) (lf 1130494775062216712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 7305586270103599759372) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117110136348821) (lf 3342703) (lf 9076897090125446414440) (lf 117110136348821)) (node (lf 31339772796967) (lf 7896125284738862252062) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007239381) (lf 747687708499165220) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584211053) (lf 7231862345302922264590) (lf 7584211053) (lf 7584211053))) (node (node (lf 10551960965571011592206) (lf 1008901984982138926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056347) (lf 7822338316140471222316) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 1130537662458789992) (lf 761931) (lf 761931)) (node (lf 974937) (lf 1062930883168305172) (lf 974937) (lf 974937)))) (node (node (node (lf 4764803079) (lf 3473689) (lf 8707755005684329529380) (lf 4764803079)) (node (lf 101716168319113) (lf 1134993975837704208) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852103) (lf 1008923970718318656) (lf 48933703852103) (lf 48933703852103)) (node (lf 8929278100447367282850) (lf 9076680864566774104072) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046286980775231620) (lf 3342663) (lf 1062957271447371844) (lf 7527046286980775231620)) (node (lf 16174669993) (lf 9297969746852769595420) (lf 16174669993) (lf 16174669993)) (node (lf 13624729743) (lf 738675560435449868) (lf 13624729743) (lf 13624729743)) (node (lf 15906726059) (lf 9076536751577721241612) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488019) (lf 3506559) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 7379517376979811090472) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1130504672680280102) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 8560172033800502018062) (lf 16577896691) (lf 16577896691))) (node (node (lf 1835164) (lf 112163272884288) (lf 1835164) (lf 1835164)) (node (lf 12684992669) (lf 1135002771931004974) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 6789032397843495747592) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 7969732112650693017622) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 9076843009546522525732) (lf 13356032135)) (node (lf 15772016811) (lf 954858784151683088) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485877828) (lf 8265105225299742343240) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 8781695088973470040072) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 3539285) (lf 1107994367903793222) (lf 783713206178758790)) (node (lf 1482805) (lf 7896125283639350624284) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 1130494775464869902) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057873101) (lf 9002893890470824935436) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3825393673) (lf 918820090991370268) (lf 3825393673) (lf 3825393673)) (node (lf 3825639465) (lf 8265042157312772997160) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 1107986671322202139) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461525) (lf 8707538824106122330132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99517145063557) (lf 10939777088) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 1080962874132135988) (lf 12819292319) (lf 12819292319)) (node (lf 16980386013) (lf 6051198663690790535176) (lf 16980386013) (lf 16980386013)) (node (lf 8523849825) (lf 9076626829067826954262) (lf 8523849825) (lf 8523849825)))))) (node (node (node (node (node (lf 155659) (lf 8523751521) (lf 9076680872263355498518) (lf 155659)) (node (lf 8412490009117514285188) (lf 918844288233209928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 900818889976905780) (lf 581699) (lf 581699)) (node (lf 16980353229) (lf 7969660047360073564168) (lf 16980353229) (lf 16980353229))) (node (node (lf 1140924421) (lf 3260711) (lf 8560118003799113007142) (lf 1140924421)) (node (lf 11068316684945203691532) (lf 918833285130780688) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 110514274869385) (lf 1135017065716875336) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 9076861008551869251592) (lf 15369543845) (lf 15369543845))) (node (node (lf 1224988445433233416) (lf 3539287) (lf 8707908146763358076998) (lf 1224988445433233416)) (node (lf 64324987297813) (lf 9298113862040845713436) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716465226405969936) (lf 1130533258372415502) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057823949) (lf 8707754992490189996044) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5973155861) (lf 85770363232284) (lf 5973155861) (lf 5973155861)) (node (lf 466985) (lf 8855355982071061905448) (lf 466985) (lf 466985)) (node (lf 9076770979996205891734) (lf 1130522266879852612) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513980596) (lf 7305649324896429572116) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 6789149506826970382372) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 963886874261880899) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713432342661) (lf 1135007169977516086) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 738665111048454152) (lf 1843297) (lf 1843297))) (node (node (lf 80396297311661228071944203) (lf 3506485) (lf 8707746009480191049784) (lf 80396297311661228071944203)) (node (lf 130303739076749) (lf 8456241168) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 9298239994716249522262) (lf 1925323) (lf 1925323)) (node (lf 16577847527) (lf 6789068428839538032652) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801122323) (lf 3211625) (lf 1108016358136594512) (lf 46732801122323)) (node (lf 134702591025301) (lf 819742002056183838) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1130494776001740822) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503584176538450182190) (lf 5534689832924518449166) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10478164980977407000588) (lf 107213659029544) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548459) (lf 7527091331768779194412) (lf 1548459) (lf 1548459)) (node (lf 123709622509781) (lf 138004682096720) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805928259798) (lf 7305793440084505690132) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 9002839860469435924516) (lf 10000375941)) (node (lf 101716168335525) (lf 783712100156669968) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512007) (lf 954875276826345536) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 7969822176946659196936) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017453136196747268) (lf 3547567) (lf 9076843020541638803512) (lf 81000834017453136196747268)) (node (lf 11745419407) (lf 6715389547731715719196) (lf 11745419407) (lf 11745419407)) (node (lf 130305886871693) (lf 137997836746760) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789388457) (lf 9076473701182937939980) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 954862087049461892) (lf 3424633) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 963857190132301854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 1130511269615927332) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584194665) (lf 8707601871202370748430) (lf 7584194665) (lf 7584194665))) (node (node (lf 14966579351) (lf 1008905283517022260) (lf 14966579351) (lf 14966579351)) (node (lf 4362575901) (lf 963864886713696300) (lf 4362575901) (lf 4362575901)) (node (lf 1827037) (lf 1108015258624950299) (lf 1827037) (lf 1827037)) (node (lf 958569) (lf 8781695095570539806740) (lf 958569) (lf 958569)))) (node (node (node (lf 4764917767) (lf 3440925) (lf 1071946878650286116) (lf 4764917767)) (node (lf 15637749897) (lf 900812289282998288) (lf 15637749897) (lf 15637749897)) (node (lf 57729259986953) (lf 1135030259721961536) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 9002902895471056437256) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603766799) (lf 3391821) (lf 9002983993249698086980) (lf 25840603766799)) (node (lf 16107552936) (lf 900805692213428252) (lf 16107552936) (lf 16107552936)) (node (lf 16040845455) (lf 1130504670935449612) (lf 16040845455) (lf 16040845455)) (node (lf 1941613) (lf 828739302619283468) (lf 1941613) (lf 1941613))) (node (node (lf 118209782210711) (lf 13086752784) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 900812289283194920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 1130533259983028262) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16309182643) (lf 1107963581578215438) (lf 16309182643) (lf 16309182643))) (node (node (lf 1368227) (lf 117653516083264) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 7896161322331974303790) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 8559919828922833928200) (lf 6510321749) (lf 6510321749)) (node (lf 8389566573) (lf 9076536757075279380502) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1204357) (lf 1024065) (lf 9002902903167637831702) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 109964250038344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 918833288486420532) (lf 1630403) (lf 1630403)) (node (lf 6510338135) (lf 6124994647185017716744) (lf 6510338135) (lf 6510338135))) (node (node (lf 4899282953) (lf 3522857) (lf 9076680881059448520742) (lf 4899282953)) (node (lf 11611234469) (lf 100059853537296) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906181) (lf 8265105227498765598796) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 6051171644292049518604) (lf 7047274567) (lf 7047274567))) (node (node (lf 1225023080250834952) (lf 3490139) (lf 9076897071433748742214) (lf 1225023080250834952)) (node (lf 93091568025198314593222676) (lf 1080949680932519964) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167571) (lf 1130504671472320532) (lf 5839167571) (lf 5839167571)) (node (lf 132507057627309) (lf 1044912086343876620) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1261056277933637640) (lf 918821190502998046) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12416630952) (lf 9298113868637915480104) (lf 12416630952) (lf 12416630952)) (node (lf 48934106603593) (lf 1130537660042870852) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 8707601874500905631764) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 7969741127546529169444) (lf 2483101701)) (node (lf 22542605918217) (lf 1080981565829988419) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 918834387998048310) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305049) (lf 9076536749378697986056) (lf 15101305049) (lf 15101305049))) (node (node (lf 11476787339) (lf 3424567) (lf 8560181064089500958776) (lf 11476787339)) (node (lf 61026049810471) (lf 109959619084304) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 1135030259856408672) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 8781316788803793485836) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704687637) (lf 3195245) (lf 9076843038133824847960) (lf 5704687637)) (node (lf 6936804533563976614036) (lf 963857187447767070) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 1130511268676403222) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192058031) (lf 6789077437138304417806) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312397) (lf 900827139401121836) (lf 10537312397) (lf 10537312397)) (node (lf 1564843) (lf 963864884029161516) (lf 1564843) (lf 1564843)) (node (lf 1008925627905638600) (lf 1130531064315183192) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 135805122822326) (lf 8707745989688981749780) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 7969876235535350530084) (lf 13221666949)) (node (lf 15637749927) (lf 954848888546885648) (lf 15637749927) (lf 15637749927)) (node (lf 15503777927) (lf 1135019264605519936) (lf 15503777927) (lf 15503777927)) (node (lf 1892547) (lf 9076626821371245559816) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093893) (lf 3293509) (lf 7969885260326791331908) (lf 112710479093893)) (node (lf 96218744414351) (lf 774704906270769180) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464516) (lf 1130533257969762312) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080992019110461608) (lf 7305649320498383061004) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2080563219) (lf 3219847) (lf 2080563219) (lf 2080563219)) (node (lf 101717107957911) (lf 7379472340983537303592) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 137999715794980) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 8560036925811680657422) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191210140077751713934) (lf 100066497904694) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 819750793988456494) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 1130537662861443182) (lf 1810587) (lf 1810587)) (node (lf 7852597305) (lf 9076870022348193775636) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 8707836070477622345764) (lf 11208302727)) (node (lf 3154485291) (lf 783720896249823248) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 138546921832512) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 1062924286098538504) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 3211601) (lf 9003056050843736145988) (lf 96217938911371)) (node (lf 12282405043) (lf 1008892084880932892) (lf 12282405043) (lf 12282405043)) (node (lf 130856783528078) (lf 137998105182220) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727060930637) (lf 8781478918390379118604) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963870386419851410) (lf 8456265744) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1515577) (lf 1008898681950699560) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 101165472284728) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566549) (lf 8707908115977032499214) (lf 8389566549) (lf 8389566549))) (node (node (lf 29140078370853) (lf 123158389325888) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 1135002772065714222) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 6124958618387998687240) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703804) (lf 9076545764274534137878) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1204359) (lf 794689) (lf 1098960780235767830) (lf 1204359)) (node (lf 100617059377319) (lf 963882476215304259) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 1080962875072053300) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 675614716265152520) (lf 6376054815) (lf 6376054815))) (node (node (lf 92368171745412) (lf 3457325) (lf 1107976775717748774) (lf 92368171745412)) (node (lf 130303739125901) (lf 100064014286864) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874296258756) (lf 1080976069211586636) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449927719) (lf 639588118269378572) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 3473761) (lf 1108004263508508752) (lf 12013707411)) (node (lf 99517816152213) (lf 774706001621647390) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1044920335634071572) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167116) (lf 8707836057283482812428) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 221203) (lf 92369916002344) (lf 221203) (lf 221203)) (node (lf 499755) (lf 1080956278002286632) (lf 499755) (lf 499755)) (node (lf 5973401673) (lf 1130533262130511942) (lf 5973401673) (lf 5973401673)) (node (lf 7986798679) (lf 7305739396888977145876) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 9076545771971115532324) (lf 4630618117)) (node (lf 57727112241161) (lf 123158389571680) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 1135007170112225334) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 747672310303211528) (lf 942181) (lf 942181))) (node (node (lf 1155085) (lf 3522875) (lf 1044936275599687736) (lf 1155085)) (node (lf 11142112669538808283150) (lf 116556688949264) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947140) (lf 1130484879457419272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047258153) (lf 6124994649384040972300) (lf 7047258153) (lf 7047258153))) (node (node (lf 117110136283283) (lf 3244399) (lf 9003074085033454960744) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 86869874835486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530389) (lf 1130533258909286422) (lf 119311307530389) (lf 119311307530389)) (node (lf 1080995317913796782) (lf 9076473702282449567758) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 8117414155484147122316) (lf 95668450885678) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056371) (lf 94566456229932) (lf 2056371) (lf 2056371)) (node (lf 123159866671304) (lf 1130538760896692312) (lf 123159866671304) (lf 123159866671304)) (node (lf 7986913369) (lf 8560181044298291658772) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 891802891542118436) (lf 1006706695)) (node (lf 12416524453) (lf 819741997224149008) (lf 12416524453) (lf 12416524453)) (node (lf 48933166964805) (lf 1080980466318344256) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925283) (lf 8560172030501967134728) (lf 1925283) (lf 1925283))) (node (node (lf 918820095354028164) (lf 3227975) (lf 9076689904751377694788) (lf 918820095354028164)) (node (lf 8781505959233624260750) (lf 7379508363183486566428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 1130538755527983112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 8707601870102859120652) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838921751) (lf 3539325) (lf 5838921751) (lf 5838921751)) (node (lf 135802505339063) (lf 7527082322370501181480) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254343) (lf 1130531060825522212) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507124990184) (lf 9002839848374808018958) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 15033680028) (lf 109964249595968) (lf 15033680028) (lf 15033680028)) (node (lf 12685058221) (lf 963865983540789294) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 5534653800828964536328) (lf 1826971) (lf 1826971)) (node (lf 7047159865) (lf 7231862349700968775702) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 8707908128071660404772) (lf 13355835527)) (node (lf 11611234443) (lf 94566456066064) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 8265096218100487585864) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443580645) (lf 8707836055084459556872) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480967) (lf 3391829) (lf 1044943972181082182) (lf 10671480967)) (node (lf 16308953267) (lf 7822320292945868685340) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 1130538755796418572) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824881924623630630956) (lf 882782498147827724) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1543675913) (lf 107212853215260) (lf 1543675913) (lf 1543675913)) (node (lf 466999) (lf 7527172394363048755240) (lf 466999) (lf 466999)) (node (lf 135804250415255) (lf 1130533261190987832) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576213) (lf 7231799298206673846292) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88255274414891845003001860) (lf 138549404860480) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 954862082686713908) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 9002650693891923230728) (lf 8389369885) (lf 8389369885)) (node (lf 8523800687) (lf 7969822184643240591382) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1335435) (lf 3195139) (lf 9076843001849941131286) (lf 1335435)) (node (lf 127005875298439) (lf 1135019269370642508) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 954863182198341686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321375) (lf 9076473698983914684424) (lf 15101321375) (lf 15101321375))) (node (node (lf 109962438189190) (lf 3457327) (lf 9076861025044543668262) (lf 109962438189190)) (node (lf 12684992653) (lf 117653516058640) (lf 12684992653) (lf 12684992653)) (node (lf 1044953874296242312) (lf 1008922873220038740) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040927463) (lf 9076437672385918910476) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161436819) (lf 3228003) (lf 1108013059601662032) (lf 14161436819)) (node (lf 103916265447573) (lf 810734798640676894) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929188018558074372242) (lf 1130537656821645332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1957999) (lf 9003056020057410568204) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 954870334661230632) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 7527082324569524437036) (lf 417835) (lf 417835)) (node (lf 729173) (lf 138003205521488) (lf 729173) (lf 729173)) (node (lf 69826975031351) (lf 8707691946493453205524) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 7969822192339821985828) (lf 9463472261)) (node (lf 57728185999369) (lf 138549404876924) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 1008916274136809536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 9002758780282980319240) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217707533) (lf 3440961) (lf 8560262128882793775160) (lf 42334217707533)) (node (lf 11745452199) (lf 131949851967504) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939107644646129676) (lf 1130504670667014152) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404873) (lf 675616915288408076) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117110136283269) (lf 3482023) (lf 9076870070726705397868) (lf 117110136283269)) (node (lf 31339772698647) (lf 9298077834343338311710) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237781) (lf 1130494776941264932) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946257) (lf 7305649321597894688782) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960982613777399830) (lf 95668451393582) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150015983770) (lf 7896125292435443646508) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778323) (lf 1108013062084804712) (lf 778323) (lf 778323)) (node (lf 974905) (lf 1098959680724140052) (lf 974905) (lf 974905)))) (node (node (node (lf 1543626759) (lf 3490073) (lf 8781541981979301953572) (lf 1543626759)) (node (lf 128105521160357) (lf 86869874556944) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 1080981565829988416) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876069) (lf 891787498379329544) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707908) (lf 3408201) (lf 1098986069003206724) (lf 918828892453707908)) (node (lf 16174653609) (lf 810733703289798684) (lf 16174653609) (lf 16174653609)) (node (lf 16040681615) (lf 1130493675819008012) (lf 16040681615) (lf 16040681615)) (node (lf 16040943819) (lf 6789149493632830849036) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532435) (lf 92361661374480) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418967) (lf 7527091329569755938856) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 1130511269750145062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 8707745986390446866446) (lf 16443662547) (lf 16443662547))) (node (node (lf 303139) (lf 116559171977280) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 95665967857710) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 7231754255613330292744) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 8560027923010472411158) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 9076861023945032040484) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 1135002771930857488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135164195684672269221896) (lf 963880279876485192) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 9003056017858387312648) (lf 15906676933) (lf 15906676933))) (node (node (lf 9346855575561) (lf 3359063) (lf 8560262136579375169606) (lf 9346855575561)) (node (lf 29140480991253) (lf 9298077833243826683932) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418129) (lf 1130504671069667342) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057873069) (lf 9076680866765797359628) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5972877321) (lf 954848888547205148) (lf 5972877321) (lf 5972877321)) (node (lf 3825639465) (lf 8855337967672552390696) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 1130538758749208632) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 9076473705580984451092) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229469349) (lf 8456265792) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 1135006070465888308) (lf 12819226783) (lf 12819226783)) (node (lf 15101304989) (lf 6789068426640514777096) (lf 15101304989) (lf 15101304989)) (node (lf 8523849793) (lf 7305793441184017317910) (lf 8523849793) (lf 8523849793)))))))
set_option maxRecDepth 524288 in
private def p35669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5dc0148031255f3e248268543081a19e4956c48f08654aae0e18f40a53b41843ea903d253a40b4352929ea53b418429d929d0faa40f41ae8265071d4aa620381e10d3a084c21f833b0aaa1eb229dd0570d3a0784830805d20d64a5c46d88d31226253444488310426024419d8345030a00a4018924f1fb63e2482681af022a46148e28171038e14ec2c052a791b649dc10852a590724a8e45c88dd23f54a8636b9066a53f46f494ec17f1fb54a6e0c4903ca53306bc02391c4a52f101c34c8557087d4a5616491b4a527098c05052918016006c341854108654a3e0d7928d8016005c2a18142a51749f4944c7c720d14a1e14f8291077d4a161ae85770f554a0e35387c72503464c834527fa2ee235293ec00b002e49ee2a29279864e051a93bc913111149d620f9273a41e2322938c7bb20d549be3298736a4db0a8c26680d88ae315c42b685e2a4d724f43925269a3f2499e8e98924a4cb00c4826848f20c20624931c265207906d614f81b5243149863298784a4bf101433785230841497641c925b917223748fc458983621e3221dc4070875161e2c385d10b1149662928420a4af16dc22185b0a4ab1a0c2a091dca29b10348a65253808e06bc9025251868a48ba927c02f00563b42926c6990aba10fa925c1c7242949264898836a48f01b404e436b8d5a01c4228436986d20eb41b55245807e4822921c6770da1490602f80a5001148fe3c282f30f1148be0f0922ea47b010c038809ca4772214423c941108d48e632c864d246f15d42285235801e002c0b55233801605b2918c65b0c9a0b1c03a8224a45f1a44032821290ab24e442a522d84d20ce624a80a0866b0ce41d28334a2eb01f48ba4ba397262ffc1e98b9c97270f241e183c5174520465c9881110122e625c9cb930ffe2e520b9c03f012e005406c416f82e6005c0b7522b83ca01241015229894613aa3c6c11502811e263c686450f11254e4a98897927e225a913c7710ee63162912c4f109d202c407e489b918e226a911c94d2443234c8fd521f84de0aea90ec6870415486e29d85e2a43302a406a521787f60d8a90ac11502d9484e32092118c861cda496c8b91259483e4a688d323f107d60ef8035050a07d2906c115028d482e05480fca41302a406c47af8eba1e2a3d5c7ab0c9a1eba903c1e704531abc11448b78742231c45b48af929222ba902c0a901ad480e0d0819b01ad480628a8768a3ff0c4c0a0427783d209dc01351e580ba47928fec341042547ee34e91f9880e10f28fbc40700d210fa8fac2ef077d47ce0278142a3e3079c355865ca3df246c41851ed8c3a13aa8f5d1eb15161dbc54451eb8ee21dcc55a51e9929e20ca8f1c91b124947668ec91e30121479e8e988eca3cb101c21e809111a6478e4a68830a3c311e422f8cc2a3bf35ec1808d1e91f3252447c51dd881a12440228432a3b719743f087630bc5476620381e11102234c1098799087d475e34f86ce928f0ddc1c28c1a905320a44a351d5880a107a21cc4070871474e4a688d2a3a3077c0fa51cf80da02628e4c7e123914736202866508d6107a8e5c293077d47263af85e2a38f1e043f851c5822a050a06dc0db001a037a2dec19507e2054c0df44c18efa1ddc32e44bb897616f426051c38c2e06540aa81bd2383158c8d9d16f10e53db630387f2828b1f7c3f887f30eba19f432e4007828a003c0a54005800e001425780c49ed707940218685064a097410440a18142002c04f4f6980da027a410c04f085d207e0048821103d216e4a4885a9ea71ad43588f6923663db47a9857f06c21eb43e7875d1ed546ce35887d70f9a3d647ab857f236546fe33c842ca37b079c1ac8253044d46ee33381f4a37315cc22851b78a72151c2f151b583ce1a941278224a3670d848c951b183b617fc0e951af85ee0efa8d6c60109a946ae1778364a34f070c8d380fca353013c0a351a7803a05b28c7c19b231d469608a81709ed346947b487c31ea546963e287c11ea9468e20681e500a2009a8d0c67f099210b28cfc67f099210d28cec6010bc5466e43e8926a3331a1c0288430a32f244c4675195838605ac00e80fc90fb253c43e51938eba1eb205ac1a10169464616282bf077d463e2f183ab036d46362fd918b894613428c4c6af044d461e0f38228a30b04540b55183894613ba09ac13b026a009a8c0c1e70d6208a2420c941108145fe20f91730de924c64a0893091531d743c2482d905a22a28bec5fd22f70f6c8bcc7df0fe545de4a788caa2eb1ac411351739262250446648ff92b623fa449c951112545c6365849e920b2464482516f9052240a458c905123222c28b6c8a51292219a8b5c8cb129e249a8b4c3ed07ee2f4a8b3c6a10d991b5632087a88da71b4c32086d492ab21ac4aa51658d4e1ea28b1c36d07660b5a8b0c1e903d60efa8afc881129a23228aec7df07be1c543fa514f87ce453a432c8bd10a32544432482b905621428adc30d117a228e4a888a2a2b3104420985e2a2af1644287852ca2ab0bbc13ac27507ae0efa8a9c1930bee06a28a8c51f0bc520be41788ff0ac5453e1758346a29b1a0c219514b90f6246e4a68880918b20b4462481d903a246c31f489f927e227a44ec95b113945260fe826aa28f22ec437c95b10dd21de48c887692b3256c4ac486b905621aa8a2c86512a221328a1c4a709d1) (ReplayFast.packedGroup 6 0x413431c92e90c7a41848ec906b24c6016c911902ca4c74b4c41b89131112488c81682130682498a911c25325354766351840d090a1144974857f1fb605f4931463d890a10342a08433237e012c25184d50bf616da31cc63320ae017431c86a50d4240b4835853b255e476231cc05d20ca19ac826866920d218e4319863d20c2488c41c88b911ba4a5c835920d8eba4832911c091031205fc0c28029249e40f47ed8f89035e0c9c3c6520d8c7218cc41c88371172244c46e8889087e4aa42aa8559241a40b231ec05d255e123c2a08091107222e446e843f0aaa16ca044d0630c7a022433a822b24461a8c972522381124bcc835822b20ae017434c92f50c9a192c352902d046640f43aa922320c24a5c46d891311120e3c0f0833b042a0aac1735223845608cc81e838f0eaa1b4c247904d255e19d4835922325f31ecc834522380ba101c9118d4f1a9a107c21084ab0a421c5c38d878b0fd60a4c1778327077e3e241aa92f782ee3f6a8e5c7170e361fac8e549458d32101c926855d11b61e844898944a5eb19d411592e4a5e719d411586a125cb1d5436741d783ce089a044c08903ae4b94978d06b25df1ef483052e584564184972902d046640f4976c17f1fb64bae1ae838ea5cb1a8c11581e725ca089a974c6a3090a4b9e33c86d0a5cb41841ad929aa543497c83441d781121a8c207822b0912114492185732541052e489893a8113415c02e840720ca08ac39e903d029640b40f0869d03ae1a7c350906720d61b5c044838f25ca418494b818511aa3e244a7891d072218fc193875b20d14b96832869f20ce1b5c350906b0c82193c326869d03c2101c19d91fb11aa236c4a78913125e247446588890c7e08543ad82ab20d24b1c82684210a421e143f282e705c21ce414086f6a58f1d6c8348d4f091e15049638785237e0c847b652e38a960c9c3c541d78456075c96fd061071e05fc0c28fdb1f120d748358391064e4b763db906883af0e3c832814b205a45fc0eb8677254341a43f9c7b320d5075e832814b205a017491190650d9e1d4c83386d7029640b48bf906b0fee1b44247904d255e1a740f0805d080e353c20f8421096a148476892dd1fb64b844a7891d254218fc96f875b258e16c4834816706421e143f9860b03ad4b8646a91faa5bf4194367875320ce1b5c6a792a10c7e1d6c963906906421e142fe87f2a5bb15740bb8f89035e07742d58abaa2ff4abc02e84071a9e35341ae835106ae3f6c0bb8f8907220c9c18f9069077e4ad4768917f0cf2413425a841f2447488c464517f8d9e1b4439c8753091e419c82687e70dae12d48bf52b5808e06bc055829101a94a8632287590d9e18fc3a992a091a706bc0a1414b80ba101c0f386a5237a089c1128fdb06b60d4c835924d11aa253c465814b0f5f05fc830414b880e4abc0bb8f892576052c8268679253d052e6a78d4d083e12ac25a8ed1008e06bc0a5814322aa007406e473da0ae0174203822b046640b40f386a5044a4a5415590670dae1a5421e88db122624ec39e87248c7b418c31e88d3256a41843d792d8a5b71d54351867504ca1b3a96cc7bd20d54b060f0805b23fb1a6c8fe47afa56a41843518675258240b402d92d31066253c4658189207a1ebc826848525594b0635181e725824b5681e825325a30d6c11352c1a56a4b3a95ec4050062108295ac6a3091219d4956c7550d994a9695792ce91a7418c469863ca53f1034956529d8eba4ad2469d0570cea4a7481e88d3205a4a7c0148031005a493c957904d1f12418420684cd086a152c96a529f8d3a4792469c05d080e079c35291bd04a63f6c113835b20d649343de88d320c2253441892b0a53b01743ea9061255e024441c88b911ba4b043ea9061257a4a740be91a583063f6c7c4857723494a761b092c4a41b1eb41b08fda8c7b418c832929d254a418494f902d00b64b4481e92d31066253c465863d25b2121482684050062108420f925f0a4a1ebc29084b520d23e248358ed1064e0d14023920d1fb54b6635192d920d61edc834826524854b663d7904d0cf24b5e13286d0a5ab1f2483447af880a1eba969c6a3081e353c6a6809102fe06140148031249e3f6c7c4904d090a19e4219843108a2144c2a484c50afa178a31ec05b03c220cc41b894f1226232c44482130c7a1a6c34b906b20ce4b4c242904d0f5f00c4210925f0a4a1ebc83483271f114b4e13287530da54a7e83292a520c21a8c969929f20794b4e83292d1a54a4b3e0c49060a59b09f41df52cb8d46103c22887ad090a1d7482692cb20d147a68f488caa59700c492f47af8062108492f852120d219dc3d752a58d46103c24484510aea15cc7ed906b00b24ac441c88371172244c49e8889254a40b4964c1e10d360d1410952a58d46103c24484510ae64a9483552c78eb21d6c83486770f154a960f387bf207a094c11286d305561ce439890670dae1a4c392529da0c6415c94e92a520c54b160be8fdaa55b013c95652b58f1614842a092b4a587078434e8212a58347ec81652bf8d4a46f295ec7bf20d54a9695792a520d61a648f252bb8a42150c95ac42120994a96952902d25674ad47ed92b306b605f481e52b9a55e479295bc951122a18aa959c6a503ce4aca95ac6a503ce0d84959c24f044d4a9602e92af254a0242957c029006200b495752b18122)) (q (ReplayFast.packedGroup 6 0x14ec81e806d1fb64b6424a863984ce028229dd03d20ae389c967903d00aa002c4a2807900e640b47a092af080e060c7c4863901fe4884768894d2532232429d46398d3a08cc0f092af080e024431c8833106e41ac4a789130aee232c444853b258647142d8833b03a205ba29dc53b25754c0631991f8a5ff0cfc96152fd8082026297dc09d00824be60bd8f88a5e7079c8ba51fd80d247f296cc18120c102260448e2720c64bcc13492fb1fb64be424a9061071e0d7496c52fb84d24be424a906125e305ec97852f984d2028297ac40d08654bce81e826701421254830818725e33e24977c041012d4bb6075884711ad4b9635086cea5c317642e98580a4d7232c4a7806925c1496e01f809690a71a74034925a8c7b00fc04c40df929a214a044d063011249ac95c903d0d46037c32f82650c794ac6351865f03ce094c8ba86d106b61224978463b8c7618cc952c33f04254a8e206804b256149ae82b92a320c2062493552a3a54a49ae81e82650116017406f86330c6a0e3c19d926b1da24a8c96fd02d24b64b0a935c26507220e3c177833b00ba353c6a692d31f1205dc7ed835906aa40b494392c305c20ba444582ab0e721d4c45c926b20cd4a9604580df02fa060c7ed8f89022a14ec94c8ed101fe4a8c7a0902d03864a940b6857720d514ee2a185450a76413296dc31f07214b562bb835d02dd4b4e95a81af03a60e441c783fd252f0c7c18983bea3fb4a5c93291fca597011c0d791c503a607742fc81c70c6147f60f091fca54b016c1a092a525854ae60be81891fb648dc83052ab8dae1be2952c88b1172237495252a187ae0e4294dc75320cd493e0d780d6a3ff0e3c8bfc35106ae4a1a39ec33b071d037e045808301be415c8bf906b0e7a40b48ff8ed1249e03fc7a092ab1fb648dc830929b1106253c4658189030a40f47c4826525d20e44826832725414a6e34d81e104224a6c10952ab8d4605fc0be9061207a1224132924325f147fe39e80df20ae45fc6a78d4d255648dc8308189030a40f47c48265008e06bc08a92b5071e0e448ff8355063e0efa955d06b205a3f6c1a2817f02ee05f48308f89207a12240d7826516ba0e440e983fd06260db2954c1af03a548de351840f246d1cf606f90570d46103c39e91bd207a06248309237891248da951c0ff0e4e3d0239ecfdb03ce037c82b86a31a9e35348da824f044e05dc0be8f89207a0d341c8831f23211c9e16391b481bf1c9c39e8029006200b4927904d1f1213340d782a301bd1cf68bf906b00ba4a8c39e52a580ba47ea951c72723b319d435291d88e4f021c832917f20d60174393873da05a49dc7ed81e10d321cf476880ff1e8247ec46d891311124b0c108929b86760aac8ca5277880e0d1492692c324cb49dc46d473da2fe41ac02e9221129a232439e9061252e062446d903d12260994444838f06764b0a39ec05d080e4a8c81e8265071e0cec94d92c28e4f45fc835869900ba46d494a82ab0e7a419c46d86d7122624ec3fb8726a2ff1a848bf86750eaa1b3c132903d254a499482b52a58d4245fc33a87550d9e099481e91d9205a4a940c4817d030641847ed8f8925561a74203805b03c20a8c954821105560b92958c4cd086145fe8bf92b120ad4ace26584c50bc54ac68dc906124ca40f413292eca4cb46e4967517fa56640b4958917f20c2016c0c4903d24ca0e3a8d2c6210bc545fe959902d20ca4ac435091a5207a45fc1c751a5a566469481652ab9da215dc07f92ab24294ac6132903d259e4acc8168265207a46960be81831fb63e242bb91a5242a3b440e180ff1e814696957840700b64aa4961833b067e4692954c883129e232c951c17d03063f6c7c48115008e06bc95d8142a5374a8c44552658d3a101c19d835d25863f6c44585591172237421f52238a4e41a28dcc40f0d4212248dc4945a58a40f239ed29520ce18de34a91f8829706bc02380d68113418c044814b0456197c31b86a30c7b4ba4367904d0eaa19ac83246378e7a052c31e902d0456415c91192f50ca2192c34f9067045608cc81e92230eaa41ac02d87f7071e18ec31b8633067625147ed834f06aa499410a925ba4b6222a931c2c124c549966a78d4d05560ad47a09263077e0a841715263852602bc13f5223a0d6197c6a790650cd219ac834904d24461934977925d881a123c2a0878b237e1e141ed8f6ca4471b4424792ee8e7b052c31e902d046640f4115865f0d424bcc36890650cd6413424792de8c7b052c115865f0d4a1b3c368863d207a46f47ed873d209a19ac97a90648e7b123c3d7463d831241843aa84890e7a419231cc05b0682084c440894d10624a94048453b8cde41a20a5c63d0c6a18cc32f86390a76052c978520d8ec20efa31ec6350c66197c31c853b0296418431d863d205a016c9698833106e253c48988cb1112084c19d92db259640f42bf92c48c7b14ec35181e70c7a4b528ecc24f25c918f631a86330cbe18e429d92cf02971a8c207848908a21b342b985750e721d3c8358fdb20ce016495887f7106e052c391453b8c66415c31e86a50d4240b495c853a8c7b415c8ec863d25e1476682b86390cbe18f483091d9209a4b94206805d0cbe48340488029249e13349328430a41b18cc92e51d980ba00c43378091241a41a231ec633257118e632f863b0c664194334866b20d2) (q (ReplayFast.packedGroup 6 0x488e941807ea37b1ebc81e443d911622e421e515181fe0242831c36120c510f646e843c845301e40f383610451418e03f87cf2501257e34791f8928b1f4403f46358c6a1af248ec1e7123924f60798026926f156421f49358bf6114400b84a30c3a4542496c5430b65248e02d892303ce40b2481c55f0b8a240c4a4890c9247016c02c902d1fb624761ac917491cb4adc47b48e3864e4a22447c68f24d1090e121849b02ee3e24944888d8eba1a0c971424382ee090c7c448398d5e4b423d7c7d300fd108e21185b08e474a1483546938ae649c229dc07f0a8a12063da9068813f027c835424380fe16cc2a29288848320e449686bc813f1eec03fc53b20c6027c351807f08a61a4c7138269248641a4120906104863f6c12987b720d5090e831809f0a761a4c713826900fe114c03888cb04824be48304241848201fc29d8693013e0dbc21b858d0902238c48c888d04850906831807f08a6027c351853b0d26389c1348071248641a41208fdb04a648dc83587b720c10906831807f08a6027c351853b0d26389c134924320d21c8c120806520c601fc229809f0d4614ec3498e2704d21b4433a906525d2413420286450cbe490c83486d300e223948dc89368e471f24830469384820784831809f0d4601fc22986930456490c97486d30da241a482687390cbe191433a8753080a11c4832906720c21a5c36b82e320d61d6c3fb87228d27418c04f86a3081e01fc2298d4f1a9a1ebc7ed807b08a248dc310857920c211c482686790d251ebe4478241068a41ac3d7888f067614ec831809f0d4601fc22985730f5a191496b488f8482016c831809f0d4601fc229888f24864ba436986d120d2413432f86450cea1014238906520c2239612081e120c6027c351875320ce0b8c34b86d720d6084c3ad888b0c7e22e4491488f8a760994831483780f648da29bc5370bc51a4e27881851f1119a627185e284a7103c03d857f08a1090629d836f20c6027c351843700fe114c816807d04a646f47ed86690d26389c120888f118e239497d84808d2719a4047807e8cd319a4713853b20c6027c351807f08a6094c921906900fa079c113835b20d61edc91690608cd3027c03e90630d4614ec03f845304a6490c83481e7044e0d6c835875b044a0aac97486d30da24ac482687390e6219d4202906720ca1a4c36b8725126a253c48e863f011a257a29dc6690a763e24020809f20c601fc229866900e2099c04e453b8a7641840c3903c8a77418c04f866900e246e4835903d0a76418c04f86690d4601fc2298267248519a681e809f1c4e19a4713903d20c64ae404f44f1809e10cc218854909e119a603d92c4813f418c3348e27013e09a439e8836926f0d14835409f813e19a4713806f205a01b47ed903d067e20de82b809f0cd2389c037902d0d3a07840358f4100aa01fc229906304ce1b4c39c87530eaa419c83282b50dae20dc10a4669a0ae01fc22d904d08ca4184334809f20ae01fc22d904d08a61194830929120d21f2c81e44f18946178a276c4ed0ba613c248fc1b902d9027e82b807f08a6418c04f891f20c2119422b8e27209a09a4022809c923f01fc2298669209a116c9498e26908725344214669a0c601fc22982650da61d4c833875520ca1b5c34a8739080e353c20686790da2193435286a124ba40b4835906903c21fdc96386690e4718fc48f8723125f250449b46f7a5ee3e2204fd03d013e1f54830409f80fe114c83186f71c4e099c04f48cb8082027237bd057207a01fc831845b209a0b0c37b48b38a8216ca41bc725111622e449e42c38cf20b0a3f9c1c302d91bde0c18f888a771ee483442c38a864a7a044c95b11660e8203fd063011201fc16180711c4e01ec7ed87af0d46122413286d12486191483487f305c715cc3d342c380e2389c03d894480ff022402a906320ae101c29d807f00da01bc0358fdb205a3d0434e922d20c2156421f88db122622240f08269071e0cec10a82ab056a4a6c173407fa0c60224713853b00fe09941619061030a3e241c892eb064e4b7483542c3a0c6389c95780890a7620dc81690570d3a01fc13280731e82078402a8d4f1a9a0e441c782ef06760d54171831f077e1bdc10a888b1172237431b90670ea60b0c17346f7a0c60aac15a90670d3e1d4c370873685c71a740f084071f120b8c10a88831116253c45c88cb11ba18dc833869f0ea61b3c32f8679209a488c21042e385560ad4833869f0ea61b3c171867707ae0cda03fc837205a389c29d905700aa353c6a68fdb00fe05fc0bb90611f1249f48349305260e022c93b906b07220e3c189831f06760d5c96183bf259e220c17082e7129e0a0414987390ea624bc37b5307a60a389c7ed817f20c214ec0bb8f8924fa41a441b807f20ae40b434e81e1080e01541c8838f06260c7c19d9307087e235446d894f122624bc444821505560b8417382810e721d4c3aa86f7a0ce1bdc83253078a760e3c1c8906920ae353c6a6855d02aa41ac1ab83bf259e0b8414980f720ca1fbc3f38a5ca60b099429d5303a362076c976c61d0c614b660f0833b22fe085415582e08def1b5c33487e70ded4b3e07a82c103a60f641df52bb8eba1e9a911c6790cee488c82648379c4e01e47ed88370f5d48869768636906f01e47ed853b04a605dc7c4927d071e41a41ad87f28a77) (ReplayFast.packedGroup 6 0x6960c981a4834f064c0d3441b880a106a20ec4050839231e1b8914e837f06540df41bd832a06f210ac1e10429083e0f0820e887f101c21f421183c208423fcc7dd0ff111062038440917311bc6a74879918e21e2436c8c710d9218646388609077246441d485f9232217a413c8b9104d212645c8848904b244c41248db9226236a474c93f11d1238649f88e0909f24fc42748a592922292411c95110450e864a883a091cf254447348b592b622d2053c95b014d22ae4ad88aa921724e44a148f1928223c241fc94f107d206e4a6881a8c7f248431f45c592221712484c90d0b8922d648485c49077243c2e24823921617121d0c8b50741029e41d80a68013208c004481b90360022412c8250011209e41380088c6f018c31b518180f648e28aec06d24b541ae03492c286d7103c1b5506983ca4872833c7e1240107d633681f4a0cb01a48fd4f6d8fbe3db2410c40d1041418e20691a0a0af10348cf47f1881a46fa090c19f02411da63f0876884ff07a413f422583ce0892111c1e7044506de0cd81b684170794105420983ca0822102c1e50409081e0f282068443079c110442f881a10ba21ac40d08691b963f186e48fdf1f7c3f847ed8fbe1fba28fc7df0fd91146207845085f707ac17d44138826147a101c1e50405073e0ce81ce8feb1f7c3fa4431881a10c2216c40d08590d8603c836084a71ab4129503d80f24afa816c1e924c51c9e03a87268f5f01f48c04723881a4662190c60722b9090e03180691e71027e1d983af06c901fe03f872320ae027c034902d04861ebc036832106c249c2190c72320ae027c034902d0f5e090c12883212079418628985808e47090c391807e8b130cac2c44f8990862322391cf890e4641827edc25112393e263d7807f0fae1f043e6903d20d641a42bf86ad06ba464a49bc52124f1222e18d83be8f5f090c7ed87af00de24dc81e81791f124bf449b903d1fb6060483082430916222c0339056a09b01bc0f3824d058e08927a0c5cb09dd24de49b90611116090c49b90610f5e09447ed806720ae3b4624580a0926f090c3d7825100de4bc47ed47af9fb640b449b824300ca1eba6a7c03b237935360d78141003a0352445c2430f5f027c03f8723a4e2107e245840f0ae60daa04fc24300fe415c04f841f08c61164830904d24aa41a43e787b50e4640f220fc41f207a01fc04f92710486098c975441f813e01fc82b868f070e0ddc96f832180fe1f5c8319060813f01fc82b82431fb61ebc7c4817b20c24a0403f92711fb61ebc7c48179207a05ec830832104864a4c248904d0076098c1c8838f05de4adc1ab809f083e3d02190c24304c60e4403f83212511107e03f90570d1e101c6a78d4d077e45849319065231249d204fcd4d1a9e3f6c3d78f8902f240f4121826307220e3c1778357258e027c81681e102f641849498491209a00ec95b811300fe415c3478407083e22e4413888b24824b64768441fa0ae101c46e88d10c6e107c8339189254d027e7ed87af1f1205e404f49458372076a3d7c94520c21ebc121903d04c6010403f928b012d4a9603792a4813f40f41218433013d4a8e33f92a2a58f0b9c13a82e8a58b0b9c174915587f6455295cc2fd028d4ade121807f0cc61994834925520994a0622c9281209910ce037825108654ac645c888aa0c71f0c83586af0aee418a94dc23525354abe1ff81daa54f1d4483252a5849a025a94fc263012d4a0692a9288a4d3128c26a51898486353c6a684ab096a46247685267a3c61af292ec0450922491a92cc6d922854626943817286c3079c1b09188a44749a435e521ba4ce1af2713c6210b09090e713807f048608fc81e8237205a08ac04f835b071d24d60f3835b0d5e088a41cc14f01d11bde3128481894613a2113c1e7044e08941a691908867079c41c42439c4e01fc1218473209a103423d906108ce415c2298d4f1a9a12042a1804f104210cc32286410d0641a437b85730f6a41aa37bc9350b5d1206713807f048611cc826840d08f64184233905708a61bdc2ba807b08a21ab483588b309011bde37b8e2691ef254447b51bd880a199492c517584962472432c8650805090e1218937928a4182491c407126d14e629c85e291c7129c38b48cfa392178c08e851e8d2702b4277453b8a92486a121c07f0a761a4c121453b8486389c8de853b00b6248c125902c9103078415a82108a7701fc938853b24ba3f6a390c52708431014210453b813e14ec8168e27237a090c0bb8f890d5a01fc348917509064134202866500621c8435e8925129a220491787c706764a02390c07f0d22078447188cf122624844448211245e0cec3d692230eb2419c390863e91c701fc3e39069064e238a8bac40f00fe4a2c228453b9c4e46f41218d4f1a9a079c03e86b1049645d4112817706b60d348c88f8920d606c429d831f000d4a763a086bc84270784109529b83c21a4495248e380fe4a7433e874720c9090e03f824311c615dc93848e380fe49c47ed8e2720ae01748de807f0d1e101c1218555087e236c4898889253640b40f08213067605dc7c488e30715498e36e9262a537079c125835b0d5e089c1118075059213b221ec407067610f4961528587b60efa941c24b06b20e3a121c09f048649768de835d0f5548de0f08637056a4a9a121d1bd1fb6389c03f86b50485)))) (q (q (ReplayFast.packedGroup 6 0x1613185af012608ac229807f0916121c6a78005022a48540b881b906763d240929027208221147654f49a05e3b4c836884580c21a44542915f042504961158f4d024a04047a441258fae40c476a8061014a00dc0748845108e45dc44291d50c66084a002c0051f124104765928b02022a1446685a311e21412002c405205e3e2c769906d03c201840198101014a2a1446488cd1036210409280049f13061c3eb8f8c9a9f40e482781871f0a045490a817103720cec6a74f4d895e3d263eb8ed49a9f41448148ecd00c21a441098101014a49e26a6c0a5006e3d225f0c6bd24c6198c3eb8f3d1e9649547a145af8b5e0282555d0411d9649cc81c45af849a16ba548c13702412a1601b91ca94b719bc21045af8c7216ba497c21324ca10fa31ac157087d16be31a8f45150a16bc0508f2d1e7224bc79f822b04c64c0479d49618a864bd2497c36b1e9a1f0c9498f3a8c6b18d405049118e9a1af231ac6350b5e2a1452d82630b5e2a1403f892f155600fc04c8015125e017c11584ed1522353431281cf245213ac1ff80d701b21b7c0d782df0e6e2f8434486a723f223749588961122224648244d4d84562ce40ab81d3035e2f84900896192c2409a5f0cd4f20752a460dc815501ce2a445f04aab820208ac9538ecf26023b2a548c2d903b6453c06c4a5b84c608ac7ec8fd31faa0ddc9004635814216bc542807f04c601c492684510d1208ac31a836b06d218f452d81011daa3b743e18eca94b72aac0ab8a90925f2aac0ab81551522296c479c62507fa073a31acfdf1fa63f8c03082b50e860844442891b125e249431a87248b5f028454285af1e5a01fc6a688f3258e3e241618f2904d205e479d48f3a4723d1491b836b24aa3d343da8f4a8b5f23cc2d782550141353e0bc8f868b5f23cc037895b1a9a2a1403f91c72586011404e82511a9e16bc93a842e9a9f49048e385431a9d23ce31c88f2a51f0e8c1b64009801203aa284c50901d54a3602292778cf210c254ac73109d925860bc8f8091e70284479807f152a098c4b0521d8d221a7482d4a95a056117c818496180fe23cc6a691c724aa01145428099152a48744b052758c5a48a290ed2412586471c9478d4e952b4904961833f238e040493a8543251a48742d781d1152a295a93ad2411a9f05e46a7521d802e150c9468147036246261778330952b055454a49619daa117c76748f3814201fc542826301420dac038895108a21a2493a8369045618f404c92fd0052011490e9277020202944b081131f1a11ac7c248498d421b42284c509109223ca6a6c07f231218e46a65189a3124c26022930780e202627f2c6790cee3f5c7f2803b24bd4c167ee85571fcd4c0619f9200a5ff02b406b52fba37640fa97cc6a125754bde17a81209e933d248e54009908e002293fc0370d1e472c93f843ea4e700dc8e5868f24e54bc6126806f23314b8e75a8fdf1fb23f5c3478063006e49cc8e552df806e472c28292dd91e2233293acfdf1faa1f0c7f35189a31201c44a89275209e11ac83652d79d6a156476952d18cfe49a2967c54b229946ee8dd90490f824102963c07112a14b0e7ef845f1fb1458e1fd916292c3018496189611faa0d1482452c380c2258419f83411fcd25860f089610426209444452bf895e475295bc0631d9240a48f180a501d22114423917711ae4a0698091d4950b02841338a849f133cfc22a8f3c9e93206c4644aa99f1203a2542c0a1239e00fc0228029001e01b403f822b02e20cec7a48a851e8a3cfc7478f3d2396232448d906b049a3ce2542cf4900fe01b48e78045007e08ac007816d037205c419d928100822a1490092a70c4a48a455452a7820209347644aa9845601b419d928124022aa412691e39d9212bc8144a858052416c767904b1f0e040405284af2396233442080c502522a141c4903b070a2a627a4c07f00da473c022803f0456003c0b681b902e20cec94083fd00521144129895b249a189434484ef0946478c7a28e8f1e923cf43a191cb251345ac93151e380da08ac19d92812512040476a8ec91db23b3403082130e86478c931528980da08ac19d928115524a24131928ba07212bc765528986de0d941778a8506f22a62940d23724ee04040529281238f471c82d846b20954a06228895b0d124874030821324f3221442380e8a4ef3b542358ecca4eb11d42349050a4e3498c332803b124e45dc21052638cca1af2926c6a908a14906820845f207548e67a2845f1e7d48de7a2846b1e794876818846b2051480683291fba4ca41aa8e5c4af2399471e22f845520a146fe0198525095e10728cfd19f20c946f633f8430a3771f143eb907ca34f17442ec84eaa34303ac91d82109a9b353482c845f20d9467e46e92b10421466616491958d5608928c4d18920b21154827518988d21174825494f8b8e253a8a7c61d2451353e7c6845f1f0d353623a845d20b5256e358845092a31a8c228494f8b9613aa4a6c67d2395233e8ac88ce89e3103427842278496089a4a4c0471a99250e34a9236928301cc8ca493f80e6469a49cc03f253d2486035929e8c77019431d491980d249da489c4072499244603492fe921f077c8dd490d8fbe471a0d4c193035106ee0ca81ba838306540e047e98fb61fa20fcc1df03f107ce0ef81f283ef077c0fb41ab832606aa0d6c1930359) (ReplayFast.packedGroup 6 0x211c46a883f00660c9c08992cb0f8e3b6a089c7c720a500ce83288d711e2211c46a883f22ee0784031803325963a8c76c803b0ea247342568ed6806745dc03184071f0a3b3408980a50066207a48fc3d7081a011424880971aa2354c83880190ea21f1c3dd907320ea1d7434192d90d4e0aa4370865c91a7114c7ee8d251a4612447eb92e325a648748fe412588a6044483288dd256223548bb8063024a4a6c81f8491155640e401f925b0cca005c48f91cd083600ec29088d31f05247e25584ad209605ca092c7d31fa9044683288dd2562235c47888470d3a0784031806d22ba478c007804502e20cec90082150d7608d415582b515560d74173811102021eec76e4111a3c601148ae806d024a04442838ed9095a1d4476b483d8b5e01fc21b858d092e01148f187d11aae35547ef85590302410455c810102f63b549698f8c81c701fc2d7800508a6038c818902b25be01c4243907c81c701fc2d78005107a247c071905b091641b2071c58908a6486c2458d491a963f643e9903b0e7a038c7c392d315523b3a071c691080a01840f0811300763534767905d239a2324466891b103623c410982150d76038c283521b9fba4164038925b1da62aa60808aa8923f457490d81011da6122c767483d80c207842d7845300fe1f4482d8071090e496c04b90511daa20f40148041014a12bc7ef891f1f193d2e8188f4b205d4c2e82d87d720754bee3ea9040a3fb47f4972c4ad23994b7696e8506a437486c96fd02b091640ba90dc58900da078403092df0916486c82d52df80c2078483681111da5162696f848b0b114b7e82c8487209d4ade3e9903e9e971f5c8134937806e12bc92f841d126e3d2a939d15d23c63a3c0148041095e3ca4292926b0839141683291e70a0910ee815902f2052018c95b8fd30ab210ec46a88d7107e211c47892cb1d9200fc92d801502f63e040d781dd03a649cc06b52b780da45748f18ec9001e00a4080816d03724ada96bc1af0286035429082a3083619ac83752cb820203a2961c07f25ae2ae28dfcf730076149420e84ab095a05cc1518fe09087210c8df52a7a4be03a476d8ed90cee4a2e3a991d6a37f3ad48df8f72a4f316bc2498495209e01fc24681251fae156455c412580da45748f18ecd001e0294092816ca4eb19dc97252738c3e49b62fd8630a4cb1d4c27652418946133a91cc4ad0cd6106c8ea85210076234c7c652378e96141a074c0a5006e12bc07480c50a0a06e40d1862703a9487601d8f7295530184554814f1a99486e0888ecea3fb3f5c7f091cd054612ac0b94033950a00cc7c2505d895612b40b982a320b93536202806103c23532554c0a515522a12265c4cb0869478e0368096957316344a7862925da2ae28e5c5fd0a3d464e4a792eca0fb496c76481010c5240a476491e325bd210e0bd8ea2907b20f476a4111880a029454280370222232241ec4af006e02940808405108604442908525107a3e34062804103464712421c4050202029425781111085412e1519042923f101408985251036210e464841c8223210c40d80e90222247a002c267000941168d8863103b51626248904a800b16bc115845304c600142c4903120824c0482d82632082122c0c0906c9f131b643a88736928706bc0034589800a098c11585af08a6250c79c8f3b067e48042c48f3e928700142d7807f12863e227f1c74d00fd3e2613187d3204d2f868fc87432435250e131822b08a61a444a187d320722f8481d8fe320c92f8624587d1207d250e02f82630456114c243849117c240ec81f891912864804824904506761a9c3e69193208d2f8602f929b1112236c83287d720b100162d7807f000a3ce45f08f449e9349ac5424be184c63cec2c48f3f0456114c5f089251a83474c8324be18d221d345f0458989161f5c7a1400584c608ac2d7845300fe00147ef8fd31faa1a446a08fd920ca474c49285891e9a3f5a2c4c4910b1135067ef82631faa122c2c4c7d71fb9001613185af012602541158453000a16246a08f891aae355482d90312082018c8328943243a480446e907906760d04958817102de41f4108801d023a1a9c7a44f89845601fc7c4902b2052018c34791f91fc7474c4928f4c9f1308ac03f921d0fa640ec81c90650cca480446a91d3067645dc492817124c6007408a87491f06410c01d82a323aa12ac06c4f4d8e9a498a6a0c589000a098c2d78093012a08ac22984911a82355c6aa905b20624104836806323fa41944a1921d240241f446e907906761a9c958817102de084400e811d1e930aac4a786252452178c06c86df05be1cda6a0c26301260254115845300fe350481d90270d1e419490091d3067624940b8801d24da1eb48214d4189223d242488093012a08ac229807f243a1f5c82c90652402474c19d892502e20074936906f0f5b19843a486bc8b13001413185af01260254115848b090e3d3481390411a82350c81f80610f5a045490a817107fa46ec3e6835f208e162495a83be8f5b4104348903f20723e0c97d88b90d5a23243e6891b208e084c3ae833b0f593d363e9906d030e4b2c7c64f498fae40ba6a7c5fb099d211625584ad01b20a8c837400584c616bc115845300fe00146a787d32076409c4228eca9a9f416c8188ed5108b0184052810120ca480446b833b108e05bc092c1b901d1)) (q (ReplayFast.packedGroup 6 0x1c9c82682c722721a2435882210a7e44341ac8f232042019c8fc8aab11a9247e476891f20fe01ac476822b1573010c04b492391da08ac050491f847608b489c8727213d23b666e82672272248c87988ed08d64492476c92321e6337413391391572247c47691249247337413391391a4612444914d23808a342e035809899bb01ac66e8d0b21e60114248809a9a17337468580a108a6122c24a910d2272449434788ec99bb01ac8988cdd1f9a33e489c8727213e33ec879803b0a4a342c021907f0ce60284229848d084249ac8864d0b80d6026c229891e99f70114249809a99f31f448984cdf808a025a66ec06b25dd2ae63448691209a427a48fc06b012e0264133824d2272427c29f8f23123e248e4919130955745dc5429124923f122c8928f49221914fe01f91250e9a2ae429f824d04b2427c83f8691123e43cc2358aaa923f01ac48f84530131247e333869100d61af44928d41221a121c04c453f957244943a680a9007e01ac04d845319ba41fc333891f21e6103424884872262443434786bd124a474c6a0883d213e40840f382c70a7e088248fccdd20fe01ac01f809b08a62ae4892874d123e2aac84f868920993376035803f0136114c55c912501520a6c06c82070c82109482690f3123e427a55cc0a9007e01ac1158ab9013641fc14d80d9040e0354212860924812ae6035803f04764a7c8644aab807a199c35e892722ee21f48ea91d109560a0492249378e8244fa491c2631159247e348809711db00fc791874d0a6d1aee89290f30d763dc44768095007e3c8c2698101095e29a2476d13111a74a7c456c7d72191210e01e842103ee148495c46bb846208d483f90c900864a7a2d7c453090643cc892874324c51626348823704210bfe419883110fa246c0fb91d10422084c1e582ff04de0fbc1d084d9915a0d1a269c4d30b961362169c2d3232914fe013815d01f914de9448a8484a30ff41b340e98a7e14da002c5af000a03a42c48f3f00de210c796848b1e86094404b804102f63ca2128c2510d752236290884585fa001a421c48d1e8a122c7ed8f52907b019c49146bb83023cea074c00501d216bc246806f252a13b214bc2970d6f1b740554629806e12bc28388ef11da45dc8e992808baf10dc27640e981d2162621b800500de09348cc84ec82230bbc19740ed8d5e0892074c0050b5e114c03f81110b1a122c2c480ed00de09348cc925b20be3b3c3a1810101d1141617b906684fb09f432e443b8ba217642774111800a01bc2d7824d02224a7c022849722ea4bcc1a98113260504462d78111256e03b2088c00526161ac497d87d70f9a0442121c5d70bc213aa092c54b0869044e31281ce815702ac13f4111a3764aec82340ed81da416c24a905881db122c246906c81d32a1425792dc81c71a7c33a874f0d9d00ce33a86ce800b00142d7845300fe00cc79c81111e7e090c0768f43092a12447a28f3d01d212bc0718e8e81db16bc0888f3f0d3a33ec67c845300fe1f5479d80ed09263cf49398f2d0ab210fc46a917702f63ca402092d3012e3a3c00b89368223122c2468f4301db1f447a240e98cca41943a68d2281c712ac256817305463d1a019c0050b5e114c03f8033092a1234249843b0b5e00cc249848d092a0014229807f00c2038c82c904f20ca235446b9177107e211c47892cb1da600fc92d8015002e211407492d71f1503a68bb803b23aa19ac837875505460ba2071c5af09261234229807f01c61a7483288d511ba45dc95880e9020203b408881130082025c00a801724ca419446a9177024a06bc92780d5028612ac15185210c02106c267866b0bc2177c7f092d30302410a092ccdf19ba3ad40c081251d95044e34e906511aa45dc46e92b10202044446b88f102261ce43aa86290a0612b47c7817b1fc1044e34e906511aa45dc46e92b10202044408991bf030205ec7c18d0d1a1604961c792c50721044e080906511aa45dc421411180c201b48ae91e3001e00a40b8925f06763b6c10a8677056a4a2c76c40ed9a8e3514766915d1fae060481c92d302f63e12074c06101c601fc2d7845320ca23548bb88d711e2211c41f848d092a49e407480ed0b46141428584ab25861ce401f925b0222005492741118b5e123424a845300fe044455c40ed80c201b48ae91e3001e00a40b681b901da0ad495341118ab24c147b986a11fca1b3a071c5af091a01fc3ea903b01c6352c6a481011d9e45749698fd902f63e1a071c59b157100ce00285af08a601fc0718063006634f469f90310d1e47e446a88d7107e211c4788111205e1244814866525963b243a687d30f76348c813903709560e3c8bf8172822340c421b858d0f821f347a58497206e40d444692eb1f0205ec7e9403380c601fc2d7845320ca235446b9177107e211c478883d006641b4248905125963b5401f925b002a005c91c9077054605cc06a84ab035e3e3401d841d0a4216c431385030e720ba2019c45300fe419446e92b111aa45dc34e8063086e0444092838f07220cec90082150d761adc15582b505ce0b84469891f092e00cc01f82a30226348c3dd8aaa9a47235c47888d522ee106c28185210c4e16c2555c4ab095a480c83f8d5925b12aa615187568227351c6a292d90f764152019c06320ca2374958869d071e0cec10a82ab05ce0ad41c888d711e2) (q (ReplayFast.packedGroup 6 0x26c743805b0d2e0d3c7b88103056a0844442884701d6000c766891d88da11dc20ec18321e644c41618fcc869f44fc34b809b1d0e432404280a906260d3c20e910d0912352a40fc1c32041107689f869701363a1c02d808523f24c0446e90212562070c0398211055603f21a7c0a901363a1c02d90c9069e070c20e807301fa4434155919e883b026c74388371a950d3e10690c920420da419f8b5c8627026c7438461103e4432051c0a31ab2427a051c09b1d0e449476d80a3053641fc0178085227e37346e48ecd1ee202a46aa9021038601cc1c7839101fa0d541a782748147028c48e8edd083a443479e8d4d22620c4c84f4edd81363a1c014802f040e41fa189d13f01363a1c0428dcd1b923b347b882e105960b041df81851f9a0c4c4a4491d9db6028c042867705d21b143f681b596ce203c5c040a381363a1c48e8ed720fe00bc0da80a3213d06d620e910d010a44fc04d8e871d9a3dc40da8f291f993b3634b805b02060ad404891ef0421247601480471f9a1074794910c883b021489f809b1d0e017434a91e523f2040c46e82e11ee24ac415587270422427a042d13f01363a1c1158085123a44e476e841d1e46012483f822f04723b3276ec22b1db5107648e91390052002c115809b1d0e3b7484f822f046641fc8648051009a43cc7e68f29221a4494257906511aa45dc20e83910a4e0c948a04f3d8d4612243684f2981363a1c0bb8185204220dc8984edd81363a1c39391b51ee20aac02b80a501fe488488682278d4a026c7438dcd1b923b74810817d02ee43247e692db044d3b7604d8e87207a20dc8648d4b831244c248ec00b0456026c7438237047e08f484f90c920fe0144026804921e63f347918473123a443402e8d4b20420d6411082ab058e3dc405280ff2441352e04d81771d0d247604d8e87047e432411b909f0456247441cc17720411c863909140810b44fc6a58f231072021276dc09b1d0e207c284c509221920e604d808f1d0d207e04d8e8725d243cc061c46d2249021604d8e87005608ac6e68dc9010a022c06191390a7e41fc0ef822f0472427c86486a50e4e40f47b89021014a05dc0bf8fcd22620b0c8798391080a0c7c113807d221a18dc46a88d7103e211c41c453f8456026c7438dcd1b9219ec104820707ae3b64810853f213e08cc864828f1db514fe03c853e9db73b648108dcd1b920c441df8355071d3b6604d8e8702fa05dc86483231f99030e04d8e87011600ac1158dcd1b9208dc11f823d213e432483f8ed9002e01f403c8075221a40847b88177014a18dc7e688d5064620fc10181410502068c0614ed99dae089c3208209040e0c441479191077e0d4c1104ed785320c741014ed5890a10c2769c6b104493b3e1048207063a0a3c1df4d4b8456026c7438d4b20fe08f4117823922723b3684f90c91ab340f48108d5581363a1c6e68dc902ee4b4c7e64d5381363a1c284c4612249028e04d8e870e4e3dc402b8d4d05c206cc17482ab01aa036c39c80a30956449408185091aa3189c0ee4d4d8d4a37346e482270e4e01f42764d4b8456026c7438d512192352c84f82371a993546115809b1d0e08fc6a6d1390536234a6a5c22b1b9a3724152c2a50536081c91586410c860c441139191002a088c13f8353077d35260bb8fcc854b0c741524d47a04205e47e640df81be21ea6a0d1d522d61af2692cd41213d33ee47c890899f3010c04e492380de0272469c67b040d22e628991a4907b1804934473d8a4a1082152c2a5040514fe352867b03ae08941049155040d049e3438208813720f4093909f0a7e4bc404d84ec8d771a1c103409b824e427c126806f0d763c8c01f809b0916123489888d322711aee093909f25e244fc12686bb1f9a14fc7b8912502020284243848b091a43cc8989139117212bc3a192dc824f1cf40939131107a1aec7e68cf9227234940368cfb21e600ec2928923091a4494886906511aa45dc210841d0cbe19cc257907f1e46010c6a2c29b040d349681086bb1f9a049c0bd913099f3049c67c473d824e1cf48984127907a14fc7b8806103c21aec7e689230922122c24a90f3221a449489c84050076199483288d522ee21f48e68a85084212ac791803f1a4a0364051881f024e05cc11582591a7b07dc83f4d2585020a6c83f8231121d337e0218202907b20f48924cdd8c42460a41ec4530142114c133913908be11ac886930921e51aee41e910d00e21aec898848b25f924e616190f2907b0104952909f107a248e050929304ce43243e99138907b1aec8988495227214fc7b880630d1e114c8fc88dd256220f4036902125364324476d27d115b1f1c8a0483d8d7644c424890f3092a44e4892853f1ee2018c347845323f223548bb8a851e462374958887d0cca010404b893904560964864906b20fe0dd401e81f68d77010435d902100da025c39ec26704c622b489c46bb8b1a010429f92a5213e1cf488680710132121c24686bb22711cf602092a5213e14fc7b8805f0d3a23b413180a108a620f446e92b10e7a098c29f8f71042a0aac15a82e7227e1d4c48fc7d1227123b60c090c88a7f01ac476822b0a7e337c879453f80d6247c864929f0a7e427c491845311da00a4021804120fe3f343398231227212542469131221a1494555d26b084114fe48f90c91246114c476822b00d6) (ReplayFast.packedGroup 6 0x22dc2d79139010a427c348809b1d0e08dc0168f7100ae15f40489249125644947a690f31222197c333866320fe45040288aac94cf1a1c55544cb899602422d7c09b1d0e3ca48868085213e356483f822f005a3dc402b82651aa6299c00187531a96000c3a9883123a620cc8bb8085213e16bc39ed065221916be2d7913109121b4a2d7c09b1d0e00b42d7865f0cf21cf26acc0030cf6097c9454d559112114c92480908e7b1cf48794d4d809a0aba6a5c4530da5210e33988429a8f1d8417d47218cbe1a1c342872121e52f860268685065a08224b0c04b085d24de24189608baf1a1c02884348a7f14fc83f42418d1e119c017866704810d3613f83be810b000c355809b1d0e37346e482c9010a08ac1128223002a002c2eb8753227208fc11e90c920fe0d4c1a68ed7077e0a3c334c6e104fd175e00182c90d56484400182c90d5608ac112800b0446026c7438dcd1b92175c89c823f047a432483f8353069a3b3a2ebc22b0b5f475c001408580060b2435580852272093c3a991d7054b000c3a99210810b3dc404d8e87010a132c04d8e8700ae221479182a520fe00bc53342a580060b24355809b1d0e37346e48245009208941528079219205f4810408581363a1c7b88057010a1f4c86440a38ca6190c3c5408581363a1c41891d300060b24355824b044a01f4886846712bd000e0519139227e02142eb85af20fe199c345929d0cd240842eb80031e4644fc05191390d16021404d8e87125649246a548858056015c8a845afa27e028c89c8741126e44c46a692491256175c0018f23227e028c89c868b010a026c74392630d7a43cc32f8663224a01448a088850a8244342d792f4926f3534924892b0bae44fc05191390d1602146a390f30d0e014449b86bd0cc61f5c5f04d4d8cd240842eb80031e4644fc05191390d16021404d8e871a97352c02a805b00ae017484f8f71221a44943a1853721e6355489881c31a9935562ba848312b5353604d8e87030a06247e690c906b246126a5c5d701363a1c0018f23005602140488105224919a604d8e870cd241fc0be8ed92192095c1c84d47906645dc2eb809b1d0e000c791802b014644e4332873d24be3f343eb9141009a0cb4864868504ae08225f0d0c922822ab612b832504112aae02892f48cd3028c89c913f010a175c333809b1d0e000c7918059224a00ac34581050e86090612080908baf028c89c857d8136132c743456f8ade15a42f14003814644e404d8e870006132e23c91248007028c89c84cb20fe199c89f868b010a15f4001924912564a722bec09b1d0e015402c805b00ae408484f8f7103860b1c90540038006021404d8e870122028c89c84cb20fe199c001857d221a44fc345808501363a1c892874302061af47b88927124a01dc43e891b121e07dc14082fd12923f340bb8183103e4084864920b22ea175a265c003010a026c74386691ee2015c2658a67812222de0819124899719a42658f70903f026c7438177103d19a6024857d221a103c0f280770152009c3348fcd01363a1c6e68dc90536482490c8609067a047441c46699b9a372414d81af256a252419483171db20efc81081c503a5132e04d8e8700ae01240519139227e20c448d88b7213e03ae15a8588800715f488680a3227244fc04d8e871b9a37240008029000600bc018802d20fe43cc7e68687224a19a42658f7105363b74122909f056a03ac91d858889c7062486444cb8d0e02a403b91a302321374271833d0a76132a334c09b1d0e040c3348f70927306bc08a8323028115f604d8e8700ba44fc05191390d1602142be804b21e619949118937814624dc89c45d78556162484f457d8afa175a45bc0a3227237346e4829b048a081c152868521921f3c8a048358a862082334c1af053648622bed12501363a1c02e913f014644e404285470cbe199c83f829b040e095c11390c88a8f1a2c5f044f1809e4b3a20ec09b1d0e11dc236893922610cf626e8668862723c441a40c38136030c74342b381363a1c014802f005a41fc7e682af84be19ec141c3230411028e53382652192028c04d8e8705064434892846d08ee43cc89882c3106e351a141c09b1d0e119422d841c8147028c89241f38ce64752051d13f14ce093c84f869704ca432412d907f01363a1c0518f2300560c4c0428dc71b9a37246e5810515563b34442809102fa3dc488688331062408403b917710fa246c4a88a690422084c2be857909ba43cc15782b3067a178c33c85e509e23f3418081f303ee0a0c33888b72282255c2a387e90fe2181c5564b5d83064322555c45301363a1c0518f2300560c4c042913f020a0244419917714d22aac8794a698ce64afa533d12514ce43cc04d8e8701463c8c0428105095e134c5344a679db6028c7918085227e026c7439125020a299c555c485221a247634a8885805604148f24847894a1b9231bc2ef06cd0d3e337852715550c4e04d8e8700b6015c84f87271ee1028e04d8e87224a028c13290c9123a44fc051824f213e026c743825b20fe00bc13290c9224a02147668f71044f026c743817d030640847e681c32551028e892809b1d0e028c864834f213e1c9c7b881030626352c04d8e870e4e3dc402b8085227e211c8798031012220c48e98637221a01f4113484781363a1c16181831f990d3e8648085227e))))) (q (q (q (ReplayFast.packedGroup 6 0x4a40d4443d9076257220ec8f90a510d3e20b858f21d10b5629a85e2855b0ab425c42d3826206b2159c6a504450ab64748868854b24144ae422790a221620bac04d0405031633d82048137213c43a40898112026c03480671c1d026e0448e3500ca3852044c05900b601747f54085891a4b1a001c0c502ea0214001809b1d0e37346e484e709be0224014802f006200b483f90f31f9a19ec29d92f48113000c04284e5221a026c743912508c20222062c453011205d4062848f2262026c74382b309c507363c5878505de4a12062c45301363a1c8798031011305d4062826521920214393909f0112000c04d8e8709ca4494886869d23ca04141138f2282eb021400181cd02e9083e270820a839b026c743913908ce073483f80c5010a026c7438257048a432484f817d030640847e6807305a5073689c80c5010a026c0f681cd00ea09ac04280732042026c743817702fe3f344769130839b026c7439139039a4434233868f00ba199c0178089010a000c8f291f9224a2354082887d1e46243c0fb80a9059a0a0417e80fd1292207c7e641cd810a139400140c5810a000c272809b1d0e031483f802f00060214044820f039a21ec8e88281059a0b820e6c1cd2219083e0018085018a41fc3339139059a1d4c17341cd855a021400184e51aa64432062c0850006026c74380c509ca1422062c003010a03140bac4e5221903160628003010a030c84f809b1d0e37346e482a5227219ec1078fcd005a107416a843d204212141888325063a45041a7820702ea0abc879840d04ee0efc0e6835502d505d604d8e870d3a016c04480851192246c8e9906b087e0cec2aa881f02e90d3e04d8e87005a01441a790f2890b0e4420e443d81363a1c1078d4885ab107404d8e87041e3f3415291390cf6000c34f8085018a07946e68dc9001e08241888325063a20e4012801d023a1da432e86e1077e0b540e680fc883b026c743820f16ba3f32157c52714b5083e15291390006031404280c3213e0134157820f05a7045434e809b1d0e016c044808503861fcc8c28555067624ba156c003010a030c69242a580060214061909f0d3a026c743805b01120a9476c9021055a41ac108833b05562502156c003010a030c429909e854b021415682a51f9a207c8108003010a030c84f869d01363a1c02d808905a6082421e923485a7026c743802d24d61c82156c09b055a3a1a062c09b1d0e02140399021018a44e4156c1771f9a0a965f088ac841f000c04280c3213e408404493012191031604280732042002c33d8ed904110226042800301363a1c11580c3213e08bc044907e818701d416940898456000c04d8e87046e44e433d928a810b026c7438085213e15f4044822f090a013483f4089818a030c04d8e871ee2015c04490f300620ab404888311236021484f820f04260cec15291390cca0e2c06280c301363a1c7b88057011243cc01882ad012220cc43e857d05fa0c8c69e42a5810a427c04d8e871ee2015c061808921e600c415680911062246c107821306760314419887d0afa3534132907f071a19cc17e81f6841f0314061809b1d0e3dc402b808921e600c41568091106621f42be8085213e18cc34891391a9a41fc0fb82fd041e09941c6420f81363a1c04490f30062030c7b88057055a02440628085213e1a4489c86891062246c001833b041e0aac3a98265054a1b3a158c6530f15031686482b10186026c7438f7100ae02248798031055a0244419883f0afa068c0d78f23014a031425791248563030c04d8e871ee2015c04490f300620ab4048883310fa45dc2be82b1009a41fc3398421111a07da158c0c301363a1c7b88057011243cc01882ad012220cc43e91770afa0ac40be9021022a4714421852120fe1084196866f22810ac6061809b1d0e3dc402b808921e600c415680911062246c41991770afa021484f80070f1a1484810863b08410ab61568f708187022406190f2811315f4042909f01363a1c7b880571b8e372c027853f090a107489882c32272152483f802f0112132c156c09b116e3a1a044c667005e1a4402b8833106221f448d890f03ee162410982eb07960ab4158808911220a2a2a4c085213e15f40278485083a44c416191390a86026c7438f710d0e175c49b92f509564434229912520ca040c46b88f10e9a141a242c57d010a427c04d8e87045e08cc11b907f21920abc89c441d8afa3dc404d8e870a9244e48928103083a12122a4c09b1d0e3dc423d88b7090b121429f8f230afa013c04d8e871ee2015c048817f031200bc81090c9127241fa270c0d3000d121648f883123a614fc791857d009e021484f80031b9a372433c9125083a419488684851daa4bd426284e10a7514fe2be804f0a7e44e42a492cf22821cf43e691308e7b14fc89c857d009e152496791410cc6021484f809b1d0e08dc7b880ff014a00ac02b854325ea10bc34384ab20fe1cf441984ca8e7b026c743802b107e21f406281f7034621122a4c085213e026c743853f227208dc7b88453110a20c48e985492262120c39e4549923e14fe7b8809b1d0e03fc015857d009e021484f82c322621524886869d08ca4794117853e8a9319e42be804f1daa128c2be8679009e121497a85491daa02dc26a457d81363a1c7e6857d16b916be02482068afb3f3404d8e871ee2) (ReplayFast.packedGroup 6 0x4c660358097262f003407e5315a0ea451408353118afa455a18bc317077d47f68fe8c690ff64c42989c08d187d4c468fe8c66a61f455c986c8f710b14c2e03780eca60b005406b530180820cd2370c1630dc14bee4558856a5e7054c1a351fda3fa201465752118c0a48428fec7ff23f916f630c85bc81a7034c3049268a5c7469c2c1434982ae1e7c1a452df87b63db296ec865034906ee07081baa5b71b9c14552d98b9e160a96bd1391f173e2c63c52d38e1a20fa968c44309314b3e8ac8144995b205465643af875e0aa27b6c70b1ed94b2e1e3905ea58f110c27652c589da4bcc16b52c38c4a1cc407d9182a57f07ac93c52b9896a428a95bc5c70e7948ee3f18279077d230e30c923a821b230c086527381a649ca940c0f7250107061fa81c0927b03e449e40ef81ea03ba95ac1fb04d54a9e09c8396a53b31e494dc89710d14a56905800b241101e603c8224a51b1e141995173a2e61be2944c1330272009a942c52724e14a060788026a4ff0ecc1d3833081df03bc013527d85e61da2372c4a70dc949e61788026a4e718240db48c39056230a2e7c5d909d106862e785e103421352937c04b093d09f68b0827d077d499e02488d2a4bf012490c524f808e036291fc2f3077d48ee07381c0a38b471419b487f926221fa91cc3bf22c209e432e4f7388223dca13bd15904ed451e8a38402a457012c21a52218ec61972110c06f0441487628a8552a43702bc13f521786220efa908c13d036d483e18882a8a37f1bcc8df520387fa0efa8feccaf101e31a26a2c0491a8947be2ec84cea3af17dc6ac51c587660aa28e0c08b031d46fe05f828aa3771ca4396865c84a30bbc128510d816e041a6e6c62109dd1cbe05f8dcc8b0f110c2c3472b8e561cbc32e420f808e083a314c4550c5141fe30e907ea0ab117c82a4fdb80c23f6a7e9c6911fa514e60cd85388a8f117c2a3453788d614da82cc45f24fd37263418dc89e47128c88646718ce24162534c6171e4512161e684848a930f5c2a44241847a09023f9c0730fe503ae02d80ea806b00d453440a78332029a76dc3d11db546d630e9182a3471874936507587aa41d28d0c5fb24d107ce01e81f29dbb1a1476e42af80760aba8cfc06d242917ce1e985f29227019c48951258c4a4492092c68302491aee02886ba9a7b182c69e518589264a324adc07d12b541a6028906886170c2c1434edb8bea3b6a8aec5f510ca3b6a8a8c13b036d45062f7812b07aa06a289fc217242d44e61e284029b9310b43048dc8a26317c46ac505f8bea417a892c3ff01f6073a886d2d109a143ce0b388f2a19347040df509f8382026c086507f89de172c318507d8c2e05540df50758bee06aa839cae7017a30e2838c075240d417682e84eea0df1c547b6506d8c4e076a832c90d1885417e05e81aaa0bb482c03b84e88993010c12c88ec8697130c26485e286930d2c1cc8348908745dc43e8842824b013c092505b8c02128c45c5059860e07da82ac0690a8d40ae8bb902aa0a7095c1995051a4ce0842827d26324e2249c43e902ea09701ac2755043807a19cc8e85037825e04ac524503382520692817c12f03ed40ae33291d4854f0124153502980a223b2153c681054e081a810c7550cea1c6a7c0c06b1f0123b614e88ec955b01040a14a878d0a2ab2538ca7101822a1a7f5d14b23a13f962a0878a834317840cd85cf0342036c06a804b099d3f8607084ea9fbf1a5c3a1846b046214da7eecaad04120c8c2a84fdb856a1a5c8d04fd98c3207027eac6ad08a13f4e33082370d793f365b7880517292af67c78aa1100a2af27c7c803102e2a9a769c07d1da53e3645e84029f17225c4604f8783363e160ce81d29f0301c4275491d88c224727b9c40f09d13dc664988051895296e0268a5a9ea7194c38e424180ba09027a6c6d923e13d2e3fb8c749e93192c38e4f479112236c2204f43896a11cc8ea4f3f8d4a0892794c453241d3c8e0aa81bc921b180c1ed890c9dbb0c941024edb818206aa76cc6fd0e0e197254ac44301f62a5276bc8af117d3b563f186df0bc5057e0af8165004d296e1968a5a9d9f103420884ce9d0f1c1437d865c9c6b1de43bf865c9b9b022c08746118c1e18446314dcb8c9a19043c5453987c2182c3ef870b09461fd429c84ce9b931a0c27892f5072f033c0db428d8bb2174c2c24289851a0e5c1444dc781c213ca6acc3d1017606aa6a9d0db1cda116c87b4d4b88aa11b47214d498ade13aa69ec3e10fdd20fe305883e9a4b48fc1974c79878a214a5aece2b20ee08dc8194aab80ee162a52dc685041525563c9856292931dc43b98c7892731abc11149378a360482497c0750441247e060828a9223094c4ad8364920b12a405a48ed8d02081a158c67d05621c6a45bc64d24dd22b62b785b291231a0410241ad8be625540d6430b873e0c2a446c205110b1a1434087f490a709bc14545f38de617cc3f4483f87c245e241cc893114620e241dc3990619158e28785910ac520e6145839f06191bfe38486ff0cb918ee1ef863a903f07ec197478d85de0cca39ec5d309a91c8633f92f48dc308641b1466f8bfa1fba31dc5fd09cd18ce35582228b130bd428b81208afb21b447e454983f60cc229fc5130b0514ee225865c8a131dbc3b88c0289cf1c348bc44e3864e1e22270c6a70f4d132e8e4878a890b)) (q (ReplayFast.packedGroup 6 0xb440e5485f861a064415ec85f114d0ae615e839b0571231e4638ed7080522561e685f1026206a23f4c6410f0d049e02881268613219c45283088e6b45b4186472b801e005c04b46018bee0f543f490748af3007c00880d6869f0124023832e84f709ec6198c3484f71e543cc8ca4839b3b9c72280ff1ea103be829833681634d4c05891fd03ba076c07782dd03360f6c3ef83ff22c234f441f860b121a1de43bf80fb0c4a456439985790e3604e636d84ee81df47f40ee8d3d0efe20fc0cd83db0fbe02c40ed83ff121a182c9a980ef05de1cd409c81cd0e35087e1e2828a839b03ec892862521e646fa09cc21f23fa077441f8d3d0ef2066c1ed87df0162076c1ff916126a63db43bf890d01de073413d860b02720c9c0db80d900263a1c0258173016e09b49a086e7224a4d840a6860118ee0f14145889510b647047e6421fa3fa077441f8d3d0ef2066c1ed87df0162076c1ff916126a63db43bf890d01de073413d860b02720c9c0db80d900263a1c025817318d2312c62a80fb224a43cc9b092eb18ba16c461f8793069d04e605891fd0fbe077469e819b0efe24340ed83ff0ef203bc0e6827b07b60bbc39a935322c2182c9be872b036e04e4099821f0637201451b40efa6d247f40ee838f26a602c40ed83db1a7a066c3ef83ff22c2182c07d91250c4a1cc48ac90c1036e0c6c09c813301de01ec27650c18e624b149be472ba3fa0f6c0ee8d3d26821dfc3bc883f03361f7c05881db07fe458448689ef18aa31a4743872b0b3e03ec86084eca58b0ecc1d692c4a7333ba43e88eeaa72f002c0a15395809e0cba9bec1af26f94e4e00a800b01b115e68928625094613cc2f18579119d4e4630c83f9037d4e3e1ed87810c061fd27ecc3f91fb14d8635f844509354cfe16e838e98ef16942cf8c76a67b1cc48c1531f99a61f9c66753138cf619dc19a52e38886188497152d78cfa1c72077c02701de09ec98f52cd894e22e292bc3d9242204f49be44d78d06135a91fc32f2186081a38cc6810e3132b63cf87f88e6b1f8c96647338e661cd432e4c6582c6057401349538fc248fa421c04700920cd2334c46b24c6210c49341cb815e19a2058c1db23fa07740cd935307b61f7c65680b105de0ff40e583be8d6f167c64d41cb8c160f6c41f8d3d0d6e4cf2058d38f23fa077430583db195a0dbc9b08953016220fc69e86e7064e06dc05b92d7267d02c6058938f12a64d840ed91fd03ba182c0cd935307b61f7c656836f107e34f4373867d0ef20c9c18a81b7016e1adc96b83bf13de27ac98981c91d0e46ec99740b1a71e254c9b081db23fa0774305819b07b61f7c656836f26a6243441f8d3d0dce19f43bc8327062a06dc05b86b7077e072c8ac92d718d231941c781db13d6308c6348c551d0e1e542cf91bb04c602c435692571cf14e3e5ec880517d94e363b6881ca54f18241ec92a6a7174bbc92d81b6a7131d7436a8784a70f144c2a985510b524a8a9c2c51b0bc54e0e439938190b606329bfc76b0246455a29dc4ef09da129c29d537da18616bc19750c3865e1a141994cada6a607741ec91fd107e1b9c8618c6917da2f241f48385227222f44498c79017e324c7b68caca18747f440290c2a40f071c46750c3a18631964008c64a1872f649a98bb113d627bc0ee8d3d0ef220fc37383d91eda3a1c62580bf26fa2cc469e8779107e19f44f789eb07b246ec74386fb121a315430587df0336167c9bf82e10d82430427680b10392070c07b82ef05e20c6418d9325184606dc01f804b0f2a09ac24d92070b6e430a860d2570d5a43043fb90c28163189427684e9039202c29bfc62526820ddc61182ef07fa086c0e68365264e09fc35681c3095213ca9bec26f07ee039c461887110ea224c427889f0512041c15b81ed010208bc1068b6f0d8209aa9bdc4a70e394de625480d8a6b3128c277872926b11b861fe86e0a4070bbc901532b8c2e164c995537792ba1fe21e9c26f07a54dd604d8106a6e7181c38587f4a5374a6c1455371870e022c0c8536f80d6025a9b6d269099e4dae0259218a6d332b499f51bf8946233a4a9d3530c032ec44028bc88be7180426743d387a617cc4a991bea6cf3b4c27653658c4a460a9b1c6ad0f514d861f783f718694d7e35787a8850f4a6c14347e990da1fa29aec0bb262902c62ef80b1094e0d329adce311c4208ec71c535989de1cb432e8ed90d06133a9abc5db0b9a153a6f8c1051be14d561fb886f11854d4e9aa9353195b20146565355a67e4d4e8fe9351a5a607729a7c6e7107d371e473884f097a042c2508dc6a69b143c864c61721914d2e8a2810e844f089c0c853438be24d0a982d25b007e4c129a4c83f03b909de0e3816302ba09da9a3c85b03214d162f883c7268704ac0d4421f9c6a009c10f8163264d4cfe99f8c64a6830e141c38b6ea67f2004634533d864e06da99dc12b22ad0096009802502854ce69778041002e050a99bc6ab0e6d4cd61eb877f0e261fb2999c0bd034d02d606480b4a6630f5482f495792ae21ca8a9c3d522a54cbe22284ec8dcb1bfc372865ca65b1e7c0ab8e1ea657143c8644c338f2630ca994c4591cbd4c9e177836292af216c0c747e992ae1fa2992d28102254c8e22193218c4213a296cc62125b12176427885ca63f0efc2ef80b4a63b17dc8a0812b26214c6e35780750449) (q (ReplayFast.packedGroup 6 0x1e3c34889190d7a34ec7a1c73b1af134e601586611e8534d625a91d4867f096c19f8d39257a34d29b1c5410f094af63e1833e8e331f8c3ef87189a771aa4a238d849a73096c12c87c319991c6614e8718867f096c1db83b106c609643f0833f1a724d8c66b4d399a761ab469c4d3b881e1f8c3f081e50cba1a1469a92bd0f6215cc69d52bd8f9e374a69dc7e10baa176c3d485849a6b05f469a4d278ae61ec219fc3b707620d8c12c833f0fc2349c3d48cd69a4f05f43f087a91a750cfe12c833f197a05f4693433f84b20cfc3538cd71a7305f469d433f84b2022412d83b707620d8c359944d067e32e469a87ab1a62119c32086890fc217543ef85db0aaa160c21f88d522ee1f3c69c87850a821484697866525795136344825b04b208ac2ea85db0426222446d87ab0aaa160ca268259087e114ca2784671a6a50fc0bc8a670a863462a27c45304b2333465c845902f2330465b854314cd5136698817d198524666ae8d291ada24646bf4fdb814a3f6aa25c7d30f7635faa20d4411ae551266d687c31ae1511e3f187e103ca1034343865ca88b1f5c3e08d7ea8871ed46bd54418f8636daa1fcd951b12116c666543d8cca198c6c7543ba296410a220c0670aba1102142c73f0dae0a1437c50518d224142a1cc12b146e4d0a8cec4a3233950de12d9432a86b0a6c35d54338536499a8fbc69d23ed07e601e81f884a70e8c1d2825312b60d8aa18c22d1c6d4e5e2e88630a66701bc11248e5802e4e5a2f3c5e70c1e23948ab531b8bfe06da907c3d70766483a423c701108d3cfe03a8f3e9b9b37342764361a6360d82908c5f526651da61e392108ce300e433842f985f21da217fc03905fd0c2e1e5830a9a9318846a44839879620e2488c07b12212f3e1f98bce97a315d4a0a43e787da0fa41f38bd0a85f39542358e74a85b0cc4278832ea8571ab495d542987a206aaa13c3a306cd48461e89210a84b3b6c5d253fb8cf24feaa11d40f25e950862ea84eaa83f1a0c21a541d87d641f2a0dc95b09d9070607381c0a83317542ef84eea82f18842c1541580f61142a09c01500160352818c6b10cb937366e68450899b13348185411847a08bc84851c5a38a10ba372c65d04f21b929fcd3f71caa4fe473a535ba6b6154aa07c64108a150361e881a892730f6c3fa436186c223cc49c43ad875a0e8c19846338c6608941fe940b82c6044aa04c7af21e6256aa03c01d001e0362a02c1190285500e30587f4a803126c20684250cb903b603a80eca7ff17542ef84e8a4230f545da4a9187b2484229ec51715210bce179853ca7fb11cc86c5203833a480a9fdc04b25e94fde9fb90e308b643fa9fcc4591cc14fde2338473219d24be340871c8c6f210c90440ed925e03b431b45cf8b9e162a9fac723085a20843418334a4c319f4930871ca7e719e497a53f183fa013c19a53ef95ea314405e8aa6a38b01448e2515d87a245729f6cde31cde12d472950858b8e42129f5c12b15394fa630384ce9ea719147a953e78e0a1c2c21a53e587b24afc199833103ca4a229f1c1e503ce09aa9adc72306692a461788a909e9319047a4453d8ef6419a07ec00d001603f216ac53d05a948e61eb9238a5734ae485c522ba1ea44442338e6aa42f19fc21650318cfe48aa692c3d71a492b361d683a3066d0f261e383c507922b3218ec31d242d409e81893e1204e08c411e935aa7c340c411f823526b5409e7118237204d40c681893e1045a08e49ad53e1a10e08bc7245031a08240c41198e28a7bf199482a53dd8d061e128e2c3d70096013c8e253db87660e9c19b53d988a2193420953d78cf62122300c76f0c014f5605e8ac8a7a70f640cd9279a2c249e41df50bf8c9a19043c240d38e1e034a842c5cb09d140fe84290bf046208dc81f80431c8d4a36199875d21864a329e8c377151d22ae1fa907c872b180c26087ee868f063442b8859115621441a3839526854f3e2cd93cd82aa4e0c83e539d8ee64e729e5c0c11d4d22be1f988ae9eaf066c30592ce8f0f1a143c34f559eaa1f1c7ab53c99c9a1f1c724531780d64c5c04c53c7a0d2082c34084cea403114c900435d86ba0e2a08dc35f02350dc61f38370a78b007400b80fca443456491085e2a7873e447ce82311f054f0627284968237046c17dc76505f50b4e1e682d2a77f07bc5b742d38be20b4a939c3dd24e5454630283dd019a45429dec0bd2696417a9ddc2311cd932b61f98cac91870fdc46153b9a5de010400b814684e30f0c18640b984e202e414553b782ce44929dac1c305ad4ece15182e4a763012c90453af8a32178a9d6c60511714eae9c9863ca753146c09083b70bc5476e35691daa5e713e408748af8b7a1e5443988af25e50e8613783cb07414bce175837325e54e9e253871aa74b0dcc18653a3819a06da463c3df077d0dc61b888c6a7431a0c3c5539f8d021c5a9cec3cd0e6a22529cdc01f003203f29c0c373068d4df63b9915686130f34094830909093d062e38f408ed314743b4536d803a003c06b5353803a035a656c61519594d06221849ca0df0f7c837473582621cd2962c03f01ad4706385851ea37f0f9c1f68c34a2db128c16484eea18304c43b9830ca0a71a8c32e4b0d900a2c327e6c6070e1649a27a8c6070e16128c9b64ed78eba372c3d44c33842e458a51bd38110cd0b4616682e48397) (ReplayFast.packedGroup 6 0x1f8c0ff833f086e1a144d085a90b4e26645bb8b7d0cba13ec5bf872d09d1268638c8685086e07fc3f185df0fc217541d883b719ea1e3c6a689a117221e545b08d7f06c935363c787e30fc20ec41db87930f32269c5b2836523e24ffa67ac6850fc61f7c67a8d21853a1c7267acdb925f2000a408c5210d1e1d349384341899e07fc3ef8d21068212bc99b43419a4207fc40884cf0fbe0d04256933696bf1a3c3a49262868307fc1a0828306461a040ba829b19e50d060ff8be1170a0d0467a82a716be339a67acd770f9e36e25c2c1ff1b8a0a9c67a434183fe2f840268d4d170a07fc3ef84ad17121f9c1a04d2183fe20445f08da9099e34846d2945119de430ca1f54518fbe12d4a27c7e7171151365c4876f1705510e3ef87e7170150fe2678437067e07fc3ef8d45053619ec24d8b8116ee1bcc5a750c3853605ca3fec1ff0ff934d601b8d349a4307fc5f08da90d020a0c3e58d709a3f1c5c3a793fe9a3b19ec0ff8d4519e52e160ff867b1a8a07fc4768cf296bf1f3c6784b57886e4ffa1a0cd7b03fe26743f187e107620edc0f2867b0cba1a9435083651ad2374c1a08b5e96ab1f7c99b4811899e07fc6898b8516aa20445c181ff0fbe2e2438c876f1a3d2d566898b85099e0cfc0ff85cd0bb6154c9ab868516ae2d5468c4b8583fe12b42578d1b054e336a5abcb77171616a45c292f90f2634825aac7e30fbe1a3c5aa8cdb0a6e1ce43a487171a352d560ff8d449023133c68988110fc21f7c3c28d13086e0cfc0ff87e30fc20eac3ef83b703ca347c1998b550412004c02180490cba32dc24d8cdb123a1a7c68e481183fe0eac2e687df076e176c34086852186346c68f8553095a2e0c5c4877516ad06664088198a66f2e2c3fd8b888aff1a142bf52c18fc21abc1ad87a896ab2e045bc877516a91ff602183230e56051a0ccc7fd16e9065e0cb819910351ff65b787fd16e52d8e6b2878f07620edc6ba836504660d045b142c98fc60b2499b4283809a0a0a95ec7b50afe36d2911cd77047e333a8f0c7bb0f6636f267cc233258115fe0ff87e10fbe2f849ab8784867f114c67c833f0e4615fc8f0846108b636128f0ccc708aa33022bfccf908a60cfc391857f198636042368d92899f07fc2ef85cd09a20a9c267433f867e114c0ff86d3286607fc2ef85cd23c21aec26851e18bbe173438784d4867f478467c857f067e33328f0c57f19f2478466384671b2533e667c806b0baa15fc2ef84ea99f3114c0ff8cf88aff114c2bf92231b0f07fc91e457f8afe45942298d871b124a16391925183fe177c2e69029286a13526c3c57f08a611ec1718a670f76175420781e50b9a1f8c2ef83bd0d0e476c6db85410f8e374a171c7e11b0e1f0c1718d908f871f0c3da8d6b0e32363a37cc6d70e761be2911c1e50afe330434385d5081e17343f185df077a476c66b9165199a331c2298a6708ea33242a087b519a515fe2bf846b08e6114c0ff923d198d15fe0ff91650afe3334229923ca2cb079433d888e9a4f1f843568d26a0a735d46b58d7b1a1e1d24942503180624b927a1c7e30fc2103c8184d7fa3e213a20ffc24503fd34ee2bb87e11a731abc3d34d298fc20b8a52dc7c719a5250638c8cd285c71ab417147879b1e1f346c347198fc21f7c19287868aff11b46d1433f94b636520ffc25703fd0aae3a8871883ff096c15581ff067e1f8c3f081e51a522504207865d0d0a36f469c857f0f4d34e63dc8dc09283096c1558d29288e359412c822b1b2a50fc4a089198fc21e9c3d4855506762462694c94119ff1ab435393fe94b711846d149418556096c0ff87bf1b8124668fd91f6911f1f8c3f0840f20a51ec6024829b24111eb63f185df077a17542e68d911b021d1e20791da85571f4c0ff42118f86000a0ffc33f04b208ac1d883b7197e35740ff8d6b288e0aac6b687ad0d461aa41b28d751af21ec4a2386a91af21a8c6ba868900b60844a2386a31aea1d1c23c8d7085570aac12d8d74855707fc6b58259197e357402d822b08ce0aac4478746910700ac08280908e8f511c34487df0d7a198c6bd90bf0a821f446b941ff9aba07fc6b6825b1aea199412c8cbf08b61a7402d822b24460aae39c87190e8e35da0ffc7e30fc2079420781ff1aea19ec82941ff9aba0cfc12c8cbf0f5a35fc34d83b707620d94207822b08e607fc3548d790556498c3d8c7390e761c646bb42ab80b60846492891b042203ac155894119fd07fe3f187e103ca19740ff89188f5b1f842bf86ad0f4d0cfe12c822b0fc20ec41db836304b60cfc65f8d5d1aea34a434887ad1afe220c52d8d6b1a7634e46b686ad02fe1ec42b98d729a771f8493187390e3245947a18d769a731a4402d89250c6b246c8e9863520d5296ea2386a71af217540f2840d0b9a1f8c2ef83bd0d0e476c6b68259197e096c6ba822b0fc21f7c69c8d7b14b607ec3c34d398cc641546b84a5ba0d20eac3ef83b714b605fc6b985412519220e23984671ad635b435694468f5b096419f8cbf1a52096c6ba87ad0f6a35ec52d81771a1d1eb612d833f1aea35741158d2924a2246c492869104b232fc14e88831aee11e43d649198fc21f7c3da87871af5220e12d833f1aea35741158d2924a2220c8bb8259197e0a7414d8d7719ce34e46b5891908a611ec5338d730a82510a48cc6611aba34a4928891b124a)))) (q (q (ReplayFast.packedGroup 6 0x17343ef85db1a26154c2938bbd1422322c376876d0c7d031e14084fb05921c5c6d18665067e36940638da70dae1cec14d8cef096a0d068b98d34818f0b24063829b19dd031e1648da5050213ec38b8da30cca0aac21b833f03fe177c2ea83b1006e12d469a88cd0dd621046b18237046a331c6b880430682340c05280c70346478c0e781d28f23199419f81ff0bbe175434284331a8a369467784b51a6a2334498881105021be46d386eb1ac608dc11a879090231a140ff82071dba010c6b8823f198d1e466638f6b1ae11c5e21b93ff086e1d4c3f1869f0bbe17543c842c9886e1f8c2ef85d516ae0b2434f87530f2114963f187df0e9e1c5a164c4fb059212b425784cf03fe10cc6dc8cf31a8a1a143e38dc485932d5c27d84cf102224643778db90cd60cfc1648d650a4a1ec44768cf0923320442678437067e07fc48c8c710936010c9b7852492332d5c40882c9099e1bbc15584370bbe17543a48d67046e08d46678d77068213aa408c81116ae0aac267843703fe177c2ea86eb123224844cd87b119c208dc11a8cb30682339a4cdc1ff19fa336411b90c31969248621b85df0baa3f8248cc4370bbe1754678891380920a6c90484ea90231ce45ab84fb086e0cfc0ff85df0baa1e7437588111b72359433588eda4d634d246bd1e10f7e1c646ba48118baa177c0ff843716ae1bac27d8063150a23248e9833f0fc218a48fb855510221384a254811855618a411b871910220d0452d48118f8e34223cec4cf086518a66b287c70fa635a438c8d5c80c7018c08086288f3728943fd8a1e8ddf1f8c3ef939e89f7133c21b87e30fbe13ec6c4867b0dde347c6c546ef89f636246c284370fc6177c2ea86ef0e721cfc6c6869f0f231cdc3a1c2cd09d51bbe5ab84fb1b1219ec6c284cf0fc61f840f2869f0cba1bbc67484b30ea6286a377c1ff09f650cc6c44525886e177ca1044fb9b0a0aac267833f03fe13ec68086af11ae23c42198d8b0e921f0c6c8850719d235143428d8f0f9e35ac29292c1198208dc6af45078966040428344338fc61f7c21945259ed61f1c6c744fb855607fc27d8d6b047e33040358ab889f70aac21b81ff0682330411b8d5f01864ffa1a0c04312410aae267833f03fe0aac6c283411a222f8427d8d890d1e50f42928ce9054e362c3a486bd124a474c35792531a011abe031895e8a4b0aac0ff83411a222f846c7804d1b0a133c3ef88ed1b1612cca2744fb8556133c19f81ff0fc61f7c0f2867b0a4a362c27d871686830aac26787e30fbe0d046c584338d0234821a0c2ab1b0a133c19f81ff0fbe0d045c08b770de612cc5a7829b19d10d0615585251b121a3c19f8d85086e125c24d83410c821a143578d91086624646af4433824610cc69d905302f234ba357c2ab0a4a3624330868f067e36143a486bd124a133c21b81ff0bbe17543ef86af16ae357c375c0c309d50d06292843709360aac6c486610d1e0cfc6c287490d7a249426781ff0fbe0d046c88b570d5e4bc46af46afa3a6246c20381e120d647dc3ce879f103a2e643758b8a86830aac2928d890cc236143f187e103ca0d0432e86af0d4e357c82a8d8c86830aac6c284cf03fe0d044ce46e98d3e4ffa292c1ff055619ec6c284cf16aa0d062598d4519d10aae2678407067e07fc3f187e10fbe07941a0803b055619ac292867b0dde12b45bb8b89133a266c5c591d50cba2324344869f0d421afc5c3873f0dd237443c8881c8ddf149433d82ab0cd60d0401d8123099e0cfc0ff81e50dde1d0c290935708421c644648d7123a6060c6638043092a491c4248d33122636b23a1c7e10fbe1e12377c1230fc61f842e687df0bb6154c6d494430a4e51345c7899f0dde197435f8b8c8a4b0aac1a0803b0246133c19f81ff0b9a1f7c2ed85250d0a154c3a1868f0f3636a42938b8f17061bbc938479ba5ca45ac5af47439b4636f4256852717051496155866b068200ec2678407067e07fc3f187e10fbe07943a185251b4612b45c4899d13362e2c8ea8b870dd21974464873f0d12246c6dd881d23e21a9c6b28dc10f3641aa292c7430556133c0ff8525095a1d245c345258d1e0aac33583410076133c203833f03fe1f8c3f087df03ca35142928cef0e7612d469a8da7171226744cd8b8b11921ba432e881d0d4e1e446d6474385560d0401d833f03fe1ce43a18d450a491d0e39c82ab0cd60d0401d84cf086e0cfc0ff87e103ca368c2568b77133a475424d88cd008624c41038281255646ec6dd45258cd61a3c35e892722ee4b9469a8cee85570d04267833f03fe1f8c3f087df03ca0aac6d286810e2e1ce427d8da30d1e49c429085270f0a36a227dc7e30fc21f7c0da86bf0cba268c3fd89a685570aac2bf834102460aac9ab8437067e07fc27d86b5092e2de429285271b6913ee1a0812305564d5c2678437067e07fc3a18b850a4e2de44cf849713423472155c341099e0cfc0ff84fb10220aac3a18b850a4e2de44cf89a11a3a36e24d0c1ff0fc61f843ef81e5054e1a04678865d0d7e1c5a3a1c12303fe0eac2e680b7095e06dc5c1812b15890aae26784fb10220d040ff868f134212bc29b8b830e86149c6e782ab1b8926861a084cf09f62044347833f03fe2e142938b8324e213fc53548118fc21f7c342878489f70d0409184cf067e17342ed8553102207942ea87e10bbe) (ReplayFast.packedGroup 6 0x8cc063807d0d0e10340ff87e30bbe0ef42ea85cd03ca40a46cb8d7722ca476c1084233818e01f4a2381ff286a40a46678cf3050635dc1558dc3123a488c1198db90d4a359a155cd770d3e1a9c108c2111b710a0e063807d03fe50d48148cf3020a00ac92885d7250a511c344833f047e123c6dc82831b861aac6b3823723c90a0e0ff807d2052031c94292510bae08fc2478db90d0e0a0c68d8051150e0aac11b81771ace4a0c69b42ab80ba031c48e85470cc62e12063c07d288e0b2406341998b5a18c2063c07d24a2175c063928503fe50d415782e3047e0664a2393ff0d4e0aaa171c6e70fbe12442a08cb3199a12cc3a4931f19290abe0ff807d024e50d492885d715224a1415785ad03b90abe03e8199250a014424e92a500fa1b9ca2382af0d4e1d5a157c07d0332511c343840d0fc207948dd86b28557512c46b8dc0833301f492885d7250a031c343840d0fc6177c1de85d50b9a07948ed8483090e332411f94451999031e03e94470102031406392850d7e0aaa063c0c5010201f4a23928524a2175c11f80c70e7e0abc24e86a903310abe34f8db3031235e2063c0c500fa49442eb823f03fe4a1406394470d0e10340f282af0593459437442af81021f8c2ef83bd0baa173424e8f4323b62d8c6e040c7818a020403e94470d6a031c155c445093908fe03e868700a207fc2e685db1fb9081e1418550818b01f406380c50b5a080e92885d6818b01f406380c5084601f40ff81270bae50d454881dc83331d2439f8dba818f4a1403e40c580fa494439185a90bad01f60ff80c5018e3b4c03e8506818f031c0629165040e0aac19f81991b1200c433584ad23aa23344789237018a459410382ab099e040c0828d050f6233c20ccc0c7040e0aac267833f03fe1f7c3a482031abe08dc7e9892911e208fc2598ce90f623404081850b0c4e066211fc0c522ca081c04084cf067e07fc5bb849f0b1a0b8a101c33f040e031c1558749206245dc4938fd3018a459431440c7818a459420782070556133c19f81ff0fc61f840f280c70f3a362c6dc8031095e33cc024823f1b861aa432e86851b8a0b246b3823700b61ec414d8d070406040c048883322ee0abc3e78d1b064635da164c79d018a08fc6e181ff00fa466211fc79d018a08fc6b381ff1da61c7c27d423f8f3a0aac0638d8b095e33cc06291651b72081c01884cf067e08dc76687b11a0d031e26780c70866362a063c0c522ca133c29182070062020406291650556031c24f84cf03fe4734464891b047e2e2c3ce823f018a081c1648d670d22016c109833b0f2a349c00142c9818a07947a18685059108fe0628207099e08fc2198d770e320b266948dc50f6a000a063c0c522ca081c267833f03fe177c5bb84331b7208dc6b38ed30d6201f48cc82c71b99031626780c7018a10cc6cb40c5818e36040628d950cca0aac103808109361014267833f03fe177c2ea87df095a40c46398a0316ee232411f82371ada358438c86eb1b36366436b868b2719031610380c71b0200c415584cf067e079433d82c91b2e19ac25691d5119a24c406282810a4a0d046cc45258e7e4aaa062c0c71b020aac1648d97095a081c018833f0cd64754464891b0cf610140ff87e30fc2079406288d30026197435086a50c7e36746b08d9b19f20c946b642078556133c06381e5040e19ec8b28d810592365c25693ff06831f8c3f0869f0cba1f7c3cd42c9818e45946c0867b0556133c19f81ff0fc61f843ef81e5054e1bbc2928ceb1b3212bc3cd865d0d421afc7a58d9c840f031c0ff82071986010c04b85df0baa412a103c4cf040e19841648433199d0b261a0840f099e1f840f2857f0dda1f343e08dc51ba61bbc16486ad0dfd1bb620787e30bbe0ef42ea85cd03ca36c46da86810f6a476c6db434180e2010c0ff83408cc3081c2678523886636e2103c1ff040e010c03880968a0f466427dc2c72831106e038804303fe025a1a0c48b0139081e103840f0fc61f840f28ccd19a21aa432e868519a61ed43e68cd71a523322103c2ab067e07fc36b873f040e333466086610d1612b41a08cb30a6e2a1446488cd126223c437a841b196a13ec65e82c71da513ee660840503c208d440e8cbf0eda250220dc73f0a0d0d0638f84cf0f625062103c341040e1a146c3848b0f0e081c342834100e2010c245841b253e13ea20dc5db0b9a153415584ad080a1a2c33086d7099e0cfc3ef8db50a46106c5088c8b271a2322291c5271a2a1ff43e78d72840f0d0402181ff040e0a6c06381e50a461f0c3d64523808607fc10382810baa103c0f285cd0fc6177c1de91db0cc201c415584ad0df224cc8cb8a8525ca33dc01d87c1257a336c24588ca8683010c155873f0dae0cfc0ff8d890cd612b429182071a8a0a041a08cf08a4707fc3428523091648f2291cdbd0556362425684cf0b9a1f7c2ed8daf0a9a148c3f38c8a8c7f1a2434f86a10d4a36646ce8d610dae1d6c0f0881c89f71f343eb8d7a8557031c6c991651b460aac0638d9322ca368c20787e30bbe0ef42ea85cd03ca1a148ed871928910b263f187df125d0aae6d487b50f9a36b46948d9e818f133c16480c719de10dc2ef85d51225031e26782ab09f60b2438b8da3086e1e446d48433018e36943478407067e07fc31f817506461f3c6b8463f8cca34d48cb84b51b52)) (q (ReplayFast.packedGroup 6 0x27161e3915d080622f4428934514523db450949bb8c0e47024d7c61b0b4e18c2249c5a7092526a62cd8422934f167ca1c49a387860f144d449a19032202451c499f817606924cec3d92635266e40089fc9333200c4fe433f8c160cfa4bdc5ad25d925e62358d4092ef06e40e949338f3e24ca2bfc5930afd124e2fc849292e325c44bb8fb308da3e9a4bbc45b08c23ea24b8ce031c02115470249698022007c31d8f6d01b1259e4b880bf12f5257e2ce85d48af3004400f80d520de15e239ec5fd24da1c2c39e494983361f7c1f09160928319440f3865b0f4e0da249ec3a306c524ce17593809263085c8d543bd817e02f456742e385c6385c7fa81831ef10b8e1718e0502fa3e62171c17902ee3912155c3bd27f20aac1718e50925f005400580d6924318842219228923b1f6c2f78822897317d409581a7082e21a443388e911f212e42e1852a9233105c2f685308c2719dc45443978ee614b20e0c613038104ee1f0860b02760e5a489c59f070a50e2476d383037d235e1ed87ee886717c4098843291a70554995471788da1c5a466c02f045e016c7f5821291971a843b2865c91930a84174489588be140c8f3895e91071a9c8bc86d9028900e601c904e90831b64354865c9067041c8a281aa903f109c06784d0903b186c83048118096133421a87fd8d061fd2009c01327c91f5e00992388dcb004c37247cf80264afa3e6c01324f11f1600993d2872b004c1ca47c380264a223e0c01318c91cce00987328f6f004c9ac453b802614ea3d6c01323751e7600993248f37004c49e479180264a0213ec01304f91e1e0098f4c8dff004c37f415f8026057a3b6c0131d0d1d6e0098ed88e93004c71a4135802604d2260c0130981051600981448cbb004c32e40278026009a12fc25f27ad1d0e08191e48e83150c8d4473f83864c5a39dc06f049a232a182c045085d0c0e03e83031a86356c1828d0c8607477c18183071a1d1c66037825511951c5e01a91e911051be604c8041036d1bd603e8237047a34fa377c2b500c24142376c7e10fbe1a0c9b146eb874222f2120c1050481031634780c48dd300fc983466b8082473a32cc6410f4d14264a485091809193e28985a70a99069e09581a6835b0f5406081ac881f471c03f434187020e145a9431b801e48ca164c803102e314215dc2bb05923c342568ef8859312cc25a90d88577444c78b84af21c9004e009840f06350ab62a28d3c847f0f449a1402587f241f2010c0210e9a1d048934021a23e1d1489d401b88be11e47284013855a004c3f280208027103c18d801300360094316823e80270d04009840f06361d441644025857627ea010c7fb05762802009c40f0636006c32780130cb2008437489dd12ee035c4b380bd140219ac27c89d70b5a16ac4f1802513d21e9c09587931d651ba615d840f0636006c316862f06821f7c8ac83a90ea245e236bc4950b651a162578f1a8cd7006c6768cef0c5e18b48ac46559d4212bc7bb4411a28e5072207c817100628021a0c40f0c3a0d0418d440f8c9e195439b8411081e1d0a331c12b242119860c18f7a8c8f0f1ca1c463f85de48fa314c4671ca517569a1812b044d16a60aa90088aff055ca1c45258a8a06da291c70b107d141e2f8937c89f70f7c38687ec89cf0f7c2734433912a15f42964423a83a05549c1431b863627ba206cde91cb212bc737433f87c206da11fc7df0336182c8ac409d895a000a00dc09d047e006a15dc805101e290a15cc5fd25d90276976809d0bfa282450787ff13ad006e15c840f0036004c20682bb0932099c04b42bb8c8e0cfc15cc40f081a125c04e89d70c3a0ae42ff86308573027420784110c3a13ac4bc8969078e0384156871f0036004c04c81d3038644944dd82b920be468c50342b987d2218c428889d117a0aec15c840304de08341b7838306f226bc4cc92b51389081e30d8582813b108c103840f0866115c237846921ee099c04e44338846081c04e8267081e103421990d108ea4332219c46308ba436a211c207081a027421982670845133e2fe84938c3618c2220c55d1d8110ce207840d219e027410390f508d6099c87f409d840e114c00d80130139108e21190d908b24442211c45f08aa438a20dc69908810d061a089f5101228f21a0c81906810ef69fb846508f611c486842e388ae118c72b4207840e0b8a1a0c80714010cfe32786cc85c7103c20682e31caa398422a8e6a85c7103c20682e308c211b486742e3881e103486c845b21e90b262fd8ece855b18747b94207840e103c20682ac855f11cc99442ad8556394422e8e52855711a422b8e5e840f11c4103428385de0f5c40f423f881e006c009840d0932125c3658096846702f4156421190ce23e42954207881e103423b84652199080e01f926e83ff1904325871a818f015c08184790121031633386bc80fb03140638d9f00fa511c0ff8127040e35c41928da90f9a1edc10142078f8a1f5c101cdad0d42368a063c07d03fe01442ef85d50422031c2488f810139031e03e944719fe031c1019445018e5104101c203042201f434381ff0b9a176c7b582068407080c03e40c78422031c03e81ff047e124c119423f80fa084420d81ff00a2177c2ea904b013908ce8148db8842307fc03e8233018e08448148d968423084403e928524a2120c11f85d68423) (q (ReplayFast.packedGroup 6 0x4ac4cd91408b8b065420584090b8a21e40df439d92121014205839d1462186c31884930bca17ec2ff8a2b143a260c09589f9133606a24d1c6190ff1268609585e5080a102c908899b90ce23e42cf852a873b242497686170bca17e4515859313120e74480499990e645bc4c44823832a102c20486170b36208c4cbc901131126362f292ec92cf242497641598f320fc40ac90c8921316b42d5858d131a23dc48486171312241c43c941d12ce27fa4c9c12b0a55259e30b8989120e21e4012439d8c2e26244838879032a259c1ce907c92131634202840b144e2424518876f0bde14a2484c9090bda17c450b898107c2279c7b68815145d26362d5858d120226342dc898913ce2014519498d8b5a16ac4c686190c2e28ca4c6c9010b1a065420584091312289c20e8a31121223d445a87dd146524262c68405081614a4295876b025634f44c0441d880a102c20487db0ede107448449898816101c0aa8560930b15e44f0497b8c4614fa4b9d1e30f3914c6045837d032114be29785bb0a610a568fe881723fa20344018c6e80470a54011496d81622a824b4c08b031e2174087453d8a7a1e722d7c2ef0f1a0cdc1c485ae92cf1024205882292c710dc8a747018e0219724a4c07712a10eb61d693268287011c9a9814292831874240464f8c9e04a40978af68c9f2b5c0958c028493092432748418cfa1b6c32e401180222102441c0111105223e008888e83cb00440f2492380225002465c01124410e5600883948f8700443e142ab80220aaa3a3c0110e8d1f0600887c08e67004439947b780221eda154c01105511eb600887ac8f3b00443ce479b80221e6a3c8c0110f210c76008831c8dff004437f415f8022057a3b6c0110ed91d6e008875a8e9300443a44135802204d2260c0110981051600881448cbb004432e40278022009a463c065259121fe90687ee903f17fc976481d81d216ca3e7ce3d047a426a3a1cb5d0e8642641178e7a8e8708f41188e3a8e7b1d5441f471987b61e2a375c3c710ca4d12372c0c1253a3b6a008c01113c627dc4f187fb13f906662fc8198802300444b1880512d91abe2fc92ec814b181c3fa405f84021f3a01ac4550069002602f80a500110bd617a8936818b119c062466d88c21d0a334c5152339196e30186508caf0f84a0146518cee19d428f4171801e002c0b8464f8086248a142c4b30cda07d443f82848c933e6c0bb8e468c67182440f41a78be2069a0d6c5f50359141e0988506855f11ac15741e78186079a2bcc5f912f507ae0f588ca8a77169c40e43ff8bf2193a1dcc4950e310dc622f86ae83f319cc0fc434580fa32ea1a1c07d1aad0c7e18f81b1000d0c763ef92ce85571f7c7ab4277877209da154c6210a7507a690b91c483cf1aac31941e58f5a1b920b5c3c306e10526163916c804701f418e401f86de4f8200cc7df118d004600883df029207a40f280230e1a0aa441f85788023004400f801901b203540d98f6d0292008a00cc14900323f34011c34326d1006600c814903b5006615580190cae079c0f2816b12920cfc1fe802304d6192469e4343934227f440389f0855705240ee82e102924abc4a44023a04220fa00cc14903ce004400c802301024a7c15583450ca202c44d989c7028202fc4a483e513d6076c1bc83fd038a0ffc75c8edf19ca338c89c89cd137a0d0c3754651829213f432d810f109e23040ee894907ca19444cc83852271196e05f8651935620244da4345829228644ec880914410aae0a4833f03b905ae0ee81498bfa05244a483e107ca0d1432d863b12d23db40db8d3d107e07440b583fb0ea24e6c092801100321d5417082ab253e19444fd86308ca3006430d924b12810aae32881e70022006401181e504d60dbc93d83270c62127c4d1861b08a2100c15588bb141626e49aa898c82d705241f0865b1eda18ec0e88969068a2524011801902d60e142008805139e264c4da8a2102a602fc99f8eb88b0f16ac2c3465b93de0d160a483e1129217f40f3801903ca34f441f83450e7218ec4b48f6d0ea21d544d581b713b2074409280bf0cb60b741fd899725de0e3c813465b9312079c008802303ca26dc170939b01ce08ac74d8e8f1d323a4474a8e970d2e19a2324c327071505264c28149068b266c4f841498c7615e41a2873d12ce261432480110046196c4b989c1135e1e2c0a489df02621dcc75849af930a15e41a2873d13b218ec4b385fd0ca2196c4bd89af13fa1e9c4e989e50f2613e478943458c7626142bc85fd0fbe0f6c4868f6d12ce26c44ef89ab12e607940f5832f06de19440f381e90cb60f4430e86310b1a074c90194390256272c3d48ea5068a3aca4d8c0110046050a4b3c9b112cd1cf62fe86490cb61c2c39e84d31fca147a4d2c3db240526161c289c507b60f044f7863b134a0b744df8403117a21444028985136a2724500c0bb206526fe1f683e9137d26964d289c507b620144f7863b0af207944c289b5139202ec0f783911d9527163ef85fd13de18ec8bc8f8522c20f9439c87510eaa074c30f83ff07fa072431882e1070a27ec9f1838b121a20144c289c5136927ee00880190132122c27649a5900a26924fac1291d4d27be4028815147106a61e385f5035126c605d80bd136127a6287843292630e2449849e3900a203c51f49dd846232f24ebc5a318ed) (ReplayFast.packedGroup 6 0x265c5e280bf06f244e445e8893269e31e24cbd2d311c11ede25191c90f6d265640b89939006318a4c8c3c707862b6a4c7c12f031920663b1811d08251c4e38987030cb9201e9b4880710322024654498d8ee604bc138498b98c61e5461042038406481246fc3ed11bd0a661478299077d26264c480bf017a2b2a4c4cbbf01762bf24c3c129079a267a4c2c0d5124123864708c61100a32aa4c1c38508052606050902692fb109492049758fc246ba0c9c3ed07d62d1a004c1930011065e0c98196904f064c413481b8326206a412c1931049238640788e092cb14cc8ce4921a3421c848c64909817a13e425cc59d0971240e04692f291f71c7c82e41099fb2026c08448f587ea039c84f861918c523863fd8c6284ef3d6c98b8e52816b0ff408982770f82177c1dd80b491bf0fa45f542778f8209dc25480b4900f318c4038c5e916b254c3d346f78de61b92190cabb100a2a7a068c70d0c4a1f7c0ce83210c0e3f3425193e923921a0c8db80d10f5a079497a84450ded219627d870d266a1de43d681e50d7e1d5a41dc3df20de204621692170d061fb22fbc6830859166630184c10a3d064e0c988170326200c4ff4193832627b44028a348b2f1b6c8bc437585d60dd49ce4539815a009a297c1c309d914a6311819b094624842f186330a361e4225bc62302be073a065c0cb019e009a23fc6770cea195a23ec7a50981107619e858a88170cfc30593870cad10268ce85170f21101e1f0860b10220cfc0278125086a19fc32b4405832208ce986852a832b04bc20e4193880e11f411989e7032a27542c78405081611fc4ba81930be204ac29588f513fe102c20487dd0c2a22d223fc40708fa08cc4f381d1131612dc4ff4407846627fc23f847d04660654205840713aa279c4ba861503a2262c1fc81550b3225bc83e447f832608cc0ca840b080e14a429c86150f2627544f0847f13b6165c2fb855f13f22404428852f04663db431d890d12ca0f044d68a01138514e623e823313cd14a60c985f508ff11f4119819513aa279c2cb87dd0816101c20486150f26240a0d6c76f035911f6119847d13f21fec4ff447d88fa14e411985a712ca08cc0ca89d509f214044ed886513e511f6294800b046614e42d389e1032a27542c6840508fe27e423e89751a7a0f844b28dc9011a394c2f7c63d25fa0cfa294c2330a72169c4f0819513aa1634202840708fe27e423e8975107e2594390808d219a394c226809888fb08cc0ca89d5080a102c20385f1025614ac47d88fd11c221b423e823f0d7226b431d89f288ff08cc0ca89d5080a102c2f7876f0a5223ec470847f12c914e611991a313b614e411981950b4a275229cc233032a275429c84f912c914e611989650466065441d89d48a5f20044f944a5894a197220ec7730a5d08ce0ca8233100a2832119c2330a7220144ca4233846607444c088df101e107246fc9090c5e08cc0ce84a30c3a20144078a410fbe1c2c4be42338466237a484c61d0a7208cc8d1898f03a224243184539846614e446fc805144514e64c0861d037249b42c689830926074c29c880f11bd260e4c0819510ca20144078a40930320544028a3a92ff34f41f08dc8883b0654432841c92fb0b5428f4909846617e42fd897f142a24244be497f832a17e42fd8a050b3a28524b7d1b30ac1219625185fb0e163f349f4851f1043012c8a6439d9042258498d423384661abc1ce483b880a101c86c90f526120234735439d900a28b41ce8987121206542ce8a0c873b17fc97682338b1a20141ce8a33046621944ca4233900a20ec4028195141a08cc4b747db87d21f6a119c4f9046511fe2028407011a11fa46fca3110ca26421cec5a7100a16340ca8405080e10245068a2d12de023427c85ed1212203c23f89871482237c1ce883e92d710bc216800b281d259e21692170d06147a432c617131246cca0e47db878e0de44328484873b1b9c1ce441d945616744c18909145505ae0ab816a832b06543ed841d12ce0ae44c881d11305259e20e87db032a259c15c899092cf10743ed861f12ce208c4b549678c3e1074411861f083a1f6c31885fb0bf228744d08a2a923b0994131849e904717f4318441d883a16342d68823100a24724a7c7730865247620e8a2d1213101420588c58be204ac1089344904706544118995107707444c3482d918a20b441d84029047201420e47db901e10722f2c57d268510764ff87db13f206544c5882313ce18544c285e5032617bc2c8841c904706544c585ab0886187c31885c9129e070c2c147db93fe06544c5861f0fba17f420584090c6226142d581d113ce25d430a81930be233ec202840b0be2167c4c9460d91fe23d22f2c1d112e908ce2028409259617d41194195832a17f44b344b78c320fe425b45c59eda0f840e944b7a0fa164c4cc439d91ce12da0cac5e5131a24241ce8579080a102c2e28195144e26042f7899a832b1f6c0ca897f0bee208a0cac617032a102c2048593123a265a2e2c7db0bfe18c43068a2d146627fc2f7815507d617124c6c5e512120e743ed81950816102430c898d02aa15e451385ef116a218c8a0881f1301263630c83f912120e743ed898d0b891796484839d0fb6186c31885c90bca110ca0b814d13560fe430c85c49357124c51689090c3618c42ff85e5073a261c202840b1337)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205c5db49c187f647d24dfca4b017e2b1a4d7c817166d23464d78af4904f205c57a4341870e0d02053c0a7104e23424c6c8830c51217676d80c12535072e0e5914324350bd60b382f50f39102e3ef885d0952180c0cd899108961134260840a877b0ef452980c114ed13c602784f09267067c9d448b7870a263231ac0670c69004645b801090bb066c9d64329879a217216bc32905ad06562cf81948cd31f8433440c5847a03121f9c3f31265121e2439308937b01ac92d493187f624c201cc665007125e633289788c6b1a7431a45e78b2a179a499c15712650aae1f082aa88fb1f7c0ce93ad095218840b390f301ee11f21f6c3e907da0fac58e49b9816609fa4dbc3e907da2a02314c6210c51043e164810f136b13f47c749b387b61d243f749b18e5a13024d7cedb176d102e09a840a935b1dfc3bc87ad055126ae4018bde821f189c0878abc88fb182c3ef8513026a264420e847d081526860608a72922f509457047ed90062bd2397c3db0efe1fb22e0c12b17ed043e401810e8b4316842e08902821f226c409881713420b2431388890b46077405f8d3d107e1b9c2e0872f021e240c5ba8081188a110c365849b093a150420345c18bd2213442788e7122e12f42e0862a9343200c5db499b922a371c48b44cb840a4c1a105c7c3067d0136105804d00920cfa102c03f04090f3e31086d509950046909801087930f241e78ba283571da40d545818d4616024ccc045086926463f192cc93133d042a9447f88fe1b3249dc4270935173e73887b31ce50d8631083611da6173a49bc6c70cb923d636c869f0e9e1cda475c0bd1ded1fd63b98b428dab1f7c30188b88a9f191436a40418a260104475809889e346f427887f480830114020854e91d701b4038853e85eb058417a423980fe08e4722822f210508e611c943091bf02b427548af925e18f20a3d3c501fa051a44dc88910261c3441f8d50879f0f3c1e68af29113189c14a485d85d604a49d2483988f611bc7294813902e200c4098c6c9063307c60e8417183520962e491ee90371eb4225848083d310b434181e88b2f057c49b431d8b2e0c72406c12917e91f6e02291bc8f9f136c2b74725833e4e12372d037149e04a454446b7870a4f42294c6090a5118a68d3858a81ff3c4c73980ff1ecd16f61c2837707022fc22c2d22717fe1dbc5fb44bf86ee2d6a1a6c2ef06d90c5e333905485af01f418b42739aa60abc31490cc843f0fb41fb8bce842b14642c2420580820cfa0ecc803101a2b020c9c85d0321053e00b800b028d045e00e8117069903462d186b68173238406885fd03b218ec05c870b0a46147c0d0861d24d21edc072d36b248102e605c81d301a20764470861d0bfa18c4190863b0172262406d814f03260e1410f820522f20e8c1d380e501f61cc416b821481cb087c1c288df01ca45744028b0a840b238406881d9064218ec05c80db0c3a17f4318814f03261b9c25f85790e0a0e144c48273224a03ec39884ed12b620dc16e8205072202848138ee709f22dea25fc385132226242d982d701ca09cc6058c8906f62bf216bc0fb0e6213b424582dd07223b9c74981031bb909ce4c888df01ca100c8ae88bd15a2224c63c419381a2076405c832111c218ec06d814f033a18742fe863113121f7c1ed890d0fde45e42d9877f0ef21b9c3b687ad088a4cbc27480f7039203ec078902d09420b843e6809526c210540c9821f900a32420c9c999032617b425f88eb10da226c9658c7915a10856a0d82d683c73c4477b85271d55064e58186e517cd053e30e85fd0c62163431d898918922ebc5768edb07a221a4433884f112e23e44818c3d0332314c095814f17f2001c1c081951d564e74256839f0515053e1ed87ef22f21dfc3bc86e70eda1eb4145932f04de03ec5eb40e5977e2b2c5d08b9b0bea1f6a05cc8af01a20764470863b1a7a20fc38286fb0c3a17f431888f5070a074437383e103361ce43ef8321107215e41ca82d50a8a1cb4254833f016e4e4c06c863d00521a240c98999078a44e445d88bd118221bc449884f017231e410f828903c609cc4cd89a11fb24e442de80e101ca053c276882510361a8c4ad8889127620c410a872521361f3c71e80c72129268659e89031671266e648890318fd20e669e883f070a064c3b586e7133244e445e88051922327441c8c12933320145e348f58f02101c4cc85b2907302fc0978838915f03440ec88e103a22cbc30e85fd0c620c84624863b1a7a318c4578199121a151461e8bf9067e13e40468381272623d431e8bd71c8a0b741c848af8b1a31245d780bf1a7a1dac41f86fb0e0a1b9c1f08c53080e16cc4cc8bf91b960e04457812f0556308441c885910e214c40c68fd911862db40a680e117ae1cc461949998ef21d243d69361265e1114922806b09d20cfc4cbc4a90f8526561bc812925b90dee1bd9131273a21441cc8f8c83b307644ca88051951265640a81d8900f005c22841d998be200463140d1900e23844ca80d10a460762068c995100e2384385860724d24904025819d0c4a034429192190f6e147a4cac1dd132a317440381db191e0c840588c1111c2189465283ed132e0b6c89280fb0e622f140a680bf06f244e446088bf109e216c4818c7d265e13bc2538d3d0982326c2cf898e932f238465283ed191e0c840588c1117d2) (ReplayFast.packedGroup 6 0x2b460858c549597042c64f4ac782162cc2562c10b18cd2b0e0858c4a9577042c61f4ab982162fea550c10b17612a7e0858b58952f042c5b74a9382162e52281c10b0a052a260858bd8950b042c6404a81821631a252bc10b1925292e0858cae9487042c5f64a4182162f2251fc10b190528f60858bb8933f0f444cf4a3b900a305a2f7c4ed00d617ba51ccaf3017a313a11ac23b046a40d2116d09d20f608b4862407b80f601b424d4a37893a222424d45e78bce2c0457487ff15fd28d67dd84591f6528ce4078805162128c656a880f15b922262d685d6905b222441644fb870213ea517c8770c324dda419c5f5017a20ca516c42f12c201146f14a2b8fc21f8c32e49eb93d62b0c05f8ac493d702ec05e8b50907301c4228457d89ba15ba098c57d02611fd63fa8b210ede2c8a3fac7710fe91e7e4f5883914561e7c23690e2945711e49fe4a2982162fec3b98c549407042c5d893bf17f5278608589af187d270e7c584fc935f042c4028c829337042c4f04993901e204a4b6c7c7225d226e44d87fb100a2dca44dcb99101e2dd2444c80f10161fec636482d905a20044028c6a905b31bc40a8cb0904f18742f148178206388a409c805183120260588abc9007042c4cd40b1821602c23afc10b12d9189e3c98a0284f7042c13d46078ebe104a2f5c4c10a09129625191a483b304bc0948b088217042c40941d586f220b20e0c6a506d1042e44484a50215043e9ea8baa8217043c085862725860752085c89b102e189c14a84a51386042c0ec85eb1ab2218c43781c1021e200c30347ed9ea21eda303c627052a3db41d4860713763d443db8625135d07663f68809104d06f6a09863c8217043c0ec86270a46077204dc10b013606f21bfc06d02d90b26164837e92330e94a1345c18a9a17022a8c7930f3230a22a6c129025e2baa1f7c7930f322b9210fc21f17be0fbc61444f18c061544278854c826304c43b989188ba7180c4c9419f8ba6067a204c625081126fe2f8933a92ab18544aa48398b1a20e214cc07d05310bd61fe82f4883b204c9b443f587d60fd21bdc62108390d861e3837a863b44941b0419f8b960c7208bc19f022d10260ce840890ff1f8443f437f937e2b8a185c37f03de0c2a513c1ef16e50fd61fc83f517bd289688c90db096a3c3a511c43b0022469a48bc917183928861de8ab2943f294c4028a4c943b182c41f86fb1365286e299834a942321bc9c8488b8a822842195c32b1115272e4e58a9a859302f41644a19843a0d3250bc3d1253650a250ac02f03ed284e3c98b6494231aec2a18334941f118487f41fd83fa4c023e2d2a70f8928360ce92068cc3198470c4a0b89461884240905d08961d6c9344a098eb61d5a503c0a9004d26ae69c9326902f205c4d547e98c9a1fa2502c0bd01762e7a4c5c7931315280e3cc8a9694031e449b249ff8be612024fec799186d17ce39684a30cd21eb426cc75b085217ca252c523021d0e8617583ef07421362184c75b09490a1e1e585f5050e0e7c1844237846e3ce2208c3eb0821129626991ad085212924f8c9f11c5a41ec11b903493f71c9c9b349f9811e388a4f5c83913d527de769822500ea13b24f9c3a5251d27c64f88231047a38fa4f8d09d045e39fa41cc9f110721e7a4f8c46908ea11dc72b49ef84ca0e424f6ce6d2456118c72f49eba85e39aa4f3c04f0861279603d816c93c705dc7de49898876262208ac11523e50a9627a82a519592786273936893bf2c3457749db801605024dac12b0be24c4227ac61509e9164628785910abd24f61fc879311a52176193833e8b770e9449e443387a221721f9c3f302ae164c21944fb825206342dd84fa806707fc01945bb8b76215a068c59b01a126a61c289a8896f12a425b488586f2456c2ca404d87c2182c442804c9337201460a4735879a4302169c3cd05a61dcc39a450785a615f428349978a1e16444a7443d8fba1e4c287843d0ff1264e95185410a3d263e2f69156922b1a7c23f48e7929213ba468c7790ed921963b69178905f17f44d9428781820a1c76d46d989de13b425484470f8518ae177833682731fbc8bc867d0e361b6409c41338ef204cc0cd87df0c56104c25385e28e93086c3a4479fa1b644442388e6c8e1b0e444e0838e8c57066c3ef87490ef204cc22286c30826126c2f18093132d18468a881350b13162401344fb89f612122ddc5bb105d183ea03939302d917a62f38ad9025e2bea2f3c129025630222d1c0bb05151686373885285932a4c05d8ba6821f043c164459586f20f0c20144fd878a0fa4201410f902e043c40944fb825228da0dbc7c3036d13d60ab879f0ac510ce97d898e821f10cc087888909ea41b430889c30b4620fc38286e71a7a182c0cd85e90c4e200c55e84fd017e18ac48a88e7097a128431291c90eda1eb42d0899b088a3112105c413003a005ca03820a89eb043c21985e91006264c307859511a2214448a89b50c5510ce08789931112139c30185a309f61dac386883f10062bd462d850f025610cc2f38c0109ea219462249d987124c9a4eac3d72405274e0ab815514ad273e1c08a82939b0bbc1c481fb065e4dfc2a449cb94e63b6c52640b5a2a2181405a81c301ee03c43c881350b1114c6821853103f127262598de4938f1d4441f49c582ae05543c98b26931f0dcc4c749c39006)) (q (ReplayFast.packedGroup 6 0x321a08dc11b205a1d5a08dd0850c4644940e58293023506d6551881510022a9a08dd179105900e69ff803881131b0449b4039807206741df81171282188c0e881eb0b5618bc2d384ed09d203c407b81c30bb20dec0448351071e0e2c2a787cd06224a5c216826300a6036c16f882c811306741df811703d613b40e1862f0c4613a42ec837b0eca03ec07b80f10b4e16ac0e880391282022490187cd27ea41c43d493890d42046c050801b03fa0b5c18c81b483fb0cd410082e081131d9427680fb01ee045c4a08555000e07f417d90710b7a1ea42a7800f26da1a84216809905c6006c044864f1f2e3a9c7ce90591f2907f600387650c46450c08b894105ea1e9432e882d03fa0c54178899317e50c5654687fb15150bc600382f106820b7c1e48a3112060e145fa42f18f120aac85d89930b0907f63c48007070207f4178808d055639147cc90bb0142011402183070d8e103a178c789000e193c2848fa2855713e404685e71f2e37fc22a80451f2907f63c480070dca47ac7d141eb89da070c96c411b83fa452202fd0a3215a116c7224039833a0efc08d82f112a6480c08b85fd1282188c2aa82ab050218ec27684e9228603c407b81c30f22176402f92d900520dec46b890d266a20bc2d5935f03d60cac18a81e90d120c6401c86b7128e139c577831708f9139e27c8501164111f67d4817920010c5e22c846b146a05e4804403988fa0c5c858903b215a3e5c850874508d600e218bc4e7214642a481c83172101139e22c843911aa236c43e892b121e3f8c931447da16e3fe485790a5210e410422a863520850c6611589808557045c0e8894101b606741df82f112a6480c2fe86230c6213b4274914311ae24348bc85ab01c2070c3c885d90efe0cac18a8319242e0dec029935f03d60204050822b05560b2435b840b820e2134428838506ee245a164c38506ee0b2454742ab81b6102c1558f831f3a3e547cc8fa11fbe3e42155c2ab16f20ef440293eb1499102e7728edf1dc63b9c77793df1dd50aae155812b188e0f3e4028c8c85572ba44028b008237045c2fe819d077e188c08d84e90fde45e443f8840851b1b945bc85e88237188c08b811b0bfa372c3f7411b8b4e14ec08d853e82cb0f749d14117822e067414a86d509520774205847d07c21f7c30289910a522024311841d1a7a139c1ca87770efa1cb415480f701f6072c0e48135077e0cfca038d46822f14a40ee841d052a101c146811702ca2a5422181dd0c161f7c0ce81c30ae24b1c254815f040a126c47a883e822f077420e828d088614a414a8407022e1cf424d41178556077420e8295051a2a5430583e10fbe2024311819d040a1e449b7851b0e4a0dec2538d3d1dae0ff417a82df022d0aae0ee828d08860a5430583e10c52220c96341658886077430583e125a2125c10286cb27164dbc0b292e2851b077414a860b157a10743af88090c4606742db89d713c234f441f808d1b96028c38282ab079e0a34970816709960e2c723452983ba06745be8b7b0a521f7c14a4b7d89461b5414a4b7b83ba20245bd838b0c121d7c311819d0b6e275c6b984a50a32128c20e829510362df25bdc4a303ba2dec20e82950e162df64bf93e896f7077423e829490371c1c40d875a89b3128c311819d20b619a42f98481089613645154903a0be02f44814b79817a02fc5644b77900a290a380c7110e012dbe0588ab885070e241414b65800e0e447ce4b6390022cda5b0c3e90dd52d7e4008af4846f08dc6f98f4f045e3d1211bc2371bde08c46f64237847a08da36fc6df09a92d765ac845f1ce92d6e03f9411277638da5acc9ed141e11d422e8e62941f11e423b8a0e93db27b4915847b08ca43da25fc385097d18d631a887a8c570f5c3154b57866a2d5619b82ef071d2cf62a18114875f123c36942afa11208c4116427387460eba00dcb3d04e60abc00d4447889a111c2d94b538ae6120c7ea4b5182aa318a5a7ce011c0a11ac7044b4b9c66395c1188e2494271e645094b49a14e42e42578eec911322243914b478ade4f625a1d0bd1de612bc85540a594ce4e540524b3d84e62cf423684551cc52cf672b846121a12ce64058b32966320544078b488bd717ac32e40a58e4210bc8a680a4965f12cc2568efa96432c846264b238c1a158a590c805192d26561e38994963b20145a54b05900a2c3a55fc9df025e2c121d0cd7d074127361eb89cc95472afc4028aa291af17f446b498b931615446314b0b902a200462241ad825606b2489c3c712252b3e2c98b0a95932b3c5644b0d8c320fe44abc957037d2c2e1bc812f08452b3e4028ace960713fc9de4903a28a240a008c4a30c3a453c00884ee81cb17ec07291a095fb504c926914e95ef17ec9204aefa02642dc0bc8fba8cc319847be8ffb03063872330c6611f3e05dc725466182fa05e4705418995de19840c481871bf52bbe7088ff7030a3dd2576c3bd01762c02572c3b700fa0cba51dc75326451d7e1c283810ebe2ae249cd0bf24851b8e88f8f21095e43c2325c6b120990d9e3ef83db24060ff430f819d0bfa0bbc329864b0dba1b8c3d38939271e178c467841306ce0d3400b8389044928661fd87a51431257e04683d112bd277e51d8bfc8217042c4ef489582162252571c10b1ee12b7608591be8a17042c2854adb8216308a56bc10b1869) (q (ReplayFast.packedGroup 6 0xfa40dd837303d618ec5dd92df0176265460341bb83522014642852303d506a615581a906e60e1407a880517c631d44078c8707422eec1e280bf09fa230444b85a1107d06a6155880518ea0f1c9658851117a06a41f48982835303d44028be281eb20142a38805101e321c0d489af070a170463a849318f61f7c07a83eb037216dc1e28aaf03a602fc89c819b07c234f441f88bb117a19f4373886f1126228c145826d073e1cc445b8c0713821de40b582a902a606ea2e0c805101e321c07a81b9102a171464245479616321207ac8050a8e20144d78b3b0b6e2abc2fe81d106e62054642838501ea301c1ed91790dce10cc96f8c74886745741cd843281eb20140d489af06c203d22dbc805177607f41d0c805074226ba2d1d19122c5068631d870b034226ec2fe861d0fd9165e072926915fa46d22c4c5890f921ecc4b645898b1244f43de912c8b131eec3e891328a9f153c3d987c71f95153e7e487bb1fa114ee29d830b861614fe402880103fa2ea431d8c408a770c2c51e853b0c06266a185c53f061621c41fc8805092641f461e453f900a2aea185c8511db60dcc0fe890d100a228c4498bf315320f2c05f8b0b1a7a20fc620876b0dce0c2c4298b6705ba2f4a29dc7fb150906a662281eb18fe14fc1b98c450a9e0f1c29d81a9034a31d48378aaf01762eea29dc589180e153c51f85fd078e0e14434886710a2225c45288bd155e14ec1cd839904e21dac28f87ef0dce0f7c2d18bba8a7714ec51f45898a9e28fc2fe83c707b624343f78c7b0ed617c498893428a9f04a40958c7b121a301a29fcc450a7e151e4078c868a7f31fc51f81d116760fac1c2941d10de22ec29dd13917760e8631d83a08a5f17249cb452994922de456c4509940a29c2279cb4f09e63ea423c8fac89e711cc2368fba89732de457d80bb177912de52a8a6b14c62b3c532440b8caa3de21c1ca9d13d22a0a1bec40b07060df455c440b952e0de454f43bb907e472c0ee43a1902a32121b9caf9100a2b9a13dca67285905ae60d8805185503d62498c7a812f025c0508071092d02c655e83bb128a09ec0ee860b133610740588b6f05fa013456d8373158e2a841f0860b071605ac54482dd14062a5c79d808b01ea4e2c711416b95b62a043ca82fd07160dcc3ee811701721eac0ab83a0816302c40ed816b081510e67fe8fa502ee393a13dc3bb083a4d4421c40b181620eca0b5c117017209ec0b54439877610e40ee447d80c2246c033443983b610744e380b1009a1cf43af838b022e09ec3d59049218e42f433381031c9e0814952908b00c208c486586ef0a8e114c26590b2881f02cc1df440b900a2b5a1ddcac5100a292a1a4c4f511620d221d9c80315710d8e0498095026a1f042c4431d93da2d645078b5d1cc10c5e3c989fc862304a409781d90ff62c1a16bc6450cb109f6515827c840317ec251882682bf045c05c413185022bb451040f18fbe20b2033c6971101006627681c9022e25040ce8039074a006409880f10f22019c0af851b282e169c0e885ab000e0f6c16b81fd063a080427c82c9989e1fec62841318032188c25b84f280cf03c42cb87908033045c0e8831100720e9c1d28941033a13b40e192d90b56019c098820105ae0f6c00c800701b60b2475f8f011d56193c0468de3145a3bdc0bc8ee7245a116478742c996f20b22100c31704020f5c00387890b0a0d447df420181b60804087cb79021e02ec5744201905a07f404682011bc61b9c31c8756862f0e9c1d283db0032001c06d83171d560d462e0854d15a90c5e5bc831720e504c61d383a502622a645268a9d15360c7425c8019134104c61d383a505ae0f6c00c80070dca036c75588051441019e27681c30072067408b92d90b56163407d81d1062225040338131063b0b5c55287fb154d0b5e16b81fc82630e9c1d283db003204c454c82ab900a2aba098c2ab149a2a7454d89cb02622a0a155c385136e0aac40286eb156d0aae4028a5280cf13b40e18039033a045c96c85ab0b1a03ec0e88311074e0e944a081b90aaa0aac1ed801900ce13e4164831797562fd46238ae90702257a164c805181e32345e183611601019e06d80070c9e0b247508eaf1d52019c34a843911b2215418b8ae718762fcc1ba894f0a22056a18bc385100a31ec57c8b6117c50b265bc9073100a31d2155c11709da070c96c85ab03fa13b40e18039075642140ce862309d217641bd811712820c440e8914301c203ec96c85ab05561e943d1865d09ce0b243ab92170e12006c1f182e1049a2762164c3a50d8e0c741b192a105c10aae2a782ab07ae1c7441687570d421b441328317128e0b24046840a862f153c21681fd011a139c3ab86a10da2099c6a58e408557001c1c585bd055607f2188c1170c46169c297853e85f7277c0948abe85eb10b490b87fc85e317e445c40398a5e00e20e5caf50ff62bca08dca510ff6294a01cc0390776045c4a08623033a449408981d1210a13a496c81cb0bb20dec08d86a1033e20b424986130b561ad43c7858d07660b7c14787271092153c1b1836f07220cdc09181fd05ae080444d808f03222164430885112961f643f38af3154a316451c81a685af203c4028ca3158232644848b10840308045798aa5189e242462c42018ff64fbc62d860115e907f60f58c430ff631120f5c80f100a) (ReplayFast.packedGroup 6 0xf840b793b3263505be2fe883f0e0626cc0e881470e6e13b2019c0b90d9e49d40198dcb065606d404582e7079645541c7816f1c86393c2ae8e1086570e7c4028815172d096e41f825b0eaa1b4a167ca65100a29b212dc83f059e17bc12d42cf8e9e245212dc03900be101c1158d3d107e07441f087df097e1cf48ec825b08fe12743448dcb05020a8c14982d9036a4c6c19584e7080238dc72f807f1ca60cec0348673059d12fe04687550369127e0348f46893b07fc23f405f9a7a20fc1f085fd0ca218b43ef854505aa24342d685410eee4c6c36d88410d46017c04482a30e35017e01c83410722028402f4141803a05021e5c1a922aa0d020bfc3cb15e905ee0c4864902f605fc6ff449b8d621a9400d449780be00e2242c79f093e00e220bc33d0afa14d43034409902a20045a88b3687ff13dc01c43cb8256316a1d0ca230e6610ea1cfcb1316ea24f45b5431d870e0c721b9c179030205f470343678702277a194c3f527990c761c28b708623452c463430b89664ae20ecc1d915bd0b3e46682132876394a144c44f051213b215bc5170aa50aae01c84f312a225c2144c69f003509b62fe8808844f20fc136421d8cfe47720fec6050a4907ce22184968003140c44a88ef000240aa0f8c311132507b6383875b14564eba0f5c4850252089a0dbc1b7038f2b044028aa4836f1fec4078aa683530e1c25f4163820604046ee405f80be352c72084612141023e04780388277127418e8038823f2d2477184ad1dcd02b65208805154102ae05187e50e7202c420380ab023e02b409d80c90c2104ee051811f015a012c3f2873901620ff49048112815b012c20387e50e7202c40ce87df0f8202b469e81c7236d047e0518407067e152c69e40ab8fca1ce405883fd0155028e3f2873901620ff405180ab802e002c0b1879c8037126c00d8038814704ec251870b07c24dcc305819d10121f7c05186230e4a472406584d70f15028e40483e126e6028c6e587e50e7202c495d83e126e60ff4305819d0fbe28340d481cf0bc647242098119023e0cfc93983bf06da0b3c05541a98ba206a406581af25ed06a638592b682771c2c3f28739016204ec0b1815d019620f209dc7e50e7202c41fe811302761f7c204416b882e00e207ac5670b7e1592057c039014227e204fc3d9036d00e607a8c4501ea027c5f980390ff64192053c5331049027e057876b01ea2aec01c85f91532027c1b983cd02d616342d38c3d0ee204a430a879309f6310c0a68155165219bc28f83df0dce2ea405d899f10d2225c42980a682d703d455d86af007102be07a87fb18861f7c55d80390bf202bc0ce861f0352144c2f181eb02d62fca0f5c5130b4e1e041ed938f07fe130c278416b807202bc0d480f51576169c0ce87fb18861f7c2fc861f0a26178c0f5816b1532027c1b981290652229c435899f0a7d07ae0b390f309ba25ea0d4c0f5157600e42fc92ed01ea30f407a80390b1a1fec621809f06e624345f981290702027c1b980f500721fec621890d17e60f343c9861515322aec585853f188202ec4cf886310d2219c4ac8897114a20a418687d9073e0e6435a87f90e3e4b6c3ab40af81ea1fec62180391576027c1b98b290c3202bc2c685a7187a05543c984fb03d902be07a8039165214ec61c91a3157500e607a81a901ea00e461e8c3b013e0dcc057816b03d62ea41e889470afd07ae07a8abb0c7607aa057c0f5157614fc07a821d1652027c1b98c3b157600e461e899717e61f7c1ed920305de164c09583fd0c3e17c454c82811ab2218c43388ff10b625549b8814d16ce073c1c4913f015e0d9c13f40a7a24a2f4a01cc0f5157607f42fe87df043a2ca40ce8c3b153214fc5858c410512163405381f107b6235c0dd877f0ef215f40e487ad007107c604f828101b603d461c8373187604ac54c85f11ab2219c47c88a501762fcc0038381032a3aac39a84ad073e285a053c09f06e604ac2f88d5910ce23e4452886301760f4407a89d109564b7c4dd8bf30ed60dd44a78195070205ac2e185110e6a0c3c2ea90f3073e07c40f9808301c2029a144c0f505722aea136d17b000d087604f897683db24345f941bb935a235a04fc0f5188a03d455d809f234607445948a9907f207b45e980e7118621d444f81bb0e3e487c29f41bb83a2128c30e860909de41740dd80fd2316463c2a1892083db03d455d809f033607b410087df03f907b607a8abb013e468c0e88b2903761cc40f5c801188106ee2ed850d0c321634251861d0c12066c4a084ef086e15bc07080b91fb205544b7409f81ea27846228c39013e17fc07a92ed03a216cc1858b28813f027c07a89e116163104622916915322f4c61c85ff0ff6310c1f0863b22f219bc0e88ba90dce1c1459480bf04de230c073887110ea224c427889f10a60a24083921f056e0f2c0f6808101161c7c1068bf316ce28743bc86c1055209ac94a885c813f27840e889e1161603d46208a99188a30e42ff8b2903fa0f84337853b25da16342d9809f02d6251c0a98b0d01160b745b3409f81ea30ec1f091790e0a1bec3ef83f90c321cc40cd809f17e6372c3c58381025e051417b851911da05341bd85a2813f0f843ef819b01ea28744e08a19043a1e940a6809f12620dbc5b3808b161906a63fd8c4281eb20540d480f5100a26bc5f18c85155e)))) (q (q (ReplayFast.packedGroup 6 0x1ce4058815f10162b7417587ff15961dd409784f682bf076c5688a8115b60fcc0af4881900a2b2a302c67b10510abe15790468b4317e42d685430a6615049ad40ad815a0744442837d81460a52056c605110202b40e88ae2815b0e440e88abd114e022c1be82950766182c1f0899b015a22340f780bf0b42388c4de8eca914f074454b8805152522160e8841c9103074408b484d909a2202405c7ff15ad1b2601d89270d0b45dc43e902f0841197e87586852231116e23d84f9164107d640582650cf219d436386c90c82116c0fa841c88b742e486e8267110239bc21b803902fa192a0fac6750cf22bdc33d880b00fe0994364865f04562214851845b007a099c12788a71c8a420c41b8ff502ee3e640fa887b1236231c85e857305ad07d66b78d7103ea47447738281008e036c9c9920901b217fc4a884a91a91221613386790cee202c44287cb21bd221640586790cee1b243e586191ce2221441b817d202d229e85190b50072391222dd0a3215a099c22d8e4491470c6c8e7489f93c6192a449c89321b2394c23290cc9127224c01c845b21e9224e72f84571cd5220644090dc903b136c3e7881c90eb21d455148859ce200e488a4881a1f2116c7374875902a2a92438c5d1175521762a985e3008e04f497f480b8d8e107433a8677239619e43648af71016215420e8af708f60ffc558480b90161b1c36486750cf2107457b8855964213e4551484d909a11542308e58909b434c2368e6480af015c048483d87ce1dc43f8912a905f311c2f88ae890532d541c848279f263cac7568fdb1f8d20963ab882c9037382422f8e029033206c40c846d08d6392240dd0a31c8a11cc85b48199c820f9c8524817a02611b480148038b564d023fec80516291fe64028b188fdb20145a647dd8f7a2cca1e2c38507891f6673b846122011f5e22d90088f7b20545b1479f8ed613ea30cc61921f639c422d90de8f2b0b5c424478fa23211b473d477f88d611cc73747658eca42e2207c40f0bc51dc6236847721c91d96725846d214d1cd66e592428c33186486a84611cb5186623686188ddf0d4400385851f45193e1c48334861742f472784612165047e5a4830b023d192e88990f917a240522e4cf15225612cc88845a58b4a39ea2e3ce6b139239da2c1c1f106a109b627c81b683d3193c40485fb0bf21bbc13681e90fe2140431781b703a602341fe81671caa028412a89d883d320242fc85fb0dde171c2e481d30c5e0ff40b390f30b0613949db864b090a418c0f4875705c9192e050864b13b1193e40485fb04da0b2440485f90dde17ec327826d02d62a7462c808d266202f427c934a8e4f1fec62d47198712098419a4703a626044436883a304aa46aa377c5ff04da0a5236ac08d031d1b3e85b90a308b242b2361c01d001e261235ec75d27411ae607d81d28d63122c24490268d5f16ac8d146978c02084a34ac7fb16e906263cd82010312250232ccc290ff6309a32ac57d1291193e575816b15d1192678084631e1d18d677b8f0f08de3c32314ce5d08aa39a2311d0e121fa116c73946199cce1154738460991a213ea303c7650f4d18160e888088c0706bc99c449f8d3a127a300c91b0a5f249428f42078a5e081a2f7cf291249000625780008bcf200440a8c508ba320145e145c590fe1e2a2e0ce7f223a118488441ad835a29fa2dbc5fb0eaa1d4c0728cdd0b2d12d604780a10b6e12d472984b31cb112d625784b51cdd16de04780a10b6e378c2dfc4ad1bbd16de050808f1bd1169673684b31bcd025e04b8484835b29f45238a7b035a29ba0c9c193020d168603f8005102e3cea2cecb11130e2f322c7c5ab0886464a2bfc0a109f2378a2bdd1c9137221fa2b3c38924fd15962d584ce8ab72cb44028b448a970f4448f42b38d525052110ced30566088400d45478276150400d43c5878a1042281d1fb0a0514fe30b815510de23fc534856101c2258a29dc3bd154514a62ad8ebc8a4b117c22c90de88a743bc234912c8123114c048451f88a61af2285c4530a1510862298420887f114c21f450388a647e2238c4530a0500e6238803888e711cc01c446f88de00e227cc4f9007114062d2803888f7140401c446d88da00e2235c46b007111de23b803888f3163c01c446788ce00e2232c4650071118e231803888c3118401c445f88be00e222ec45d0071116e22d803888b3116401c445788ae00e222ac455007111d623d803887cf11e401c43c388ea00e21dec6b9007107561e181d482630ef4098400188be0002052c3db0149068629181a0833f188440d40678bc2067a030c06100cd087e1f3821e8a2309b44d945098af6206227ec3ab15c913ee46b8808826709b409944f78786221221ec615087913ce51587d689e328ac46544e7900a203c64c44d7900a203c5f744c3901e2d3225fc80f1799127633c89e688ff005c4ed446988d200e21e5c59d00710dce8bc87190a3d0ac609d801b0b56169c216407380e62aaa046c08d0071062628e873282f705ec1b98188826304c45e1425b8c5e15f2105c57d08a10736284852882c707340b18df11d2500ce2fe8651107e00cc24486a3255905be4028a7680bf0e144e7403380be34f441f81d10bfa194431687df04b616ac24a873d00661b0c0b7871b0562194c36d820b0bc505be16c816e86572714708416f907e) (ReplayFast.packedGroup 6 0x11ac78a46db9e921c7436d8dcc91273c0c22f8f148a4f05ac1e590d88083186c2fc804088df1d4c231d0850c490856231821486c7224c1b1889308de395422a8e6088f311e48678fb50a4e440a476c69f110111be449846108da433a231c46f0786118a237c46f08ba11a4868446f88de436a46dcbb301762bc246cc8d90faa4e6246ccf150fa63ba2237c45721ed118e10a846308de43322c0cb3916690b4e30d859305a6160246bc1310ffe043a229c67d11510f261e48453078611ac87348d584d60b743d7423796b608dc08081031bce37641188dda91a33a747b281051bed233602790569197315c0b58b20842b085486c90cf08be438a10ac21521ea1164888421588aa11ac87f40a3842a028a1bec37d01450a5614a80a2822f045c05148b795ee028a458d17d014502d605a80a28b4316840514207840e028a2b2c565014514fe29f80a28b6f16dc05146c38d86028a2c7c58f014506260c480a28d5f1abc05142b98572028a0ddc1bb0145096e12d80a28b2f165c05140338066028a0d0c1a1014522b66a780a28cdf19bc05142b18562028a267c4cf0145229e8f680a285e30bc405142018402028a072c0e50145222644480a28023004405148239046028a446ca370145221649080a2873b0e7405148819282028a432d14f014506660cc80a290ab267405145878b0e028a249c493014515e62bc80a290a74c6c0514841a36a028a40fd07f0145204e93680a29017468c0514809a342028a31dc63b0145186e30d80a28b4f169c05145ad8b5a028a2d5c5ab0145187630e80a28bf317e4051461f8c3e028a0e8c1d1014518c631880a28c5f18bc05145ff8bfe028a2fec5fd014517ee2fd80a28c5b18b405146df81461aac2fd87870dbe1972401c0a312821f9635185928eef286c39047758eea01dc3e487770fc71f8c3f28e7308d63a023f2c47308da447a3bbc0a3094618742fd87e50eee20246df911f1b8211dc401912e9013028c251861d0bf611d41f38dab222e36b4401c56f12ca508a3bbc4151ce63a041e187768fcb028c25185fb001e10ac3f28e731d02335466b83c304022d1c73c47e58146128c2fd87e51b7e447c6e0820108ee2d1c89747e58146128c2fd847507ce36ac88b8dad168e08023f1d0f11cba0f9c87047c98146342c01f848723191dde05184a30c3a17ec66a8cd71cba39e44b288ac8eeb1dd488590fd08d60f9c86b8d231cd11dd63ba845f0ebe1164685804521c11dd688f846108aa3a0469190f08ebf117c2338e728e23028c2fd871112f90b36051861d24520b344a047278fbe1e2452d8ccc8df31f8c3ef92d68d9b2cdc3fd8b348d2f13e49f64625a5da028a310c1551c2d182e80190f10aba43422e8d0012012116480945b5903e028a22dc62713a63ff211ac45b046a09c22d8c34513ba33322ced18d0145164e36981f50d99141e03791948a07128c31081ec883b2544005927685d712b42598efe83b7115470a40a38146076a058c6910d2d028e20e873901460bac05844f78f661eec80e44e78cfe26621f9cad10c760fcc62b43ffa6ea3f621f9c80118b50fa63938c58855f143c2c988c4842b0f7c33791790e261d7410a423587fe2152116c2af046a08b21e4d11d21be11bc88a42c989ce0b221bec76d2395070616981c10d990d8e23b845d08d23942169c6d303ea459a14ac3db022d0a1e30b856284e32a6c4028ab283df1e4c53641dd91ca4bf20b7c16f14e5069653080c11489057e5588a51018229d208bc5fd10c9042e8d980f481a301a428140b58b564bb2055c0a303a202ac06880b517ba4b0c62740d1815603445ee8bff176a2bcc1c0828705ba289a068c3c916f2028c30f88051832034458840b58792028c30f810b022e034405d80b50ba1045e05a8afe821702d460640d1870a04a44ca81a5100a0e6443382d310b6229413887c9032202340cc8ca2816b028c0e88993070a028c30f880524da2f34588859d0b1a0d8409488671946216c0cc815e8157028c30f80b5079202ac0688117017607745ff8c4f0252267c4348867112e216c429810b0dce02e407290f283bb0fa44ca8812822f2ed44028bcc81a302d45bc80ab0792417c433885b0146187c0688bff176a0e04143810b03de02e45b990f301c220cc040808d0d96200a085c3810252141c2cd819118b2066404640d187d226544c940b583a2028a055cb11100a2bca051cabd083a1d7c0518a810156290414a80b50dce1c2c52b80bf0866270c0858a4305ba02b205ad349052902ae0ee80b501a1028e0ee8805157a10742d880ab0a020a540518ac309f20d8c08b8e6a86c70ff41028d0b2816026208bc1170b6902ae14a83f3083a0344055820506c600743128791095213ac277844506f902ae20e80ab07e61b2c068819d09ed16c606883f3157a10740ce8081011a1b2c14a80ab09ef1214312936107671f7c69e883f0eee210416a437d87c21ca41ca41d58c7a1be2068c0d10839057e046819081a320241d981dd03b60df40af8ad103b62b0c2f6811702be2024514875f15a204bc05c930f01a1057e0ee888103b6057c0978379052a028c30583e113361fbc41f876b0dce075447e8805157a290452b85ed017e455c4e180b9276e2dda068c1db015a2af406885b103220a54040808d015645c21f9c0ad03b90bae3f2829482bf)) (q (ReplayFast.packedGroup 6 0x377418381cc834b0ee45318a4504e206944fa43b9811a27ac6ee431b8b4e150c2a085ad01421b4c33c86d110921a7c35283b90e4649dc18d82390eaa0eea11cc2c9113606dc27c823886370e441c78829159a4f6c31589f306364ed4170428fa86a1aec548828f13aa074a178c2f10d9d0ee621485ad0da24ba447642f185e2115423590ae84930ee412486a50e050bc6852845f214107862fe865081d701c43e7924c81ab1e241a080ad1c223934030c1550fe900260308009109a03543f893f30096202206ac0d5011a03ac06a846108ca444c004884d0a8205461dd81b681d70354004884d21f211dc3ec85410012213403080d521f211dc3ec8d971f0e18b41dd80eb1e0e04140db40eb809649dc9f980a72565035673780d5001221340308e6508ba1f646678f8701d6012c9f980a70c5a4aca075c80901ab002442680611cca39bc22e87d90fe215041dd826c80c300240308e651cde117c73d406180c20f9c230910680c3446423390f88073297c3fd8a5c80130024030877f0f1d00de0058015107e41bc06a400980c200dc00480391cde11a43178e768073018401b8009007211b43179112806f333c2368da4801301843128837082a22dc20e866101d60bc44ad8e3b03c2254400a8f870caa37d470e8e6f0c3a207474182b50172052c0a88de9006e0404004441d85e225447c380610c4a195441b8415116e1a8c22385930c3a1d4c13289ef0876490c1c7885d11e62a440e942f181d639bc0308625082a22dc351857300060bc413289ef0da21cbc136c26d05910bc63df8e4a81d70184312858d082a1a8c21b846d0c96023420e40619f0e03ac178806110160cf645b84a30c3a17ec4b2856f100d0186075806105e336e46c58679111d018619e80eb00c243748758771106e401417884dd1ebe040c20ec08f02fa1d7c3b242f180c20cf486e877101d643ac41b90050c3a3e1c17888e7083a05dc40e8fae883b0cf486e862f0ee10bc67c3847480c3187419e80eb1f0e018420e82f10fe2446423b883d08eb18bc2b7441d9f0e25ac20e85f92232178c23b853322550186391833d01d6137426d847512b625ac20e91190e8611dc8958541106a41dc7b79135213244dc7e28061229619c223ac5cb067a03ac225862517a2169c41a87f11f8a05dc80d433d81d6396473d8679067a10b421885f90016254430d85a70c610cf633c8ccf1f0e2024100804b25ea14cc40540eb81d6396419e8e77078639ba19ec33d0b4e15cc00184750bee1ed47424475867a15a46678f8704010cf666786b51f0e209c4ad8e3b199e3e1c391883512d638ac3a18e0b0bf21504299861d067a3a142f18df50ce2136c43d847d1d0503ae1f3881b011e260c44f895b13021c8c41a896b0bf215042998fbd02ee0f9c23a84371f0e3694849807f2246192c19e86710d523d8c43d9121123603aa4c0cf871301227e1f38475086e3e1c2d38569113e3694100489f906a10b4320889e93070f9c23a911293033694413c8070a660802403c8090402012c97a86450c82201c209481b87ce4372401c0a10456099c12688031f76346468b848700e23eb431e84691d5a3f0c257881b1e5604044138271249a17ec3e7481b8142099c2438fad08d23f0c20f80710c7a3ab404c84e50b3a02841338fc71f9608d416e82df01fa1fdc0e881309007099c7db47458e8a117c2358fa68e8b3edc22a8fac875f0e441a08b651f32117c7cb430b9036381217ac70b121a0f6c17a42c38e8a061c161830b075e393c4018aa30eaa017c45881b69007061c739880312fb1d4c2ee480389f225f4401823492fb19e43aa8881085a0b242a083ba875f39cc33c826513de0ebc9458755116206dc27c888105910c2e18581868e8b061c161874506170234047846106163f023a2c7391ce61d142ee8e8892b3435c45cc501220a061c1618fb90c7239a4046808f0617060c185875f84ca0b3a0c3c1870c522424235845f21ad18a60c385010c52441422f91168c530a1492a81870c52117c3e391288c530a140c392550f8e443a142c1870ebe39a41f390fc830f442c0c38e8108c2447a0c3d10b0a0244bc88f845521e2495489e92930f96431a0c2c1871cf206141424187830e445c23690e908af25643f84187830a061a142ce791cba11a4739418788ee00e48704185830249dc3f8849d0e46002c0258951030e061423b8fc0830f144c2fc8679111e1a8c66a8e2f1bd622e426d82d30da239cc744875504560a1400141818c5206040c3846508ba39ca0c3ce69030a00e47dc849d21ad0606050918504d225f422b90b30302061c808866b1f7125f68558181030e401c3358fb08c5344143148e79230a43a422a91168c53441423091168c47188c314846d08c2435a4bdc46708be3812449c8931e1925c61c8834d071d25be2fc85fb12c125b67868ef908aa3c0a4b1cf0108ae3bda4afc805101e328a4acc5f90c49177634f85928a6b17742ed8535119d253e2fe917892972c943fd8b26928f3eb41f38e00928b0d041c88818928317f43ef857c926f17f411349218546036a292c525124211ac22a91089243435422f90ee9207240c7dd491f88be400a48bcebb1d7e115475e49159c2e384c2358e1a8a4b447429290fa921343f488f845921c1082e03b820a8a77023429d49039f6611647d448ef9df2) (q (ReplayFast.packedGroup 6 0x34f41f086fb067e372c8cf81452026157488f40618b560d04395837f0b5a4ee405c848b092212540e9833f10a61e241e083dd19be226c0309319058e104411640618f121ce40318f5500c242ec7788101036d15b67a48f530f4d15662fd84a30e8e22020d6ca9d04e205bc0d68ab50dee293a2abd1b10169018e7f88eb91fea3fcc0318f2e8a770e1408744118b0a10443fa452987f228bc01244dd983a30bc3ff8c2c89372684526447da52e001a220c47d09361104781449b8aae14a223ecec71e32156478544779c363cd4081901288eb08c46ec43958ca6130483383a5072911765a087fb167d0f0e449864908ba0f0c782446992da258c22e84691de9119e31a88ef078611a477d4465904609b222ad17907764be448c443b890209b2217c4f902d623aa216c26b204e0da450944298c324fcc20ec5c1083a119c22f8e70883b399c1f390fa87731cd496f8938876b18744ff43af901e1fb21d4c1f72336147a1c6c0ff020204146fc436d896616fa1aac2f10f961492199c01b092e0ccc3e589390c310d160d287d30f961702199c01b092e1f2c3df81f50c3222a4311432f8c1222c2188c31108c20f9c6ca4311999a117c661416999a632e465e8cb7068a335c1888670815f02bc0b443219a162192108c50f0256069c2f882108637128c30e88e711010c56038924d0f922102185c06b10c90c0e31e859c85f7277c17d8fa91f320de446542899fea3fcc22a8ff084771744144823b1ffd0b3e80e845f202d05a60b48e14815f02bc80583e7201101f603e90010fae385a03ec07d08c211b47ff428988d61154805423b923e17420b0c13b0a8605820edcfcf204605dc744416182c20a3a0d2c1a503b642b41f390ae83b7119c23090b682c305841718177030611847f941d7811a06da0b4ce1b08be385a0b0c28f034a0b8c0bc8e1b08be3852047c01503b6299c92e81d704ea15d42b6816902c2023c167819b0bfe25fc181823b036e13e416480cb05110c0e00a81db059e25fc44d42cf84ea075c15bc16703a5023e047808d059d08ee736807f16b608ec1ac81a4851f0c2c1478fb708c23eea159c61d09d10a3e185897b07ce3eca0ebc1db002a0acc0eb8171051d075e316862f0566076c92e80150aea15b40eb82b712fe2cf44bf87df03a60e3c0d4819d0386058c1a588b10dca0eba15bc01503b6497431781d705660adc91a8884856f070c0db838f0352058a0ebca67085e10b44b3800b0c82075c1c78238856700540ed8a6712de20844b084c525324a8c1dd827524ba0acc7c3857085670edc1d58337071a0c0c18a808d0e4d0a3e442842e8513129440487e1033e03c213cc7451205076e7b481da84eb00542d941ef83de33342358cc083df0f9c2368d8883b7005400d85750b65073655482e6824f245440b847307ce4002064c7bb1cd901f60ed8e12802b00540648391039a074c548943700fa16b405081ef01920e440e681d3152202dc1ec813d071e0bbc486836f002a169c05c862d0b1a0cdc3c1924310921a7c31181b71136120409382c909f2397c2ae896883df03241c881cd03a60f6409e80150b5a1a8c79e92430c090736064838f002a169c2d681cd106e252447941cd839a16b4064838f07fa0e4400a86d30b4e1e541a681c324c90736064838f07fa0054316903d039e03ec79f40c9802a01f42d680a10b4e03244ad849b092e490c3e58618819316b400a807d0142169c0648497068206a417781ef039a074a0f7ca91027a0f64a19832e839b0ff43ca91aa819316b400a807d014217e435186d10cb619d433d92410471005603e85ad0142169c00d8945002a20640d482ef014e0e8c1fe81d3152204f492b829b065d029e177895b12224c9a00ac5ad014201f44a2890d0b4e006c4ad80151a52032409387e2802b16b4050807d128a006c1c7801507fa07442d3895b0c5a029c1a681c30566243442084ef09521f0409f8989064a014c4908824814f0e3c1fe819d0c5a16b42fc92eb0d5a082c0e740158b5a028403e89450036169c2fc81d3033604f400a80a70d5a34a495d820b1311029e00a85ad00fa074c2d3862d0142006c4ad8945121a1f8c09380c905e62a440cd838f014e0b841fd834d13ca145c1009406819316c444d40a7827a2a440cd82ef003617e40b280c9014e1e0c0e6905d0bbe1374253865d051218441aa9286839b0bbc1fd827505b603c2053c5f913120adc03b879b241500562d680a100fa25140e983d9027a2a440cd838f05de169c00d895b0c5a17e492682b30d52136c00a800b039a0db41d882d50bc620a415380a7053603620e6c2d706ae22d495d874704f216ba093c08d0642023c0f740af88c2119c809407d8a8217e4057807d077626ec46487ee80fb0c6c2d385ad00fa049c1c883410142226c1dc831880fb02bc2a185330a8201f41c7888b09fa0f5c19983b5040101f605785430a66150417781cd066e01f414741cd87520eac10040af8a8615042d68723015e0e441c78829121a18ac1ec80db039a06dc1648b790afd02be18d85ad014216841a080af046a42dc29d8e44815f16b405085a106821c8c18d85a70a86150405783bb077216b40508238815f02841a08723254602bc11c83b992b606940e6c08f113506967228e4308be3922057c0a10c760cfc0d28319011e02bc4ad830b1c9a) (ReplayFast.packedGroup 6 0x4de21b804701ae461418280451a1610c416b86290aba1a0c3218641013201b403791a70bf21f6c050892f05be18942a185f90b32098c9ad83690b7a189c1968eb881af011c21b861d245201ac03ecd0b008a0c0a023c43702a2011c2fd861d0902128c3a784d5116e4fec7c385f2808f054421b816106c609d40fa80b9008e176412087ad0565011e0a88437008e17843a982b2808f18740a8843702c20d8c13a81f50d8228ac2d985f90bc6129c04480470eba10dc0b0815106c609d4311855d00fa1d4c16e893f09d9011e21b816106c616cc2fc861d02a209d40fa86c11456178c2548553008e035c09b892f027d04de046861d086e05841b185b302a209d436083b302960e3206bc00b002e129c04480d7027a017c24b838b0a0a0d5c1ae879d00fa055409ac1f714b1035e23f890d036d011e0b0843706c616cc2fc85530c3a054413a81f50d8228ac2f184a9026a011c06b8027026e0d0c0a8813f8eaa02340b0869707760b22023c161086e0d8c2d985f90aa6054409f804704520d54046838d8eaa1a5c1644355886e05841b1827502a20d0e132805f092d08a60b0843706c616cc2fc861d02a209d40fa86c11456178c25387550b3105860b0845702a105860a887f1093a10dc13a85410c3a0b743aa875304ca0eec276893f08760b8a0a8c437027616cc00d8541083a1f1c0b08437027609d416e85b30036150c14785411cda02340bb80af127e13b43a8815082c310dc09d827505ba16cc00d8541083a14cc188845f08c2332c1008723068609ac0d2816104521ee47404343886e04ec2d9801b0a860a3c13a822b0a82107422f8461062214cc66582010e4638a4338887b1236092c71c906b06760e2c486826c8657127c83543139bfa388c0bc8e0c85d34aec1aa42e783520e3c0d241f183e24f0a117c3d518d508762c68423075d03fe07f838d1d3e040c6f541498b621bd41a1822f1ac9038e1958e4e81533e1c115880b002a0524054888105d20f9c0718313043a19fc5338b5b0622080412087ad0e660b9a1f3c80b0456005417485b3015221940a484a30c3a17ec93488b7009626f49fd8a671042023c8138b5b07220c4410087250ad61e444b892a915990c4e43285fb231626f400d42e9815222042fd822b059a0ba41f383130d0e40a46a2926887cf0b3411582e7110221940a485fb04561d443a99269137a409a174c5fb071e0e4417082e705de034c387872d03a649a492083fd250e10943f084f2815308ac40580150292128c30e85fb088e0f9c45b918b06260a8c1f784450d620ba4170838f07221d6c96183fb267a1f840e982c101521f121f7c5fb09460524405822b002a111c1f388b723160a8c30e85b3089607b417443e784560054974848316a616cc0478a670ade0c641d88970829308ac1f38ed30c3a05221f3c865018622021dbc5010da90d8e24c83628757151c6e543798b56081a000c001203d0dc62fc80150c610d260fa8278865b235c0af4325890a25ac09d43238cce2852189c8b7054e1672183c3bb11621af2180c5fd12cd0a9637388b082330464a0291f3008e16720afc15f054a2de405d8afe854b057c5bc8bc084bb201409842479e2a1eec78c42418a3214542d9420f860a01062d3804083ef201452f414182aa055c4a540dd86f2264a058c61d0bc500b6023814101b9000680c802b1c3e12442459007202200b40008ec6805b40640158e1f0d6a26f4115802d1fce0974120402d816240443478667005a387c2489007007a1d344bc851f0a6e12ac49389251d8e21f48e9904306e20a049228f3681631224245901f2032387c016c74d00570f9c015802d1fce08f405882471e6e040c06380598626142a016c08100b21f1c812402b87ce16b435a802b006200bc0168ec7200e083c7f340b187ce16b435a80b11fce07dc0158031005a3b1c803820f9efe1a1c444820f064609020fbc0b11fce24ac924892911e20f9c0638f370a16041476387b1095611c2058c92710fa0f9c2d680810cce00bc0fb82fd054a041476389431efe0c041838ffd01624092152c92911e2142c1f34247847a199c062851f20221a2c27290228163387c02c8fe7047a199c1f3874d07160e4419d824b1fde016c05840599c3e1ad4152832500b2012454340599c3e0f9c763802b020a0e2c1c8833b0456091c7f7805b0d220162152d01f07ce16b47fe81831efe0cb44a18ec7020a017a120cffd0fa6407a11fc4cd0e724f9c0b8901f1fce3b1c70f901104824062106cae115ea0d2415281cb1002083438f88b109f61de457886b30ed9084628785f102562314108852b11fa2184436818d22a608fc0ab8ba5151e309c05e906f18390abe2a882af07dd09661db8090828f13342d692a281230eac376833680b3355410940578062024402b80591e6904061388523036d00d6030848b092a0ddc3e980351e0a08ac12692011dc100d62d684950922122c03081d300be10443e9810105ba00d47b090d1028e12bc2c24035882201842d5805f020216b424887d30b7a074c24a82dd049a00d42bf8f5c806b0184126825905ba10442d5805f020216b424a849103a61f4c1bb822b095e16140a380051e9e00d48af906a8b0b0cfc2ce82c88aff051c49f85bb10a510462d580b92362074c24584950b5a1f4c87b84110f121f2c88e4411907e))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc3b6883f06e6089c183835106910346249861b070a0e1c3ea87cb0fa60dbc06887a5065e226c11480f50b5602d44098557225a17fc16490f308a6080c2e440f586de1f2c1c2838701a21e94197889b04521e8c249861b03d218c42b9857701ea4f7412440f5870a03443d2832f06de1f2c1c3889b0452186c0f486310aee15cc24987d30a4a08ec199845302f209e416f92fd116e4e4c164826d1449034617784930aaa0ddc1c283870faa1efc3e9836f01a2226c5b5856525be0cbc0528b6903ee05ac35286a312b20cac84740d18faa1efc3e980d10b561b2c89740d18926186c1c287d50f7e1f4c1b781e90c6207dc360821503fa3e1c0ff862280430e041bb8385070e1f543e587bf0fa60dbc6148c0116ea004401080d101ea124c3d1822904aa16ac89682dd049d09563d184930c360bbc0f486310ae615dc89f824f0493092420e424f97be31bc22993dd05be22dc5538bb707a60b22124c52514ce09341d642298926186c365861303d218c42b985770452098412a83ac84530ccc9f8842881eb0dbc3e987bf070a0ddc614838118020e1c5ba80110faa008406884930c361f2c07a81f70d9607a431881fd042a188c16188b8842b092413087030cd60da20ffc7f127f6140c93441fd86de20dc127836883ef0dbc89785ab030e15d41b4901f02f205f47e5873b1d0103d636090bf227903462498c5b05de159496f832f014a314436087a502d643c2010c82d09f61de4458867d121a1fac2fe861b05de18c405a80a5004215cc3d2888300ce4c82010cc6d1262034410d87870b260082068c3690aea061c31185dd0e7e13b2008c38506ee30a41c08c0105de0e1c5ba87cb06de318c008890710f2034489f8bdf03ee20b427d877902fe03d20fbcbdf120e21e448088f703ee316c4df8af503a203d20fbc90d18de07dc0db40f591562cda068c011120e21e448088f7070a0ddc614838118020e1c5ba87d50f961efc07a864d0ca6144406840f581ea2cdc63181fd105a22c427d87eb121a19f462d89bf15ea066c287814d05de470c455934d01c22f7c1f2861d05b21ccc13e918303fd07f607a8b3718c622ac16e8bde81eb318c0e88af5137e316c48680d1905a31bc0fe81b680230e14631837718520e0460082ef070e1f543e587bf0fa60dbc068882d18da1f7c45884fb0fd61de44868c5b042a06741fe920302fe1b740a680f5086e2534166902d002108563de8409050d05fe1fe89ab04a103466318c2905de2dd41b7817f01a205f40aa8b3703a20ff41288af502264c9c0708d3904362a9c329875d0a221524637935d176d03466318b7501ea011c365901f203a1d7495d8d390d1203447f6417f98c6053407a80470af2316c2b185b90c2e2cdc0e88af502fe2a9c4df81fd11fa31bc43692df0c763564908887083fb318c0a681f701ea011c2bc8c5b0ac6185c59b81d1263a2bd20fbc901120e214443c81f715ea074459b907d05ba0fd20fbd15323ae048c1418bb6826f2c8c4df409980de02640fb862d0b6617e407885410a6602e40e9819b1a7a178c09b815503fa19fc1a588e283fb0024451901483ef026431680f10b6601bc2a080b903a608d40cd8d3d08561ddc09b800902aa228c80d845f201902662d9806f0a821b9c1dd813701321f1c20e81f708be02e44518155201d07de2d9806f0a821b9c1dd80990f8e107409b90fb0172228c0aa82ce813316cc03785410dce0eec04c911d0fce04dc05c887502aa023480988a31cd902662d9806f0a821b9c1dd81370e9607dc022809883ef16cc03785410dce0eec20e87e7194e05541a287b3015e4b541424099864208d2037c2150b66006c04c806f03ee011c0e9814b04da43dc00d87d302a107de00d806f114608ec05c8155027b1f743de8b1c826f2cc42c0406f803602640e888af026e011c037813d03eb07d4138825d093507d612e810e827b085416f8274826f006c0e888af046a04dc05ec16116422a8c05e813c82c3200440a93ee826f04dc037413f93be04a409ecb0515e1035e156833e806f41bc3ef863d006e06f4263819b05aa34f204cc01b0b3a0c2c31e406f9e023c142358ef4808f011c05c406b8f763c3a023c047086e01bc03585b30c720852035c43700de187406b8047014217e404c92590c4a04f413482550d821d3c04484ed048201ac685863d25fa003c2a987f309821d743bd83690b7a0a242ae81571686137209ec5f901ae18940378047086e04f40e888a3047604fc0a5c63b1a7a0f849d581fc827f035c04c8437008e02842ae818705be15b209ec047013210dc30e925900de028409e827905ba04fc0a5873f047605e40a8d29305e1052e2fc91a709da26c42a9413f80de035c04c8437036e04f413c8047115e028413182df0ea20bc429d84ed02f21cfc48b413d81ae074c0378437008e4bf4335847f00d608ec479890d0aba1eac13689088133035c023809900de028431c88af086e1d5c13182df0e5a1ca41788599036e09b429d81379e1e116477b409980de011c21b81d1013204dc451823a826f18e40234099808e18e42ae843700de011c0508757030e098c39682e880df035c02380a100de0b7c9d5406f808e035c3ed804508621a0c09b8657230a02640368437060a0b5c314855d059e01bc2fc8a910c4a150c42989f30b7a0e2c18b87e71ff5) (ReplayFast.packedGroup 6 0x274847401187ba02e400a858d0316156c008818f10ae23fc4aa81fd89862cda0c5c0b907ea185c0fe80b90c2e06fc439885b0316063c091834103521e3495d836883fb0dbc4ab4063a63202840fb81e901724c0c24584ed0a0e16340e981fd0246018c1b78329043a1b32031d303002a4c640fb80a1091613b428384910c3a48a40e981fd277207a410182ef036202e4396836925760cc403181550022132408f845c80c71ce40088062840702e439c838f0352050403141fd814221540fe838f00c107f64298855072216ea0fbc72b0142163c1bf41e98b564b8a0e5c1c10bb61c8440341c1801e002c21593d8830f177c2f085d92566501c0258538830b012c5034181812a024c01341518a26169c0468501077a01041698e74828f1f8428e8200827f201458441378ce61a12011c02324cd02668e9891b0d3a0262099c007063e0c9c1c4866f113504967208f9502ee3fc2085cf9508d63e6207acac913862b4a078c3c7045d03a633383a881832894597865e817b1a9c95d40a79466072a04cc21302ae10fa044c377070a309201bcca118da4d1458740258c3a20b42fe87df004218c40448025006e16cc0ce81d103ba02642b4848700e215bc225825b040218f4253851121e608d41c58ee702c20bea04cc61d105a17f43188037004a16cc04480210032177404c8d0b008a054204cc61d0bfa48a44b38150806f20b42fe802501120ae42d981d307c2132c1028d0b239e26342764025905a17f43128089105a17f40788099046a41bc30e84a3006e135406b859d004a074a04cc493011220b42fe80f10c72029c0a2841f0cde0eec04c806f07be00962998024814f124c0538187099601c418a863d017a3c4a053c0210f764a4c85b40898a0206d404680210112391473580a7002a03041328e6c8183124c3dd87c71ce6051473840a7836a023428080891cd60084722882d0bfa03c42d980e9018239b405387bb12fe39cc0e9856b004a0c1a074c82d036a023428080891cd616cc0108e451076029c060c2650da5029e736801b0f7615cc3f14089836a3e1c41685fd01e211ec11a906f09460804044861d101616cc486853305aa03a42688d3d282604fc15540898bfa03c430d86311a9215bc1689320804b19fc30f819d0bc60d2c9d34021814a00460088025070a0ddc010880118490046012882d0f961efc1b78011070a00841b38c5f0c2a243427d8c570ef2022449e813c8113317c0e8817f026e2bc2008c801002102166358af1263a315a016c5e5137d00963e987cb0faa021401687bf06de1eac16b8021070e0e141c087fb113631845ff8089014e2cd4012893d008e15e462c40a785de2a94630861f07fa074457980a7033222a462c8549137e04ac2f88bb511fa21b4a0640a7808e02340538e6321fe01bc92a910881130bbc5528c6125f21b2c023808d004a0ff437080a71cce4bf438c4025966a05540858024805b17f41b780f5070e0e141c0802d024a18942d6808925761ab43ae84e101a20b5c3c592bb0f5602e43f5863b0fbe187499782b3205a178490189c101fa4a540e9839f283e04cc42a40899a7a13ec00383511f9100b62fe8625008e1eac31d85fd0b6609d44868bf5173a051469e83bb0cde2b5437d8253018244247848089028e00b490e41458a824aec97c86ad00dd03d638589bb01a31d7427092f90ead02163e987bf0faa02143e5838506ee034407a802081a306a42de92df065e307436080d0810b02143e587bf06de0e1c1c2837707021964010889b0ff62ffc6308c59126218545ee83f7028a07441288af3026f053409b414591a62cd2042c181070a0e1c16487d50f7e1f4c010889b0ff605145528047011a13e488f90fd010a39ca0c0c38106ee0e141c387d50f7e1f4c1b78021113619643fd8aa517fe051404681810d82061c18a8e808303011c179830903020da48d5941507fa228c7344181808e08644ad863d1172188a0a2c6cb0b5a44ba07ac381070a0dbc07a92df1376148c7b6834117f22b541d283a3074e246430a8365029a086c09b8bf70efa17ac394884681eb0e041c2838706de03d40688bf518922da4486832f188e086c49e91ab07fa2caa07ac36f024a03d40f085fd030a16cc13a86c10bd60e5437d837d08aa1504a0a8622824b1b2c35f832f068103d62fe808501ea1b5c31881810c3e1b2c1cf8b6c81eb2434133834081a318ec2fe87df225e44f488f862d01a224340cc84f900bd03462d980d1203e05e47e581250dc606bc0a140d18c5a36fc46780d11d02060c7e59299024a1b8a068c4910dc600fc9bc40a580421fec4008377070a1f4c05281a90b7a309c61285fd0aca4b7c486832f11620bd44188c1d0d82436c27c86b6814b00844008381070a1f543df87d306de03444ef882d063a1f7c2fe88b109f60f6c3bc80a50f4a051438986dd2406074c0cd89c105c9029627d8779116219f448685fd0fbe0bbc30d893117b60fdc05a80a501ea066c0e8813d1546230c43b895d13461c7c31882a9262e096c31140f58bfa02d448684fb116219f42fe87df05de029407a912f1b7e061c8788569094a232a07ac2b70381034601087fb07020e143ea87bf0fa60dbc24980d106822fdc5ff80f503ee1d542fe883f22f22b541e08919268605340b3886314222c7a07ac565099e17f424987a30f4a)) (q (ReplayFast.packedGroup 6 0x1e14160897480f3074c03c834103520bbc3e183d9007e0d3c31f40798672226c164808b1c8a1d541368e4b091e12b472040738022074a021c387070a1a545b9403f8bfe027a002c61d208a000c39880fb103d000e002861f06e2000c411803f217e1cb423186a30d5a162201fc03f000a187c0018823113606dc04586310b9a172c40982c906e202b40ce82e100e6010c14f829b052224bc0a1822500f21d4c40f81c302f647fc0e04079800a187c0018823113606dc045881305920dc40c9902700f20e3a039c2e1007e000c3a8875505420a4c4fb84850e12001430f80031046226c0db808b0c62172c409802106e2175c90b88cd2646027403940438b8e14043e8859b0b4a28ec05c403f800a187c001881306e202b4395930526660b8401f84e7008a175c1398972807f028404882e1000a187c0018813015a4c141b8872b155a208c164889b004207cc04b80b90086166c15d903f05420a4c384809d071d000e170863b007e030c01080050c3e0dc405680ed0e562ab424880030eae0a8414e82930e1202f49858221266642fc2a7862b0b0502f644d80ad013a0e3c06693c3066a160a04ec0ad033a0ff44ba87850c5620a40f886ee800700fc07680c309220444002861f06e202b43958aad0c76226c2d58021033a4bc43a884d30592030408f87bb071e0e4490783fd07ae0a6441480bd00060274175807e822318ec44d8005015a02a498240ed8c76226c0db808b007e030c2d580050c3e0dc40ce807307fa064c17780ed039a4a1c0f3814881db00140ce80c30b5600fc31d889b036e022c03983fd0c3e0dc40c982ef05320f5c05c8021015a062c00d81a503961eec3e381df0222058c08a80ec83bf0ff41ac893502263a2c91893dc839739247318359126a386c2ae8e80834b00140ce80c30b5600fc31d889b036e022c03983fd0c3e0dc40c982ef053205244ea82930eae06942d280a90591069644d81b7007e08dc81380c30b5600143e389f1017a070c0e0418b800a187c1b8803f0c76226c0db808b0326030c2d580731da6062a0c9c02107221e249e4418b82920ff40ce82ef13aa0a64149823709ca1d5a039c021071e1eac72487bb1c9d00fe061858d0042001430f8371015a067435f86c5092a123c244803f03160b8431d81b70592022c0f287530eaa13b403980e1039202dc14f82910326254c2c1418b815200fa061c0050c3e0dc40c580c30fe202a41dc89bb1135030e002861f06e2062c53382750142008404781cb05ce06941c880c306b61e94197889b015209b45ad40c3800a028417390f30042069430f858b0382176406193208397023c002861f06e2062c53382751da615cc0e08319007f00fc44d418b84ea028401080050316023c00d88191da615cc0e0c38f07fa25c20c5c2750142062c2b986a30da2490c0f0889b015205020c5c275014200840028497071e0e441fe816721e63cfc1a687a310921a8412f82950cea06dc44d808d01520b2425a82e1053e0a4403c40cd9a4a1e22048c48d092a11ba03cc005015a4c1430f82ef240617346638ccf0c6212b400a8cc102860242031c64700ab201455b40398c3e067410081cb0a2e07042f98a00803f2d0462883c517850016170800501a6074a002c2e12606005400f803f000a1d443a9803911360b240db808b00aa2224813874316b612cc0318ddb08ea1692031c1d307ba4aa4066941f10510156039829b0e862d6c2568b4a80730b840e983dd260600542c68055007e001411180791da6089400d800b082a2224a0f839d0b56238444d806306de20a409183290ab600e422e850f0bda022c2024063836e022c8c480d4803f1874822803f1136001402a89f70316052401f80630b56238400a858d05c218747c381d30eae07341ee88530dfe0a4c14e8123204e2d6c00f838f07224a5c1ab84e3059206dc36c83e524fa022c07093cd0a1a064c0c8855b095e12c4119418b80c61224276818b016e038401f85ab11c2226c0b981b7020e212c4378a69032f0ebc366418b80c6123c01f80050eaa226c0b28173811606da0b2c2c900e74fb41b6840c80c74c0c0318055007e0014921827500e615cc0a0c1b704da02342e7407385c2015403186d10e1219ec32292e704ea27ec01f80050c3a13a427692250bb201cc30e84e90bc24ffc16487a9113608e48bf84b480c700140a0813b00c6006a0a0c2e1007e00147698757113609b414e8b5a80c7005490b875680ab0b8400286410e5a018c02a8141089609d419284850bf210c44f3816503a5050609d82b104e9018e3968641000a4cbc35f9361088a03f421a80150275015630e86a10d4613a427692250bb203f4039927704ea0d8a01fc63b05c100467c38032800b187405093192606122c91484ed0e5a001431d832f02e60e440304005a63202840fb81e901724c0c24584ed0a0e1cb445384a90c3a48a400a808100c64b140b9801102aa001401f87fd073d00fe1ee872d0142125400a8155007e05041b4860305ae4aec303928d04121fd4116400581424c6430e9303091648a40fb81e90172020424a849109da090c45384a90e5a141c03192c502e6005400881550ab611742f6828124b6015438f85df09420e3c1c882ef05fa1d4414d917f250e00141f281df11360274305841903f221ec0cb843d03f9027611887bb212e) (q (ReplayFast.packedGroup 6 0x100c0979347117d041e07981b7020e039c05e84d6820f03ec0db80d7011a264c136810d0b2903ee07981b7011a00cc0e883d9017a135c07380fb059209b41ce816b04ed03ee30e81b701e602f426b80e701c6023406b803303a24a9c251888520ba02dc38f83ff020e12fc425889d243d03ce0e8819681af07440cb83f907d600cc62d8c6f036e1dbc30e83eb07f2000c1f88c2907ea085c0198c5b07320e4c04685ff0c6216cc06b814d0aee24c46008381025e0c3415e83b681af0f2c1cc839307ca000c4ec8021180204bc42f40338c3a03ec2da85a7017203cc0e8819b02220ecc69e814b0c76035c019890d0ba60514a0383ab0fc62794093815501921e4c52f84f9003d044607d85b50b4e011c05c80f303a2044408a88a304da397a08ac26d0b52065a088c0fb0b6a169c05c80f303a2043c5e8826d032e20e4310410f821e000c32086c10d52113c16f86db0ead043e001807712921394228875705be3d2207dc61d0b6a169c07981d10bfe066c001822b0a4603ec4ad84a30cd217cc18d8a0909de1ab422780bd127e4f149059317152213443a087e902d2259207dc19b076903ce249861d0bfe03cc31840f984e2000c16f816f0de6071a079c08d01e606dc04081d10336148c69e863b01ae00cc2e98545280e4e4c15589e502ee049a079c61d0102066c0eb83b30a4634f4019890d075503be2d584a5116e09040cf40ed900a203c61b40e385be000a06ac4f90402311a067c12b068d030e087849b04e102f616e8002815b001c19384fa815301ec90a40a189c621543c4409f8d96000a04ec3db0fbe159c901406d80da075204bcae917aa2eac138826f021e0f44145889910d6285c83a899f105e313c486880c8123314409889c317c9023e1cb852d0f3e277a03cc1a710ce23e443488e90bea12ec25e84150b861634095852d0ed613ec00381e280e7220425185fb0c3a01cc3538ed509e1002e7c3800b008601e400d8425110218742fd8091011e194c394925906e620b2048c4a30c3a13ac440872d105a41bc168408f8016010c03c801b084a24ec44084a30c3a13ac2fd89231456051c8e4820103121e443b3873700060b7c90d8f890016010c00182df0342080428680b900f2006c21284a30c3a13ac49d81890276163407085fb095620240e980b7241600fc0d9810101de01d41df8107278e0f94425884f04d614fc460836f0d9a022e89c87f880f3002c02184a31016123c456859d0946187427588810d3e19d4515807911ea033c35c40799102128c30e84eb11ea3e1c0c440438b66202a005c06100163e1c35788810bf6187410086310fc20c44021869f03fe1772005c0791016002c28c856b0b56221402193fb25220a143d98428808716ac021888080f3146428d888100f216ac045804380361a7c021408b8a36146403c85ab0bf6128c30e84eb030a13540cf802480f32204251861d09d617ec09d83630d3e19e40c2807880c3018440540798cba496426a4061998e331410080610a1239cc25185fb0c3a15c429a8e7100f220dc3da8e6c80f30474251861d0fe613aa030ce1700c201e4739808b1cbe157405c408b80c201e4739880b0b6612240644079998e3314100806100e61ab43b187a680e71d8c270888080c3331c662820100c215ac4054061998e331425185fb00c215bc40540618b0e39cc6638cc50402146430e84a30bf61c9470b80a9264213ac72f841b11ba4ac44638e3700ea1aac02181851e461b7a021c4a3115a006c0cf8592807f06bc08c4023a17a1eec85b40158bfe066c16b84f0800b17fc0cd93dd098a4722001c0030152068444d400380060b6c001804301f6074c001804301f203cc011807300f200fc0308175000603e497785ff03361cc400280150eae06c416582c1058e409c44d87050b8a34f2030c00301f203cc01f80fb0e62001419f889b0eae0b1c448831900c2409a03cc0730bfe066c001804301e6008c00289bd24124ec49278049003601e44a28445137a17fc0cd80030e621d5c0d982cb05820b1c813889b10fe1db203cd40709fa105c31b40738336000c02180f901e61cc40118391007e1f0c1ec92090eae012416088290df21c32021c0030e62008c00280150c3a13bc27684a9088e3b443ab804304ea023c90b844b224a25140e9832f007e1f0c1ec9261054e2d5a021c61d00061cc400284ed1da2008c3ab84ef088a01cc0e9912500f20cbc9bd8681008645d40db80db046e226a021c0030e6200142768ed1088a01cc03c832f01b606dc021816280f3036c00a83910682001c0b1816f04e2287c37293ca80e7000c3988023000a16ac05c84ed088a3b443ab8015088e187427784a90bc23d040568073007e0e441a0889102c612dc81381b7058a0afc3b683e110fd01ce05680030e6213b422280050b56008c3ab861d002a111c27784a9255206cca0380d9054e05b4039832f24c220a44214073815a000c39880050b5602e427684450eae3b4430e84ef0bc250641c8834105c601cc033876d1a7a1d848c885a3085a038c22d81031eb101ce1c88015113605cc06a4023800a005400187310672008c2768489088e1a8c8dc86d1248607840a04023800a000c07d807301f203cc0118079036d008e7c3800301f6074c002807301f203cc00a838f07220fec17787c307b200fc01183370cee) (ReplayFast.packedGroup 6 0x5bc138805f143e3b6c43488970a9610cc1378a7880df187441185b30fbe17f4a0a820b039e23cc1d187ab021a045a036c61d10461f7c2fe81d11f0e112c2be84930aea0cbc8798301000e0e2c2de8ddd024a11b4773406b83a20102026c1d101c6036c011804103ae011e1368de28083038c0fa402380121ba4243859d008220e4087861d001201041b586e9090e1674001826304ce074441185b3121a011c01180e300be14ec0358f12808f187402088230b662434023800304ce1d5c37380090dd2121c2ce81d1017a038c026805f09f20e1404b404d8c3a010441185b3121a011c00182670eae1b9c00486e9090e167403892fd04c610dc0e880e301e6013427c816f143e04a42198a82809b02f40718871012e2014048404180121ba4243859d00e24bf40018263049a099c21b81d101c60104225804d0ae615d41b4806d065e16f4079828d0dca17a427c8ee680db074400486e9090e010400182670b3a01342b9826304da0084011404d8c3a02f407180110099011e30e80090dd2121c2ce80710006099c0e88f87017a038c008924d09ca0104023804d9046119c25c81ac808f1874317857501d60ec40e7400983a2038c001804d0012099c0de9293008601b43ab872d0e5201bc02385b30b320292037c00304ce083c01082f080db07440718009037a010c00182670fb61d4400c806e808722043a88808801318740e880e300da1d4400480e52451002605784930012006c0e880bd01c6004406d80e70602010c0d640af80da1d44394872d009a18bc0e880e3008e16cc2cb859901b602960db826d065a3c02036c0090036013405e801909da011c49688b3127e0a3c20e80af02ee1f1c73140098c3a01340e880e301ba1d4c3aa85b70032450c00480470b66166407c808d0876397a026c04d08de04ea026c1d101c6000c13381bd0786202c0fa4043802202346f1849309710046008804d00da010c3a9801903a5010e30e806d0086013407d80110a42000c2d980471046202c1b188e103ba09a413088af08f211a406680a480db010c02680dd0022148403685b308a2239440580c280db01b400880d301c6036a069c06d0796010c02680dd01f628ac00887551f0e074c069883704b6044c1d1894f0592029c21781b681a7187441182bb059101b6021804d0eaa22da021c521009a1fc42fd80dd1f0e04dc021404d809a0044290804500da167445b870f037901b60368521009a011400881dd01a609e409581d300321cb439480ef0a22029a077c1d9100a0d42069c011009a22bc0368521008a077421b844b01a603bc31d832f1f0e074c4a090f3071616f407985e9051a05ac77140f38216200a077c04d01a601b42b98521008a0b240b5826d21c21eec86d40d380220134290804503ba030e30e882307960044164816b0a4e3eac27c812b023502960af880f018501b630e8521009a011400880030b66208c03786e91072167423390bf05be057c3b783c8808b18741828487008a342c914404d8c3a01b402680110a42000c11587310ea2038c7c381d3014a034c31785b301ce03940d084a30d86229c3db94091a9206dc8f985730aea02340b440e7860209b2069c61d10261192052c485003607bc31787cf0b6501b602680110a421d5c7c381d300c2485c1368485003607bc2fe86fb0b66112c2be851121e60e2c2de881880c3187440988810b66112c08a404d809a148403681a103ae0182036c0e30022148418082c9036e2de40468a2c809b121431785210b66019400d85730fc6004422584db0099019600d848500ca368c6d0856e80cb01942b78cc508e6360a032ccc708e63612026c75701c63e1c08a87bb01b6446c7368f0f0fee023451040118c3a1484001822b0bfe066c0e880d30fbe0f8431d8523104634f44bf883f0b66004437d867d0aaa01b406b85730ad2132c3f1812706f606ec3e7878b0eb202f42bd84010676029440c8353009a039c34d88c7110e1eec485911b0fee1e82026c61d01a620fc37d80030c76148c4118d3d0a4216cc00880d709960f842ff867d00da15cc3ef856903360dec0dd878b0f9e02f42bd81d1080225fc052881906a60cec3ac804d024e1f8c2aa822b0f76019495480ef02ee11b44a340ef9cfa395c6f98e390fee05ac15a8be480cb019471c846d21190196032869b118e221c48587a10fee41e478e8e7d0e2e43b2073c7bb2121029630e852101a6208c05285b281af18744118523002234f441f867d0b6618ec1f085ff056208140ea8d0b27560cfc0dd814e80db17fc2ba806d0561034e30e81b7011a0f2c0cd85ff0a42000c07980d3004218c42d980d718de2c340a9865901ce3f64084887304da216c0c88123025e2ffc1ec82ef071213f413d80ee81cf039c05e8bdc82133f64439810910b602dc0c88123025e21545ff40d7817a18740db80f30ff6034c5ef80e70ede14842ff86310b66035c04681d10336038c5db83d318a2128c0a18115028223ec934414383a217fc326872d141505060cd85ff07a6487c62888a1022a20ac886926880c70e140314137813e07fa098c6730d9104760c48864813300ec09b406980d2026208cc8d5000503ae24580ea822b17ec2814111847a0c8a086c64d0729041e0018b7081f71b1c00140dd8d82000a069c3cb01ae06dc04680fb020e034c5c980dd1326)))) (q (q (ReplayFast.packedGroup 6 0x111415940138c3a02f407180330012000c00980db280e074494a801f0916237c0c0401f8c3a02f4071801301b6074494a81af004602e40048199013e006c00f803102aa00ba018c1d10012027c2ad8197026a11dc004809f006205dc79581031f7500c64e381d1017a002404f80031c1237cc73e8179025e392412584451c72287415a8b1a805f002404f800304561ce470d901320063cd4081805900ad007e30e801301c6036c0d781d1004602e405e80330b1a00240cc801f0d121a34345802f032e0fd4469852912be316a017cd3d138e4aec0ed401f817a038c06d81d1252a06bc05c802f006205542ad801f024a05f40bc8e00803f055c004800304561ce4332851f124e249448d922f003e05e40bb80991c620914189401f82aa007a018c0e301b606bc1718009017a074494a800304561ce401e86650a3e249c4959249007637ec0188f26807718748bb80e301b606bc17180bd03a24a540048003045600ec04c92e5008e198402487510d26036201ece131fe2060c7bb402f800608ac1b7824b04ae011401e90011c263cc47eb8d2d1eee34ac01780c71fd2199c001822b00b61eec17f403d817a0024001822b0e72199428f8927125645dc9248047007a02642108329003f007c0cb4047800608ac03f8e0d1e5a00c601880c6808b000c12b824b001208ac39c815502ae156c0cb801f02ee04bc09680e91c4a38843328601245d004e30e8013008a008c01980090332027c001822b0e72011c0e880410042013402a8eb91d863afc75d8dd70496095c33280311d6e3ad4348851f12f203a409888450815015630e80090332027c02a8de71dd605dc0568eac80ab02e40ab8009013e006c001822b0e7201843dd87c700aa147c3328eff28563bf202ac0bd00061a24348832f00aa001c1258ea502ee376a030c0bd000608ac493892510fa246c91780550496095c6ed8ec902ee04444228ea480ab000c6ee8edf02ee1ebc10d8ea7065e001a026c009013e000c1158739049a098c2458edf1dd63b8c75c8ee50d3a1994034852e808f187405c80bd0b1a002400181d30ab60cfc4e38123003e122c0499224803f074c69e876b01c6002404f801b086e007c0268021008d013659b8b2b0c2a1e4c2f685910c1a455a023c0bd01c60fb4045401f8a1e22ec45e88ff11ee14b42dc85ed0abe1e4c00f4045804602e405e80330b1a06e41fa81d3067e048c01093cc8027187401180b91f0e02f407180330c5e16340048199013e000c02287ab0ada0b5c454804705ee1d5c32686530ec613c426d84a909be006c0c088f3012a098c049812103a6004c01a81230652065a022c04503a2065c30e80e3001206640269261004602e405e80330c2e05541fa81bf10e60b2442d858d0012027c39c84f700421b8c80c802b031d013630e804503a2008c05c80090332027c1648021032e030408f81550f761f1c0509024808f002404f856d09c21d5a022c1d3008a0ff40898041014e1874071876901c200240cc809f059206dc4198081003613943ab9261008e1ecc3dd8f1e808f002404f86e30f8e3c92022c61d0012008c05c8041017a038c019858d0332087c16480a70ed217d40d5802110a222f420186591316055c06783e8806718740118009013e000c40986310bfe00cc02287ab01c6010406d8047123a2362023c61d0012208c0cc809f27ba1622022c61d006618c42ff8023104600244098199013e038c02080db208a0ff408980450eae15b49308588808b187441188e109c2139422040338c3a208c00488130332027c32286530066038c38e90450eae0ff408993c109ca266409d40338c3a002401187ab0c6217fc41188e11026027c071804101b6166c12340238012110c1bc40118dd21672004c009011a008a004c00903a600cc00880551539008e008800903a600cc01180390996035a01cc95f07d1008e30e8061008a0024822803903a600cc008802323623e1c02387df01ae15f42b98569009a03fa023c0450012074c01980110046038c164895f008e02fc5d64061808a002401181d300661d543f8873d02c9011630e8009208a00e40e980bd0046038c0019393275606bc94a804501f61d4c132873d05524894136918105c5011630e80e300464eac00481d3006602f494a8961208a00e40088f87003615cc2b487e3008a1d44a0c804d819213e41e780d4808b038c01193ab0012074c0198961003646c441f875704da136c03240398c3a00240e98033236200e2011c61d0012074c01991b1004600e62d986308047187400481d30a4606dc046803323623e1c05e84a3028607b445b9269008a06bc005844d208a032c2ba8932801318747c380e303a20024011804d0bf616dc251803909b2112c0f686c3116e03948f98a6721e604641c5880b04b20cf201cc61d009a06840e880e30b6e17ec01180091f0e02f405c859712b61d4437e870723061564030893f03921dd401c834d0a7a262c21580ed02ae049a01cc61d009a06840e880e30bf6165c3a891830e0e3e1c37e8559017a24fc0eb80a7036e002403b84510b6e1dd4070880b12b602e4011800304561fa40369315016e167401c892d02d101b607180ab062d013630e8023001207447c380e301b60134411806b00da16cc486806f0e5a037435687570dce017c0468deb0f76379a02fc0bd01c6) (ReplayFast.packedGroup 6 0x4650401f80021c6a00ec0830005006e0008c24802f000462b401580022cca009c00113bd003e0008bb2801b00045e5400b80022bc2004c001161d001e0008b20800b00046354003836a000605e861d0002002400285ff016a18c449f80070c3a0014004800d03a2065c1fa85ff016a02e483e887322de216c30b81b70c621634000893f029a066404f80030456003c005885510a61e241e080132192158434c801500421ecc3dd818f11a24474043866c802b163400480030102098c01a818e8027065c010850f20fa21bc45d840307d1002e002800903a217fc05a800b0001003e30e8005001200340e881970bfe18c42c680b50172048c0108328801b187400485ff016a07440008199013e18ec291840707c2183c05488528017038c30740078c3a07440cd85ff0012128c8c192290f6e1114394801513ca120c17c875b116d0016071861d000a00040a68009033200840538769134e00e2002c63b034207d4003800503a63e1c06d80210c3a00040e280090aca1f7c2fe8199013e3bac3e387bb1de23bcc3d5850901a20d7c3e087eb081d001e0048003012a00042b28171001a00140e9893f034218ec04f80070eae1b9c37d827f00161f7c4d2400b800a00242b281a1000224fc31d80db00be00840b140078c3a002400180950aca18ec06d8199013e1d4449b88b10776034400387bb1bce3ab40c18eea800f03fc3728eb2800b1874004856501723e1c0d088230b1a000449f863b01b61f7c2fe8199013e000c002875711620eec020826306ba1dac46784db0036507c014800701fe002404f800304561e5c3dd8de71e0a3a643368f0e800f1874000814d0012066450f80630705001630e800103a6071400485651f0e0684411893f0c76036c3ef81990df60014006827f08fa1d440048003012a095c029848309d9001630e81d3000a00040048565127e068431d80db0332027c9f3807b004e24143ef85fd074e02cc506866e800b00040e28f870c761f7c00e800f002e05741c588b107b61bec13f87cc8003187400f833b0066002400984910906066404f800304561ce400380011c2a386c34780050bae3834333851f124a246c8358e0f04961f4c70840058c3a002401980130922000424181990015000630e8007001200cc0098483004602e47c380bd01c616340cc8001201234c401581a1036e04140818ebd1e664acc9b5850d03a20014018900f07ea1ecc864402ba012038c01581b7080e036c0208ebc805704140818ebd27623cca000c61d000e007c19d80090066004c24180230172066404f800304561ce4015802f0bae101c0db82c9010e000408280bf202601fc487919b0189000630e8009002606640158023017200cc241801f0676001c01781d1017a038c01d80fd241210d4a0f82d71d8a1ecc000403b8c3a00240cc80230172004c0198483003e0cec003802b005e101c0db80e300763afc0818e8c8077187400484832726061c275402f83a200c430b805d095604040178865095602f4004809f000608ac39c80e1278a026c02188952402061403a8fec805f02dc021402b8c3a001c00f80330012004c24180e30332074c479936b00860174004809f0e72175c0208eb51d86031434785ee800f187400f80090066004c24180230172038c0cc80030456055401881d111e64dac015817702fa00bc01d85d7008200f40278007026610d4322817e807b05f40bb8009013e000c11587391d463ab475380c5049624940348ea48077187401180b9002600240198483003e06640aa803103a223cc071936b008500be30e80e326d600240cc802f00860102017c00304563aa40998ee48057187400481990026008c05c8155006200ac017403183a600c40cb402f8c3a004c0048033003e124424180e303320744479936b007e3782015c61d004602e40aa80330012004c2488199013e15740158427009e012c01e803b00d6379a015c61d003e00cc00480130922120c0718199005e00ac0e888f3243237ac01fc00b008100ae30e80090332074c0158196805f187400480330026120c0cc80231f0e0b5c017403d8d1e0554004800304561ce40148427009e0144025803b03a201046ec8dd501d204bc094813f0a9900ee0e9833f032d00be039843480574f9c41f401f8c3a00840048199003e00e430e80090332008c0198013092200ac3d584830172027c4028c310f32055c017823f0e162232015c0090f5602e404f87391316307c62d8157265a407c0159018803f00840118013082a02e4019858d0a1e084400f80a703a2065c0ac80ed0cb1007e30e80130012066400f80318a46101a00fc033004602e400980090f5600842c684150422120c05e80e3013e0abc01786e7003e1c2c1068041100a03d2017c61d0012008c3d58033002612440cc88b1126e0e2c21c401f8c3a000c004809f07161244071906904d6105424180bd03321d4426684ed00ea461c6e5801f09023d2200fc70b1a7a0abc0208ef28003002404f87390001004e009859d0026128c30e801f1f0e00cc31787e10bc61d9c8e48013115a1bf4383864d09e20be438580bd052e1d4407180090332000c1598447007e417427787910196072492f83bf07c6210c327861d001202f410f836f0332029c01783e90012027c095854e805f1bac4af401f802622b43a880090eb6)) (q (ReplayFast.packedGroup 5 0x68c002800f00920ef400688af000e004e0b08f0e801b0004007805d008e0ef402480051cda200440a87f118a2017c62d4007801e0194029897d003100160218565000a0004280804700ba200440a8041176e0f4401085d4800b41bc0214001801a001c00080250346005c002812b0ede008402d80690172003e2d58060801b0004402880f004d001e0008059004a21644289343007100060128001001a005c007885910a2000c8378006801f00340008025002e17f400788670006069c00380b70e2a49a2007c01f001a009400b812b0b3e00d40838001002a00a42f888f922de003c00d80b9003a015c034818d029a004a00ec1fb033a0f7c1fe82ef02ce276404e923b0e91006e27a89cd0035004e00f8001001a005401280170256167c2f8819d07be004c3b5866e802716ac47c87df0bfa14b428680b11c4e505c2248066801f007c47c88a5004a003400b812b0b3e0004140804d002606440c683cd273a265c1ba8773032a0074176830f02b6037c01f400d800217f40128385001e004c01e85f112264d142cf89970ee607ac0a688670172011c42d88f90b560034027400f80020094402906f09f622c4003876b0ef217d4019871310ce216c47c8023001b0e14489859f025614b44df814d00d2143405c85ab0892505a000c5fd004a068c010800d002e014400785f10b3e04ac0d383d10baa219c02388f90002143c05a80b8801b008401281a3078e20140118037001a1bac434802f00760e6c44b8013054a0a2a034c50100d100962bc8024803f007c4bb405f82d6011c729401f803e0092020c05f102a00f640280228063179c003401f8bfe02d405c86250b1a00840dc8155003e048c4d493cf031a0fe442c88f7008617fc0d88123016a02e42bc819b126e19bc3b5803118b6263c628401f8372010c2ff8625016a15e40cd87df07c20cfc41f866f006219f4151801f0082501c20b803c80d3011c0c840658346074a025c5ad101500c62fe84a30c6600c4025406380a625f444040618886081c2c781c3260501161e8804480bf316c40080168023017c243801080bf219407b807c80971c443ef820100961c042228413023a4f12001c66300050006000808e80bb000c0008150806f000401b405b8002021202cc00101e1015e0008088804b00040124055800204f2029c0010fc9014600088db0005013e30e80a2809b00041b3404b80020e82024c47b0005011e0468002808b2c0c0014043800220b2020c0010c3a04e201fc531000500f630e925880770d840014035a6e2000a019d2cb000500c630e91c8805f02ec001402b89fe000a014c00118d9009e0008cb08047) (q (ReplayFast.packedGroup 3 0x7444028815001100060018007000a02e4021800110022054006800f0096316c4cb802d0f3e3002007c001100220545db802f000e010c2fe81a30062036c01586f10af2189403c8c5a801b000440a8003000e001405c804307be19bc3b5802d0af20fca001c0050172010c00083c1079a0f1c1e88801129e19bc6008bb70ed61e0438a83f3006226d40014007800a02e42cd8043000201241de8047000e39b40108801102a018c01885f5008a07ac5db8c0107be2434408805f0081001e00f8001077a012402181a3000e003440a906f037a3c3c0178011162d00360008063000f068c4578639077a012400940058002) (ReplayFast.packedGroup 0 0xf805503a2000c0008b5f0015000e00f80550002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35669 : (runProg 6 (evenMask 217) (s35669,get4 s35669 0) p35669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h88 h96 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R u60 Z3269 60) 64),(R Z7354 u104 104),(R u1 Z3 1)⟩,⟨Z926,(R (R Z4552 u96 96) u127 127),Z926,Z926⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5607 u96 96) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u109 Z2360 109),Z6754,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z141,Z3498,Z7578,Z141⟩,⟨Z1095,(R (R Z4825 u72 72) u127 127),Z1095,Z1095⟩,⟨Z1843,Z5781,Z1843,Z1843⟩,⟨(R u113 Z2555 113),Z6872,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z357,Z3718,Z7777,Z357⟩,⟨Z1321,(R Z5164 u127 127),Z1321,Z1321⟩,⟨Z2049,Z6132,Z2049,Z2049⟩,⟨Z2768,(R Z7001 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z575 12),Z4167,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5380,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2236,Z6536,Z2236,Z2236⟩,⟨Z2991,Z7202,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3320,Z7390,(R u65 Z30 65)⟩,⟨Z983,(R Z4618 u127 127),Z983,Z983⟩,⟨Z1736,(R Z5657 u96 96),Z1736,Z1736⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6793,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3542,Z7688,(R (R Z193 u72 72) u76 76)⟩,⟨(R u88 Z1136 88),(R (R Z4854 u72 72) u96 96),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1871,(R Z5849 u127 127),Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z6901,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3773,(R Z7808 u104 104),Z455⟩,⟨Z1346,Z5240,Z1346,Z1346⟩,⟨Z2136,Z6228,Z2136,Z2136⟩,⟨Z2791,Z7025,Z2791,Z2791⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4292,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),Z5437,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2260 12),(R Z6606 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3025,Z7244,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,Z7516,(R u65 Z63 65)⟩,⟨Z1013,(R Z4731 u127 127),Z1013,Z1013⟩,⟨(R Z1791 u39 39),(R Z5713 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2506 113),Z6829,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3617,Z7714,Z267⟩,⟨(R u88 Z1177 88),(R (R Z4903 u72 72) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1950,Z5992,Z1950,Z1950⟩,⟨Z2661,Z6925,Z2661,Z2661⟩⟩,⟨⟨(R Z506 u76 76),Z3854,Z7846,(R Z506 u76 76)⟩,⟨Z1369,(R Z5284 u127 127),Z1369,Z1369⟩,⟨Z2176,Z6358,Z2176,Z2176⟩,⟨(R u64 Z2845 64),(R Z7087 u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4426 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1500,Z5479,Z1500,Z1500⟩,⟨(R u45 Z2303 45),Z6668,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3060 60),(R Z7270 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3439,(R Z7539 u104 104),(R u1 Z100 1)⟩,⟨Z1031,(R Z4784 u72 72),Z1031,Z1031⟩,⟨Z1825,(R Z5741 u96 96),Z1825,Z1825⟩,⟨(R u49 Z2523 49),Z6849,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3656,(R Z7746 u104 104),Z300⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R Z5127 u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨(R u103 Z2020 103),Z6052,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2720 113),Z6965,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z554,(R Z4003 u72 72),Z554,Z554⟩,⟨Z1406,Z5357,Z1406,Z1406⟩,⟨Z2211,Z6416,Z2211,Z2211⟩,⟨(R u113 Z2928 113),Z7139,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4527 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),Z5545,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2326 109),Z6722,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7315,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3274 64),(R Z7362 u104 104),(R u1 Z18 1)⟩,⟨Z933,Z4584,Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5618,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2364 109),Z6758,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u12 Z155 12),Z3505,Z7585,(R u12 Z155 12)⟩,⟨(R Z1118 u24 24),(R Z4831 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1852,Z5796,Z1852,Z1852⟩,⟨Z2575,Z6879,Z2575,Z2575⟩⟩,⟨⟨(R Z375 u16 16),Z3733,Z7784,(R Z375 u16 16)⟩,⟨Z1328,(R Z5177 u127 127),Z1328,Z1328⟩,⟨(R Z2054 u39 39),Z6160,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2773,Z7006,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z585 12),(R Z4210 u96 96),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1441,Z5388,Z1441,Z1441⟩,⟨Z2240,Z6548,Z2240,Z2240⟩,⟨(R Z2995 u124 124),(R Z7207 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3333,Z7491,Z35⟩,⟨Z988,Z4658,Z988,Z988⟩,⟨Z1755,(R (R Z5662 u96 96) u127 127),Z1755,Z1755⟩,⟨(R u64 Z2452 64),Z6800,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3570,Z7693,(R u65 Z221 65)⟩,⟨Z1146,(R Z4859 u72 72),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5859 u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2613 113),Z6908,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3795,(R Z7815 u104 104),(R u12 Z471 12)⟩,⟨Z1350,(R Z5258 u96 96),Z1350,Z1350⟩,⟨Z2157,Z6252,Z2157,Z2157⟩,⟨(R u103 Z2816 103),Z7039,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z694 u16 16),Z4318,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5454 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2270,(R Z6620 u104 104),Z2270,Z2270⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7249 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3390,Z7520,(R u65 Z67 65)⟩,⟨Z1018,(R Z4755 u72 72),Z1018,Z1018⟩,⟨Z1799,(R Z5719 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2510 113),Z6833,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z281,Z3632,Z7725,Z281⟩,⟨(R u88 Z1181 88),(R Z5091 u96 96),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1967,Z6004,Z1967,Z1967⟩,⟨Z2670,Z6946,Z2670,Z2670⟩⟩,⟨⟨Z510,Z3861,Z510,Z510⟩,⟨Z1384,Z5308,Z1384,Z1384⟩,⟨Z2180,Z6366,Z2180,Z2180⟩,⟨Z2852,Z7091,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z758 80),(R Z4466 u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1504 29),(R Z5502 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2314 109),Z6682,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7280,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,(R Z7543 u104 104),(R u1 Z104 1)⟩,⟨Z1035,(R Z4790 u72 72),Z1035,Z1035⟩,⟨Z1829,(R (R Z5746 u96 96) u127 127),Z1829,Z1829⟩,⟨(R u49 Z2527 49),Z6854,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3675,Z7752,(R Z322 u39 39)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),(R Z5139 u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6064,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2736,Z6985,Z2736,Z2736⟩⟩,⟨⟨Z558,(R Z4012 u72 72),Z558,Z558⟩,⟨Z1410,(R Z5364 u96 96),Z1410,Z1410⟩,⟨Z2217,Z6440,Z2217,Z2217⟩,⟨Z2942,Z7152,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4532 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z5572,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z6726,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,Z7322,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3280 64),Z7368,(R u65 Z22 65)⟩,⟨Z959,Z4593,Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5638,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2385 45),Z6768,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z164,Z3527,(R Z7606 u104 104),Z164⟩,⟨(R u88 Z1124 88),(R Z4839 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1859,(R Z5806 u127 127),Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z6888,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,Z3741,(R Z7797 u104 104),Z406⟩,⟨Z1335,(R Z5192 u127 127),Z1335,Z1335⟩,⟨(R u45 Z2090 45),Z6196,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2777,(R Z7013 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4247,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R Z5407 u127 127),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u60 Z2245 60),Z6564,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3000 60),Z7216,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,Z7495,(R u1 Z39 1)⟩,⟨Z993,Z4687,Z993,Z993⟩,⟨Z1761,(R Z5692 u127 127),Z1761,Z1761⟩,⟨(R (R Z2482 u104 104) u128 128),Z6807,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3578,Z7701,(R u65 Z233 65)⟩,⟨Z1165,(R Z4874 u72 72),Z1165,Z1165⟩,⟨Z1939,(R Z5871 u127 127),Z1939,Z1939⟩,⟨(R u113 Z2617 113),Z6914,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z478,Z3813,Z7825,Z478⟩,⟨Z1355,(R Z5263 u96 96),Z1355,Z1355⟩,⟨Z2162,Z6260,Z2162,Z2162⟩,⟨(R u103 Z2823 103),Z7058,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 Z709 80),Z4334,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1492 93),(R Z5459 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6636,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3051 u127 127),Z7255,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3397,Z7525,(R u65 Z71 65)⟩,⟨Z1023,(R Z4766 u72 72),Z1023,Z1023⟩,⟨Z1815,(R (R Z5724 u96 96) u127 127),Z1815,Z1815⟩,⟨(R u113 Z2514 113),Z6839,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z292,Z3641,Z7735,Z292⟩,⟨Z1190,Z5109,Z1190,Z1190⟩,⟨(R Z1972 u104 104),Z6016,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2678 u124 124),(R Z6951 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u12 Z516 12),Z3875,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1390,Z5318,Z1390,Z1390⟩,⟨Z2185,Z6374,Z2185,Z2185⟩,⟨(R u88 Z2870 88),(R Z7120 u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4513 u96 96),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1508 29),(R Z5531 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z6696,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7290,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,Z7548,(R u65 Z118 65)⟩,⟨(R u29 Z1050 29),(R Z4800 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,Z5757,Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R Z6860 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3691,Z7757,(R u103 Z341 103)⟩,⟨(R u93 Z1286 93),(R Z5144 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6080,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2750,Z6989,Z2750,Z2750⟩⟩,⟨⟨(R Z562 u76 76),Z4130,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1414,(R Z5369 u96 96),Z1414,Z1414⟩,⟨Z2222,(R Z6504 u104 104),Z2222,Z2222⟩,⟨(R u60 Z2959 60),Z7165,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z900,(R Z4538 u96 96),Z900,Z900⟩,⟨(R u29 Z1565 29),(R Z5587 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),Z6737,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3207 u128 128),Z7343,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3284 64),(R Z7375 u104 104),(R u65 Z26 65)⟩,⟨Z970,Z4602,Z970,Z970⟩,⟨Z1730,(R Z5652 u127 127),Z1730,Z1730⟩,⟨(R u45 Z2398 45),Z6772,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3533,Z7618,(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 Z1132 88),(R (R Z4849 u72 72) u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1866 u104 104),(R Z5816 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2589 49),Z6895,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R Z7803 u104 104),(R u65 Z441 65)⟩,⟨Z1342,(R Z5221 u127 127),Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6212,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2782,Z7020,Z2782,Z2782⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4276,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1473 29),(R Z5417 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2251 12),Z6588,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3009 60),(R Z7240 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,Z7512,(R u1 Z43 1)⟩,⟨Z1003,(R Z4718 u127 127),Z1003,Z1003⟩,⟨(R Z1786 u39 39),(R Z5708 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2493 49),Z6812,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z250,Z3613,(R Z7707 u104 104),Z250⟩,⟨(R Z1171 u24 24),(R Z4889 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1946,Z5968,Z1946,Z1946⟩,⟨(R u60 Z2645 60),Z6921,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z502,Z3823,Z7835,Z502⟩,⟨Z1359,Z5271,Z1359,Z1359⟩,⟨Z2170,Z6284,Z2170,Z2170⟩,⟨Z2840,Z7082,Z2840,Z2840⟩⟩,⟨⟨Z724,Z4382,Z724,Z724⟩,⟨(R u93 Z1496 93),Z5468,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z6656,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3056 60),Z7263,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,Z7532,(R u1 Z90 1)⟩,⟨(R u88 Z1027 88),(R (R Z4773 u72 72) u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1821,(R Z5736 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2518 113),Z6843,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3647,(R Z7741 u104 104),(R Z296 u72 72)⟩,⟨(R u88 Z1228 88),Z5118,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1976 u104 104),Z6032,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2708 113),Z6955,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z531,Z3880,Z531,Z531⟩,⟨Z1394,Z5347,Z1394,Z1394⟩,⟨Z2198,Z6384,Z2198,Z2198⟩,⟨Z2893,Z7126,Z2893,Z2893⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4518 u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u93 Z1532 93),(R Z5537 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),Z6717,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3076 60),Z7311,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,Z7553,(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R (R Z4815 u72 72) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z5772,Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z6867,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3710,(R Z7771 u104 104),(R u103 Z345 103)⟩,⟨(R u93 Z1299 93),(R Z5156 u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2043,Z6114,Z2043,Z2043⟩,⟨Z2757,Z6994,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z568 12),Z4152,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1425 12),Z5375,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2230,Z6520,Z2230,Z2230⟩,⟨Z2979,(R Z7180 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z908,(R Z4547 u96 96),Z908,Z908⟩,⟨(R u29 Z1569 29),(R Z5602 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),Z6746,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,Z7347,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R u60 Z3270 60) 64),Z7356,(R u1 Z4 1)⟩,⟨Z930,Z4553,Z930,Z930⟩,⟨(R (R Z1627 u16 16) u24 24),Z5610,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2361 109),Z6755,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u12 Z146 12),Z3500,(R Z7580 u104 104),(R u12 Z146 12)⟩,⟨Z1112,(R (R Z4827 u72 72) u96 96),Z1112,Z1112⟩,⟨Z1846,(R Z5782 u127 127),Z1846,Z1846⟩,⟨(R u113 Z2556 113),Z6874,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,Z3719,Z7779,Z360⟩,⟨Z1322,Z5172,Z1322,Z1322⟩,⟨(R Z2051 u39 39),(R Z6140 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2769,Z7002,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z579 12),Z4183,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1430 12),Z5383,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2237,(R Z6538 u104 104),Z2237,Z2237⟩,⟨Z2992,Z7204,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,Z7393,(R u65 Z31 65)⟩,⟨Z984,(R Z4619 u127 127),Z984,Z984⟩,⟨Z1749,(R Z5658 u96 96),Z1749,Z1749⟩,⟨(R u109 Z2421 109),Z6795,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z194,Z3564,(R Z7689 u104 104),Z194⟩,⟨(R u88 Z1137 88),(R (R Z4855 u72 72) u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5852 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2604 113),Z6903,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3774,(R Z7809 u104 104),Z459⟩,⟨Z1347,Z5245,Z1347,Z1347⟩,⟨Z2150,Z6238,Z2150,Z2150⟩,⟨(R Z2808 u39 39),Z7029,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z671,Z4308,Z671,Z671⟩,⟨(R u93 Z1484 93),Z5441,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6608 u104 104),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3041,Z7245,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,Z7517,(R u65 Z64 65)⟩,⟨(R Z1015 u24 24),(R Z4732 u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z1796 103),(R Z5715 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2507 113),Z6830,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z268,Z3618,Z7716,Z268⟩,⟨(R u88 Z1178 88),Z5073,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1956,Z5996,Z1956,Z1956⟩,⟨Z2664,Z6926,Z2664,Z2664⟩⟩,⟨⟨(R Z507 u76 76),Z3855,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1374,Z5296,Z1374,Z1374⟩,⟨Z2177,Z6360,Z2177,Z2177⟩,⟨Z2846,Z7088,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z755 80),(R Z4427 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1501 29),(R Z5480 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2306 45),Z6676,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3061 60),Z7272,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3451,(R Z7540 u104 104),(R u1 Z101 1)⟩,⟨(R u88 Z1032 88),(R Z4786 u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1826,(R (R Z5742 u96 96) u127 127),Z1826,Z1826⟩,⟨(R u49 Z2524 49),Z6850,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z303,Z3658,Z7748,Z303⟩,⟨(R (R u88 Z1249 88) u96 96),Z5129,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u103 Z2021 103),Z6057,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2726 113),Z6982,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z555,(R (R Z4006 u72 72) u96 96),Z555,Z555⟩,⟨Z1407,Z5359,Z1407,Z1407⟩,⟨Z2212,(R Z6420 u104 104),Z2212,Z2212⟩,⟨(R u113 Z2933 113),(R Z7147 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4528 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1552 u96 96),(R Z5550 u127 127),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2328 109),(R Z6723 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7316,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u60 Z3275 60) 64),Z7364,(R u65 Z19 65)⟩,⟨Z934,(R Z4586 u127 127),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5619,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2365 109),Z6759,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u12 Z158 12),Z3506,Z7586,(R u12 Z158 12)⟩,⟨(R Z1119 u24 24),(R Z4836 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1853,Z5800,Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z6881,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3735,Z7785,(R (R Z377 u16 16) u24 24)⟩,⟨Z1329,(R Z5182 u127 127),Z1329,Z1329⟩,⟨(R Z2055 u39 39),Z6178,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2774,Z7007,Z2774,Z2774⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4211 u96 96),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5389 u127 127),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨Z2241,Z6552,Z2241,Z2241⟩,⟨(R Z2996 u124 124),Z7208,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,Z7492,(R u1 Z36 1)⟩,⟨Z989,Z4667,Z989,Z989⟩,⟨Z1756,(R Z5671 u127 127),Z1756,Z1756⟩,⟨(R Z2457 u16 16),Z6801,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,Z7695,(R u65 Z226 65)⟩,⟨Z1148,(R Z4862 u72 72),Z1148,Z1148⟩,⟨Z1924,(R Z5862 u127 127),Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R Z6909 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3799,Z7818,(R u12 Z472 12)⟩,⟨Z1352,(R Z5259 u96 96),Z1352,Z1352⟩,⟨Z2158,Z6253,Z2158,Z2158⟩,⟨Z2817,Z7047,Z2817,Z2817⟩⟩,⟨⟨(R Z695 u16 16),(R Z4326 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5455 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2273,(R Z6622 u104 104),Z2273,Z2273⟩,⟨(R (R Z3048 u124 124) u127 127),Z7250,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,Z7522,(R u65 Z68 65)⟩,⟨(R u88 Z1020 88),(R Z4756 u72 72),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u103 Z1808 103),(R Z5720 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2511 113),Z6834,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z282,Z3633,Z7728,Z282⟩,⟨(R u88 Z1182 88),Z5096,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1968,Z6006,Z1968,Z1968⟩,⟨Z2673,Z6948,Z2673,Z2673⟩⟩,⟨⟨(R Z511 u76 76),Z3864,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1385,(R Z5309 u127 127),Z1385,Z1385⟩,⟨Z2182,Z6368,Z2182,Z2182⟩,⟨(R u64 Z2854 64),Z7092,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4470 u96 96),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1505 29),(R Z5505 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z6683,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7281,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,(R Z7544 u104 104),(R u65 Z115 65)⟩,⟨Z1039,(R Z4792 u72 72),Z1039,Z1039⟩,⟨Z1830,(R Z5748 u96 96),Z1830,Z1830⟩,⟨(R u49 Z2528 49),(R Z6856 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3679,Z7754,(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),(R Z5141 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6068,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2742,Z6986,Z2742,Z2742⟩⟩,⟨⟨(R Z559 u76 76),(R Z4043 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1411,(R Z5366 u96 96),Z1411,Z1411⟩,⟨Z2218,Z6496,Z2218,Z2218⟩,⟨Z2946,Z7155,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4534 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5576 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),Z6729,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3202,Z7323,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u60 Z3281 60) 64),(R Z7371 u104 104),(R u65 Z23 65)⟩,⟨Z960,Z4594,Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5642 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2386 45),Z6769,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z177,Z3528,(R Z7607 u104 104),Z177⟩,⟨(R u88 Z1125 88),(R Z4840 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1860,(R Z5810 u127 127),Z1860,Z1860⟩,⟨(R u49 Z2586 49),Z6890,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3756,(R Z7798 u104 104),(R u1 Z408 1)⟩,⟨Z1336,(R Z5197 u96 96),Z1336,Z1336⟩,⟨(R u109 Z2110 109),(R Z6204 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2778,(R Z7014 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4250 u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),Z5410,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2246 12),(R Z6572 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z3005 60),Z7221,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,Z7496,(R u1 Z40 1)⟩,⟨Z997,(R Z4691 u127 127),Z997,Z997⟩,⟨Z1762,Z5693,Z1762,Z1762⟩,⟨(R u49 Z2490 49),Z6808,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3589,Z7703,(R u65 Z239 65)⟩,⟨Z1166,(R (R Z4875 u72 72) u127 127),Z1166,Z1166⟩,⟨Z1940,Z5956,Z1940,Z1940⟩,⟨Z2626,Z6915,Z2626,Z2626⟩⟩,⟨⟨Z491,Z3816,Z7830,Z491⟩,⟨Z1356,(R Z5264 u96 96),Z1356,Z1356⟩,⟨Z2164,(R Z6264 u104 104),Z2164,Z2164⟩,⟨(R u103 Z2829 103),Z7059,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z711 80),Z4350,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1493 93),(R Z5460 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6640,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7257 u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3422,Z7528,Z87⟩,⟨Z1024,(R (R Z4767 u72 72) u127 127),Z1024,Z1024⟩,⟨Z1818,(R Z5732 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2515 113),(R Z6840 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z293,Z3642,Z7736,Z293⟩,⟨Z1193,(R Z5114 u127 127),Z1193,Z1193⟩,⟨(R Z1973 u104 104),Z6020,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2679 u124 124),Z6952,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u12 Z518 12),Z3877,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1391,(R Z5341 u96 96),Z1391,Z1391⟩,⟨Z2187,Z6376,Z2187,Z2187⟩,⟨(R u88 Z2873 88),Z7121,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R Z4514 u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1509 29),(R Z5532 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),Z6704,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7307,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3463,Z7549,(R u65 Z125 65)⟩,⟨(R u29 Z1051 29),(R (R Z4802 u72 72) u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,Z5759,Z1834,Z1834⟩,⟨(R u49 Z2532 49),(R Z6861 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3696,Z7761,(R u103 Z342 103)⟩,⟨(R u93 Z1287 93),(R Z5146 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2029 103),Z6084,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2754,Z6990,Z2754,Z2754⟩⟩,⟨⟨(R Z563 u76 76),(R Z4146 u96 96),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u12 Z1416 12),(R Z5371 u96 96),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2223,Z6508,Z2223,Z2223⟩,⟨(R u60 Z2962 60),Z7174,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z904,(R Z4539 u96 96),Z904,Z904⟩,⟨(R u29 Z1566 29),(R Z5598 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z6742,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3208 u128 128),Z7344,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,Z7383,(R u65 Z27 65)⟩,⟨Z971,Z4608,Z971,Z971⟩,⟨Z1733,(R Z5653 u96 96),Z1733,Z1733⟩,⟨(R u109 Z2409 109),Z6773,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3534,Z7619,(R Z190 u72 72)⟩,⟨(R u88 Z1133 88),(R (R Z4850 u72 72) u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1867 u104 104),Z5838,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2590 49),Z6897,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,(R Z7804 u104 104),(R u65 Z446 65)⟩,⟨Z1343,Z5222,Z1343,Z1343⟩,⟨(R u109 Z2122 109),Z6216,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2783,Z7022,Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4277,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),Z5425,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6592,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3012,Z7241,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3361,Z7513,(R u1 Z44 1)⟩,⟨Z1004,(R Z4719 u127 127),Z1004,Z1004⟩,⟨(R Z1787 u39 39),(R Z5710 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2494 49),Z6813,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z261,Z3614,(R Z7709 u104 104),Z261⟩,⟨(R Z1172 u24 24),(R (R Z4893 u72 72) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1947,Z5976,Z1947,Z1947⟩,⟨(R u60 Z2646 60),Z6922,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z503,Z3824,Z7838,Z503⟩,⟨Z1360,(R Z5276 u127 127),Z1360,Z1360⟩,⟨Z2171,Z6288,Z2171,Z2171⟩,⟨Z2841,Z7084,Z2841,Z2841⟩⟩,⟨⟨(R Z745 u16 16),Z4384,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5472 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),Z6660,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7266 u104 104),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,Z7533,(R u1 Z91 1)⟩,⟨(R u88 Z1028 88),(R Z4774 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1822,(R (R Z5737 u96 96) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2519 113),Z6845,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3649,(R Z7742 u104 104),(R Z297 u72 72)⟩,⟨(R u88 Z1231 88),Z5121,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u103 Z2015 103),Z6036,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2713 113),Z6956,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z538,Z3881,Z538,Z538⟩,⟨Z1395,(R Z5352 u96 96),Z1395,Z1395⟩,⟨Z2199,Z6392,Z2199,Z2199⟩,⟨(R u49 Z2895 49),(R Z7129 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z4519 u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1533 93),(R Z5538 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2323 109),Z6718,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7312 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,Z7554,(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),(R Z4817 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R Z5773 u127 127),Z1838,Z1838⟩,⟨(R u113 Z2552 113),Z6869,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3712,(R Z7773 u104 104),(R u103 Z346 103)⟩,⟨Z1304,Z5158,Z1304,Z1304⟩,⟨Z2044,Z6116,Z2044,Z2044⟩,⟨Z2762,Z6995,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z569 12),Z4154,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u60 Z1426 60),Z5376,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2231,Z6524,Z2231,Z2231⟩,⟨Z2982,Z7181,Z2982,Z2982⟩⟩,⟨⟨Z920,(R Z4548 u96 96),Z920,Z920⟩,⟨(R u93 Z1590 93),(R Z5603 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2357 109),Z6748,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7348,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u60 Z3271 60) 64),Z7357,(R u1 Z5 1)⟩,⟨Z931,Z4555,Z931,Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5615,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2362 109),(R Z6756 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u12 Z149 12),Z3501,Z7581,(R u12 Z149 12)⟩,⟨Z1114,(R Z4828 u72 72),Z1114,Z1114⟩,⟨Z1847,(R Z5785 u127 127),Z1847,Z1847⟩,⟨(R u113 Z2557 113),Z6875,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z366,Z3722,Z7780,Z366⟩,⟨Z1323,Z5174,Z1323,Z1323⟩,⟨(R Z2052 u39 39),Z6148,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2771,Z7003,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z580 12),(R Z4186 u127 127),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5384,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2238,(R Z6540 u104 104),Z2238,Z2238⟩,⟨(R Z2993 u124 124),Z7205,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,Z7395,(R u65 Z32 65)⟩,⟨Z985,(R Z4620 u127 127),Z985,Z985⟩,⟨Z1750,(R Z5659 u96 96),Z1750,Z1750⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6796,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3566,Z7691,(R u1 Z195 1)⟩,⟨Z1138,(R (R Z4857 u72 72) u96 96),Z1138,Z1138⟩,⟨(R u109 Z1905 109),(R Z5856 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6904,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3793,(R Z7810 u104 104),(R u12 Z460 12)⟩,⟨Z1348,Z5256,Z1348,Z1348⟩,⟨Z2151,Z6240,Z2151,Z2151⟩,⟨(R Z2810 u39 39),Z7034,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4310 u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5443 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6612 u104 104),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3045,Z7246,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,Z7518,(R u65 Z65 65)⟩,⟨(R u88 Z1016 88),(R Z4752 u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u103 Z1797 103),(R (R Z5716 u96 96) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2508 113),(R Z6831 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z269,Z3619,Z7720,Z269⟩,⟨(R u88 Z1179 88),Z5079,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1957,(R Z5998 u104 104),Z1957,Z1957⟩,⟨Z2666,Z6929,Z2666,Z2666⟩⟩,⟨⟨(R Z508 u76 76),Z3856,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1380,(R Z5297 u127 127),Z1380,Z1380⟩,⟨Z2178,Z6362,Z2178,Z2178⟩,⟨(R u64 Z2848 64),Z7089,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4432,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1502 29),Z5494,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2312 45),Z6680,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3062 60),Z7278,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3452,(R Z7541 u104 104),(R u1 Z102 1)⟩,⟨(R u88 Z1033 88),(R (R Z4788 u72 72) u96 96),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1827,(R Z5743 u96 96),Z1827,Z1827⟩,⟨(R u49 Z2525 49),Z6851,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z305,Z3660,Z7749,Z305⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R Z5137 u127 127),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R u103 Z2022 103),Z6059,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2731,Z6983,Z2731,Z2731⟩⟩,⟨⟨Z556,(R (R Z4007 u72 72) u96 96),Z556,Z556⟩,⟨Z1408,(R Z5362 u127 127),Z1408,Z1408⟩,⟨Z2213,Z6428,Z2213,Z2213⟩,⟨(R u113 Z2934 113),(R Z7149 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4530 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R Z5558 u127 127),Z1553,Z1553⟩,⟨Z2329,Z6724,Z2329,Z2329⟩,⟨Z3158,Z7317,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u60 Z3276 60) 64),Z7365,(R u65 Z20 65)⟩,⟨Z936,(R Z4587 u127 127),Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5623,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2382,Z6765,Z2382,Z2382⟩⟩,⟨⟨(R u12 Z159 12),Z3514,Z7591,(R u12 Z159 12)⟩,⟨(R Z1121 u24 24),(R (R Z4837 u72 72) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1854,(R Z5801 u127 127),Z1854,Z1854⟩,⟨(R u49 Z2577 49),Z6885,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3737,Z7789,(R (R Z378 u16 16) u24 24)⟩,⟨Z1330,(R Z5186 u127 127),Z1330,Z1330⟩,⟨Z2083,Z6180,Z2083,Z2083⟩,⟨Z2775,(R Z7009 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4214,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5399,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2242,Z6556,Z2242,Z2242⟩,⟨(R Z2998 u124 124),Z7209,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R Z7493 u104 104),(R u1 Z37 1)⟩,⟨Z991,(R Z4671 u127 127),Z991,Z991⟩,⟨Z1759,Z5678,Z1759,Z1759⟩,⟨(R u80 Z2468 80),Z6803,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3574,(R Z7697 u104 104),(R u65 Z227 65)⟩,⟨Z1160,(R Z4866 u72 72),Z1160,Z1160⟩,⟨Z1936,(R Z5865 u127 127),Z1936,Z1936⟩,⟨(R u113 Z2615 113),Z6911,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z474 12),Z3800,Z7820,(R u12 Z474 12)⟩,⟨Z1353,(R Z5261 u96 96),Z1353,Z1353⟩,⟨Z2159,Z6255,Z2159,Z2159⟩,⟨(R u103 Z2819 103),Z7054,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z696,(R Z4327 u96 96),Z696,Z696⟩,⟨(R u93 Z1489 93),(R Z5457 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2279,(R Z6624 u104 104),Z2279,Z2279⟩,⟨(R Z3049 u124 124),Z7251,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3393,(R Z7523 u104 104),(R u65 Z69 65)⟩,⟨(R u88 Z1021 88),(R (R Z4757 u72 72) u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u103 Z1809 103),(R Z5721 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2512 113),Z6836,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,Z3635,(R Z7733 u104 104),Z290⟩,⟨(R u88 Z1184 88),Z5100,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1969,Z6008,Z1969,Z1969⟩,⟨(R Z2675 u124 124),Z6949,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨Z1388,(R Z5312 u127 127),Z1388,Z1388⟩,⟨Z2183,(R Z6370 u104 104),Z2183,Z2183⟩,⟨(R u64 Z2857 64),Z7093,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z767,Z4494,Z767,Z767⟩,⟨(R u29 Z1506 29),(R Z5508 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2316 109),Z6684,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3066 60),Z7285,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,Z7546,(R u65 Z116 65)⟩,⟨Z1042,(R (R Z4798 u72 72) u127 127),Z1042,Z1042⟩,⟨Z1831,(R (R Z5749 u96 96) u127 127),Z1831,Z1831⟩,⟨(R u49 Z2529 49),(R Z6857 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3689,Z7755,(R Z325 u39 39)⟩,⟨(R u29 Z1260 29),(R Z5142 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6070 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2743,Z6987,Z2743,Z2743⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4046 u72 72) u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1412,(R Z5367 u96 96),Z1412,Z1412⟩,⟨Z2219,Z6500,Z2219,Z2219⟩,⟨(R u60 Z2947 60),Z7156,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z883,(R Z4535 u96 96),Z883,Z883⟩,⟨(R u29 Z1557 29),(R Z5580 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z6734,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3205 u128 128),Z7326,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u60 Z3282 60) 64),(R Z7372 u104 104),(R u65 Z24 65)⟩,⟨Z962,Z4595,Z962,Z962⟩,⟨Z1712,(R Z5646 u127 127),Z1712,Z1712⟩,⟨(R u45 Z2394 45),Z6770,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z183,Z3530,(R Z7608 u104 104),Z183⟩,⟨Z1127,(R Z4843 u72 72),Z1127,Z1127⟩,⟨Z1864,Z5812,Z1864,Z1864⟩,⟨(R u49 Z2587 49),Z6891,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R Z7800 u104 104),(R u65 Z434 65)⟩,⟨Z1337,(R Z5207 u127 127),Z1337,Z1337⟩,⟨(R u109 Z2115 109),Z6208,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,Z7016,Z2780,Z2780⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4251 u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),(R Z5411 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2249 12),Z6580,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3006 60),Z7238,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,Z7498,(R u1 Z41 1)⟩,⟨Z998,(R Z4707 u127 127),Z998,Z998⟩,⟨Z1763,(R Z5701 u127 127),Z1763,Z1763⟩,⟨(R u49 Z2491 49),Z6809,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z244,Z3591,(R Z7705 u104 104),Z244⟩,⟨Z1167,(R Z4887 u72 72),Z1167,Z1167⟩,⟨Z1943,Z5960,Z1943,Z1943⟩,⟨Z2628,Z6918,Z2628,Z2628⟩⟩,⟨⟨Z492,Z3820,Z7833,Z492⟩,⟨Z1357,(R Z5266 u96 96),Z1357,Z1357⟩,⟨Z2165,Z6272,Z2165,Z2165⟩,⟨(R u103 Z2832 103),Z7062,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z714,(R Z4366 u127 127),Z714,Z714⟩,⟨(R u93 Z1494 93),(R Z5462 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6644,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3054 60),Z7258,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z88,Z3427,Z7529,Z88⟩,⟨Z1025,(R Z4768 u72 72),Z1025,Z1025⟩,⟨Z1819,(R Z5733 u96 96),Z1819,Z1819⟩,⟨(R u113 Z2516 113),Z6841,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3644,Z7738,(R Z294 u72 72)⟩,⟨Z1194,(R Z5116 u96 96),Z1194,Z1194⟩,⟨(R Z1974 u104 104),Z6022,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2680 u124 124),Z6953,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u12 Z519 12),Z3878,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1392,Z5342,Z1392,Z1392⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨(R u88 Z2879 88),Z7122,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4515 u96 96),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1510 29),(R Z5533 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2320 109),Z6714,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7309,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,Z7550,(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),(R Z4811 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,(R Z5760 u127 127),Z1835,Z1835⟩,⟨(R u113 Z2549 113),Z6863,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z343,Z3707,(R Z7769 u104 104),Z343⟩,⟨(R u93 Z1292 93),(R (R Z5147 u96 96) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z6092,Z2041,Z2041⟩,⟨Z2755,Z6992,Z2755,Z2755⟩⟩,⟨⟨Z564,(R Z4147 u96 96),Z564,Z564⟩,⟨(R u60 Z1417 60),(R (R Z5372 u96 96) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2224,Z6512,Z2224,Z2224⟩,⟨Z2965,Z7177,Z2965,Z2965⟩⟩,⟨⟨Z906,(R Z4540 u96 96),Z906,Z906⟩,⟨(R u29 Z1567 29),(R Z5599 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),Z6743,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3209,(R Z7345 u104 104),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,Z7385,(R u65 Z28 65)⟩,⟨Z980,Z4615,Z980,Z980⟩,⟨Z1734,(R Z5654 u96 96),Z1734,Z1734⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6774,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3536,Z7620,(R Z191 u76 76)⟩,⟨(R u88 Z1134 88),(R (R Z4852 u72 72) u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1869 u104 104),(R Z5842 u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2591 49),Z6898,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,(R Z7805 u104 104),(R u65 Z447 65)⟩,⟨Z1344,(R Z5234 u127 127),Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z6220,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2785,Z7023,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4280,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1476 29),(R Z5432 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2257 12),Z6596,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3015,Z7242,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R Z7514 u104 104),(R u1 Z45 1)⟩,⟨Z1005,(R Z4720 u127 127),Z1005,Z1005⟩,⟨(R Z1788 u39 39),(R Z5711 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2497 49),Z6814,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z262,Z3615,(R Z7710 u104 104),Z262⟩,⟨(R Z1173 u24 24),(R (R Z4897 u72 72) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1948,Z5980,Z1948,Z1948⟩,⟨Z2651,Z6923,Z2651,Z2651⟩⟩,⟨⟨Z504,Z3825,Z7840,Z504⟩,⟨Z1362,Z5279,Z1362,Z1362⟩,⟨Z2174,Z6350,Z2174,Z2174⟩,⟨(R u64 Z2842 64),Z7085,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4402,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1498 93),Z5474,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z6664,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7267 u104 104),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3436,Z7534,(R u1 Z92 1)⟩,⟨Z1029,(R Z4782 u72 72),Z1029,Z1029⟩,⟨Z1823,(R Z5738 u96 96),Z1823,Z1823⟩,⟨(R u113 Z2521 113),Z6846,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z298,Z3651,(R Z7743 u104 104),Z298⟩,⟨(R u88 Z1234 88),Z5125,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u103 Z2016 103),Z6046,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2714 113),Z6957,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z550,Z3885,Z550,Z550⟩,⟨Z1396,Z5353,Z1396,Z1396⟩,⟨Z2209,Z6408,Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z7131,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z4520 u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1534 93),(R Z5540 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),Z6720,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7313,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,Z7555,(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),(R Z4819 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1839,Z5774,Z1839,Z1839⟩,⟨(R u113 Z2553 113),Z6870,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3715,(R Z7774 u104 104),(R Z347 u72 72)⟩,⟨Z1307,Z5159,Z1307,Z1307⟩,⟨Z2045,Z6120,Z2045,Z2045⟩,⟨Z2763,Z6998,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z573 12),Z4155,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1427 12),Z5377,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2233,Z6525,Z2233,Z2233⟩,⟨Z2989,Z7183,Z2989,Z2989⟩⟩,⟨⟨Z923,(R (R Z4550 u96 96) u127 127),Z923,Z923⟩,⟨(R u93 Z1591 93),(R Z5604 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2358 109),Z6750,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3267 64),Z7351,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3272 64),Z7360,(R u1 Z12 1)⟩,⟨Z932,Z4556,Z932,Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5616 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2363 109),Z6757,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u12 Z152 12),Z3503,Z7582,(R u12 Z152 12)⟩,⟨(R Z1116 u24 24),(R Z4829 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1848,(R Z5788 u127 127),Z1848,Z1848⟩,⟨(R u113 Z2558 113),Z6876,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3724,Z7782,(R (R Z374 u16 16) u24 24)⟩,⟨Z1327,Z5176,Z1327,Z1327⟩,⟨(R Z2053 u39 39),Z6152,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2772,Z7004,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z581 12),(R Z4187 u127 127),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5386,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2239,Z6544,Z2239,Z2239⟩,⟨(R Z2994 u124 124),Z7206,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,Z7490,(R u65 Z34 65)⟩,⟨Z986,Z4651,Z986,Z986⟩,⟨Z1751,(R Z5661 u96 96),Z1751,Z1751⟩,⟨Z2435,(R Z6798 u104 104),Z2435,Z2435⟩⟩,⟨⟨Z218,Z3569,Z7692,Z218⟩,⟨Z1140,(R (R (R Z4858 u72 72) u96 96) u127 127),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5858,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2612 113),Z6906,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z469,Z3794,(R Z7813 u104 104),Z469⟩,⟨Z1349,(R Z5257 u127 127),Z1349,Z1349⟩,⟨Z2156,Z6244,Z2156,Z2156⟩,⟨(R Z2813 u39 39),Z7037,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4312 u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1486 93),Z5445,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2269,(R Z6616 u104 104),Z2269,Z2269⟩,⟨(R (R Z3046 u124 124) u127 127),Z7248,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,Z7519,(R u65 Z66 65)⟩,⟨Z1017,(R Z4754 u72 72),Z1017,Z1017⟩,⟨(R u103 Z1798 103),(R Z5718 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2509 113),Z6832,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z272,Z3620,Z7721,Z272⟩,⟨(R u88 Z1180 88),Z5090,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1960,(R Z6000 u104 104),Z1960,Z1960⟩,⟨Z2667,Z6930,Z2667,Z2667⟩⟩,⟨⟨(R Z509 u76 76),Z3860,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1383,(R Z5302 u127 127),Z1383,Z1383⟩,⟨Z2179,Z6364,Z2179,Z2179⟩,⟨(R u64 Z2851 64),Z7090,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4450,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1503 29),(R Z5498 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2313 109),Z6681,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7279,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3454,(R Z7542 u104 104),(R u1 Z103 1)⟩,⟨(R u88 Z1034 88),(R Z4789 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1828,(R Z5745 u96 96),Z1828,Z1828⟩,⟨(R u49 Z2526 49),Z6853,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z308,Z3672,Z7751,Z308⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u96 96),(R Z5138 u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96)⟩,⟨(R u103 Z2023 103),Z6060,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2734,(R Z6984 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z557,(R (R Z4008 u72 72) u96 96),Z557,Z557⟩,⟨Z1409,(R Z5363 u96 96),Z1409,Z1409⟩,⟨Z2214,Z6432,Z2214,Z2214⟩,⟨(R u113 Z2939 113),(R Z7150 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4531 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5566,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),Z6725,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3169 64),Z7318,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u60 Z3277 60) 64),Z7367,(R u65 Z21 65)⟩,⟨Z957,(R Z4588 u127 127),Z957,Z957⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5624 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2383 45),Z6766,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u12 Z161 12),Z3515,Z7595,(R u12 Z161 12)⟩,⟨(R u88 Z1122 88),(R (R Z4838 u72 72) u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1858,Z5802,Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z6887,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3739,Z7794,(R (R Z379 u16 16) u24 24)⟩,⟨Z1333,(R Z5189 u127 127),Z1333,Z1333⟩,⟨(R u45 Z2084 45),Z6192,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2776,(R Z7010 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4219,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),Z5401,(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨Z2244,Z6560,Z2244,Z2244⟩,⟨Z2999,Z7210,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,Z7494,(R u1 Z38 1)⟩,⟨Z992,Z4679,Z992,Z992⟩,⟨Z1760,(R Z5679 u127 127),Z1760,Z1760⟩,⟨(R u80 Z2474 80),Z6804,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3575,Z7699,(R u65 Z232 65)⟩,⟨Z1161,(R (R Z4867 u72 72) u127 127),Z1161,Z1161⟩,⟨Z1937,(R Z5868 u127 127),Z1937,Z1937⟩,⟨(R u113 Z2616 113),Z6913,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3811,Z7821,(R u12 Z475 12)⟩,⟨Z1354,(R Z5262 u96 96),Z1354,Z1354⟩,⟨Z2160,Z6256,Z2160,Z2160⟩,⟨Z2820,Z7057,Z2820,Z2820⟩⟩,⟨⟨(R u80 Z708 80),Z4332,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1490 93),(R Z5458 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2290 u76 76),Z6632,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7252,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,Z7524,(R u65 Z70 65)⟩,⟨(R u88 Z1022 88),(R Z4761 u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u103 Z1810 103),(R Z5723 u96 96),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2513 113),Z6837,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z291,Z3639,Z7734,Z291⟩,⟨Z1186,(R Z5101 u127 127),Z1186,Z1186⟩,⟨(R Z1971 u104 104),Z6012,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2676 u124 124),Z6950,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u12 Z513 12),Z3868,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1389,Z5317,Z1389,Z1389⟩,⟨Z2184,(R Z6372 u104 104),Z2184,Z2184⟩,⟨Z2867,Z7101,Z2867,Z2867⟩⟩,⟨⟨Z776,(R Z4510 u127 127),Z776,Z776⟩,⟨(R u29 Z1507 29),(R Z5521 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2317 109),Z6692,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3067 60),Z7288,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,Z7547,(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),(R Z4799 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R (R Z5752 u96 96) u127 127),Z1832,Z1832⟩,⟨(R u49 Z2530 49),(R Z6858 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z3690,Z7756,Z340⟩,⟨(R u93 Z1281 93),(R Z5143 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6072 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2748,Z6988,Z2748,Z2748⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4047 u72 72) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1413,(R Z5368 u96 96),Z1413,Z1413⟩,⟨Z2220,(R Z6502 u104 104),Z2220,Z2220⟩,⟨(R u60 Z2958 60),Z7158,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z894,(R Z4536 u96 96),Z894,Z894⟩,⟨(R u29 Z1564 29),(R Z5586 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z6735,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3206 u128 128),Z7330,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u60 Z3283 60) 64),(R Z7374 u104 104),(R u65 Z25 65)⟩,⟨Z967,Z4599,Z967,Z967⟩,⟨Z1723,(R Z5649 u127 127),Z1723,Z1723⟩,⟨(R u45 Z2395 45),(R Z6771 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3531,(R Z7610 u104 104),(R (R Z188 u72 72) u76 76)⟩,⟨Z1131,(R (R Z4848 u72 72) u127 127),Z1131,Z1131⟩,⟨(R Z1865 u104 104),(R Z5813 u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2588 49),(R Z6893 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3761,(R Z7801 u104 104),(R u65 Z440 65)⟩,⟨Z1341,(R Z5211 u96 96),Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z6210,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2781,Z7017,Z2781,Z2781⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4270 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1470 29),(R Z5414 u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2250 60),Z6584,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3007 60),Z7239,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,Z7499,(R u1 Z42 1)⟩,⟨Z999,(R Z4708 u127 127),Z999,Z999⟩,⟨Z1765,(R Z5707 u127 127),Z1765,Z1765⟩,⟨(R u49 Z2492 49),(R Z6810 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z247,Z3596,(R Z7706 u104 104),Z247⟩,⟨(R Z1169 u24 24),(R (R Z4888 u72 72) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1945,Z5964,Z1945,Z1945⟩,⟨(R u60 Z2643 60),Z6919,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z495,Z3821,Z7834,Z495⟩,⟨Z1358,(R (R Z5267 u96 96) u127 127),Z1358,Z1358⟩,⟨Z2166,Z6276,Z2166,Z2166⟩,⟨(R Z2835 u127 127),Z7066,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z722,(R Z4378 u96 96),Z722,Z722⟩,⟨(R u93 Z1495 93),(R (R Z5463 u96 96) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6648,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3055 60),Z7259,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R Z7531 u104 104),(R u1 Z89 1)⟩,⟨(R u88 Z1026 88),(R Z4772 u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1820,(R Z5734 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2517 113),Z6842,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3645,Z7739,(R Z295 u72 72)⟩,⟨Z1200,Z5117,Z1200,Z1200⟩,⟨Z1975,Z6024,Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z6954,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3879,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1393,Z5343,Z1393,Z1393⟩,⟨Z2197,Z6380,Z2197,Z2197⟩,⟨(R (R Z2887 u104 104) u128 128),Z7125,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z4516 u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u93 Z1531 93),(R Z5536 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),Z6715,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3072 60),Z7310,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z7552,(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R (R Z4812 u72 72) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z5769,Z1836,Z1836⟩,⟨(R u113 Z2550 113),Z6864,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3708,(R Z7770 u104 104),(R u103 Z344 103)⟩,⟨(R u93 Z1293 93),Z5150,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2042,Z6096,Z2042,Z2042⟩,⟨Z2756,(R Z6993 u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u12 Z567 12),(R Z4148 u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5373,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2225,Z6516,Z2225,Z2225⟩,⟨Z2978,Z7178,Z2978,Z2978⟩⟩,⟨⟨Z907,(R Z4546 u96 96),Z907,Z907⟩,⟨(R u29 Z1568 29),(R Z5601 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2339 45),Z6745,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3216 64),Z7346,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3319,Z7386,(R u65 Z29 65)⟩,⟨Z982,Z4616,Z982,Z982⟩,⟨Z1735,(R Z5656 u96 96),Z1735,Z1735⟩,⟨(R u109 Z2412 109),Z6777,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3540,Z7625,(R (R Z192 u72 72) u76 76)⟩,⟨(R u88 Z1135 88),(R (R Z4853 u72 72) u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1870 u104 104),(R Z5846 u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2602 113),Z6899,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3769,(R Z7806 u104 104),(R u65 Z452 65)⟩,⟨Z1345,(R Z5236 u96 96),Z1345,Z1345⟩,⟨Z2133,Z6224,Z2133,Z2133⟩,⟨Z2787,Z7024,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4288,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z5434,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6604 u104 104),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3018,Z7243,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,Z7515,(R u65 Z62 65)⟩,⟨Z1009,(R Z4730 u127 127),Z1009,Z1009⟩,⟨Z1789,(R Z5712 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2505 49),Z6815,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z263,Z3616,Z7712,Z263⟩,⟨(R u88 Z1175 88),(R (R Z4900 u72 72) u127 127),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1949,Z5988,Z1949,Z1949⟩,⟨Z2660,(R Z6924 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z505,Z3830,Z7844,Z505⟩,⟨Z1368,Z5283,Z1368,Z1368⟩,⟨Z2175,Z6352,Z2175,Z2175⟩,⟨Z2843,Z7086,Z2843,Z2843⟩⟩,⟨⟨(R Z747 u16 16),(R Z4418 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1499 93),Z5475,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2302 45),Z6666,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7269 u104 104),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3437,Z7535,(R u1 Z99 1)⟩,⟨Z1030,(R (R Z4783 u72 72) u127 127),Z1030,Z1030⟩,⟨Z1824,(R Z5739 u96 96),Z1824,Z1824⟩,⟨Z2522,(R Z6848 u104 104),Z2522,Z2522⟩⟩,⟨⟨(R Z299 u72 72),Z3653,(R Z7745 u104 104),(R Z299 u72 72)⟩,⟨(R u88 Z1240 88),(R Z5126 u127 127),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u103 Z2019 103),Z6048,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2719 113),Z6960,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z551,(R Z3985 u72 72),Z551,Z551⟩,⟨Z1402,Z5354,Z1402,Z1402⟩,⟨Z2210,Z6412,Z2210,Z2210⟩,⟨(R u113 Z2927 113),Z7132,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4526 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),(R (R Z5541 u96 96) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),Z6721,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7314,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z139,Z3491,Z7559,Z139⟩,⟨Z1091,(R Z4824 u72 72),Z1091,Z1091⟩,⟨Z1840,(R Z5778 u127 127),Z1840,Z1840⟩,⟨(R u113 Z2554 113),Z6871,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z354,Z3716,Z7776,Z354⟩,⟨Z1315,Z5163,Z1315,Z1315⟩,⟨Z2046,Z6128,Z2046,Z2046⟩,⟨Z2764,Z6999,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z574 12),Z4163,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u60 Z1428 60),Z5378,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2235,Z6528,Z2235,Z2235⟩,⟨Z2990,Z7186,Z2990,Z2990⟩⟩,⟨⟨Z924,(R (R Z4551 u96 96) u127 127),Z924,Z924⟩,⟨(R u93 Z1593 93),(R Z5606 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2359 109),Z6753,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3268 64),Z7353,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35669 ok35669)
