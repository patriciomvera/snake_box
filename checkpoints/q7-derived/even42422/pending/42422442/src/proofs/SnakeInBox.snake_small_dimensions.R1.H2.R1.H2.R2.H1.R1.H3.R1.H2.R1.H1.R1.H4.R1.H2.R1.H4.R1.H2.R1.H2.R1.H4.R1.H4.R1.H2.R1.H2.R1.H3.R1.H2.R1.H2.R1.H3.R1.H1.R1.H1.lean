import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s19895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116559507521576) (lf 57349) (lf 57349)) (node (lf 8389140541) (lf 127550328602632) (lf 8389140541) (lf 8389140541)) (lf 136904835899561) (lf 3522881)) (node (node (lf 112711552835717) (lf 9150539923744552026166) (lf 112711552835717) (lf 112711552835717)) (node (lf 44535120437257) (lf 13959299128) (lf 44535120437257) (lf 44535120437257)) (lf 62129856913489) (lf 105562780467216)) (node (node (lf 127004935774343) (lf 138004279394312) (lf 127004935774343) (lf 127004935774343)) (lf 1531287650685304900) (lf 140204444672215) (lf 98967589650476)) (node (node (lf 1089971177462849682) (lf 16846340214) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 843877) (lf 141304358969585) (lf 138552156323916))) (node (node (node (lf 2483134469) (lf 9297978762848117375020) (lf 2483134469) (lf 2483134469)) (node (lf 8523341879) (lf 1107999865461932040) (lf 8523341879) (lf 8523341879)) (lf 9224444023324234301610) (lf 3318163)) (node (node (lf 44531361898509) (lf 9371900858127027437632) (lf 44531361898509) (lf 44531361898509)) (node (lf 13758980235) (lf 891820483057057848) (lf 13758980235) (lf 13758980235)) (lf 1153054011731837160) (lf 95667175669776)) (node (node (lf 57728185999369) (lf 2056212) (lf 57728185999369) (lf 57728185999369)) (lf 1843413) (lf 9372058511608756486326) (lf 116559910174766)) (node (node (lf 1499191) (lf 1130537660042870852) (lf 1499191) (lf 1499191)) (lf 7852564549) (lf 3195139) (lf 138552827412566))) (node (node (node (lf 2617434119) (lf 9371765740242601426990) (lf 2617434119) (lf 2617434119)) (node (lf 140750441922748) (lf 17181032462) (lf 140750441922748) (lf 140750441922748)) (lf 132507057823917) (lf 3408241)) (node (node (lf 19059408916) (lf 131955086458956) (lf 19059408916) (lf 19059408916)) (node (lf 8707800064226900869260) (lf 8560226106682844512324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727597867061) (lf 7527172381168909221904)) (node (node (lf 59926403964941) (lf 138005219033110) (lf 59926403964941) (lf 59926403964941)) (lf 1827027) (lf 141303956283625) (lf 139650057355316)) (node (node (lf 66524816023607) (lf 140754334580840) (lf 66524816023607) (lf 66524816023607)) (lf 7449927751) (lf 3211535) (lf 7379481348182792060968))) (node (node (node (lf 7453250302387237781643) (lf 136351522422836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1468229558448218118) (lf 140751447654422) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 140203907735787) (lf 3473789)) (node (node (lf 125906229469349) (lf 9298276022413756923988) (lf 125906229469349) (lf 125906229469349)) (node (lf 132505178579089) (lf 1153049061915164752) (lf 132505178579089) (lf 132505178579089)) (lf 139104664330421) (lf 9372080975723843518480)) (node (node (lf 11142328850567594852366) (lf 2056248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1826911) (lf 9445872513900345131196) (lf 136352327729216)) (node (node (lf 1548443) (lf 114354578178056) (lf 1548443) (lf 1548443)) (lf 66528037642313) (lf 3260711) (lf 9297978760649094119464)))) (node (node (node (node (lf 1138821) (lf 138549740404776) (lf 1138821) (lf 1138821)) (node (lf 8389107757) (lf 936856480001851400) (lf 8389107757) (lf 8389107757)) (lf 132506789159081) (lf 3293509)) (node (node (lf 918828891648401546) (lf 9150666024534118629430) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12101532530700077006856) (lf 108864805060676) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1657386792527921232) (lf 116557896908816)) (node (node (lf 1035927981531660455) (lf 17181925384) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1761367) (lf 140204310421719) (lf 112161729380396)) (node (node (lf 31339638464533) (lf 138004279394360) (lf 31339638464533) (lf 31339638464533)) (lf 1990885) (lf 141304358772929) (lf 1835104))) (node (node (node (lf 4630814725) (lf 7822338316140471222316) (lf 4630814725) (lf 4630814725)) (node (lf 17114341567) (lf 140753058463752) (lf 17114341567) (lf 17114341567)) (lf 68727060930605) (lf 3473761)) (node (node (lf 114908697059469) (lf 9298276011418640646208) (lf 114908697059469) (lf 114908697059469)) (node (lf 59928820162629) (lf 1107994367903711288) (lf 59928820162629) (lf 59928820162629)) (lf 1153054011597586640) (lf 98965710602256)) (node (node (lf 127554691580068) (lf 138004279394324) (lf 127554691580068) (lf 127554691580068)) (lf 1843401) (lf 66528440295481) (lf 138550143057966)) (node (node (lf 65424633159703) (lf 1130531063107223622) (lf 65424633159703) (lf 65424633159703)) (lf 15638241477) (lf 3350935) (lf 139654083887216))) (node (node (node (lf 13355835527) (lf 9297978767246163886132) (lf 13355835527) (lf 13355835527)) (node (lf 11953940561512800755716) (lf 140751447654420) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 139104127590605) (lf 3309941)) (node (node (lf 1843393) (lf 9150666036628746534988) (lf 1843393) (lf 1843393)) (node (lf 1712209) (lf 9076843027138708570180) (lf 1712209) (lf 1712209)) (lf 139104933028083) (lf 112159850332176)) (node (node (lf 95119232770189) (lf 1130537657895387172) (lf 95119232770189) (lf 95119232770189)) (lf 1728715) (lf 1153058410315284712) (lf 1490998)) (node (node (lf 66524279119913) (lf 1130538762373087342) (lf 66524279119913) (lf 66524279119913)) (lf 6912794663) (lf 3440925) (lf 7527082322370501181480))) (node (node (node (lf 5167489035) (lf 9372026952319524274228) (lf 5167489035) (lf 5167489035)) (node (lf 117661167575174) (lf 127554355527716) (lf 117661167575174) (lf 117661167575174)) (lf 140203907735727) (lf 3383707)) (node (node (lf 810742502202318980) (lf 9372063014101892137072) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1080987069898653840) (lf 1153055660595642472) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 9150688575524852891828) (lf 105564391079976)) (node (node (lf 1071961176664260774) (lf 16845946950) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 17114603743) (lf 14093884496544902529118) (lf 1638472)) (node (node (lf 1564827) (lf 891803990382395400) (lf 1564827) (lf 1564827)) (lf 108807751488355205487820872) (lf 3359023) (lf 7822320299542938452008)))) (node (node (node (node (lf 1204363) (lf 9371900844932887904296) (lf 1204363) (lf 1204363)) (node (lf 16980123837) (lf 140750642249736) (lf 16980123837) (lf 16980123837)) (lf 8855486620552901755048) (lf 3293511)) (node (node (lf 96216999387275) (lf 9372080996614564446262) (lf 96216999387275) (lf 96216999387275)) (node (lf 128107132035271) (lf 127556637229126) (lf 128107132035271) (lf 128107132035271)) (lf 141303419363561) (lf 139647641436176)) (node (node (lf 1384489) (lf 85221546852364) (lf 1384489) (lf 1384489)) (lf 16577650887) (lf 140204310323383) (lf 131952938975276)) (node (node (lf 93091568025198314593337364) (lf 17181925432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 133056612319460) (lf 141304224686273) (lf 2080894))) (node (node (node (lf 107763146522757) (lf 9371909854331165917228) (lf 107763146522757) (lf 107763146522757)) (node (lf 1581121) (lf 639588116658765836) (lf 1581121) (lf 1581121)) (lf 139104396091627) (lf 3162467)) (node (node (lf 115460667555987) (lf 8855355999663247949896) (lf 115460667555987) (lf 115460667555987)) (node (lf 114912724082829) (lf 140753058463800) (lf 114912724082829) (lf 114912724082829)) (lf 16443662547) (lf 9371756716550672252944)) (node (node (lf 1400875) (lf 137999849668630) (lf 1400875) (lf 1400875)) (lf 778323) (lf 1693419988264484920) (lf 109963242962996)) (node (node (lf 104465887019174) (lf 1130533262801600592) (lf 104465887019174) (lf 104465887019174)) (lf 15906676901) (lf 3514795) (lf 6641602578033813061672))) (node (node (node (lf 9740205138888510980100) (lf 9150449850652492824628) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 117111747289221) (lf 13288128534) (lf 117111747289221) (lf 117111747289221)) (lf 9298240007368016167116) (lf 3424633)) (node (node (lf 1351717) (lf 9372081008709192351820) (lf 1351717) (lf 1351717)) (node (lf 53331750395921) (lf 9076734941847163109446) (lf 53331750395921) (lf 53331750395921)) (lf 134706483601589) (lf 131951059927056)) (node (node (lf 1062952877763674276) (lf 1130511269750145062) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1663131) (lf 2089211) (lf 136351656640566)) (node (node (lf 516157) (lf 9395339272) (lf 516157) (lf 516157)) (lf 15638257831) (lf 3178789) (lf 9297969753449839362088))) (node (node (node (lf 5167751181) (lf 7822284278442500816950) (lf 5167751181) (lf 5167751181)) (node (lf 1646665) (lf 114360350015526) (lf 1646665) (lf 1646665)) (lf 9372026984762366017710) (lf 918826688060915747)) (node (node (lf 30239724216359) (lf 1269768) (lf 30239724216359) (lf 30239724216359)) (lf 16309199059) (lf 69827109511255) (lf 116559507521576)) (node (node (lf 1466419) (lf 16846225512) (lf 1466419) (lf 1466419)) (lf 193520556818512) (lf 9445881521099734106334) (lf 138551887888456)) (node (node (lf 2056371) (lf 13288128520) (lf 2056371) (lf 2056371)) (lf 108807751488355205487591464) (lf 3178809) (lf 9298059825442386935848)))) (node (node (node (node (lf 1409359877) (lf 9298275998224501112872) (lf 1409359877) (lf 1409359877)) (node (lf 4362592311) (lf 1107994367903711240) (lf 4362592311) (lf 4362592311)) (lf 7449976939) (lf 3391829)) (node (node (lf 95667176464518) (lf 138551351017536) (lf 95667176464518) (lf 95667176464518)) (node (lf 15638012101) (lf 135255500439656) (lf 15638012101) (lf 15638012101)) (lf 132507057856721) (lf 9150341744470226436112)) (node (node (lf 57727112241161) (lf 747682759824424974) (lf 57727112241161) (lf 57727112241161)) (lf 1761493) (lf 9372063017957968363702) (lf 100067235512366)) (node (node (lf 134153036538034) (lf 1130517868833275972) (lf 134153036538034) (lf 134153036538034)) (lf 7047258181) (lf 9482770506746634698944) (lf 138552693194836))) (node (node (node (lf 2617319431) (lf 9372080991117006307372) (lf 2617319431) (lf 2617319431)) (node (lf 175926223028284) (lf 936825693676175372) (lf 175926223028284) (lf 175926223028284)) (lf 139104127639725) (lf 3309929)) (node (node (lf 1252030384766599174) (lf 131954818023496) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 130306155323533) (lf 8560181070686570725444) (lf 130306155323533) (lf 130306155323533)) (lf 16309182643) (lf 105562780467216)) (node (node (lf 15772000427) (lf 138004279394326) (lf 15772000427) (lf 15772000427)) (lf 1810643) (lf 16712130805) (lf 117659824472116)) (node (node (lf 135252682399910) (lf 1130534363923857512) (lf 135252682399910) (lf 135252682399910)) (lf 1892455) (lf 3260681) (lf 9150359772062875484200))) (node (node (node (lf 9740205152083120300036) (lf 112162266251316) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1026937276696404100) (lf 936856480001851414) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 9298226494919463764140) (lf 3219847)) (node (node (lf 99517413531813) (lf 136355548954736) (lf 99517413531813) (lf 99517413531813)) (node (lf 62128917192721) (lf 1153049061244076102) (lf 62128917192721) (lf 62128917192721)) (lf 136905641205941) (lf 9298113855443775946768)) (node (node (lf 1062952877763625100) (lf 1130533259983028262) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14832804045) (lf 1711436586065756220) (lf 1572928)) (node (node (lf 11585104751533025017898) (lf 91262015422472) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 16577781959) (lf 3309861) (lf 7822239234749645635624))) (node (node (node (lf 112711552835723) (lf 109963377180726) (lf 112711552835723) (lf 112711552835723)) (node (lf 57729796874311) (lf 1153035864956862502) (lf 57729796874311) (lf 57729796874311)) (lf 1144045712696983726) (lf 94567664025616)) (node (node (lf 96218610196615) (lf 138001863180296) (lf 96218610196615) (lf 96218610196615)) (lf 16309182611) (lf 69826975031351) (lf 136350717116456)) (node (node (lf 16308936883) (lf 16846274670) (lf 16308936883) (lf 16308936883)) (lf 17248821457) (lf 9408965512754617893054) (lf 117661435084876)) (node (node (lf 9224227824150015983770) (lf 2097160) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 132506789404841) (lf 3375425) (lf 8855355982071061905448))))) (node (node (node (node (node (lf 90119) (lf 117659019165736) (lf 90119) (lf 90119)) (node (lf 499765) (lf 135247849521160) (lf 499765) (lf 499765)) (lf 128108474212521) (lf 3547567)) (node (node (lf 774698310208405636) (lf 9298113876334496874550) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 57729259970569) (lf 15570108472) (lf 57729259970569) (lf 57729259970569)) (lf 62129722695761) (lf 109960827043856)) (node (node (lf 100617059360903) (lf 138004682096648) (lf 100617059360903) (lf 100617059360903)) (lf 1531287650685304852) (lf 140204444672183) (lf 100067101294636)) (node (node (lf 1482805) (lf 2097307) (lf 1482805) (lf 1482805)) (lf 13060808272824844976162) (lf 141304358969537) (lf 139651667968076))) (node (node (node (lf 4630618117) (lf 9371765739143089799212) (lf 4630618117) (lf 4630618117)) (node (lf 8523341871) (lf 140751447654408) (lf 8523341871) (lf 8523341871)) (lf 1941613) (lf 3375457)) (node (node (lf 44531361898505) (lf 9150548936441364922432) (lf 44531361898505) (lf 44531361898505)) (node (lf 128656552321162) (lf 936856480001851448) (lf 128656552321162) (lf 128656552321162)) (lf 1085498367919587536) (lf 6715425569931664982032)) (node (node (lf 128104447402149) (lf 16844783636) (lf 128104447402149) (lf 128104447402149)) (lf 16711852233) (lf 2039929) (lf 117659421818926)) (node (node (lf 31339772698647) (lf 1130538759554515012) (lf 31339772698647) (lf 31339772698647)) (lf 6778560549) (lf 3219847) (lf 139652339056726))) (node (node (node (lf 4764917767) (lf 9150449847353957941294) (lf 4764917767) (lf 4764917767)) (node (lf 1613893) (lf 936826793187803150) (lf 1613893) (lf 1613893)) (lf 139104396091597) (lf 3457393)) (node (node (lf 19059408908) (lf 136353133035596) (lf 19059408908) (lf 19059408908)) (node (lf 8707854109071898132620) (lf 9002947964452679057476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 66528305913909) (lf 109960827043856)) (node (node (lf 59926403915789) (lf 11007123492) (lf 59926403915789) (lf 59926403915789)) (lf 1827019) (lf 17249018101) (lf 105565330604086)) (node (node (lf 66524279136297) (lf 1130537662727225452) (lf 66524279136297) (lf 66524279136297)) (lf 7449927719) (lf 3277079) (lf 6715425583125804515368))) (node (node (node (lf 1155085) (lf 138550545711156) (lf 1155085) (lf 1155085)) (node (lf 12027736550504451858438) (lf 140753058463766) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 132507192090799) (lf 3506557)) (node (node (lf 125905424130181) (lf 9372081013107238862932) (lf 125905424130181) (lf 125905424130181)) (node (lf 132505178546321) (lf 9076897076931306881104) (lf 132505178546321) (lf 132505178546321)) (lf 9298276040563618513108) (lf 94569274638376)) (node (node (lf 131403384971431) (lf 13154607172) (lf 131403384971431) (lf 131403384971431)) (lf 6510338135) (lf 9445872513900345000124) (lf 138551351017536)) (node (node (lf 2056381) (lf 127550328324104) (lf 2056381) (lf 2056381)) (lf 66528037642281) (lf 3309863) (lf 9371765736944066543656)))) (node (node (node (node (lf 1204357) (lf 139649252048936) (lf 1204357) (lf 1204357)) (node (lf 1024061) (lf 1044942872669356040) (lf 1024061) (lf 1024061)) (lf 136904835670185) (lf 3342661)) (node (node (lf 918828891447050372) (lf 9372026953419035902006) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 114912455614661) (lf 114362363281476) (lf 114912455614661) (lf 114912455614661)) (lf 132507192107241) (lf 131951059927056)) (node (node (lf 1035923583082487942) (lf 738675560435449868) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 65426780905495) (lf 140204310421687) (lf 1409068)) (node (node (lf 64325255864357) (lf 138004682096696) (lf 64325255864357) (lf 64325255864357)) (lf 1925351) (lf 141304224751857) (lf 1966192))) (node (node (node (lf 11074117765) (lf 9298077842039919706156) (lf 11074117765) (lf 11074117765)) (node (lf 12819292335) (lf 140753863868424) (lf 12819292335) (lf 12819292335)) (lf 62129722466349) (lf 3490145)) (node (node (lf 14026940559) (lf 9372062987713613070400) (lf 14026940559) (lf 14026940559)) (node (lf 44535388872717) (lf 1044949469739221048) (lf 44535388872717) (lf 44535388872717)) (lf 1990771) (lf 7822230214356251344912)) (node (node (lf 127554691580068) (lf 138004547862548) (lf 127554691580068) (lf 127554691580068)) (lf 2040033) (lf 66528306077753) (lf 139649654702126)) (node (node (lf 93696104730989123407855654) (lf 1130537660177088582) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15638241445) (lf 3416479) (lf 138555109113976))) (node (node (node (lf 13356032135) (lf 105565196386356) (lf 13356032135) (lf 13356032135)) (node (lf 11953940565910847266820) (lf 11140382742) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 139104127590573) (lf 3252619)) (node (node (lf 15033958544) (lf 9298239989218691383372) (lf 15033958544) (lf 15033958544)) (node (lf 53331750395977) (lf 1153049061109858372) (lf 53331750395977) (lf 53331750395977)) (lf 136905641320629) (lf 8855355968876922372112)) (node (node (lf 103915460010125) (lf 11141341222) (lf 103915460010125) (lf 103915460010125)) (lf 2056403) (lf 1024123) (lf 116560447045686)) (node (node (lf 66524816023593) (lf 1130538762775740532) (lf 66524816023593) (lf 66524816023593)) (lf 16040927463) (lf 3473693) (lf 7822230227550390878248))) (node (node (node (lf 3020038157) (lf 9372080995515052818484) (lf 3020038157) (lf 3020038157)) (node (lf 126457260597382) (lf 17181212708) (lf 126457260597382) (lf 126457260597382)) (lf 140203773485231) (lf 3506559)) (node (node (lf 1026919682631073957) (lf 9372081032898448162936) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1080987069898621072) (lf 1153056760107286632) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 9298276040562678857908) (lf 109962437656616)) (node (node (lf 1071952929991475342) (lf 13959913552) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 17114587351) (lf 14093884496544902398014) (lf 116561655005256)) (node (node (lf 2056383) (lf 140748628738056) (lf 2056383) (lf 2056383)) (lf 108807751488355205487820840) (lf 3424565) (lf 8265042157312772997160)))) (node (node (node (node (lf 80273610948740) (lf 9150666016837537234984) (lf 80273610948740) (lf 80273610948740)) (node (lf 12685058221) (lf 936857579513495560) (lf 12685058221) (lf 12685058221)) (lf 9150634525732254580904) (lf 3457353)) (node (node (lf 96216999387271) (lf 112163071557696) (lf 96216999387271) (lf 96216999387271)) (node (lf 15638012103) (lf 17181491270) (lf 15638012103) (lf 15638012103)) (lf 132507192074449) (lf 6346436645261274316816)) (node (node (lf 22542605918217) (lf 1130531059214909452) (lf 22542605918217) (lf 22542605918217)) (lf 1108007568553951430) (lf 140204310192311) (lf 136350985551916)) (node (node (lf 134702322573477) (lf 891820488761327684) (lf 134702322573477) (lf 134702322573477)) (lf 1876069) (lf 141303956250817) (lf 117661971955796))) (node (node (node (lf 1105927) (lf 9150666019036560490540) (lf 1105927) (lf 1105927)) (node (lf 1441187619047702584) (lf 1153011673955860492) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132507057873101) (lf 3178857)) (node (node (lf 3556941843) (lf 9150503904843137646664) (lf 3556941843) (lf 3556941843)) (node (lf 130305886871693) (lf 140753863868472) (lf 130305886871693) (lf 130305886871693)) (lf 16443662515) (lf 7084369458605781860368)) (node (node (lf 3154485291) (lf 1269782) (lf 3154485291) (lf 3154485291)) (lf 1007711) (lf 1693419988130267192) (lf 112162266251316)) (node (node (lf 1107989974220161190) (lf 1130537660848177232) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16443547845) (lf 3547567) (lf 6715389554328785485864))) (node (node (node (lf 79791760605864921497911300) (lf 9298023803242437673012) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1026937276964864197) (lf 13959299094) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 9298240007368016167084) (lf 3449251)) (node (node (lf 29140078370853) (lf 131955623329876) (lf 29140078370853) (lf 29140078370853)) (node (lf 62128917192777) (lf 1153035867104346182) (lf 62128917192777) (lf 62128917192777)) (lf 139104933028069) (lf 136349106503696)) (node (node (lf 1062944631225090188) (lf 1130512369261789222) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9224371956932425629850) (lf 2056435) (lf 138550679928886)) (node (node (lf 499763) (lf 76969572139016) (lf 499763) (lf 499763)) (lf 16577847527) (lf 3195173) (lf 9371756729744811786280))) (node (node (node (lf 81000834017446539126980612) (lf 9150449851752004452406) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 44535120453701) (lf 127554489745446) (lf 44535120453701) (lf 44535120453701)) (lf 1080995317913796782) (lf 1080973869248479267)) (node (node (lf 88859811084653856798556166) (lf 2056200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14295916691) (lf 69827109511223) (lf 117659019165736)) (node (node (lf 3691421747) (lf 15838961772) (lf 3691421747) (lf 3691421747)) (lf 23623114846) (lf 9445881521099734106302) (lf 139651399532616)) (node (node (lf 1400987) (lf 13959299080) (lf 1400987) (lf 1400987)) (lf 108807751488355205353373736) (lf 3277113) (lf 9371846801737359360040)))) (node (node (node (node (lf 2483101701) (lf 7527082324569524437036) (lf 2483101701) (lf 2483101701)) (node (lf 4362592303) (lf 140750776483848) (lf 4362592303) (lf 4362592303)) (lf 16040960235) (lf 3424597)) (node (node (lf 95667109314694) (lf 139650862661696) (lf 95667109314694) (lf 95667109314694)) (node (lf 15638077641) (lf 17181769832) (lf 15638077641) (lf 15638077641)) (lf 141303419347153) (lf 9297915697060171284496)) (node (node (lf 31338833158153) (lf 10403037198) (lf 31338833158153) (lf 31338833158153)) (lf 1843415) (lf 9372063017957968232630) (lf 105564793733166)) (node (node (lf 134152566751396) (lf 1130531062973005892) (lf 134152566751396) (lf 134152566751396)) (lf 7047258149) (lf 9482770504547611443392) (lf 139652204838996))) (node (node (node (lf 4764803079) (lf 100067235512366) (lf 4764803079) (lf 4764803079)) (node (lf 175926223028280) (lf 1153035863212032012) (lf 175926223028280) (lf 175926223028280)) (lf 130307900154029) (lf 3195245)) (node (node (lf 10256777044238822162438) (lf 136352864600136) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 130305886822541) (lf 9002902928456405270596) (lf 130305886822541) (lf 130305886822541)) (lf 9224480056519836713138) (lf 7822284257551779889168)) (node (node (lf 11745452171) (lf 138004547862550) (lf 11745452171) (lf 11745452171)) (lf 1810635) (lf 141303956300009) (lf 131953475846196)) (node (node (lf 35737953558581) (lf 1130537662458789992) (lf 35737953558581) (lf 35737953558581)) (lf 7449944167) (lf 3293449) (lf 9297933724652820332584))) (node (node (node (lf 9597722763) (lf 8855355988668131672116) (lf 9597722763) (lf 9597722763)) (node (lf 1026937276964839556) (lf 1044942872669356054) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9298240007367613317292) (lf 3391869)) (node (node (lf 95119098552453) (lf 138555109113976) (lf 95119098552453) (lf 95119098552453)) (node (lf 12396716465226405969936) (lf 1153056757825585222) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 136905641074869) (lf 9371900831738748370960)) (node (node (lf 1433647) (lf 1130534359494672422) (lf 1433647) (lf 1433647)) (lf 16980353237) (lf 1711436586065690684) (lf 116561118134336)) (node (node (lf 1564861) (lf 180232) (lf 1564861) (lf 1564861)) (lf 16577781927) (lf 3326245) (lf 7896026211044618059816))) (node (node (node (lf 95117487743109) (lf 8855355989767643299894) (lf 95117487743109) (lf 95117487743109)) (node (lf 44535120453641) (lf 1153049059096592422) (lf 44535120453641) (lf 44535120453641)) (lf 1974385) (lf 95667175669776)) (node (node (lf 127005338443943) (lf 108862053597192) (lf 127005338443943) (lf 127005338443943)) (lf 1089988771796639890) (lf 140204444672243) (lf 138549740404776)) (node (node (lf 12282388627) (lf 16375832692) (lf 12282388627) (lf 12282388627)) (lf 1843409) (lf 141304359002361) (lf 123158993305676)) (node (node (lf 4362575925) (lf 107756703383560) (lf 4362575925) (lf 4362575925)) (lf 136904835915977) (lf 3408193) (lf 9150503887250951602216))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 131952670539816) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8389107765) (lf 17180327944) (lf 8389107765) (lf 8389107765)) (lf 136905372803273) (lf 3178821)) (node (node (lf 918813498284261508) (lf 8855401025763917086774) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 57729796874249) (lf 16375513144) (lf 57729796874249) (lf 57729796874249)) (lf 13577312605488510992464) (lf 112159850332176)) (node (node (lf 127005875364007) (lf 138005084798984) (lf 127005875364007) (lf 127005875364007)) (lf 16443416773) (lf 136905775440055) (lf 105564659515436)) (node (node (lf 31339638579221) (lf 2097403) (lf 31339638579221) (lf 31339638579221)) (lf 1892581) (lf 141304358904033) (lf 1736788))) (node (node (node (lf 2483200005) (lf 7527172396562072010796) (lf 2483200005) (lf 2483200005)) (node (lf 12953575607) (lf 1099005860212703240) (lf 12953575607) (lf 12953575607)) (lf 68727060930667) (lf 3408225)) (node (node (lf 44531361882121) (lf 9150666030031676768320) (lf 44531361882121) (lf 44531361882121)) (node (lf 1679437) (lf 1044942872669356088) (lf 1679437) (lf 1679437)) (lf 1153054011731837136) (lf 7084360451406527102992)) (node (node (lf 11342758052) (lf 107762541953044) (lf 11342758052) (lf 11342758052)) (lf 1745097) (lf 66528440393833) (lf 131953073193006)) (node (node (lf 65424767508519) (lf 140754334285892) (lf 65424767508519) (lf 65424767508519)) (lf 15906709733) (lf 3260675) (lf 136355548954736))) (node (node (node (lf 4765048839) (lf 112161863598126) (lf 4765048839) (lf 4765048839)) (node (lf 46734412161093) (lf 1153035863346249742) (lf 46734412161093) (lf 46734412161093)) (lf 139104396091565) (lf 3482023)) (node (node (lf 1581201) (lf 8855392030659290234956) (lf 1581201) (lf 1581201)) (node (lf 8707854107422429315212) (lf 9076734940747651481668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727329169461) (lf 8855337954478412857360)) (node (node (lf 11068532865973856059428) (lf 16845668388) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 2056415) (lf 16712114409) (lf 109963377180726)) (node (node (lf 35737953542185) (lf 140754334613612) (lf 35737953542185) (lf 35737953542185)) (lf 7986798663) (lf 3375389) (lf 7084360464600666636328))) (node (node (node (lf 1140957195) (lf 139650057355316) (lf 1140957195) (lf 1140957195)) (node (lf 1468229559387742214) (lf 11006312484) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 140203907735783) (lf 3539325)) (node (node (lf 99517413499013) (lf 9150666042126304673878) (lf 99517413499013) (lf 99517413499013)) (node (lf 1080987069898653896) (lf 1153055658985029712) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 9298276040563618513076) (lf 98967321215016)) (node (node (lf 131403384938639) (lf 16845930564) (lf 131403384938639) (lf 131403384938639)) (lf 8523620447) (lf 9445872513899808129212) (lf 139650862661696)) (node (node (lf 1564851) (lf 11006148616) (lf 1564851) (lf 1564851)) (lf 62129453998121) (lf 3391789) (lf 7527172394363048755240)))) (node (node (node (node (lf 1138823) (lf 8855392010868080934952) (lf 1138823) (lf 1138823)) (node (lf 12953559221) (lf 1098986069003108360) (lf 12953559221) (lf 12953559221)) (lf 9150666052579048063176) (lf 3162439)) (node (node (lf 918828891648401540) (lf 9298276005921082507318) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128106595147973) (lf 127556503011396) (lf 128106595147973) (lf 128106595147973)) (lf 141303419363565) (lf 136349106503696)) (node (node (lf 1035927981128999046) (lf 10403020812) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 14430134471) (lf 135805995245751) (lf 116559775957036)) (node (node (lf 64325255864341) (lf 138005084799032) (lf 64325255864341) (lf 64325255864341)) (lf 1990887) (lf 141304224751809) (lf 2031736))) (node (node (node (lf 13221601413) (lf 123156845821996) (lf 13221601413) (lf 13221601413)) (node (lf 17114325175) (lf 140753998102536) (lf 17114325175) (lf 17114325175)) (lf 68726792233005) (lf 3514795)) (node (node (lf 114358941237388) (lf 9372081002112122585152) (lf 114358941237388) (lf 114358941237388)) (node (lf 59928820162573) (lf 1107999865461932088) (lf 59928820162573) (lf 59928820162573)) (lf 7986913395) (lf 8855247882485865283600)) (node (node (lf 15570641062) (lf 138005084798996) (lf 15570641062) (lf 15570641062)) (lf 2040009) (lf 1693419988264583272) (lf 100067638165556)) (node (node (lf 135801968418983) (lf 140754334302278) (lf 135801968418983) (lf 135801968418983)) (lf 16443613413) (lf 3449251) (lf 139654620758136))) (node (node (node (lf 40134926016521) (lf 7822284277342989189172) (lf 40134926016521) (lf 40134926016521)) (node (lf 117111747322053) (lf 891803990382395414) (lf 117111747322053) (lf 117111747322053)) (lf 130307497500845) (lf 3375481)) (node (node (lf 303139) (lf 9372026965513663807564) (lf 303139) (lf 303139)) (node (lf 62127843418185) (lf 8560226107782356140102) (lf 62127843418185) (lf 62127843418185)) (lf 139104664576213) (lf 9298077826646756917264)) (node (node (lf 130303739076749) (lf 16845684774) (lf 130303739076749) (lf 130303739076749)) (lf 1728667) (lf 1040507) (lf 117659958689846)) (node (node (lf 11511056563710617616424) (lf 140754334679156) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 16577798375) (lf 3490077) (lf 8264952085320225423400))) (node (node (node (lf 5167521805) (lf 7527136373262611120182) (lf 5167521805) (lf 5167521805)) (node (lf 1035945575462789254) (lf 1044925280483213348) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 140203773452463) (lf 3539327)) (node (node (lf 1026915284316102788) (lf 16844488712) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5839167571) (lf 1153056760912593012) (lf 5839167571) (lf 5839167571)) (lf 2023543) (lf 112161460944936)) (node (node (lf 1071961176664260750) (lf 16846028880) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 139653010940118) (lf 14093884496544365527102) (lf 131954818023496)) (node (node (lf 1466539) (lf 458760) (lf 1466539) (lf 1466539)) (lf 108807456308923179341512744) (lf 3522869) (lf 8855337967672552390696)))) (node (node (node (node (lf 1089541) (lf 9298239969427482083368) (lf 1089541) (lf 1089541)) (node (lf 16980091061) (lf 1044943972181000200) (lf 16980091061) (lf 16980091061)) (lf 9150666052579047833768) (lf 3178833)) (node (node (lf 79174434898054) (lf 9371864829330008408128) (lf 79174434898054) (lf 79174434898054)) (node (lf 14027399365) (lf 127557308317776) (lf 14027399365) (lf 14027399365)) (lf 141303419363537) (lf 6715371526736136437776)) (node (node (lf 31338833174537) (lf 1130537656284774412) (lf 31338833174537) (lf 31338833174537)) (lf 14430150857) (lf 135805189939383) (lf 138550008840236)) (node (node (lf 103366241173668) (lf 1130512371275055172) (lf 103366241173668) (lf 103366241173668)) (lf 7315726437) (lf 9482770506747171700960) (lf 131955623329876))) (node (node (node (lf 1006706695) (lf 9372026947921477763116) (lf 1006706695) (lf 1006706695)) (node (lf 1441187619047702584) (lf 114358605185036) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132507057873069) (lf 3211625)) (node (node (lf 5704425491) (lf 9298077857433082495048) (lf 5704425491) (lf 5704425491)) (node (lf 130306155323589) (lf 140753998102584) (lf 130306155323589) (lf 130306155323589)) (lf 16577880275) (lf 9150404794865009737744)) (node (node (lf 11745468587) (lf 2056214) (lf 11745468587) (lf 11745468587)) (lf 1558312547588390986) (lf 141303956300021) (lf 1474612)) (node (node (lf 135252682399922) (lf 140754334384208) (lf 135252682399922) (lf 135252682399922)) (lf 16443547813) (lf 3178761) (lf 7527046293573482151976))) (node (node (node (lf 9740205152082650513412) (lf 9371810779537410097204) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 954875284611965060) (lf 15570108438) (lf 954875284611965060) (lf 954875284611965060)) (lf 8855504637150434525356) (lf 3506553)) (node (node (lf 88255274378863047984037892) (lf 136353669906516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53331750363153) (lf 9003056051943247773766) (lf 53331750363153) (lf 53331750363153)) (lf 139104933028053) (lf 138548129792016)) (node (node (lf 1062952877763674252) (lf 1130517866820010022) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 15101305037) (lf 2056427) (lf 139650191573046)) (node (node (lf 516139) (lf 9529573384) (lf 516139) (lf 516139)) (lf 16040911047) (lf 3227941) (lf 7379517376979811090472))) (node (node (node (lf 95117487743115) (lf 9298023804341949300790) (lf 95117487743115) (lf 95117487743115)) (node (lf 57729259987013) (lf 17181229094) (lf 57729259987013) (lf 57729259987013)) (lf 1144046262788374702) (lf 1117024657037197347)) (node (node (lf 88859811120682653817520134) (lf 16844783624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16309215443) (lf 66528440148023) (lf 123156577386536)) (node (node (lf 12282405043) (lf 16846258284) (lf 12282405043) (lf 12282405043)) (lf 193520556818512) (lf 9445881521099733975230) (lf 1671244)) (node (node (lf 2056363) (lf 15570108424) (lf 2056363) (lf 2056363)) (lf 136905372803303) (lf 3359035) (lf 7822338313941447966760)))) (node (node (node (node (lf 4630585349) (lf 7896026213243641315372) (lf 4630585349) (lf 4630585349)) (node (lf 8523358271) (lf 1044949469739221000) (lf 8523358271) (lf 8523358271)) (lf 15906726059) (lf 3539285)) (node (node (lf 1187857) (lf 9150539929242110165056) (lf 1187857) (lf 1187857)) (node (lf 1044949476249747652) (lf 135255768875116) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 141303419314385) (lf 9371702673355143708688)) (node (node (lf 57728185999397) (lf 137999715434516) (lf 57728185999397) (lf 57728185999397)) (lf 1761481) (lf 9150697582724241866934) (lf 112161863598126)) (node (node (lf 1098981675319574692) (lf 1130533261996294212) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7315693637) (lf 9482761497348356702400) (lf 131955757547606))) (node (node (node (lf 2617368583) (lf 7896026214343152943150) (lf 2617368583) (lf 2617368583)) (node (lf 175926223011896) (lf 114358739402766) (lf 175926223011896) (lf 175926223011896)) (lf 139104396091621) (lf 3244397)) (node (node (lf 1269907) (lf 139651399532616) (lf 1269907) (lf 1269907)) (node (lf 8707854109071898132676) (lf 9076689904751377694788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007157) (lf 9150449830861283524624)) (node (node (lf 15772016811) (lf 138004682096662) (lf 15772016811) (lf 15772016811)) (lf 2056413) (lf 17249018103) (lf 136351522422836)) (node (node (lf 66524279136309) (lf 1130538761970434152) (lf 66524279136309) (lf 66524279136309)) (lf 7047274567) (lf 3326217) (lf 9371720700947792756776))) (node (node (node (lf 13624254603) (lf 9371864822732938641460) (lf 13624254603) (lf 13624254603)) (node (lf 1630279) (lf 936857579513495574) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 3416479)) (node (node (lf 125905692598437) (lf 139654620758136) (lf 125905692598437) (lf 125905692598437)) (node (lf 132505178579145) (lf 9003056057440805912656) (lf 132505178579145) (lf 132505178579145)) (lf 139104664461525) (lf 9298275985030361579536)) (node (node (lf 61026049777679) (lf 1130537658029604902) (lf 61026049777679) (lf 61026049777679)) (lf 16980353229) (lf 141304224719085) (lf 117660629778496)) (node (node (lf 1548467) (lf 107756703105032) (lf 1548467) (lf 1548467)) (lf 15503777959) (lf 3162407) (lf 8855256902879259574312))) (node (node (node (lf 112709673787525) (lf 9371864823832450269238) (lf 112709673787525) (lf 112709673787525)) (node (lf 57729259986953) (lf 13153894456) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946281) (lf 98965710602256)) (node (node (lf 100616656707719) (lf 138001997414408) (lf 100616656707719) (lf 100616656707719)) (lf 1744981) (lf 136905775538359) (lf 139649252048936)) (node (node (lf 16308953267) (lf 16846323828) (lf 16308953267) (lf 16308953267)) (lf 2105569) (lf 141304359002353) (lf 131955086458956)) (node (node (lf 4362575917) (lf 108856349229064) (lf 4362575917) (lf 4362575917)) (lf 136904835915945) (lf 3440961) (lf 9298077839840896450600))))) (node (node (node (node (node (lf 1106053) (lf 136350717116456) (lf 1106053) (lf 1106053)) (node (lf 499757) (lf 891820483057057800) (lf 499757) (lf 499757)) (lf 136905372803241) (lf 3195205)) (node (node (lf 7527046280383705464964) (lf 9371909859828724056118) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12101532530700077023300) (lf 16509747256) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1657386792662138960) (lf 1179664)) (node (node (lf 127005338427527) (lf 138005219033096) (lf 127005338427527) (lf 127005338427527)) (lf 1098999269653364932) (lf 136905775308983) (lf 109962706092076)) (node (node (lf 64324987412501) (lf 138001863180344) (lf 64324987412501) (lf 64324987412501)) (lf 1925349) (lf 141304358904001) (lf 1753174))) (node (node (node (lf 4630683653) (lf 109962706092076) (lf 4630683653) (lf 4630683653)) (node (lf 12953575599) (lf 1108013059601661960) (lf 12953575599) (lf 12953575599)) (lf 68727060930637) (lf 3440993)) (node (node (lf 9731956877) (lf 9372026958916594040896) (lf 9731956877) (lf 9731956877)) (node (lf 59928551710733) (lf 936857579513495608) (lf 59928551710733) (lf 59928551710733)) (lf 1153054011731804368) (lf 7379508356586416799760)) (node (node (lf 127554691580068) (lf 138001863180308) (lf 127554691580068) (lf 127554691580068)) (lf 2040021) (lf 66528440393785) (lf 136351119769646)) (node (node (lf 65424767508503) (lf 1130517868967493702) (lf 65424767508503) (lf 65424767508503)) (lf 16443580645) (lf 3318163) (lf 138554572243056))) (node (node (node (lf 11208351879) (lf 9150404814656219037748) (lf 11208351879) (lf 11208351879)) (node (lf 11953868503918762827780) (lf 458772) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 132507057627309) (lf 3178869)) (node (node (lf 1843345) (lf 9371909871923351961676) (lf 1843345) (lf 1843345)) (node (lf 8707854109071898083468) (lf 1153035866970128452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 112434528969722038816768052) (lf 9298059812248247402512)) (node (node (lf 11068532865973856059404) (lf 137999715598372) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1826971) (lf 17249018089) (lf 112162400469046)) (node (node (lf 66524816023605) (lf 1130537662861443182) (lf 66524816023605) (lf 66524816023605)) (lf 7986798631) (lf 3391773) (lf 7379508369780556333096))) (node (node (node (lf 3020005387) (lf 9298239976024551850036) (lf 3020005387) (lf 3020005387)) (node (lf 126458200129735) (lf 114360215797796) (lf 126458200129735) (lf 126458200129735)) (lf 132507192058031) (lf 3359103)) (node (node (lf 125906229502117) (lf 9372026971011221946454) (lf 125906229502117) (lf 125906229502117)) (node (lf 1008921229187940496) (lf 1153056758496673872) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 9298276040563618382004) (lf 100066832859176)) (node (node (lf 855780147877691534) (lf 13288824902) (lf 855780147877691534) (lf 855780147877691534)) (lf 8523604055) (lf 9335178535360133824700) (lf 112163608428616)) (node (node (lf 1564843) (lf 11140382728) (lf 1564843) (lf 1564843)) (lf 66527500509225) (lf 3457325) (lf 109962437656616)))) (node (node (node (node (lf 1204359) (lf 9298113868637915480104) (lf 1204359) (lf 1204359)) (node (lf 12953559213) (lf 1107993268392067080) (lf 12953559213) (lf 12953559213)) (lf 9150666052579048063144) (lf 3211591)) (node (node (lf 1215980696489771014) (lf 9372062982216054931510) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 14027399367) (lf 114362497499206) (lf 14027399367) (lf 14027399367)) (lf 132507192107217) (lf 138548129792016)) (node (node (lf 1035927981531652230) (lf 16845471756) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14967038151) (lf 140204310323415) (lf 117659287601196)) (node (node (lf 64324987297813) (lf 138005219033144) (lf 64324987297813) (lf 64324987297813)) (lf 1990891) (lf 141304224686305) (lf 2064508))) (node (node (node (lf 13221798021) (lf 9150548925446248644652) (lf 13221798021) (lf 13221798021)) (node (lf 17114325167) (lf 78074720927756) (lf 17114325167) (lf 17114325167)) (lf 110016382146554406048989228) (lf 3539297)) (node (node (lf 1543675923) (lf 112163608428616) (lf 1543675923) (lf 1543675923)) (node (lf 59928551661581) (lf 140751447654456) (lf 59928551661581) (lf 59928551661581)) (lf 16577896691) (lf 9297969740255699828752)) (node (node (lf 15570641060) (lf 17181925396) (lf 15570641060) (lf 15570641060)) (lf 1117015867253227720) (lf 1693419988264583224) (lf 105565196386356)) (node (node (lf 135802505322663) (lf 1130531063778312272) (lf 135802505322663) (lf 135802505322663)) (lf 15906676933) (lf 3482023) (lf 139654889193596))) (node (node (node (lf 9740061023700435124228) (lf 8855301945472603127860) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125908377247941) (lf 458774) (lf 125908377247941) (lf 125908377247941)) (lf 139104127393965) (lf 3408249)) (node (node (lf 319523) (lf 9372062994310682837068) (lf 319523) (lf 319523)) (node (lf 62128917192781) (lf 9002947965552190685254) (lf 62128917192781) (lf 62128917192781)) (lf 139104664576181) (lf 117657408552976)) (node (node (lf 846771849111306380) (lf 137999849816102) (lf 846771849111306380) (lf 846771849111306380)) (lf 2056395) (lf 2072827) (lf 131953610063926)) (node (node (lf 11511308765289750364200) (lf 140754334695542) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 15638257863) (lf 3522845) (lf 8855247895680004816936))) (node (node (node (lf 42334217707533) (lf 105565330604086) (lf 42334217707533) (lf 42334217707533)) (node (lf 126458200121478) (lf 11140530214) (lf 126458200121478) (lf 126458200121478)) (lf 1144046262788374758) (lf 12080021539)) (node (node (lf 1026919682362613892) (lf 137999849668616) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 5839151123) (lf 69827109511283) (lf 1376296)) (node (node (lf 1071961176664227982) (lf 15570526312) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1843297) (lf 141304358953199) (lf 136352864600136)) (node (node (lf 1466523) (lf 13153894408) (lf 1466523) (lf 1466523)) (lf 108807751456828358694338600) (lf 3359031) (lf 9150485872852442087464)))) (node (node (node (node (lf 872488965) (lf 9372026945722454507560) (lf 872488965) (lf 872488965)) (node (lf 16980091053) (lf 1098987168514752520) (lf 16980091053) (lf 16980091053)) (lf 9150666052578913616040) (lf 3211601)) (node (node (lf 95667176464522) (lf 136352327729216) (lf 95667176464522) (lf 95667176464522)) (node (lf 128107132035269) (lf 17181573200) (lf 128107132035269) (lf 128107132035269)) (lf 141303419347177) (lf 92368640737296)) (node (node (lf 57728185999399) (lf 140754333827084) (lf 57728185999399) (lf 57728185999399)) (lf 16711868629) (lf 9372063017957968363734) (lf 139649520484396)) (node (node (lf 1098981675319574692) (lf 936856485035114564) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7852597349) (lf 9482770506747171569856) (lf 136353669906516))) (node (node (node (lf 1543577607) (lf 9372062976718496792620) (lf 1543577607) (lf 1543577607)) (node (lf 1441187619047702584) (lf 127552744914956) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 139104127639757) (lf 3228009)) (node (node (lf 5704687637) (lf 9371864833728054919240) (lf 5704687637) (lf 5704687637)) (node (lf 114912724033677) (lf 7674737355146901635140) (lf 114912724033677) (lf 114912724033677)) (lf 16577880243) (lf 9371765723749927010320)) (node (node (lf 11611234443) (lf 16844783638) (lf 11611234443) (lf 11611234443)) (lf 1827037) (lf 136905775554793) (lf 116560312827956)) (node (node (lf 135252212596902) (lf 1130533264412213352) (lf 135252212596902) (lf 135252212596902)) (lf 15369543845) (lf 3211529) (lf 7822194198753371848744))) (node (node (node (lf 9740205152083120300038) (lf 9298059832039456702516) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1026932878649892996) (lf 891820483057057814) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9298240007368015970476) (lf 3187075)) (node (node (lf 88255274414891845003001860) (lf 131956428636256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62127843385361) (lf 9076843028238220197958) (lf 62127843385361) (lf 62127843385361)) (lf 139104933028021) (lf 139647641436176)) (node (node (lf 8707709974640019669132) (lf 1130531060959739942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16980386013) (lf 2072701) (lf 112163071557696)) (node (node (lf 417835) (lf 78069083783176) (lf 417835) (lf 417835)) (lf 16040911015) (lf 3260709) (lf 7527091329569755938856))) (node (node (node (lf 112709673787531) (lf 9371810780636921724982) (lf 112709673787531) (lf 112709673787531)) (node (lf 40136939708425) (lf 140748628885542) (lf 40136939708425) (lf 40136939708425)) (lf 1144046262788341934) (lf 92368640737296)) (node (node (lf 100617059377319) (lf 107762541953032) (lf 100617059377319) (lf 100617059377319)) (lf 14430134419) (lf 69826975260727) (lf 131952670539816)) (node (node (lf 12148170899) (lf 15973179502) (lf 12148170899) (lf 12148170899)) (lf 23623114832) (lf 9445881521099197104318) (lf 116561923440716)) (node (node (lf 2056347) (lf 16509747208) (lf 2056347) (lf 2056347)) (lf 132506789404873) (lf 3350935) (lf 8265060171711282511912)))) (node (node (node (node (lf 1409392645) (lf 8855256905078282829868) (lf 1409392645) (lf 1409392645)) (node (lf 4228309039) (lf 1098992666072973320) (lf 4228309039) (lf 4228309039)) (lf 16040943819) (lf 3391835)) (node (node (lf 9346855575561) (lf 9298113881832055013440) (lf 9346855575561) (lf 9346855575561)) (node (lf 15772262603) (lf 17181818990) (lf 15772262603) (lf 15772262603)) (lf 9445818464107210014928) (lf 9297933711458680799248)) (node (node (lf 57727112224777) (lf 1269780) (lf 57727112224777) (lf 57727112224777)) (lf 2040023) (lf 9372063017957162926262) (lf 1425454)) (node (node (lf 134153036538020) (lf 1130534361507938372) (lf 134153036538020) (lf 134153036538020)) (lf 7315693605) (lf 3187075) (lf 136353804124246))) (node (node (node (lf 4764852231) (lf 9150404811357684154414) (lf 4764852231) (lf 4764852231)) (node (lf 17248559295) (lf 127552879132686) (lf 17248559295) (lf 17248559295)) (lf 132507057823949) (lf 3285391)) (node (node (lf 1269899) (lf 9372026963314640552008) (lf 1269899) (lf 1269899)) (node (lf 8117504253868195217548) (lf 1153030369411907652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727597867093) (lf 9371810759746200797200)) (node (node (lf 1417261) (lf 138005084798998) (lf 1417261) (lf 1417261)) (lf 1810587) (lf 16712130793) (lf 138550545711156)) (node (node (lf 35737953558569) (lf 140753058881640) (lf 35737953558569) (lf 35737953558569)) (lf 7047274535) (lf 3244301) (lf 6641611585233067819048))) (node (node (node (lf 13624270987) (lf 131953475846196) (lf 13624270987) (lf 13624270987)) (node (lf 1468220762355195910) (lf 1044949469739221014) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 69826572574767) (lf 3441021)) (node (node (lf 99517145063557) (lf 139654889193596) (lf 99517145063557) (lf 99517145063557)) (node (lf 132506252353741) (lf 9076843033735778336848) (lf 132506252353741) (lf 132506252353741)) (lf 139104664461493) (lf 9372062961325334003728)) (node (node (lf 11142328850567594852390) (lf 1269816) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1135030266232471756) (lf 9445872513900345131228) (lf 131954281152576)) (node (node (lf 1548459) (lf 108856348950536) (lf 1548459) (lf 1548459)) (lf 1908841) (lf 3211559) (lf 9150404808059149271080))) (node (node (node (lf 112711552868493) (lf 136351656640566) (lf 112711552868493) (lf 112711552868493)) (node (lf 57729796874309) (lf 13288128568) (lf 57729796874309) (lf 57729796874309)) (lf 62129856946257) (lf 100065222246416)) (node (node (lf 127005875314855) (lf 138002668584968) (lf 127005875314855) (lf 127005875314855)) (lf 64327135043605) (lf 140204444672231) (lf 95669054717996)) (node (node (lf 16308920467) (lf 16510050422) (lf 16308920467) (lf 16308920467)) (lf 17248821457) (lf 141304359002305) (lf 136353133035596)) (node (node (lf 532541) (lf 114354578456584) (lf 532541) (lf 532541)) (lf 132506789388457) (lf 3506497) (lf 9371864816135868874792))))))
set_option maxRecDepth 524288 in
private def p19895 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152c2ad456d8a9a15b2301c5351775173e30185ce8bef18b431545bd8bee16f2308c6210c2117be3228612866b197419a45a58cd217ba19ac61f066900162d28004974f15741d68ba697830f54133403f807e2f025dbc045176d0bc62a982f080430e7c01045658a9e1592012c11d00492d662a88b5896970f445a540b1817a02c225dc553097515c62a885708aeb15442ba45778aa215da210c5550841158e2a785628ac3153c2b0455f8a9e157a2b3c54f0acd2f7e105855896d308b45b4464b8096192a585c35d16152dd615b82568b3307b40f381b282b3166c26a859881eb0efc0678b7501e9054e0a981df02b12f76184826897b70f541354bc3875e2f0a57ec22b15f92f661b58b4e9753045c294805716eb2dd41f74b8f97520fb230cc3d9171d0c0618086250cba18625ebc01d00a92f5606780f497a7027c0294bbb875a2eea5e8c01900a92f3e59781b6975f0e645d74bcd80ba0d4a5cac41b0ade11ba5a9cb1d171919660208b948c7f0d945a9463b831a149c0e745f58cb218ea2f0c3a105fe131a0e7c115034a073c02b45c3807602bc0d4830b0bc22eda0ecc6690bea07622dcc5c30c7e16e25e5c4af0a2d2f261d2841b091611525e3c38708e52f0e0168bc280af033c02b45a18cb216840328004976306a45d18bb7176218425e2c03b00a90a361d2802d051a2f0e15d825696870f341498b4297830f041304b7b88de06be27d8390835b06b40d781f88c13122c5de45a78b4e182202cc3cf051a0ea42094057878e2dea000c057000201625dfc01d04952ef620d8472977712bc2ae84e2977304f40fc4bb7819e0f2407a4bb5800e0ecc18282589767181c3074bb18c42178a5d7c01d04912eb61ca83ee97570fbc1308ba996e218ca5d3c453071e138a597c04b165d2e9625783b307212e5e0d48b9697470f14185826297432e3401d8b9f8c7216ee02a81b98c4216ea0dbc1b703ca06e25cec3a70a8a104a012c0cd00492e6e271817908b52e5e0678b96973311cc23c85810ae92e5e1df804101e92e5606780af034603d42f0c0bb0bc22e4e31f85c297230124135419f81be066e0cf81dd03352c960258b24971f0c441334661852e0ea420644eb867a0cdc116857489cf140c5a340e9805603a222dc4eb0712139a22bc45b070e115a037c54b00de2d8c21681470cc2179e32285e6913f1304261889e971b0ef41f74b8b895e139206ac22b036100860668021028603525c4c4af1709021e02d80868a3f12bc274451b8a360e3428f4b87844e2caa5c2c3d30ade146209bc15102b204dc0424b8380b602125c0c0bf01090bc617884ba96ff016c04a4b7d826e004a32bc03b0cad2dee0d280f496f305d40fc46d987ae0e42357c4750b691aae36c86af097e1aaa36cc4c109861b625bbc0530ba7174c32c85b696eb11d4319465784c2014c306c60d0cae16d259fc00f167d2dce142827911f924b609a81668ca726340c4892c8c37194c30d44b58722154c25a83528cb70f2c20745ab8cb616ac328c62506e516b62d6865096e3195c3064b6f867e0d4415f4b6d834a1f525b5c0cd01a912c62a984b08be30e6413f82488bbb11cc09a81f8896312c41a9402583120e6c01280d6839f073c2ee86570be10236270856281130224004808c96bf2d7c1b94b698aa20dac289857496cf101416e84a89673086c59c4b6589ba13341c84b63841210b42ad4b6186ea2d7e11c8b5d8c5618b42ff4b5b8a9e0d6c26a856696b308a42bb456586ba15925abc54f0ac6159425783ad0721168e00285a30b41107e20f82a296ab154427d8575068212ea5a9c3750ada2d463338622969f08bc2bc4b4d8752094a5a5c3ab024610425a4c39b01a92d1e1168572968b0f54147826a96870c441364b4186de032a59fc01101292cf60be81f896770d641614b39840208e22bcc5510af117ce31f85f2966f00bc0094649841a032a2d3c5a70c912cd61db802f04ad2cb632c85d28bb70f3c13545a98b52176a030c0bf00c1017e02f80949497029401b8a53006e00e401d8033149600dc01d8b2c96670f740b44b319636246a528c551021e0f5c1ed8578949729445258b2f87ba09aa596c28f14a12cae09a816c96532c841ba464b87ba043a31ec20f048116fe32585be8bdb192c31e45b38b6617b2593c54f0ac9181e32c8606964b0f740864b238b8e18922f2c65d0bc92c8657c8624963f182431085d88bd7083c58645c98bd6194c2e445738aa215ca58ec6070cb218d258dc0bf01292c662f586530cbd2c5e09a8168962b0f342064417826a113406e8150882b10541c2841696270e341c7846e96230e141c3846e961f08f4331464380c6108c58646418cb610a42d58641091116be2d7864295ff081c57f4b0984062c22586c13502a92c2e2a78217089e159a243c3e3090d15662a585589613152c2608558960f17ec2e3c65d0b8d2c16336823496070364109814e96030bb41814aff8852156a57ec17515f704d410981f88cdb2be42fd44778766096223ac6570bb9026623a838b08ed025e04b800d013118c63368601846a167e2d986008707167c31883828bd319a42f4412b81be04aa57cc65d0cb5199e334866695ef084c0a84af58472173633386690bf116c62ff80c3047b16c42e6423b847a074411d4af383fe0302578c29f05792bbe21081f306a5) (ReplayFast.packedGroup 6 0x32ec0d485b90175033648f88f107a20f3c1e6894b0956259a039c41100a3125c4c14003996601444b1802f128623c400180218236257a001c1e103e605546598973121a01444b1802f1286050c4788015004217542ec85bf037203344b7824312d60ab4052828500e6000c029424392de250c01085d9037223c414a8291073e259c13e8242873f2e442ed429192de250c0108b2d0c6a174423a8143073e23c41a381e907720a4413e8967168a0f741ec8977129604a44bf857908fa00e45ea87bd09e60faa148c943048623c2066c02f128625cc48680210bb206e448f88f1002a124c14880cd12ce0f441e6894b095725fc2e1893289270a6448689731286050c48f81e103e605541a8833f03de0b0c4b58b4d055a0c144bd819d031e206a066c3a9128625cc01085d9037217441cf80cd0522259c25584930cc218ee2a38982895725cc1a88347067e0d3431d8977072210641e084aa85230a442edc9331236027c65d424398660082028c90d12e632cc1ce82af048623c400a805104e20a0c13b85db12dd0146124860b0b7a01ac02887b5806e24ca121c33f06a2090c162890d12e60abc1ce8cb3002a07840f98155197a23c465b895f1052206c06f87b5024204544b7894b07a232e441282490c1616f4149829b12ce25ac01d80a500a132e61388b9c9053247c65c80b7104a20a41418277063225bc3348966996f247c121833f069a25ec1838cb6997b090c0188cb28bb7176c4b34cbb806e013a65cc0b7064a20a265bc2ff105112ae2558382996b0c440da46af8136246a0adc0bf01362c6c0ad809d0d5d32ce05e80bf002502361ad8215011932c603880c2995f03dc0964433886610fc1c84cad827605b2655c43d08620e42654c4cf09be0e42653c365187232965a8837299470e341c284e89873088461c4ca1959a327e5918372993b2b3464dcb2306e92b36103806b01852b061b28764943b2b0450e8277159927f6139828113f93266140827f1451325e5638a11050a2b2a64ac0f702d5324e07c812482df14041b5857482d705bc0f3816a8c3f2ca430f4c9181ee06da647c4691911323628981b4991703dc2cc8168991308bc2bb406f826601ba536c0d303920f8c536465f84222c9a30dc61b0cbd03ae1d880ea990f140c2ba4c8581d60ed41d8856698730d9461c4c838266051a58cc4c5163132062c0846909cd31fe26b85628c37186c1814c7d8206035263dc441086a0e4262fc36718bd31e625e8bde98ef08742b54205840a13142ac4c7586e217dc32a4c7381b205dc0ca4357842e0d5a03ac07b00e915b622f856c80eb01d40094c7181b20492637c175033131b61a182c28c3b2c142ac45b38b661872635c23518c319b42ad4b19840a2c642ac435786ae3182634c3d70211319e234822f02d2011c0b64c658cce15b2179c17b05e602c2631c5cf0c3931862c78c4e98bf13c42b54c5d829e316e1d880ee98b30f8c2444c5784163156211855a98a712f40cc41ab81e206aa628c0470025313e2228b26989b17dc1b84c4b888e312603f8154988f0f6413348e589e613e44724b1996320642622c19d188707b40a84c41897e156261fc4bf17bd30f6113816c987713e42b54c3989e615aa61bc3b501d530d632f85ad0a6529361c7845093d303dc0b349d9949a27a4022804313b127a652689e90082277a526c037007200ec5264c31874e30c22e9cc110ba600025fcc04717f130ce2ec81b91497292c02a4c31879612442a0840e97b701245ed4c2f89261042137c31d04dd2fa617f8be895ff011c57f4c25876e3092616c12301dd30ae016825498530edc017825a883f017420f4c27871e0e1c2744bd3802e00d45e94a4b94960002612c02f04b12dd61458b74971f0eec2408b8e98472f8c2da4087874609245b582a5027e021a610c017009d2dd60168b7497ff048c5ff4c1f874e15042064c1d87460922148c3cf0521304e1e18017013e304a60dc3c1002e029432b4c19853e108260bc175036930561e180390146304e0ae86af80a61abc079429185222e42085c3dd02151836130860d00a12e3e5c782609823009c0c480d6981f01040d18bd4981b0ed40774c0b82ea08ac0da4c09870a09aa603c38501d930161098b0c980701fc1604c01875603b25f3c3cb17cd2ffe1e883ab17fb043408580ef15fa03b25fdc3b701dd0b1e1db80ec85830b0419d82c696a70e645a98ba097f305941eb810e95ff059457f4be396e2098230bc4c907211856112824085b7008c15582da866b0dcc19a862485b70b6c30b86150c0e2dc45f14bf782ea06525fac17d05e12fce09e839097570ef41cc8baa97e30f2c1d2848b081d2fbe15485f08a6f0e9c1e68537081d2fb61ab855e86ab0d5415e4beb872e14ac1f74ba180462e825f4c3a104952f9e248840c97cb0f3429b8bca87e70d2415f43f187e60e041f84061854201825f1c249070209825f0c545060d2eee5d88399004e18d4303824a97630e641f64ba987aa09b25d0c2ab0be12d8e200853f0a8a12ec1c84b4995f2184a57fc3d702152bbe1ee826c8cd30f3c136465d84fa2e82322c3bf1751073e01c81ce80df0824037463b8aaa2bba316c0390c7518ae0228bb08c4303345a4461f8a962d8a046c54f0119035e06680d681e7033c079456b8a9a15aa2b4c54d0ad1184e2a58afe8ab7)) (q (ReplayFast.packedGroup 6 0xd4000802112e602fc0548007006625ac15c84570116027409f814d005102a60548035073e035c010897303e607a44a5896b00720efc21a815b02cd035e0548035073e000401081f303d205a44a5896b12ee32cc0158129051e035c24787c0805300a44a140a9873e0004025803501522d144b540a98096198401581f303d202a40b6812f021502a6054896a806b000401a8007005a115401580211286258c1cd891f0ba6257a22ac09d01462dfc48d42bb813a028c59840358002115401a82bb004217842d442bb92e602fc04e80830ba22c7c15d45a98b52014a2f0c9730b6e181c15d45a9817a02fc0198012806b0e7c33084550002008405f808b170204fc04e85a90c4217640dc8053007200d405389188b5325cc05f808b029a250a22ac0010b7225ca1cfc00112e60e7c20d802112e602fc4b3803b077a16a42dc80530b6e06e43038b2d0c72174415d808b005a0e6c4b1891f07da2e341258be908f6148c17e897b174e115215dc2a505720aec4b585f112c517460108973027e053431089428b7302fc2dc45a9807625cc05f809d0b52005400e80850576258a2d4c09d004225cc05f85d1010a115c04182a5057625ac09f814d12c617c44a1860b0b5218822e8c09d077a008401589430ba200b44b1839b077a0a941248be30c090e7e0008973073e02744b389770076178400a860c8bc325dc05f808508ae020c15d896b053a111c2f0460d877a00844b9802b0736250c5c7896b05721746044813f0c422f8c2e845bf85720aec4cb439f800200844b980bf073e16e600a85b8815302a458d45b9803a006c4b1894305760534045428b80a616d45b88933174625fa000c28b12ce000c01980af004225bc13e83bd0002005c32b4001877a09f46118001122111c61cc8248882316e4228439f8b7e259c4b789770776195a145c4110006012c23881e9009207cc0b38007004225cc21a828b073e252a145c28b00490e7e4bb839f000600cc05780f30bc606e402983c392de0a0c4b140f3878603cc247c15d123511c60f48003009207cc0258167006600844b98411086a095c4bb89631296246c4b7890d0506304a12bc28b04ad10d620d83d5091e11ca208c1e9000601240f9804b02ce00844b9894b123625bc486893312d60efc00b8285182a2f4c4bb85b70b6a06e420d83d50c0e11d431c8ba1172e258c4bf8ba512f60e5c1f6847b08e215bc4c142919652156a12bc2b5166900864b9802100a323c412b896e804304441d28051079a008420d848b16f62fc2010c9770222008441488f100061044025896700a20a441e683a504e214fc209429187820444010882911e2243400b8003006602bc306405191e20a440284411929604544af4051804204444148003000e30041d2841100a2103a208c3a503de0d342a284bb072210d41968410905300ac414402191e200844a145e1890222e22d3c5a70bc120a61d8814d01d9115e15c8b8088ab078419f845708aa0eb42b1482583e6078405f8085011200ac0a8481b84ee0982357c09d0cad198605e80bf0096004a014c3a300522ddc5b5400182420002301c3251851177e194831b04cd176e1ca811907d91756023809a8b87082c2ad45bf92de09f44b3410b8096042a2dccb9516ad06a61d281ef069a0f2c0d445a18156025a208c3a5082102be001890d015e246c04f88f0815f00cc024804711e2259c4a589330792033c00b891f12be02bc08a8c0f0b42177a255c57b0ac5124e26484ba88b30e940f0833f082210541c585450a8e158c228439f8036005c485429391f609d447b40d783e607a405f809b16662e42027c5b7009d033624683d3172902ee20d86d880e7258c4b58025875e0332001c07312de000c12b88f0800701cc4b78cb307360a4c00a890d000607cc0f0833f004a09c44788283050a09f44b1896b12ce00bc15a814f1286094c18280bb01ae17640dc839f0716116422a849b0ac50096039896f19660054486800311e2292c012895e87370e641cd8963005e250a14ac0e5029d00960dc86390b6e2cb43038015004a258c1cc824b17420bf44b5849307de0a54294897e89270eec1de8977168a259a14acbeb12f6180c4c14025805e250c012891e852732cc00183af076200c212bc12112bd033615a825681770c1448f818f12f501ce05e80bf002623c405d8111019a258c486800303e607a414a896b16de0294155828100e60a4c4b3803b05b60f2c1e8849312ee252c0b4891b02ba211216dc3a505b611ec31d840e80e723c40668963000602ec14a896b0502243415580a516de04441d286c1015a01cc249c1f303d202fc1e583d102d2026a14ac111074a126414d84110523257c1e88115129502ee0668963121a07cc0f480bb07960f441e78977129605a44b388f1008a02fc13b8c130d5d091e13882930536259c60d896a817703344b1801500060e94486891f0176122c20d829104e20a4c14d896712d62dbc478803100760294155845500a6039406d85b70f92181c05b82468177247c0668963002a000c1d2890d12ee0a54478863b055a25ac05282811836259c14984130176048c4a542ad874a126414d840c852b00c4066c003074a00bc4a188f100420a6406680510c761032148c3a5048707bc1a681a98916106c2068b63082102ee01c8669168624cc184897f015e) (q (ReplayFast.packedGroup 6 0x159a0a3c5cb028d2f4e10e823889130f842444ba382ea0a4a2f3c5e715992c6e20384a8953308a42c3824093af11942b940a5814a275a31bc3cb174516c60ff85b1046d17b62f6863694d72c6c0a845db81b2084c2ed411393f229d40898a6a94e70f442074a3d841602a24fbc9f702422a62517c5530aaa0e42509c275142525de105897692f7082c4bd49e794e604844f349d593aa28bc0528a3c979323cc4b0812112e127464ea89d1014227ca5d5c3f907212e9e4b0894d022a23ca5d1c3cd0af12e864c889c10242242217dc2fb06a52e561118c5e923f082c48f4b9182ea06c25a1c3d102d116e61178b4289b305d426c8afd0aa616e25c7c2010ab12dee289857896ef135c10a8c6e96eb11142c581e896df07fc0614b638b8e030a2dcc17515fa08ac2aa85b896a70f4c2904b5181b2054a5a1c46d08d623c2599c21503312cc6116850303692cb6223815296530f842994b1f83fe086c4a1c94301512c6e2ae819a960b07b40ca4aef83820e060ff83809497110c2b249e983fe02a24cbc0d9042611142ed4993880e12824c1c135045e11a4045881b07b62c5a4bdc55b161e0f224bbcaf90b8e0f242ad8063084630124b9c33718d9247e57c85c70426247a4b7c555027207e226cc21301ce13640cb496b928603024b3c58109cd258e0b881d8924b05d4492495f817a05dc57d45e7961e2f7a2e5c5e70b95252e271819892872c1c11c493388360542492c21305b5247e62a860f8c1e246e0f682da8c1f183c0aa491982ea0b6a488c1ed03be0662486c1790975169e2d383c2899705e42658b548bc31784332490b8a022f6247dc177002523de1d3819a91e32bec0bc8390885b0824216855b0cc608f4658419d897a067231fc5110c7d206e0b4881b02d921165f981f89037011c08647b582f207e20abc15703391abe2e383c88cc30ba454b41d783ae057a32bc46d072118fe28583908c7704e460c462b8a063242310c2191609183e03183c88c1b11ac60c460988d212822f0c59f0471176e0d781948bb305d415c45d3884e156a2e8c5c7159916fe30985bb961e2b322dcc3910b5204140d9415783da055a2d4c4fd0a0a0e422d0c0d9025d15b609a815088c7118c2338390891f153431f40358a8600d21dfc3bf0bb5122e1008c6a88b309e45a9445784ea2eaa22ac2230ad910d601d881a852708b46464025804a0a4a208c20719610ad611082b483d308540f443c98416030a1e1c02717d10f061d58c2c8747010c5d142c7805e0b1a1d0c04b15dd0e7e117846d01f62c5a1cdc2cf06e90e0611b8b0719610d4659a8bc3029d0b6e57c8c5317bd0aee10a84e103310ae607b80d4856b0d9c61d42ad86920c1a14bc1fd04650a361b28372851703ec2338b1684c30d8c1b9424786e62d442b54243845627a20f4c4d70ac106be0f681dd01b2054202dc16902da016c62841a9842631120adc201188103d60f381db01e7111c0aa40d7889e1592054c06d0185022e11784690ae5021e27f81ae80e70eb405d4053817a02fc00d403f8622146a01ac55d00670de42ca402584fa0a0c4c94021834603d200cc4d50ac5005e15a8450800323c44b98001074a005c4bb83cb0066090a00bc973002e00cc012896b003200d44b380730076008405f83c11836195c130890d013a028c3078bc30106246c3038b2d12c605340438942802f005c2dc890c806700944b58973003200d44b380730002008414c8963003a00cc1e6808b196500ce01f80010532258c00e8973003200d44b38073004207cc0f480a90066014c48d804712960f2406b81690d5e025a06bc973074a00840f0833f0836122c5ca839116ae12bc228845312f60a9409f814d0742250c1248b1f16d5014e00e802512d625cc00c803512ce01cc01d8001074a00840f0833f0146014c32b85b707020f04303824912ee0a9420d848b082102a6000829912c60074012896b12e6006401a896700e600844bf83c501160aec32b408b92fe022c051891b008e252c3158932811700ec145403f80020a644b1801d004a25ac4b98019006a259c039803b074a00841a881f303c20cfc057890d057e014c12382ab0b6e16d44bb860708ea106c1e58bc904920e4416d814f0742048c4bd895f129612bc02b897e804b000414d8973000200640128963003a126401a896700e600ec01081f303d2022c15282b9015e014c2db85b50c0e2dc40d48c1d12ee250c01f8b4b123605a42d0408b92e6000424c837b05c9009614b802480e709c413b827b00e500d601a82710066012400c8661129600e4000802112e606a44bb80f30bc606e404580af18422432045c2710cc202fc1468963050225ac24c82b908b2022c0a68124806b00cc024891b03d2006433081f302ce252c01c8001079e00844b980a9121a304c01a40a9806607a400c866103e601240b3894b007200041e78973004216e402a85b508ea03cc01ac60912ed00ce6598019800225cc0038003005a258c00c82770502259c4b583cf0c760ab200cc0070006247c0158943005a258c00a802112be1ed400c85bb0bb100a60538b7e80330e8c608400192e6000400c827117860f0a00cc01912dd006e0158012803300044b980bf073e00d40148015003a006c00c85bf124a022c019814d14cd00a6000839f006a00a44b9896312d600ce1d78b748053) (ReplayFast.packedGroup 6 0x254c12b8958807300e432243fd87b20ff228cc28317ad008601c85550aa615446ae839107260ed428c852107fa25044e5852b004114862a985510a4114662a985510a3214861fe89bc8a33154c2a8828313460ff6188852087f309f4141899484cb0e5423e83ea80af07c40f581b102220d141a5812d0a3235941dc83fd07f20f2c1e7831300ae14fc4e7405793b207ac0f881b112c225a40fa81eb02d2154402b893112b6069c185883d110e117c442405780ae178c3088265126920f641f883d09e221026b4c9ad1acf269413b89089acb04b41d58a2e8a7f153c2a8837d0b2914662a98551079a14fc28c4d63932214a44e74d6187aa25e26afc53d138135762aa8553076e0e426adc9a9133609dc4804d5987320e5c4d04d578b2630726aac2cf084e0a426a9c39904ea2e32094c3cb07ae04a2132c043061609922d3c18d0b4d0fce1ac83f3060d2e3e10e8b8e9aa3117c2474d4f85c2111c25245b98aa216e26a6c20f0c85352e2ff85f706e508ce0e08232973f007409083bd173e2ec23fbc2d3059a1fda365c3650cd631da362cd4b0d8a0b2c3654d4b85aa0b4445846c185a60b643604157842603640ab4d4986e22c845ef4d4787c6070c2994b8f84020a3412386250c5e2be42cf8b8f0a4e08da630c201085231846074d4589ae159a6a1c4430afa157a6a0c2110b22292a69fcb070bfd00662c680189a7b08bc2b94d3b838e348269cc3cf04cd13562c584d48b9707ec0e385ca983310dc60c4cbd83f632f230dc205098a186a69bc203018133ae1118246951b2a34141827d15112e262cf823a806b126c01a460d842e33aa29ac535171107ce09e860c83c307cc000842303c205520bfc0bd02fd34d6312826098cb0d94632837289630d7c2584d33840e030a698c3650df934be0ed81b49a330ea468c4d2d86ca0d8c3d14d2b860a0662694c3650d21020e00680070105349e1ee8390951b2a3413b8a909a4b07fc5b04c4d93ea27bc13a89f08acf08542b3466b989a19aa632cc650c45348e1b2821d16c134861bb8b5d0475347e0f681751035347633f868d194e1a42682c1791a09346e2228c209a3300b412c4d1784022f4a683cc250581115e01d845697370ecc5cd42f785ee341a538c9f3022a29c268ac3a70756065a689c3a904b1228e27984f91145344644a806d0d7d343e11282270c95343610a8ca90acd091e1b2824697d32fa417dc17703e205e417d4d0b8cf210443424d098eae1044382407d80fa004a683c1770161341626882f099f7171c20846e98dd233ec37c81c10dcd340e116850b19b129be03580710d0927b61dd83ec8353039c1d381a893cf27b44f38a6e93db340c4fa811713d9340e08c8115150534060238b9099ff23ec0fc466d8cda08ea67ec38d070a138a2f0c2010bc22e3a67dc1cb037e1d42374c6e90ec2070c3a14cf98e0607043894cf784362ce460787148357087c0d54cf5833212bc4a5cbd912952c1e2fb837689130b34244463188222c1c60745cb843a18c462f44d586b61352075c0710856172a074c2c701d603a4160452f898614ba679c103036d33c61d283ad0a91166607b8599048533be00480070129147e28f857499db06040fc4ceb8896134c2b041d781be0492078c0f10386075c0d544db89b6066261bcc3701d61582674c1050361331e08281b694eb08441128cc68033084400c415d82ba29d2673c2010ab512d61ec84b481af085c06b4cdf81b6337a672c2170992158a671c21703f1338606e812e97570ffc5d545c987621142297c2030b922fea272c4f50a5d12ce25984e48ba7082c2e94cdf8102053a66ec2290b06090225cc4b905ee060266dc4451866158266cc17d0365335e07b822b162d05fe2a9817f03f1335606d812499a700440058084997f07ec65f4cd183fe08e24a1c1ff1285333e2e38bfa961f2fec5878204999b0cb41734ccb81b604ba2f6c5ed085d180662886009993080c11c401986b60062663c58d0481172605b85c8998b036c0408152998705ec0da4cc187c214c265fc21d197b071c11b4cbb8886157a0a0c14103b132c61ae8cb09973101c0964cb18892134c2af4b7b845a2dea30bc35d0aca158c21b84490c2d064605b84c30321320e1e7839089ab13542af45cb9906172c6584cb7895e328c28c416381ee090c0b581ed02c5102e205812c9967090c0f682b898a3082c6284c8d82f60ae214bc21b052d321e081816698db05ec0fc4c6b826a2c340a88c558056314e1d580ee97f7080c05b80c08c87082c2e38af90c85174e51e8b0f0ba5190e1e486430ab500be0178bfa98a3171c57c80c1031a2f7a622cc1d019530ee1d384e48c3b080430e45c98b920642619c15502a200ac6064a438056065251cca3913fe027c521414583fa051232bc46b0cad30b61eb846e98532dfc024829c984715fc1204c21842a13841ad8566983b089c12042ad86b20ab416249eb822e27aa119c219046523de1d588f698370b1c160451d87b614720b1c56f02c530561b58578982705b40b4804716fd047e08f89ec982306545ec80ec8ad311742b44bb98aaa2ee20b1c163036528d60f681988f6b154c3da49d582da059c1eb810c8957085426b84aa93a327444ea809f014628d2607c1fd04712fa60cc8bd9096312c42714be3845a321a5ecc195076a06625eac35d0886)))) (q (q (ReplayFast.packedGroup 6 0x6943eb4033806a00cc00b804300aa24244c883bd17d618cc5b8804480ab010c0798ba0808b098c4d24043806600d402280f3002e0de402a85230a7a268c0218457120d01561cb854f0aa2165423d8bc9077a0fb43198b7112ca098c4794043931e04844834035808a03cc4de8d5f008a03cc4de899b0aa6154401a83850a2e0c2449c89010086005c00e8bc900aa16d45b8825e806b011407989bd006626244cd84bd00ae15542a981e3067a07c41a58199060e24a40c682ff0f960e4448083db022a255a019c4c70aa200cc1cc8395006900ce01986350c6618e43038b710372045c4d0890504c70ef421a4117808a005c08b8263124e23e401d8bd084c70ed400b85530a9e098c27182fd0496256401388ec84c7150c29c89ce80670ef400b85530a9e0edc1da811707da0fbc23d85230066138c17e89a5125e009c125860b0b7a242401d8518822f0ed41de8045002e154c2a78117131e261c4918539004e138c17e824b0c0a2dc41e28bbf126e0c240218262878b253c08c88f4822f048408b88ef076a154c2a789070a72138c18c8bbe876f005c4c683b7024224121dbc3ed07de11ec2918033139901162638965008a03cc5e4847b078a005c5d8863316e20e8c49b801711e611ec01d8b9e808b005c2aa8551076e26142908419133e12b46ac8c2d0089106629085a7130a0edc07982c9002e015c20c83790aa2153c5e487ed1aa61fcc3f887eb0c6a0d94303848f03a2355426d45218b4e0edc079801700ae26e44c484ed03d607c4480852112ae06cc08a8b6c8b4f26141968032808b254402289868a4315542a88c2c808b011432243b7930a131c07983b7070a00cc25685231ab214842d3801700ae2f2419687ec8b4f11f44ba452181e6005c2aa854f08a20a945e48b8d0c6a181c26dc8f3175e2592263c0f312e10ede1db8a2e895b150c019441989da0ff64208d6287d307c40cc43b781e60ec41db897508fa25c21dbc0f3076a0ff41d88393078a005c1db89b7133a270c1f486350c0e276449543b781e60ed41db83fd8a4600cc4e08525139900ce2a7855100650ede1da839309da03cc00b83b70b4e26221dbc419078a0fa43198b7107460edc1c184ad127d0ede33a832d0ce503ce14d83b700ae0eac1fe801703ea07ac2a880f3169605a45d387f30fda117c3e043b780ae0eac1fe897881e712744c2401784e20edc0798b35002e131c1f58d66898f131c13d82771331131e47f827311f1005e13880f3166a005c1db88fd132a0a044d3842f935a0fae1bc83ea87fb0f2c61740f3876e005c13880f3184a0fe41bd8d6907d7153c2a883ea87f3015c1a7833d057e20a415e43eb8a8e12742ca40f3876e09c402b81e303e20fac20a80f318aa34ac1db805704e20fac20a80f31052005c1a7833d057a12746b440f380ae0d3c19e80f3058e0afc24c82c487d70edc02b833d06960fac0178be087d7078c0f884da81e707d40f180f2876f0edc00b827100ae078c0f88d5b107a00ba1dbc01704e2015c132802f184a0fac132c3f911fa09d447c41cf96e623fc13e89a6802f23cc0e783fd04e20a142db8265002e048408c83b7165e25421dbc3b7110e253a132c265184a015c01783eb83c607c469542658a46154c2a882651356268a132c529130d095e4a9804b1689005e12e80570aaa0d3c0fb8345067a259416383b7005e357459a8c25027e221c25a818307720f5415282fd0a42005c4e48305138e12b4263864708ea2e5c49e40179aba0ee41db825707d6099423d801684af2cd41528057058e04fc31a86330bea11d412b841908fa10ba12bc96d068a0cf42aa834f03ee0edc25a8257153a2e5c49d45218a42256c20c847d0bda09922dbc3fd04ba09c42a883950b6e266401acd59133a00d44d245b7984a0c144aa43fd839e0a0c47941cf878e073c48043c7875625020e7c2710347262402b855303d6153c2a881f112720fc44ab81b1022a068c3f183fd137a0f1c32c81cf0a46149c27889bb0fb60ed418c84e2839f04542a780570fc21f7c0e7832703061f6460684c513750ff62a9855107f90fc65928cb50741015e02b83f104e22cbc5ee43f18b6e25a449888f300ae048c08883dd110e0ec41da897119060fc201bc0370a310fc64b0897d126a14ac01b883f07e1320e4ba85550aa211ec23e846f12f124c64b285b71262015a2d3c9bb133626f449484ad0b4d2f762db896897af00745f74931876e24c25d6c3b112e924c64b488878aaa154c693465d88de125448445b791e6015c091897100ae04442aa8553077a09f42db83b71aba1b641ed89610cba2fac44385291262272a443cbad07e211ec44380178aaa153c4ba801712d9221e24089788cbb015c2db8d5d07b609f43198b7113020e8c49a45b7910e25944be8399003a00ec08885530a9e0ed428c865d0b6e148c30384e305fa2562443c965022209f401d883f110d2efe2a98551177d221e1cb83bd171a2ec45f5852308f6221a5dfc3db0a2d276613a83c293570f64188851692b30e641418bbe92ab0e541cb89c31366095c4d549538aaa07d40f5855107aa2f6c0b38478928315542a98c8292630edc2a9854f060a138c2a189ce910f14fc4c848418a9e15442918032907f18e40dc8518907b34ac6124659800e24a45ee86588c230c1427145e3864e3092290c95512a2) (ReplayFast.packedGroup 6 0x57454f44b5844e2c5a256c20f1839098e1b28262890719ac61c447d8afe2d6223dca6913ea046c54144758ba21892238cd311939116613b8ad288af0d9465044358b56156a1fdc1f507f5092613c8248804b00944df42218442123a217c36f05cd09d65088275143510962e38d32883b029c001441988321074575852715611076292852b156910665598aed0a522ba213ac27514510fa611483e8880b018c05643fd96c618921fdc01702a10fe664c8c9687e3085463f43ef84ca356a075c20701d50fb600b81f503c605421f4c21118450f761008b5e878f1b1416786c0878b09f450443bf8af6035a1dec23116810eee2348c94868b08bc1a243b996ba08da1dbc21b04710e760e0823a8733005c5fe439789862c021cac217088a15821c1c217189d0c0e5fd8c6306050d3e0e3823a868b11a40b6433d81da066a191c20d18dd0c1e0ba8b3085ff101425441a38346104217ec22318c90aae10e82468553189457c820484df071411d426385a20dd212fc2271259058e116816284bb0dac1a94257841a2a62126c2831425092e06c8213160a2c0a124c285140d06e61068d568347171c3128376822f12fc6a440f3960e198a02bc21d046d015620d841d02d901165468c4c80871384637403380661bdc1f086f880730b3c457403785960b4c460403387ca0f9c3d24027952a0474540402386d20baa010c2db0c49007616888c8802f008419680170042007402b802f069e07dc0f18345067a153c011824d17d1008e00b86030043078c00b8c25060a015c1f4802e803b005c18e83191849005e011801700960f741378b2e802f2594010801d002e23cc01183c712e2120c5eb86070c6a010a00ec975003a008402b882901e6259200ec96500460f1c4b888f3003a008c01082c907f2005c1cc85f10c16181c2de8635006e00cc124802708f627b2019c037006623ca01bc023078e23cc4b8897502320ec4443894c804f15542a983b11ac20e42010c027004200dc48083c711f900de010896d004e00dc4d48027085d00de010896d078e0a3c0d14021806e25b4010802711fa15542a8890307aa1972010c0210047009c4b44021806e25b40118395051e095c14783df002e015c0f581f11316048401c83f1036224f44ad87d5034e008201cc3dd07b2256c01c89c8806f25b4011839507be005c23e83bb12ca23cc5e483ed0c7206e401b893480870efc4a64023804e25a41e389710aaa154c2a8802307aa0e4423783b1092a2712011c023006a2eb4443403580862532011c02312c900ce01b893a8047008c1cc80170aaa0d3c0fb8345067a25e44ba83bb07620fbc5d884b508f60ff2011c01700ae18d430389751052243c0118471054a092424d8984804f045c2aa8551006a009c1e5846f09222612013c03512ca011415482ab004e015c0198829091a245a019c965008a0aa44ba402780660fe412489b7004e15540fa81eb0aa211bc04c83d702cd009e02b8aff129a009c021c11911e500d64bc803307f2259412e803500aa005c0218249136e120414e88b8849315542a785c880ab00cc1fc8965006a01544b2805710520114079c2ab121d011601983f904ba005c022405580660fe44b280350945011614e88ae806b0eac2aa854f006a11444ba8043855211fc46040358756005c2aa855308f600d415482ab12ea015c4148042806b230445783f70721009e4b2803307f2005c02b85550aa6153c2a88921004e00d41ce80450756015415487e50ffa19c43ff8249072218141dc83fb07960f341fb87fb0ff211fc21289c909de0e0a02ac045075600d41ce8921004e00cc1fc801700ae015407982fd0496182c2de8bc511fd03ce2a9854f0a8a138a02ac5550aa60cf42a7834b060e26cc02a82ff01e6203c213839107ee2032022c0351242009c01983f9002e015c19e854f069601141da830704c60ef412f89b305fe203c3fa84271775097e5f78b1d04bd098e4d789bb05520bfc3fa4045806a0e74490802700660fe400b80570aaa154c2a78551008a098c4d782a90ffa19c43ff82490ff210941c8860508fe0ee423a89b907061b641e98957137a13dc5db4263808a00d401983f900ae045c15484830ff1045e019896c808b00d41ce84231242009c01980170aa6153c23d8045077a0fb45dd863505fa0bfc30384a917de26cc2a184e2808b00d401983f904ba005c02b89af05520a743f24035924200cc1fc80170aaa154c2a7803513620ec4228847b008a26bc1de8bbb05fa0bfc4d984e30a8626d201ac92100660fe400b805704c60c8c1cb8035022e0bfc3f4897500ae15542a9854f10520ec4489839107ee114201ac05705561fd417f803513750e5e01983f904c60c8c4908057072e0aac3fa82ff12f90e5e490803304c60c8c1ef825d002e015c08b82ff053a1fa2191c5530a9e0ed427185230a8615144e08459138a015c414891684c7248401983f9002e0cf41a58307076a098c02b8017076e0e5c40383230fcd0ede18a87e6872f015c1cb88030aa213c44054397930215445f2897084c70bf42aa854f077a2eec23d845112e9097e1de84831761045e02b89c310522452079c7fd0fea0e4425f83fb0ff501562a787e90fe212fc3f785471369011624b89b48087125c48b4035931a015c2aa855303d607c41d5839107a20f340d9895d1396)) (q (ReplayFast.packedGroup 6 0xf0e1d383a50abd052e0a5814903590e8e1d18bb3078502f605e807503c1110601782c0804f009c53341678456154c2a88b2b0aaa04d40b386d907da110458841eb845604d40b381030a9e085c0f58075017a31b20f5c2170a9e08ac09a81e1167a07aa280c36b0a0215ec1178574807317d401c439786ca149217dc0b7072d093613f824c823f15f408f404b845e012a021c2150085087e21d863a81e3087c07841ef83de0bea319c1e51a3d06a61d281a88c430dac5a7837904c911f61088229055b15fc156847c8b0715f4525416f8452160c0b743b987720dca30fc17b01a9186e10b844f1891181603f8b2c8b13153c671455d845e07e22a3c0a7029d150e0ff8d228a7f07fc4b5453583f618ca287c3651939134610180a887fb0d8c1ee41bf841606fc11b43fb85da06c21f5c21303290f4e0dd8201840218842ac43ad964209821bfc35d1a850d1e16480ac867717e4607425b841210a4169829082bb11740ae41f1837608ea0e7c59b164d047e218811f0aee0cdc1a18b2703be108208fc1db03ce2c9c19d8420822f18fc5a340538a1e073a025c4690af100fe16a82d30da100a6062802903c207c4113895f026a08340f78a4300b609040cc819501b230c4029804b0c1614d44bf805117b2013401f8a990afe16242c186570f1213443798363023e1f8434a87dd0fbe1f6416c8116823f13d4403403f807e1bf2026c347069a0c4a01fc6e709e6150c37c402983e2089c4af8135041a1ed401f8063009a00a457b80e70056016c22e85b908c6047c03f81af0f220d94247837503a20ff20d7c78b05b21a1a08fc0c5026a07c457e803f044e2bec01481af15ee00ac12d4029844e0834120803f029a066c09a87b5075a01341b780bb06fe047c014437f829a066c1d6855d091a16e42a18594817705b405d816684b72e0c00689d4809b03243c4403f83e22bf4113820d04823014211837d007e164c54c85910f120134072c7ab0f5e329c3a9404d84b6013407287ac84b71d54072c20b031901366538790807f07c457e81351606089c1e989d5180a08340a7824106fa2bec07288fb0122108c01f857f0b061e24343878b05b20ddc31286290b5e353437d8c590f5500fe1068135029e039411381f115f60f4c47d8b0315fa275404882410f6a30141d8803f07f60df41bf804d07d6096a29ec44f0b2901363c586870ed21bbc02683e513e9142621a868b08f70b543b4443585a61da21fdc0e50762089c5ff84b508360f2c478403f807e2c9425a43ef85b21e2a1bfc49b06fd0f4e1068135029e089c0f88c0507622bf43da82410096047c22e81e30836123430285b9012623c41e58227041a0904602837f13ce04d40a780e507622c0c1be83ef07a6096e14e832504b50fbe4f3837d089e1654193832d04b20114375437f86fe0ba417583eb889e0cb42ca411f970e011c25a404b8092012c0b3411d88f60fac08e811e87d727940908a6487a71bac37b86fd0dce1bd43fb822083e308340f88017032907d600b81f507f6053c246805a801b003400380848767086c3184379827a3062181c2d506ed0ab6055857484cb143c284839083c704d40f141eb826a2cac0f1c167161a18140a741cf86d615c20d8c0b70605065e2b18337010e15d20c7c19b058e0ab20a1c21719ca1834593812788720e42055c3d3164e106c5ab4059809209a201fc41b07aa0e4201ac1f10aa207ac055818f130a14f401f854700b200d41ef8017024e073c5b9814304c900fe0d8803e831f02ac4a68985015601640f881eb036626044b0801707be049c01a8529034a1f7c2a1818e831b0d9421a40ab80b20f7c00b812f17921f9c055898500b22cbc1ef801703c6153c2a881f1179204bc0e78b7307de0de40a18543032e0ecc0c687d10fa61f1429087cc8767005c0f881e30a86065c2c9818d0aa21efc3e787d3098e1f320a1c639130a0de400b81e30a9e15440f8853f0766126c0cb818d0fa21f4c3d887cd02860d9415b861f0f9102ae4c28059165e0f7c00b81f503c607ac0f883eb0a7e2f240978547039e0fbc24a849b076618e40b68197015606343d88143056e02222a3c05907be005c0978bc90dd51506176861a87d726141f5801703e2078c2a1819700b20f7c5e4818d0dc90fae02c83df002e04ba0c7c01703e2078c0cb818d0f8501664b889850aaa154c2a78541031e0fac2a3853f1756005c4b08945031a23cc4b6811b0f8e0a0413d896500b225a22a0c01703c607c40cb85410c69063e2a08c3a831b005c0c789471292063448e418f8ca6062c0c789228287005c4a2890f028625d2308c7710e622c3c3b543b38aa6153c1d986108c73005c0fa81e3029e2f0c1fd4635802e154c0f1854f03e2065461d463385b22d82305c22b026a05d457e895f017e078452180131a02321a303c229182901f60f681df032901de03b807c8c0b0ec405d400380a6000a01cc037007222c2301cd030cad17d615282cb007222e22f8cbfb0e1917b61b185b68ba317fc2fb82608b93070469045bd839608ea2dbc1ff16bd16d60ff821d16bd169e146862f0b3e087466845459646098229cc59f073914962788c768a4308741b283dc8a330a345ae805686d30da42b8405783fe015a28bc1d1018513de2c680d689df089460b44e386ca115226dc2d9098f088c6a8415d9482) (q (ReplayFast.packedGroup 6 0x161c2c884470bb6017416a883d10f2329c45d405d8faa0dda00ac01116820c7c4e8808100c60c74107801500ba15fc585835d089e11dc15e834906860c4c65b80d900f9017601f83770c4e16b431285c7063e2d0400a823f06de16541b5805d07be18dc3f9840d16960e1c0d48a6708e6181c276810f0a5a14c40c583c90e7d01761b5823f041e04bc09685a101ba29444738101009a118200ac64b109100465a0823f063e083c1b7831d13a2018c00880150b0e164402e811107be125c2ed84c50c4a189c2e385ad0d7a22a409184ed19d614b439084bf0e51048e0db81b50246310a088cb410b2227440318c2b0b4220bc26283c50c4a021635785c710ad017618e8035061e0c341888553036a332c06d81ed092e054200acb4113a200440d08063063a08fc088831f041e08c409f836f078e0ddc31286270b8e16b444e805d07be02142ca814909da143428a853b024e0e4c06e813714ce00545b585d70be606a4087852d0a62062c0e64149836e06d41e88b4b03da05f40938150810b0dac5bd8637178e2f9a02ec5c713a2018c615823f041e332c097812d0b420f145c0808501ba05340a480ff00ba1f441c884210d5e215c2bf8098913b0c7418f88d4821f1fa439e401180c60c7401a8b41063e0dbc00885870b22043c24b85db098a1f5631285c70d7a1fa43ea410f801a04b447e838d021d00460068035047e22741c688d511fa0f341e583d1009a181c66a812518e2165404281490b1200440c048fd847e083c665812f0b422e040428149002233b246acb2f109122a646a8861161e236a44ec10f0fe521263f983cf02591fce09688a902491f96096812507562f9a3eac73d194e0f2442446bd8792030c101886a8d771e5c58487988aa70d7c0428b81179912e62f5889d02a111862308312891f29c454041198aa610ec1f64115822a1f54502811914ed098e1e2826288a304d41078c5d0bd50b1619b83430589098e3f287f304c61fc202ac227026a083c2f5841b00aa11420aec22302ba123a20dc1550762053a04ac7d10875002609a809516fe00240a7815518b60ec4228841b19150d2e1a584b903f1118617a84b912de0e4222cc6bd0d661aec23086a487f30fe45118ac7081a0f3c22c480d901a226a47cc36b191d239e2b788e691eb087410c875486630cc41b948f38f0a1e3c0ad878c91c323844718c39110523c610c821b107523be1ae8d0c91db12fc2f048e7843e0992468c6570c411bce1b586f291831d6c5fd872e917b2dfc45cc08100c122d61288081058122c64508bfb10a922be2c580d691530eac206403f807e0b6445c489f952e290405189f8913b00ac5c144d5888a135242bc8b509a2215a443c8a110aa2c3c45646dd961e1b72316cae5155e29e45738a490c5a288a030c06100f2004a442c6d1059e1b222aec551026a157233ac49d13cd17761c28389070e06042ee438f871e19d45cc438f871a0e3c5cc48518ffa1e5a00ec2d90039213606c8af6898b0ddc1688774889b113442888a9098a2272226c89f10a612fc426443b889a10ec1c8406180c2004a437c50d07211f563ea81149083252c67a82f5062520fe16c82d111810f1650e824d078a2ada41ec2d5117919d60c0896e84eb19d413a48319446291404f8a3a80c32df4030482f85aa20a616888ae903b2cbc5ed8b16901b225c61c886e900f0364649480385b2216a3ffc44516191ff626284bf0e791fde234890a80fb01f453547f58c7e022a338c0f719b118362c58217088a0e5430684c90ce11fbe30680868fdb021c69e41438af618340a18ce50cae13fc69e400597260012093c44b024d18261cf8469045e101c2c086090ae613ec63d47d791ce2394442451d8fae20c20d6c1ad096e14723f5cc5100ad1fa610180c28fc700345bf47df98a208ea3edc587191d1f4e3e9837484c71f4c131460f8b8e183a3ebc82f09e620723eac12113d51f1e3e387a28fa718942e38a3c8fa3154c59e47b1841e1ec23e7c6250c5e31445c447cd81e630fa3e5c6430c491f262238b668f8f1e7c279874c803731ec00d4455843a2bd422a415981ae056458545ab8b5631023e2cccf0c491f0e1058d228f83164460e47bf9a96303a3dac59101951ec62c986148ae315f41c144bb87ea32aa249c35b16ca157a218c17d0925065e25581e9042a135c19c8337087a10c40cb808703ca12ec2b8846519550bc61ad85630abe077422484370c7e045c17886568deb08442bf85628a5f0bd4486446182e606f4297411f88c2047a379c513009502ae2b780aa84031304100405388ca014a1d6c3ad161111f61ad847c8db30a7c1c846c5894a132423146c1805a11da12ac58504ce311c360425384aa094c0038c088d8311941b4466d9612071c33641b1898606c20cec0dd07fe04ba068c0d1033904565588a29022a29ea00dc13503ba05ec0a8801b161919d633a8acb04ee2b6233ac28304fa2afa339c26316461342338c13508c6264c61945698456322a148c20b05210ae611282b9192203dc0f684ed0ad205a2335c3650f35197622385ea8cb3086c5b0465383fa348a323c44509490ab6114821106ba0ab2322c173163118ee1178b168c730b6464e453b879a14ec206463586ba32ea1fccc9707f22b841418a228beb0864630456d81ba15b22aac0a911a11496253841b0951) (ReplayFast.packedGroup 6 0x42e2e68c38821315f408f821501fe32a419c8561087a32ac132890c820707fc1dc40ff842a32a42b140f5884e339a077c58b0c8d037669f823881b3086c60740af8a7218ba04fc21509be158204bc2e305fd021603a8b0281030d94241407d808e1a22013c4a9094a0fd4629802708f101563128af900a901e63468ca70cfd01861078a9880130024343405598ae183a026c45f05f9012616984c6808f2fec33e402f966a0d440a84009968200242568097005e0134223804900120c7c5a0820f0c2a015444f82c91532011c3c64055821231a41e884a0809b025c004836f113e0c741754049863a2d041078009005e035c12081e70092111c07a884d00c611ec06c4049812e0dbc175889e805f002418e802e808f1e441b2815d06ea188c3338c39107500be1b7882f05ce2a5a013c1391265006e11287d0802b28fc4fa809f146d004665387dc801f2c9c2b0835b194500265a08011026a089c00480150cba304c0048b410022005432e820f026a111c0a880630b22161c1b7831f001e00a40b2849509222dfc024812d005e30a44f38d3101fa0dd41e286250d5e1fc200ac36f16820c7c0088009001e04d41078015096a011c5bf85eb083604044738606802b0dbc5a0831f002200240148135041e00542ca8101161605441da8b1300a90056008836f16820c7c004800f02ca00a41138135041e0dac2b78015069a06dc1a5401586260c7440e400f8052089c09a820f170e097c1eb8119004e1974223808100f2054400a80ef0712003c081801b000607e2007c9d5164a003c0c08b85009a07e200ac135082e03e400a8462804f2e1c01480270b2a2c445898b0b00ab0c64274402784be2e1c113820f004e040c149817d02f622e40f14027841e089c5c3825f004e0f5c02a843b05ea2c9406e4027826a337c0134055970e097c1eb81190052089c09a820f0bd60544040802713aa2c94077800f01ba0d342ee4027826a105c07c8657002b05fc0304009968200440148227026a0c7c107836f015e01543e8805d002a043c0938c7b0b2a144c6798008802b004402a8b4100ba04d41078029063e2e1c12f8243020600542c38591092a12442468151005e0c74417826b00fa098a00ac05500222d0412f8103170e083c0578135044e1f440f1824300ba0c7c1b7801508de1654588843902a200ac1cc4015907e0dbc174801116822e1c10780af026a089c02a87d103c6018c22e824300520c7c2bf83770c4a18a42e385af0216108c0a68bf1004e03fc00a8485063a0f84042410b907e01545a0857f06ee189400880af041e00a409a824306de0ba45c382270fa2078c031825f0206017418e813502a200bc635826b024503761b5856f062501565a0820f002202bc0148135044e0d2c06e810f00aa16442468497093612d402387e319de2cfc02f81f508a20a2c18e813506de20bc1a8826b078a04441a9836106ea18942e3864310ad01565a0801101ba043c02a80af0052089c09a831f041e0dbc2ca85890fc60ba441f8cef167e053c0c0838d162612d402383c1063a04d41a8826b078a1da206ec055168200440578029044e04d418f836f170e046c2c884950922123408585eb07da00344ea819d11fa12cc25b80dd063a20ba06eca81152a03743c64123878a021208dc01116822e1c02a80af0052089c09a831f041e0dbc2ca85891626060466981e281bb14a42958ae280ab2d0400880af005204d410785870afe157402a810f0fc62cfc20d8a4d030101565a0857f002202bc1078587005204d4113834b06de2e1c02a841f01ba044618c835e80bb041402e410f826a083c25c410b844e04d42c4810b08ce1652085c227026a083c5dc81f908de12341f64101888e14f2057c001015e108c412401b82fa041400d40ff902620642e987fa81bb154412e40db9022329c3ec403f86d62dea008c31d0021007616882d91196007425f88c4802b205451e87f88023004418f8b41041e0dbc01f82c905ce0bac22385870b22127406d8675023a042c00a82b7008a1da200ac10b02aa07b418c8c25002a0b14420401586ee189457c801481b734c406d83750c4a183c37d403f9682004418f803f0b0e164406e847b00fb01f454040dd9a62037407ec2d50fcd037637c83750c4a2be418c86fb187e1bc203ec48f01322a541e884130756299c08d89f2807f00fc5408011063e105454a809900fa201206dcd310df20dd43128af90dca2c2437d4099824227ca03ec6f907c21f9a008c0970021017628a81b6802b1e3439a8b090f1d004618c807d002a00445a0823f063e0dbc06e82dd01b6165404c844f198a087c02e850d0a2a0e442018ce081b70dac5bd851300ba036c66281291779037603e801500222d0411f836f05d6111c24e8495033a3314096821f00ba03fc43740d986ee18942e383c90fd2218a03ec31d00220b245a0831f00fa161c2c8849d0b4222a41bb862515f2171c31186670e6a2c245fd88e080fb00441b782ea802b0c742178011968208fc18f820f06de004418e89d1006a020400a807d01b20674223825900ba143428a83910272087c57881510fca0cfc0a5405d836e01740da40d98b2a2c2c1ae844f08ee0af4578834906862354189850d0a2a0e4460f8ce080fb0dac5bd82930fca01760bd80fd00c100565a0831f00222744031831d002a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7a156c6410c2505be16a868680430ab4062802082671e9c3d780490ee100863ba8293001205bc10681cd0f1e1c2c2a5813304121e4411183730c46258c01042ad818a1dd4156825708be114221dc43b0d1911862f38ca106ca19ac25f87ac88bf00240e6878d0e1608242d583190f0911466a0878e855b0ab40048440855b1dd400482ad0f520dae34883db0e2d0ab61b582ad08a1078e0f185e70f4a12fc3ca4451801210ce21984498f4e1a3c1ed871488671e2c34381e30e150fd625284a707ea10ca220c365009a1a2c650871088771a2469485aa8863184c37d442f8f4a16ac3ca4055842601520b8c787007a1c7c18f8787063205c43ac821b0f0a1e3c476878c866711e41e584a882e31d6410d805300cd00f601e878682bf0d943d44153859e1dd201ec31f0079034603f8152807b1e1c38f803d0eb21e2c10d81ff0f1e1e3411c88ed0bfe1e142fb8315086a0dda01ec71f16821d643c5803d043607fc3ba8239059e34fa01ec03d06de01fc2278b0b02be2d4425e803f0dd208ec2fe85ad0f1a1bbc6a38748807b00f43c540b58e260ecc3bf403d813a0c6410a80b5174600f43c640b58436019e0e685b6807b086c21785f90bf617f42ff85e90b8e17942d685f706ee1e14385874906e607fc29f8b6f02660704199801f016a019c0ec803d02e211fc240814501a214ca217c0d919f208ea215c4350f150f3620583cc87130dac1c4429386ba0a4a213c2d11005108616c885e883f066c01883051735107648f8d34881715f4046435f85b20ddc3128af903c61ee461f87b683df0d7c0f743fd97f2128a1f8c4f50d6d0fb61b18ca1039d0f7e27884f90d69063e57c85c704160f242ad80630846063a1edc2d905150f5e0e0810287ab01fc2238d070c090f3610a83cc839f148c28e84f51045058646384f510f9057e1ae844f039d00f60af8161019e00f21e6c4e1011a2f542cd424789e2091a1e3c1ff076d0f0e1fe814c87832b3441b43b583fe19621d1c21b0b6d0cee0ff85d1076d0bf62c5835d07e1093e170807f088e110430241eb8a22142c21981ea8283152c19d848b028216c203bc2f300ed03a617080e883d70b0459d824f0db102f65428a7d149e291c53f83a3150d023e2a781eb15fa024c05e403d807a0bf4047439982a605541da81e70a3d00fe01f8ba30632328c6138472872705441ed816a810f0d742c584430abe132452581db1962047c04389d707210cfe221857d023e160c24981db08ca15cc1e6849e85f70d6c17d4313812232b2187c97305822e942ba42fb88860b8414342f18b160d7422182e119621b142af41098afa047c1878108850f01dc14342c38a0a331a08bc2c305e210dc22484cd0cae045a15fc251057d073e10a8d45039d02ae0ba8b33042a02aa09fc2fb0b6604fa161c1f305e2124c26e846d022d0a1e16082c304a20a840094265850e10dc22488d104ca133c297428786ba159c0f988ef09be11b431040ab9816137c1ae80ab06f218fa0c8c22f0af632c40c8861703ba0a1c32b837907210a1e2bd84c916a906461c5846d0fd9060622488ee82fb07940f681790175054608f808b191e0cdc5ab4149880e32ba084c11f0afa124c5b2843d072632aa029c57d00a6042204fc11f0afa0c4c2758511013d013e0be804e82870bdc02740e78af6050a02dc217026a0544586822f0aa2257c073805b08da11ac2dc833f1a1904fe1018190824b15ec0a4408581ee3234042813e81c7140c679859901ee3234092817f0ad202440718012810b024c0488cd50025013e09a808480770a1c01d85a3009d050e1178143066e32242ba846b030102164038084868304d4117821703d6029c049841d161a106c3e881270cae041431d414997c6140c2738341066e11b423581490722134c678855e872718fc5fa4235839608d21c7c469011613fc40d43898b022f8a02cc05904cd0e0e5c38c1319de11421a9c20f0f8101ce2be807286a3085c225856c80b301641ea8b2f02d50d3626081c70c390d2e10c8102862715f408f80ff061f0e14187409f8a1618fc655809e861f119408b40ef90562b343664073823e11a464787f5066e10f41e184a0804f101c25384a90a4a10f42d48549099201cc096400b8f620e54264814f16ea0e0c19f8337042e11142a780ef163612a45a98cdb004e0f2c0f3800b071d0c362c084690c12259c4c140e381c6195a03ac551045e257c09a8213068a319c04880bd00ea0a5467f426b827609aa17fc71701b21caa17ec5a30b810bd627c824685cf228c2788872858b0ad438c8b950ea10af62788cea83ef13640fb8136856f08743c1410b821608ca149c58d07e10a2e23a837680e310ac03840df81be04ba038c1fd0c620754038426b84562de2131c09104bf024c009425d81ee102a11fc57d11f108963c7842d0e15087e0f580a702b9051e167878a80e31044038814683eb0b2c16886c283c70b64079c0f30c2507361b28790837f0b9c51d41a985960b3c45f419d88221c5a0cbcca91219062e41f8884830315ec3f7417f845619c20bec21318e505ee2c987c882bb085c3ff414f96ea18320a6c0090f0d052e2bd8196829313f4218413f826a090a09cc219037d04de109860a825322dc16988cc824722cc16988c88237086c38e411984361c9a088c21b043a1caa087c21b0e49) (ReplayFast.packedGroup 6 0x36e06d8797171e1e6a06dc0db0c4a007206dcaf902b614843d640d580d600d205ec02b006a1e3c103806b01aa1fdc07c83730c4a2be45ef855b097a108c48880bc80d703143ac40358f1e00ac103803506de032c0dc8257087500ae01a878f0d0e0314015875901b603ac2fd8625051a09843d1806b025d03ae57c86130a421ea206dc78f006a1a1c06287590056036c1b1878700d61e2c2fa874881b7081c062875906e6352c3128af9047208641838208805700d43c78687018a1d6406a81cd06e62c8401540d5840e1e343c28c410b5619941b187870b3e2e8c1ce8748817f0b840a48c1a817b08bc23485811902264c1c74035813a00d204cc8f5047101ae2838c0a806b00d45a081b90865017e07b8b90806b1c2c02f8035194211241b282570f5d017e3ac870b159a173c33288f280b3179c3c7405195f231e40c740359942078c23083610fb500ae15280eb187e1c4a00ec1cd06e500561b78649188a0dbc3da401186de032c01a801511ee29cc32d8011044e08540b5816903da33bc6084015802a00d400e836f00d5005601a805900220dbc065801d07d20c746968227042a0a543c3811d05d209840c086230c4a189c07686670b8e16b40038cef0056070c23a84bd002a1a2c1f18d4707da14b200ac05107c60052028cca1070d007602c801d1a620dcc31186250cce171c028848119421ef461c87b280a311443dc401d86de032c1f4801180b200d41b780510b2a004418c8787064a0c6428481a480230dbc01a80510b2a0164008801d063a1054175850915c2288c0908aae803b00d402c805100220dbc2ca851b065e34b41b986250b8e2be402f88f7081e0a6c14c8a73071633f4235811308a618b401582c11a1600741688bdf01dd017e28d878700220dbc2ca8115164a11e469683730c4a171c31186670f0e070c1f1830a802334c400883730c4a2be402f835f19421eea02fc6930c261a6a028c36f006a014418c83250f0e105402f806b85d6142404c405f86c60dcc3128af9056501465a0836f044e192401a805f00a20c7417585090132202440087cd0d320d7c409405f91ee103c539838d085e252a028c03500b21e1c1b183730c4a2be4159836f065e1544324811d00a20a544f382c705920a3c02f81ed032606b405e405f982204f40cc405986de05d463e822b0c9203546054045817e09aa01ac48506de19242458b41183a164402f8319064a11ec69687870a360164682803503da244460884bd19de11cc130804507821a1a022c045057a11bc0358706806b0dbc3248c1d044e036c01a88f709222d0c2094035806a0dbc3248c1d044e04744f3805103f2064c07e8467092a0594086808313a20fcc0fa86250b8e342a07ec81b090605b206dc3730c46199c40582b50dcd017e1b78649168230742c882270916121402f831d01fa23dc248841301b633f448840fd86de19241138c1d0b2203f44f3810703da2444608813d99fa001c086410781b6119c24a8165021a020c4e8868681fb34c440480fd06e61894405891b01b6117411040db903605b41c28cfd19de0cf202fcb4106de192460e8591091612146968787065e0db41b986230c4a199c06d805f09220fdc3198c11000e33bc086816a80bf192460e8591044e0a544f38bc900a20b7424a805f03da04ec09e891117b20a8c258405f83f2206c0b681ef020e017a06dc5c703862be44048c3f01b5122e1158175181631f406ac0d5020a31bc5fb8bd9095e005c001c003108911ee182847a890b0dbc12b80ca890733bc60341f586ee20bc0fa86c888a32b3434c430191060ad447142bd8c4a171c22882bc8387070c15a887e834b146c1b7832505d606945738b2508bd026604c8a8085db098417683008133026454a44818d3a30e434a41a58a362b9c53c8aaf034a0fb223fc18b0cc10fb643f84f107da1ada218c0f905f31bcc3a441978d222b3438b412f91ea303a07dc0fb072103e61b1878681bf04b409780f90006037c096801311f633fc07d8bb917e60be40cb4387906a207c65388328023205c008881286171ea43a78ca70f4906061c28387030102f6138847f017a10c418589f688ff29fc4f88121152110c65298a4f13b60a6c0908a5485671bdc21886e28443088437342b185620acc24f447b858e066a0f4c57b03d111e65758ad90616298a23aca3513a911ce1068491187a05ac0f6813d07a234541c8446f9a921b1a235c1151802044a22fca6106162b4a0e7c4f1039d114631285c70c46199c56683c910420ad441c442f83da05e432b816887830b5441e8457104d03f607e8696857b0f24699869e852b279c08e8b25058e0a720e9c20d1839070e1e086de835704d4109829481e30f8c1b184f5038614c4326864f0caa17a42d28af90bee03c40d5837108fe074c2ad42a58f2a184c38642098e9e184c38141718afe02320afc7af057a1eaa075c613041210ba036c2d30f1500863c38171004201b438f80c500120894062831f00a6002403786230c4a199c2e3819d08220d94111856b0e2613b427984ef0e0501be1bb82d11a520dca036c17100421c7c062800902be01b4152806f0e22174c38a406f80de03ac3d3415f82be0a9633c80eb0d15057e0af871109b61c5a0afc2d1193a03ac0af406d801215fc152808906de051c1748a3b00da1a1a010c1710042)) (q (ReplayFast.packedGroup 6 0xdcc1b0878517f62c3c05585c70bf600ac38f80d9022602d2015c02b191e15f43d5410d8c4a04542e385f08217042c335877706e618bc2e784110e19042e5fd80ab0b8e1894130828d0f460c7c3d6410780061c0439980e1076610b438f873f01b70d140ef80da8173037c05c810b020e0ddc0a387748217000c07dc73b0e0201c439940b981c203ec05c40df8eb2037c07f810d0e1604541b9810b0f090456312862f0b8e167c5fd81f104de03643a586f107761c82086c10704c20dcc1bb810b0219044e18f870e821b1e543c982d3063a1daa085c0ab01f20c7c3c641078c4a18bc2e3859f17f607c43a5870d04de036411d86f10e42071c071879681ff000c39a40ef8c4a18bc57c859f0c26303c06c823b0e7e086438f872d03221cf40e58cb30dc9037e06f8ac106e618942e380eb0006212a06fc0ef01be0b24070802781fe0a3428c8625038e06ec0e285c718a22fec3cc874b0f2e1bc42c5802681ff1e6c5fd8b0f0156171c3d787ad0bf60bc417f40ef81be03bc07d8ac101fb0dcc31285c701d503ee2d3879b0f5202ac16987ad065a1dca077c00301c2212a076c40516dd038600185a70e81037e1bb86250b8e037c07080eb97f61d6a070c0df01730ddc05c862481bf000c39780030a861d0205cc5c717f61c34329879a800b001405c40d585b2150a05fc4210d5102f60de84f5198102ee0dd814081572fec2e38625066206c2046c4c3037a139203cc1bd0c8901ae0b981bd027d014e2058053065d019e1e587f280a30b541658684808b18e434840438c4a18bc2e3859f01b2342200ecca10d1d0046193870c8007000c01082610c5e167c008871f0086036400e87588087000c01083630e3e03141d18704803b03140084015848a0bb2008c00300420d8c3858ca10d0d000e00e8327003a00540018043008a02ac18c80110f561e7c216877f00a234d2008c01d002a011418c80ab0086000c008805d085a019c07c80510ca1019e3bc80bb0dd901763d080bb0df50116008805d008a1d443cf82190bd901163a4839d0bfe17dc07c83728087004400e80150e26009405583190dc602ec387402586320092001c015002208c400e836f00860c6401280030ea2086402280bd079a1ba41c0877e808b007402180030ea2004418c8025011a08c41b780ed0b35000e008801d00860c640128003002200740218319004a023400a823106de019c2cd86e9064a01e43a2874f05a6348200ac3bd002301ac02e80150f0e0d8c008804519420dcc34786810c4a095c10682db02ea328468e404586c609842248ca10c4a2d24345401180ba00543c380110e2a1c4c38286790416098410682270c4a171c57c82db147a15642ad817502f21c2425e84230e06066c65380e1032e10bc0f980fa802b017400e80430f0e0d8c05f8015008a06bc3118625193a199c2e380ef0cfe1a0461c8171032d02fe02187130e0a1c0c0b88ca70e2d02f6055854f042a0234610840b0576123424b843d0a36079418980de817717442de40ab82ea03dc6468c7d03ae004c048813b0485019e06284e1011a308415d819f033624442cd81e502f205dc070865701760c4c12f405d86320072022c375064a142201ac7530f5e0ad43d0402b8b02323a012c0f90e0633e41a5401d8e16009400e802b0007000c18f82fd0296035469684ed06e60aac3128cfb0f05000e01a804500ce000c69683730c4a171c208877f056e1e0c1238778800708542a78c6f099e05d45ec8bf718fa08ac02e800280cf081c033828d0c4a171c208877f02161d1a033c8f50f5a1d545778782808b00d410382150a9e110c0c08bd5099e118c1bc8ca9015634b41b980670c4a05d41158c7d008a2fdc08285c70366187c69984ed166e018c15582c105c2065a055c21517aa0604267846306f232a401a8207039a02fc033c3730c5e167c04c4035840e08542c1823f013e03e41b986250c5e171c2cf84110efe08cc3a3402b817a1d62012c01d004a00d4015405f8c621df201acb77006a23d4033402b804a00745bb802b0e861d3c14980eb0e8d00ae01a831f1a5a32841b9802b0c460a4c3338765056a1d72015c02b01d61d7c062868a80571d5c0628684804b00ac118801d042a153c1b780ab0b3603f407f8c6f008a009402f81051796302a02fc17518fa08ac0d9861f09da2f9400982ab0256045437e4025842a153c63784cf02ea2f645fb804518fa08ac17b805f18162cdc29b805d09da0c744228311055600943b940ff8b4e1d5207ec21900cd02ae015801d01da1d245d180ab01fa1e94038877e81fb03f413083770f3a0b3c3bc40fd8c4a18bc2e3859f082217642de86ec81db1e3403cc2190382040c1c080f904ca1dd2015c01d005601e4076836506e618942e38411045605d410a836f01fa03142cd87570aca0d7421b8ce901fd03f6115805f002103b607687a880f30074015830b01da0d9465080ef00f2329c062874281df1d84062868c81db1d94062836a805700ac3ac40eb859e068a06dc4690afa0e4c69e40d5842a162c26b8563067215842a4890d097502fe28a8c0a817b08543e04035845e15ec26b84ab03d2132c19b85770cae0ec40cd402b8afe074a00ec70b00561e3c01a80bd01aa036c00e842d040e189431785c715f2167c6998bdf0ab6018c25e84230a4202640cd80bf0f05) (q (ReplayFast.packedGroup 6 0xc943c5802300f200943b885bf0d05009603c82d301e61122011c011008e0d6c012857f0dea137403c81af08fa008c00c830507f21da2012c079014e02f41698045004a037c5668092804b171c2e786250cca0dd41b28024808b00440238079014e02f4169801901b20ddc31285c701be188c3338045187202ec04882b901b5037e1b2819681b701e405380bd008a110431c867a817b1a2c3d4809985aa143a048c079014e024405e82d307ca0ab43d780990d1d029e0538682812301e4008804700060064108835b082a321404880d914da19dc6988ca081b31eb41b286390d19032e0998728817b34c437d825b0dd502ee31c867e81730b4c1b18c75017902d61688c9a80bf0b6464d40478e161e1402f8047016a02e405d85bb040902ee023805f016a02e405588da8173000c05c87fd0bcd02e6001873e808f011c05c80ff017602ac0088d41065a1dfc168828a817701e434340b9816a017c00180b9017602ac46c40bb87b602d205cc3db0e7502d605a805f865a011e00180b90c2202ec05c804700f2000c02f867c8173011c03c801101721a0c0658d4110520a2a065c0030d061cc414580ab05b21e9205cc0b901770b5414540b9808e02d603c80030cfa02ac34640a78ee61db404cc3650c71024e12d868e808f011c18f8786812319f422b8740808f01e4001836304c218942e38ca1008d022e3e28260810f04b4687827480f30314008406b816e01ac3d080790e9901ae05b806b0a821d4a039c73d0f2e1e7c02187aa804f0d94013407184361ca2025c7a70f2a1cec021c2a904c100c63cb83ad0e6d00ae39f8c410e79009e10e83b8804b1ea430987ae80271cbc3ad8b0f0ec500463ac836f01961c2c0088013004a1dd41d9871e804b1c2c07f8025023a08fc03980f90e9208640dd8102804b03fc05a81cd01da043401285fb0b8e10441968766804b04340f8826f0ed21d2412e86ee8027041c008c02b000602e41708013004a009c38086ff0436004438980ab069a1c3419f87148023000c38080870e2a2c3c008402781fe0b840018043004e0cfc07d8d4b01b21ca43938319075a1c8a013c04b0062009c05581c70bf60a5c390404b85c2110c2be811f0b060dfc0ed8ca3014e0c3a021c523010e0c9c018c0270bf618940f880d904c2037a013c1ff0b8e036c5798bfb0e421e6410d80430bc10096077801381720b8401580030122024c013846900e2022c00987010e261c5405583ad0e1a1c3c379802480270b84234808b00e203fc01885fb0b8e2be45fd86bb0026086405d878e80630b840388469011603fc00180f503e200c4328801386b2171c57c8b6f00c601dc0f582f30096004c1a182be80ef1d4458487528063194406d823a804f0734049809101c2352c170800303e202640138359022601dc179801305f60a1c128843f00620fcc0748b8b1921044e47a8cbd0ea1009e1708026813309bc0f881ff05e2044c68b809902921bf2089c75302921bea06dc5c718a22fec3cc40b981b603fc0ff80b901f60c9c6a5810b847608e40e3811881c71cec3a084e30e3d036e38580030e6a036c2fd85ff0b8e17dc5fd810b0f09036e06d80e300061cd41a7878c81c7064407185fb15f21e2c309878e81c7000c39a81f104de1d2407186ee81b707343c8821d0f7d022e221857d094901c62c082e108d2022c27d83f480570dbc01580ca80bf02ac36e4043830e0502015c75900be00ac38f83b30e1500ae038805f00561c74384804301b217ec212806301f60d1c1ba405f80e2017c08980db023b08943ba411796de171c2fd87350f1a045665f8790822701c4015832701690436165877481db0dd40768624816b073400183730c4a18bc2e3859f016a04342088774821b1c5c65f871281db171c20886530f0502d638084110e6501c602f802b00e203b4170833f01fe02d4085c37301f70c6407c40b58c4a18bc2cf8cf7016a08ea076c00300be01c417080ed0b8e17ec312837301eb10c40f8873481df07341d1871e816b3144394407180be0b840e68c9f01d9017e02f875880cf0c643ae405f80ce02d40388711021e017a038c00301f607ec03887090dfe0b3c10d80dc816b019c01580b50e221df420885c70c4a098418c879c816b000c07d80710e120b3c1bb86250c5e171c57c859f01ea07c438a87030b4e06740928d3b0e2501c6038877480cf1e2c033802b01fe07ec077862f016a167c1db86fe81df0dcc1bb8435062a03e205ac62f0b3e036411d81c7064e1c9a033c02b00ce03bc05a8325086902d603380b501df0c943b640b586ee019c05a862f0b3e08ec0e38327064a1dba05ac00301de1c02033c06d06ee18bc2cf8271016a000c39d871103e209bc3a786f70ca603dc3d48caf02d618ac03340b586ee18bc2cf862515f2043430980ef021608ec1b181cd038e02d2086c62f0b3e000c3808327069e1c4a085c3770c5e167c31285e50b8e07f412d8c0f1a4608ec0ea821901de09bc0e38af303120514211810b064e1eac3a886f902c6045a085c0990f5e1bf43d6824303be2d6a077c00301de038205dc1ff02e602ea083c78b0eea01c438540df8e461c9c1c48718817302e429f80b70f0902e610d871e816b1e1c3c785010f1900ae001802b0e5e1d6c07580ab0b8e1d84312831f04c21d72015c0b901be041c085810d04c2) (ReplayFast.packedGroup 6 0xea017c325001d00ae0358792803b0c7407c8370802b003c05583250f09004e0188798801f1da43c680c5001e0044009836f002a00742ce802b0f160b4c01783770c4a18bc321859f04261cbc1ce872c805f1d8c2e487528057021420a803315350056007801500260074015878f09821d641e9874880570dbc2ce8011010a2da407c802b05a60dc43128af9161201743b1402b8f4e0eb43ce401d801e00540088013026a0dbc10b83410c3600dc172802f003a0f84015839f06a2103446a83c4805710543748aaa803b1d3c3af80af007d003e00a8011002601d439a8015018a004c00784c10eb20eb41e982f90f0d003e0088015002601d43c78217088a15f40078044802703143c68013003a00f438f82610c5e167c1e38758803b004c00e802b06ee0b4c3af87a7021e0d3439d402b8c4a2be4015872f16121d8a015c62f0b3e014438f8b390e7d007600e8013007e189431785c70b3e00ac397875f11821d0c05c806680570e74015872c807f01b41bb402b83fe042a00ec0130eb207fc00e871f0e76086c16980dc803b071c0ff80150022007458584bd007e03e41b983b90c4e043c2d68b28803b071c01b8d20802700541b7801300421c7c02982610c5e167c31285c70022247c00e4013802a00ac00987590e6a1e3c478834c8057004410b84450afa15c41ca8a4b066e0d6c1cc8063021a0ddc31285c716de2302009c0150022004c010871f013e0984312862f0b8e247c2cf801d8ec607fc5b7807900c6092c37d4013802a08b4008809d06de0124009844700fe0b84023824f12e62cec0f580ad054215e42ba85d50fc9004e00e87630e5e004c1d68066803b0074165811b0e660d343c0401d83fe0ddc31286290c5e171c57c85ef0b3e2bcc061801f00a21c7c33787330e7e00ac10d807900d2152c2e18bdf0e6e08dc15782a7063214ac39c801d06c60bbc19a40518c5e167c3128af9161201c465e40498afa04245b4832e802b1da406280490f5a015402480150f520b4c008876506ee18bc2cf85bd073a1bf40428754809303143c68365002a015402482d307c20dc4312862f15f2167c028808701360042028c36506e218bc2cf86230cce020402a836f0b3600440288743197e0aac28c83970e5a1f1c0a186e880a304d430d8085014d0126024875f171e1e9a024c36500220dcc317859f0ebe0c2c65f808f0e75005606280490f5a012400a80550eca016c088834d0195012602a807b00a2210c02488a480a30d940ff8098802b024c3d6805500220dbc2cd80d70126014410b83770c4a18a431785c70b5e167c05888a7112a12242118b270ac20d6c25e88b11142005401e40b183fe044411c40a785ca10545704093802201541b7859b01ae024c053871f098e1e92053c2cb024502663d2876108aa1c9a049c05500f70d941b9862f0b3e188c333809300f60e5c01080e281271d7c026871a80ab01543b4405b8e8202641b1802080ab03140088055026a016c223807f05c2011c45a8c4b167602b40ee83490162098a02dc01100aa07341b986230c4a199c2e3805b0126029c3d589770e79029e00881cd06e6024c31280a70f5e25dc3a040a7839a0dcc04981cd06e61894008810d0137026c3b189770e5d026e3658b8f09da1cfc60580e4812718bc2cf862515f2021c3d680918ec21fac3d5408796121ebc65f876280b7057410f806316de203202ac0c500220154170807f088e011c59d829f010e0dbc02d8596810f0b84223809080b701541708011088e011c6018217060a2f5202ac05b0022024c06281cd010e230c46d8861059601541ba4087839a021c04cc7650f5e04441ee4093818a016c3c68011039a0dcc317859f010e226c2de880b132e2192043c3730c46199c38f8223172a008442c884b0596349202dc01106de016c223807f05c2011c0628b3b053e021c2cb80918666353a043c01100b601fc17080ad088e011c59d82a10136300c10b8bb517a9016e02d80c5010e230c0e6820305960dd4312862f0b3e225c088823718a2236a043c1cd06e618943178af90b3e2c2403d889880b7004422280c500b6230c0e683730c5e167c03d889280b7004410b81cd04060b2c1ba86230c4a18bc2e3859f0186030403181550262016c44b8111046e06140ec854d11b9016e0e683750c5e167c02d889b00f7044465e405b839a0dd4317859f197e1d6201dc217088a047c2be85710ac212942548337074e11942048ca9072230cc25781e70ae900962238605007601fc60240018aa208bc012895f00b6098c211844b02fa000457d4079843608d202cc30905cd01460d48128808f0b841ea40458afa054201dc24f01d1009603d81aa80470b443e9401180221c2a00ec03b05110046023832500f2008c008809301fe00746a0878f09820164343401d802201e4011801d0ed2161c1b7808914de01440df401d8ed2000c03c80450126007401280910d1e0b5404c40258022008c03c8047042216446a0835b0482022453780510ac6197c51d83050932021a00ec093000601e402280a7004a0d9400e80919612024433140a780f2008c0088003042216446a08c37011229bc0288a3301a611c433b40998d1e143c3d740938f1a0c9c0234091847a17dc06f816f06e901163a08731013219f2012c7410f5e1bf42608b0907ce072461a4023808e)))) (q (q (ReplayFast.packedGroup 6 0x171c2cf8203007e1fa45fd82b500c60c04008818d18a2108c02b85eb10e1009e00e802f06ca0dcc31285c717f6080c0058011009600ec10e802718ca00cc0e2845d19ae203a025c00b00220d941b98625041e190c3cc403b805e0d9407e402f803a00ac01f802f0116098444387cf11c500be005802b002200fc107808b04c21f2c471401d80760d8c1b986250b8e00740058011042e04d4227802e809308440158011026a13dc585844f194630cc2b68bcb02fe13a2023c1fb17a5007600e803e808719cc3a3401d803a0d941b986250b8e01f404586730eed0076015803f003a0d8c1b986250b8e00f201fc0110002053201cc365043a14d2011c02b06de0562007c02b0002003c35f401d8056022c36d400f805600046888895016a1fa2005c0010e3e00e4008814d0016003c111824700460074223803f041e1e340bd87b10b2618f40f3815500c60f242e285c70cce189415a83030e8900fe0248758803b00741118011029a091c1b18327007d008e01c800b001e088c008814d048e1a3401186810f620bd433f40238022088c1e1401d844600440a68247001200740118447008e010c10785930482079c0aa80630a8a0f22021c363009209846528625056a010a024c2230bd9011e2ab8011083a01ca011c223048e0d8c13086230c4a18bc333859f056a2ce401f80430f62008c3a34043808e24943a1403f80461dfa00ec14d06c61a241308043194a189433e82b50426246433f400f801600ac00e879b064e00ac008814d0f5a0eb40078260803b00440a6802b04c2010c007c625123e1d02005c0110012053401c803f0016088c1b1802b048e0074457800f0c46199c01a87b10b6e1d8a00ec3630056057c6a085b70ec1002e008803f0446053401c8247003a002c1938223048e00ac3bf815f0ce6346c39e400b8072004401f8223029a091c00e804904c2188c33382b500162dd43c08753163e1ec43b1400b80220024015836f00961ec42c9800b0ea5012e0258733163e1cba025c6250c5e171c2cf8cc901d5012601c8011007e088c0a68247003a00ac3bf815f00de2c7c10b86230ec2199c2c88615058900760a6868f0d1a2dd426a858b0cfa1a2400e8394808f1cbc021875a80731e2c01c871f09b600fe0158790807b13443c140398d4200dc02686d0806f00ac36b403189a221b2015c00100562d02017c2030186018c0aa402b80020044018802907d200c40158011005e02fc004878706c60dd43128d4d10c600ae017836f005615fc01b847e805700e4008814d04c2189401585c700620044107864309a21e02015c011041e3374015814c807300c40178011041e05341b18cdd035e00f41ba86250c4e2be42d6803900ee00fc1d6808d01721e641928770807f190c3d54039802205341b18031005e06bc1ba86290b5e18941078cdd007a00ac0d08039082e335c07b8602807300c40088039041e33740a68183045200fc22e846d0ade011c02486431119012616c83ad090e1f82023ccf3198622f4022c135041e17ac0f08094807f04d41c1403d8f4e0eb43d2403b829a0042018c0310afe00e6114863d002100de2bf80d7002100c638f80110f1e00c400080090f0e0d8c107803705b20a441ba84230c4a171c57c83c917be018c25e803919ba1cd419181570f1a1bbc078874880730eb4021878d064e1e1201bc00100121e1c1b18031005e0fbc1ba8625006e247c39d403783060eb402583270f4900c60008686805f0184008402b8d1e0eb4346402587a206da005cccd001500861f886de803b12f41fd401783ba34ba00ac059115613d443b4001818a0002009c8d3161e217a007c2610f4100063ac8011002604d4000800f0c361e3c00a8785161e1cd410981f7009e190c3a480170ddd003e0ff800f0026000400e87750f16355418f80f8803b0004196878f007207fc008800101ce348c3c8400f8022004c000801d001e1d6200ec44700fe0b8401280851972101c1fe80ac801f004c000832d001d005e2fd8138801f0044000830d039a003c1ba8625002a005c32182130e6a2c3c019821d0f35005e0088001029e1e3a00ac3270001004e00a80130eb200040088017077e00741b180210f1e0c9c39a8b0f0f090076000871f076a0cb421540178002005c1b180f900421c7c39a821b0a7e02dc18b8784802f07fc38f878b02a6196200ac0010022004c2c08015088e18141708c03012e178a00ac001063e1c7c19680f90eb2003c1da401381de1d62007c77505961da2000c0c50f1a1d640078011002a000439a821300261d241ce85fb0c861e3a009c213026a04dc00b854702cd00060078011002a004c00087348027003c0088015002623d40e683d70e91004e0478734801f003c01780ab0eb5003e00a836f038e02ac00e8031001e1674009802f0f3208043a54013802202145b4866d00b9003e00a8031003a02ac0c1800f006e0c9418e8013005500de379832500261e4a018c01d0156003c192879b171e1e6200ec037002a00440078031026a186c3c581530156007400a8011001e0d04317859f073a0c943a540378022005409a861b030600dc01d8775039a0e6c317859f022900ee055800f0f521e542e583150f3900de008801502ba018c08b4015802a1e32019c2030c4a18043174015818a00543ac871f0676008439a403185c6) (q (ReplayFast.packedGroup 6 0x15c22f803b807e0252007c00f012e00ec02389f0812f27bc0208a88810f01640408051810e09a41c2805080ef0204129405780ee286401c8ad080ab015402b804700822af204acad90072286a049c3cb0001005628d801500f102464f089dd008a278a01bc8dd1136071c4324005806e0012014c0290009023e1aa800480330064002408d86d20012045c2550009021e2ef8004810b0d5c00240818642001203fc58f000901f62c2800480f70b7c002407980f201ec5108045144d01ee025804715bd01e65648a0f00722b1203bc03f0086288203ac669007901ce1be800480031054000840c80e32a5c4fc803900822a6c69c8a9280df00ec4ef4025882a0004012406d984a00f2035c619179d009602e8025081901a6064800480bb10540008b1480b30c6c002403d80ba00f2008c367043a2bd463b400180020ea4201803300222cbc007c00f151500f602c8ac680670dec002401187fe0e1420084030fe5003e4f9803d151d00061ff8001070a00cc1d483ff00020044201800e8067177c008400f86fa0172000c2c907560ea41d2806900d6000416080d100c601b4007897a8003100c019800100db031c035c40300921a1a034c0050806012406383a5074e1b541be8bec80cf2b1c511804b15c101960338065008e01145004067954627fc0258aaa80cb27ec01c8aa480c3297c0238a5a80bf00f452e405d80ba00ec0208a1080bb286c0238abe809b01345678a1f007a2b0a026c04d15760104506404d808e0132010c0210fad016e5568a0300822aa202cca23007a2b4a02bca0f0076286202acac515a200f4510404d942e00ec50f402180420134278888a80a70ca40024051800e0962027ca2515ba010456a404d89ea0082007c429001d012e141876880930b5c3b4404785021da2022c27f0ed1010e13e8768808309ec3b4403f84f21da201ec2770ed100ee139876880730a143b44037853200da015c02b000900de1908b4c806b071c351402f947200bc0528a30803b00743b44033859a1da2018c0030d9d007e00f84f509e2179c448402f814602844e9401d803a27f44fd827b154100ae10a80298b1e292a009c01304b1006e14e801b0ed1009e1958004804730940ca402191d22394444401f839e147200ecaa3154e09dc4ff401b80360f14126824880370f1400d828104e6285200dca0b04f62ae200cc61917820da2009c3a9075e12a2000c0010ef5004600088d6801f0004416400b8002031c3c4400990a21eaa002c0010f11000e1ef8020800300140008003001600a45a0400580020024005801116820d4c00d80050e7d0026004801d002500260098005001e0024290884e8013003c0048005004d0026009800f0012001435286ad0f860b4c19286a68027001439f80090026003c0058011041e00fc00c801f089e2c34031800504c2189439e85c70a2e091a00fc005002600fc007801f04c1004e0028013005600c401f8363002200240028023084e0dd40178624805700143544013807e0d8c0088009000a00ac358886900be004a018c86701aa214a017c5c700220014011884b01aa27a442d401380561ac4435885513d2008c42e40098012004c00ec01b0021004e004800f000a02fc00e8013004f0354425401d8012003c00287c30d490026007836506e6188c33380050016004401f8009056a0074013873f00921cb2013c03f000a007e3118667056a18942e3867d0e7e1ccc39680a914ea074462f873c803b003c1b285b5000a212a007c02b10ca0016000801d000a003c0158011007e002413086230cce009c01f82610c46199c00f82b50c4a00bc1d68c510a320c9c439402f807e09843118667003e0ad4317859f10ea32fc193888c803f00fc13086230cce0044004802b003e009e00d8034803f00fc130862f0b3e007c1d683270056223c0f888aa803f00ac45681f11121006e005814d041e1f2c130400f801e002c115800500560dbc008803f041e12b410182610c4a171c32187e900c617ac00f868f0ce6006c3c0401f801617ac11584ad00560dbc3708555003701141618100801f0074193800f06ca16d40078005007e0984312862f0b3e006c1d680908037001444c400f803a0c9c002803f04c218bc2cf86250056003c45587df11d5003e015803f075a237a002c00f000a006c0058011007e098431186250cce171c15a87e900c617ac22780430cfd006e00e800f000a002c008803f0036098433986230c4a199c2e382b50fd2018c0ae802310f600e4018401b807e0d941b986230c5e199c2cf82b5008e1aca002c00b001e0074008803f042e04d413086250b8e1fa4031801b0016004401f82610c4a171c3f4806302ba34dc059801f00560dbc0138065000a0c9c2cd40058022008c005821703420d6c1b78563164e1334093810503160ba45308a790082033c002402786ca16d435c400f803a009c005802b002200fc1b182610c4a18bc2e3859f0fd2018c00785eb089e00f4348400f80161fa4031815d0056008c00781f110fa27a435b402780160074008803f042e04d413086250b8e1fa40318027003717ac25681e1083610e400d8391020a12d406681b6804f002c008803f04c218942e387e900c605741b1802b0046003c01b84d1119a0b6469d8327119d0076005802b003a009c017836506e6188c312862f0cce) (ReplayFast.packedGroup 4 0x127c03c81b70846069c4bd888c8023016404080731a3201d2002c027010a02240418635005200ac25e86c1184e328c134801b00be2e7400e8bab095e015400b81a711020fec423400380b20204029800b006601a40398011000a0054623808b0005005600f801a800b001404a400380a601dc02c83a10f0e148c0db8079002a13c40b0800311ea250a00fcb4d0075004602380730016014c02c801f0c6a004469c8c470831004603980330022014c5498ae5008228aa008c053010200cc039803b007a344c677802d184a066c02c80690f0e148c355844d005e149c00880368047014c02c80871a72311c03c401183fe004200fc047006a01ec2918059010233f45e5805304ce116c25e800b00e61e1c01e8c250d8211dc20f802307d6005c00f805b95b62b9c0208a2c803f148c00f8030806b014c0408059008e01ec2918d41005200ac03f81dd03b6328c1338bcb001606d401e852319462f2c13386c108ee33bc01a805b005e00c201ac47719de1b044e8852308b2070401a404780f6014c02c807d00e1011602380451451017e0378a5900be2782037c06f0082011c52b405780ae2b7c513804115ad0186039803a80970244030804b0072296204acd39007901be03789dc8077026404a803b008228a204ccae115a6010c511409788f2))) (q (ReplayFast.packedGroup 3 0x33bc418400580ba024c0464001879e0002001c0530066002c0028003004e1b4a002c0070102001404e807313a2003c6778012800f000c0138059010e01cc003806b00320194025851b00f2069c43f400780b234e2002c059001601cc008800d0106111c0028087011e2f0469c82b0800b002c008800d0106111c00380590102000c0398787000a009c00b8015001201b40cd4017804e2ed422d8cfd0036176c5ce4015809a344c00b401180b20204001800b00e61e1c002802700c6004400a8bc3184a1b0424f819b1752002400bc04f002e010c01f8a1e802f285c01c8ace802b009c00d804b00ca0e841368ba907b2) (q (ReplayFast.packedGroup 2 0x1e40288056800b01640298081000e014400180590102014c039800b006600140038067074206dc01380510096019400680090a520114565400d834e014403240098d6a01244444007800a01643c3803300e6014c04b40058066002c03980530006009c0408059004a000400280310042012401e8d131a32) (ReplayFast.packedGroup 1 0x660004276802300a600cc0018027000201740304001806601cc0298003004e020402c8005000e000402d40078066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19895 : (runProg 6 (evenMask 217) (s19895,get4 s19895 0) p19895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h46 h64 h76 h79 h80 h88 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R (R (R (R Z4222 u15 15) u39 39) u79 79) u103 103)
  have u33 := (R (R (R (R Z4223 u15 15) u39 39) u79 79) u103 103)
  have u97 := (R (R (R (R Z4224 u15 15) u39 39) u79 79) u103 103)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s19895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5390 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1504 29),(R (R Z6833 u68 68) u92 92),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2669,Z3619⟩,⟨⟨Z292,Z5690,Z292,Z292⟩,⟨Z1831,(R (R (R Z7635 u24 24) u88 88) u92 92),Z1831,Z1831⟩,Z2846,(R (R Z4773 u15 15) u79 79)⟩,⟨⟨Z972,(R Z6008 u68 68),Z972,Z972⟩,(R (R Z2157 u44 44) u46 46),Z3031,(R (R Z5209 u15 15) u79 79)⟩,⟨⟨(R Z1304 u81 81),(R (R Z6488 u24 24) u88 88),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u49 Z2490 49),Z3295,(R (R Z5283 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1566 29),(R Z6861 u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2731,Z3756⟩,⟨⟨Z357,Z5737,Z357,Z357⟩,⟨(R u109 Z1906 109),(R Z7688 u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2888 u88 88),(R (R Z4818 u39 39) u103 103)⟩,⟨⟨Z1009,(R (R (R Z6188 u24 24) u74 74) u88 88),Z1009,Z1009⟩,(R u108 (R u76 Z2281 76) 108),Z3051,(R (R Z5228 u15 15) u79 79)⟩,⟨⟨Z1360,Z6560,Z1360,Z1360⟩,(R u49 Z2530 49),Z3319,(R (R Z5301 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5531,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R (R Z7117 u24 24) u64 64) u88 88),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z2773,Z3827⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R Z5792 u39 39) u103 103),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1973,Z7742,Z1973,Z1973⟩,Z2959,Z4859⟩,⟨⟨Z1105,(R Z6288 u75 75),Z1105,Z1105⟩,(R u109 Z2318 109),Z3089,(R (R Z5246 u15 15) u79 79)⟩,⟨⟨Z1420,(R Z6672 u64 64),Z1420,Z1420⟩,(R u49 Z2587 49),Z3384,Z5330⟩⟩,⟨⟨⟨Z244,(R (R Z5629 u39 39) u103 103),Z244,Z244⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7376 u64 64) u75 75),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2815,Z3877⟩,⟨⟨Z924,Z5850,Z924,Z924⟩,⟨Z2072,(R Z7807 u64 64),Z2072,Z2072⟩,Z2991,Z4903⟩,⟨⟨(R Z1172 u24 24),(R (R (R Z6452 u24 24) u88 88) u92 92),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2382,Z3206,(R (R Z5265 u15 15) u79 79)⟩,⟨⟨(R u93 Z1487 93),(R (R Z6771 u68 68) u75 75),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2645,Z3503,Z5361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5395 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1509 29),(R Z6840 u68 68),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2673,Z3639⟩,⟨⟨(R Z297 u78 78),Z5702,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1844 u44 44),(R (R Z7643 u24 24) u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R (R Z2866 u24 24) u64 64),(R (R Z4777 u15 15) u79 79)⟩,⟨⟨(R Z984 u81 81),(R (R Z6028 u64 64) u68 68),(R Z984 u81 81),(R Z984 u81 81)⟩,Z2189,Z3037,(R (R Z5213 u15 15) u79 79)⟩,⟨⟨Z1321,(R Z6512 u92 92),Z1321,Z1321⟩,(R u113 Z2508 113),Z3300,(R (R (R (R Z5287 u15 15) u39 39) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5474,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1583 93),(R (R Z6873 u64 64) u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2749,Z3761⟩,⟨⟨Z383,Z5750,Z383,Z383⟩,⟨Z1936,(R Z7703 u92 92),Z1936,Z1936⟩,(R Z2892 u88 88),(R (R Z4830 u39 39) u103 103)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z6212 u74 74),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,(R u108 (R u76 Z2286 76) 108),Z3061,(R (R Z5233 u15 15) u79 79)⟩,⟨⟨Z1380,Z6580,Z1380,Z1380⟩,(R u113 Z2551 113),Z3328,(R (R Z5309 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5596,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1735 u33 33),(R (R Z7271 u64 64) u74 74),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2777,Z3848⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5811,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z2030,Z7757,Z2030,Z2030⟩,Z2973,(R (R Z4868 u39 39) u103 103)⟩,⟨⟨Z1127,Z6392,Z1127,Z1127⟩,(R u109 Z2322 109),(R Z3100 u92 92),(R (R (R (R Z5250 u15 15) u39 39) u79 79) u103 103)⟩,⟨⟨Z1428,Z6696,Z1428,Z1428⟩,(R u49 Z2591 49),Z3454,Z5343⟩⟩,⟨⟨⟨(R u14 Z256 14),Z5649,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7506 u24 24) u88 88),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2822,Z3881⟩,⟨⟨(R Z930 u81 81),Z5870,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z2080 u103 103),(R Z7841 u64 64),(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z2996,(R (R Z5197 u15 15) u79 79)⟩,⟨⟨(R Z1196 u88 88),(R (R Z6460 u24 24) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2411 109),(R Z3232 u64 64),(R (R (R (R Z5269 u15 15) u39 39) u79 79) u103 103)⟩,⟨⟨(R u93 Z1491 93),(R Z6809 u68 68),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2649,Z3536,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5402,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1530 93),(R (R Z6847 u64 64) u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2677,Z3649⟩,⟨⟨Z329,Z5707,Z329,Z329⟩,⟨Z1850,(R (R Z7654 u24 24) u88 88),Z1850,Z1850⟩,Z2871,(R (R Z4783 u15 15) u79 79)⟩,⟨⟨Z989,(R Z6058 u92 92),Z989,Z989⟩,(R u108 Z2223 108),Z3043,(R (R Z5218 u15 15) u79 79)⟩,⟨⟨Z1330,(R (R Z6532 u64 64) u92 92),Z1330,Z1330⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3305,(R (R (R (R Z5291 u15 15) u39 39) u79 79) u103 103)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z5498,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1606,(R Z6890 u92 92),Z1606,Z1606⟩,Z2762,Z3765⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5757,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1954,(R (R Z7722 u64 64) u92 92),Z1954,Z1954⟩,(R u113 Z2927 113),Z4837⟩,⟨⟨Z1042,(R Z6244 u75 75),Z1042,Z1042⟩,(R u45 Z2302 45),(R (R Z3077 u44 44) u64 64),(R (R Z5237 u15 15) u79 79)⟩,⟨⟨(R (R Z1407 u75 75) u92 92),Z6612,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,(R u113 Z2555 113),Z3337,Z5314⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5605,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1756,(R (R (R Z7334 u24 24) u75 75) u88 88),Z1756,Z1756⟩,Z2781,Z3860⟩,⟨⟨Z883,Z5816,Z883,Z883⟩,⟨Z2045,Z7774,Z2045,Z2045⟩,Z2982,(R (R Z4879 u39 39) u103 103)⟩,⟨⟨(R Z1143 u88 88),Z6412,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2326 109),(R u109 (R u93 Z3147 93) 109),(R (R Z5255 u15 15) u79 79)⟩,⟨⟨(R u29 Z1468 29),(R (R (R Z6719 u24 24) u68 68) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2605 113),Z3488,Z5350⟩⟩,⟨⟨⟨(R u14 Z267 14),Z5656,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1818,(R (R Z7570 u24 24) u88 88),Z1818,Z1818⟩,Z2835,Z4277⟩,⟨⟨Z941,(R (R (R Z5982 u24 24) u68 68) u88 88),Z941,Z941⟩,(R u109 Z2115 109),Z3005,(R (R Z5201 u15 15) u79 79)⟩,⟨⟨Z1254,(R (R Z6472 u24 24) u88 88),Z1254,Z1254⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3258,(R (R Z5275 u15 15) u79 79)⟩,⟨⟨(R u93 Z1495 93),(R (R (R Z6820 u24 24) u68 68) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2653,Z3581,Z5380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5415,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1554 29),(R Z6854 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2682 49),Z3708⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z5730 u39 39) u103 103),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u108 Z1858 108),(R (R Z7676 u24 24) u88 88),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2878,Z4796⟩,⟨⟨Z999,Z6118,Z999,Z999⟩,(R u108 (R u76 Z2272 76) 108),Z3047,(R (R Z5223 u15 15) u79 79)⟩,⟨⟨(R (R Z1356 u74 74) u92 92),Z6540,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,(R u49 Z2525 49),Z3314,(R (R Z5296 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5508,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6984 u92 92),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2769,Z3799⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z5764 u39 39) u103 103),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1966,Z7735,Z1966,Z1966⟩,(R u113 Z2939 113),(R (R Z4851 u39 39) u103 103)⟩,⟨⟨(R u93 Z1077 93),(R Z6272 u75 75),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2314 109),(R u108 Z3081 108),(R (R Z5241 u15 15) u79 79)⟩,⟨⟨(R (R Z1411 u75 75) u92 92),Z6660,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,Z2575,Z3355,Z5324⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5617 u39 39) u103 103),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1762 u97 97),(R Z7354 u75 75),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2785,Z3868⟩,⟨⟨Z920,(R (R Z5832 u39 39) u103 103),Z920,Z920⟩,⟨Z2050,(R Z7786 u64 64),Z2050,Z2050⟩,Z2987,Z4887⟩,⟨⟨(R Z1147 u88 88),Z6432,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2360 109),(R (R Z3181 u46 46) u64 64),(R (R (R (R Z5260 u15 15) u39 39) u79 79) u103 103)⟩,⟨⟨(R u29 (R Z1483 u13 13) 29),(R (R Z6766 u68 68) u75 75),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u113 Z2615 113),Z3495,Z5356⟩⟩,⟨⟨⟨Z283,(R (R Z5664 u39 39) u103 103),Z283,Z283⟩,⟨Z1824,(R Z7611 u64 64),Z1824,Z1824⟩,(R Z2839 u103 103),(R (R Z4769 u15 15) u79 79)⟩,⟨⟨Z968,(R Z5992 u68 68),Z968,Z968⟩,(R u109 Z2128 109),Z3018,(R (R Z5205 u15 15) u79 79)⟩,⟨⟨(R u93 Z1287 93),(R (R Z6480 u24 24) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u108 Z2478 108),Z3263,(R (R Z5279 u15 15) u79 79)⟩,⟨⟨(R u93 Z1499 93),(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2661,Z3614,Z5386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5391 u39 39) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z6837 u68 68) u92 92),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,Z2670,Z3620⟩,⟨⟨(R Z294 u78 78),Z5691,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1834,(R (R (R Z7637 u24 24) u88 88) u92 92),Z1834,Z1834⟩,Z2852,(R (R Z4774 u15 15) u79 79)⟩,⟨⟨Z979,(R Z6016 u68 68),Z979,Z979⟩,(R (R Z2159 u44 44) u46 46),Z3032,(R (R Z5210 u15 15) u79 79)⟩,⟨⟨Z1307,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1307,Z1307⟩,(R u49 (R Z2505 u33 33) 49),Z3297,(R (R Z5284 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5453,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1568 29),(R (R Z6862 u64 64) u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2734,Z3758⟩,⟨⟨Z360,Z5740,Z360,Z360⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7689 u92 92),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R Z2889 u88 88),Z4826⟩,⟨⟨Z1019,(R (R Z6192 u74 74) u92 92),Z1019,Z1019⟩,(R u108 Z2282 108),Z3052,(R (R Z5229 u15 15) u79 79)⟩,⟨⟨Z1368,Z6564,Z1368,Z1368⟩,(R u49 Z2532 49),Z3320,(R (R Z5302 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5539,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1712,(R Z7120 u92 92),Z1712,Z1712⟩,Z2774,Z3829⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R Z5793 u39 39) u103 103),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1974,Z7745,Z1974,Z1974⟩,Z2962,(R (R Z4860 u39 39) u103 103)⟩,⟨⟨Z1114,(R (R Z6354 u24 24) u88 88),Z1114,Z1114⟩,(R u109 Z2319 109),(R u108 Z3090 108),(R (R Z5247 u15 15) u79 79)⟩,⟨⟨Z1422,Z6680,Z1422,Z1422⟩,(R u49 Z2588 49),Z3427,Z5340⟩⟩,⟨⟨⟨Z247,(R (R Z5630 u39 39) u103 103),Z247,Z247⟩,⟨(R Z1789 u33 33),(R (R Z7387 u64 64) u75 75),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2817,Z3878⟩,⟨⟨Z925,Z5852,Z925,Z925⟩,⟨Z2075,Z7815,Z2075,Z2075⟩,Z2993,(R (R Z5193 u15 15) u79 79)⟩,⟨⟨Z1187,(R (R Z6454 u24 24) u88 88),Z1187,Z1187⟩,(R u45 Z2383 45),Z3207,(R (R Z5266 u15 15) u79 79)⟩,⟨⟨(R u93 Z1488 93),(R (R Z6773 u68 68) u75 75),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2646,Z3505,Z5362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5396 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6842 u68 68),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,Z2674,Z3641⟩,⟨⟨(R Z298 u78 78),Z5704,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1845,(R (R Z7644 u24 24) u88 88),Z1845,Z1845⟩,Z2867,(R (R Z4780 u15 15) u79 79)⟩,⟨⟨(R Z985 u81 81),Z6046,(R Z985 u81 81),(R Z985 u81 81)⟩,Z2209,Z3038,(R (R (R (R Z5214 u15 15) u39 39) u79 79) u103 103)⟩,⟨⟨Z1322,(R Z6520 u92 92),Z1322,Z1322⟩,(R u113 Z2511 113),Z3301,(R (R (R (R Z5288 u15 15) u39 39) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5479,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1590 93),(R (R Z6882 u64 64) u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2750,Z3762⟩,⟨⟨(R u80 Z388 80),Z5751,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1937,(R Z7706 u92 92),Z1937,Z1937⟩,Z2893,Z4831⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z6216 u74 74),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,(R u108 (R u76 Z2287 76) 108),Z3067,(R (R Z5234 u15 15) u79 79)⟩,⟨⟨Z1382,Z6592,Z1382,Z1382⟩,(R u113 Z2552 113),Z3331,(R (R Z5310 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5600 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1736 u33 33),(R (R (R Z7320 u24 24) u75 75) u88 88),(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2778,Z3854⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z5812,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨Z2041,(R Z7758 u64 64),Z2041,Z2041⟩,Z2976,Z4872⟩,⟨⟨Z1138,(R (R Z6402 u24 24) u88 88),Z1138,Z1138⟩,(R u109 Z2323 109),(R u45 (R u29 Z3115 29) 45),(R (R Z5251 u15 15) u79 79)⟩,⟨⟨Z1431,Z6704,Z1431,Z1431⟩,(R u113 Z2602 113),Z3455,Z5345⟩⟩,⟨⟨⟨(R u14 Z261 14),Z5652,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R (R Z7511 u24 24) u64 64) u88 88),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2828,Z3885⟩,⟨⟨(R Z931 u81 81),Z5872,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z2081 u103 103),(R Z7842 u64 64),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z2998,(R (R Z5198 u15 15) u79 79)⟩,⟨⟨(R Z1197 u88 88),(R (R Z6462 u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2420 109),(R Z3234 u64 64),(R (R Z5270 u15 15) u79 79)⟩,⟨⟨(R u93 Z1492 93),(R (R Z6817 u64 64) u68 68),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2650,Z3566,Z5377⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5412,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1531 93),(R Z6848 u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2678,Z3656⟩,⟨⟨Z332,(R (R Z5717 u39 39) u103 103),Z332,Z332⟩,⟨(R u108 Z1852 108),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2872,Z4784⟩,⟨⟨Z992,Z6080,Z992,Z992⟩,(R Z2241 u75 75),Z3044,(R (R Z5219 u15 15) u79 79)⟩,⟨⟨Z1342,Z6534,Z1342,Z1342⟩,Z2522,Z3308,(R (R Z5292 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,Z5503,Z88,Z88⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6958 u64 64),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2763,Z3793⟩,⟨⟨(R u14 Z465 14),Z5758,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1960,(R (R Z7731 u64 64) u92 92),Z1960,Z1960⟩,(R u113 Z2928 113),Z4838⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z6246 u24 24) u75 75) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2304 45),(R (R Z3078 u44 44) u64 64),(R (R Z5238 u15 15) u79 79)⟩,⟨⟨(R Z1408 u92 92),Z6620,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2556 113),Z3339,Z5315⟩⟩,⟨⟨⟨Z164,Z5606,Z164,Z164⟩,⟨(R Z1759 u97 97),(R (R (R Z7335 u24 24) u75 75) u88 88),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2782,Z3861⟩,⟨⟨Z894,(R (R Z5819 u39 39) u103 103),Z894,Z894⟩,⟨Z2047,(R Z7775 u64 64),Z2047,Z2047⟩,Z2983,(R (R Z4880 u39 39) u103 103)⟩,⟨⟨(R Z1144 u88 88),Z6416,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2328 109),(R u109 (R u93 Z3150 93) 109),(R (R Z5256 u15 15) u79 79)⟩,⟨⟨(R u29 Z1469 29),(R (R Z6720 u68 68) u92 92),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2612 113),Z3489,Z5351⟩⟩,⟨⟨⟨Z270,Z5660,Z270,Z270⟩,⟨Z1819,(R (R Z7572 u24 24) u88 88),Z1819,Z1819⟩,(R Z2836 u103 103),Z4573⟩,⟨⟨Z959,(R (R (R Z5984 u24 24) u68 68) u88 88),Z959,Z959⟩,(R u109 Z2116 109),Z3006,(R (R Z5202 u15 15) u79 79)⟩,⟨⟨(R u29 Z1255 29),(R (R Z6474 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3259,(R (R Z5276 u15 15) u79 79)⟩,⟨⟨(R u93 Z1496 93),(R (R (R Z6821 u24 24) u68 68) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2654,Z3585,Z5381⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5434,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1555 29),(R (R Z6855 u64 64) u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2708 113),Z3710⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5731 u39 39) u103 103),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u108 Z1861 108),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2880,Z4797⟩,⟨⟨Z1003,(R (R Z6122 u24 24) u88 88),Z1003,Z1003⟩,(R u108 (R u76 Z2275 76) 108),Z3048,(R (R Z5224 u15 15) u79 79)⟩,⟨⟨(R (R Z1357 u74 74) u92 92),Z6548,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,(R u49 Z2526 49),Z3315,(R (R Z5297 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5524 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7015 u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2770,Z3811⟩,⟨⟨(R Z536 u12 12),(R (R Z5765 u39 39) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1969,Z7738,Z1969,Z1969⟩,Z2942,Z4852⟩,⟨⟨(R u93 Z1082 93),(R Z6276 u75 75),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2315 109),Z3083,(R (R Z5243 u15 15) u79 79)⟩,⟨⟨Z1414,Z6664,Z1414,Z1414⟩,(R u49 Z2576 49),Z3357,Z5325⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5621,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1763 u97 97),(R Z7356 u75 75),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2786,Z3874⟩,⟨⟨Z921,(R (R Z5835 u39 39) u103 103),Z921,Z921⟩,⟨(R Z2053 u39 39),(R Z7796 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2988,Z4888⟩,⟨⟨Z1148,Z6436,Z1148,Z1148⟩,(R u109 Z2361 109),(R (R Z3182 u46 46) u64 64),(R (R Z5261 u15 15) u79 79)⟩,⟨⟨(R u93 Z1484 93),(R (R (R (R Z6767 u24 24) u68 68) u75 75) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2616 113),Z3496,Z5357⟩⟩,⟨⟨⟨Z285,Z5676,Z285,Z285⟩,⟨Z1825,(R Z7622 u64 64),Z1825,Z1825⟩,Z2840,(R (R Z4770 u15 15) u79 79)⟩,⟨⟨Z969,(R Z5994 u68 68),Z969,Z969⟩,(R Z2133 u97 97),Z3026,(R (R Z5206 u15 15) u79 79)⟩,⟨⟨(R u93 Z1292 93),(R (R Z6482 u24 24) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u108 (R u80 Z2479 80) 108),Z3291,(R (R Z5280 u15 15) u79 79)⟩,⟨⟨(R u29 Z1501 29),(R (R Z6829 u68 68) u92 92),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2662,Z3615,Z5387⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z5393 u39 39) u103 103),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u29 Z1507 29),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2671,Z3632⟩,⟨⟨(R Z295 u78 78),Z5694,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1837,(R (R (R Z7640 u24 24) u88 88) u92 92),Z1837,Z1837⟩,(R Z2861 u64 64),(R (R Z4775 u15 15) u79 79)⟩,⟨⟨Z980,(R Z6020 u68 68),Z980,Z980⟩,(R u108 Z2176 108),Z3034,(R (R Z5211 u15 15) u79 79)⟩,⟨⟨Z1310,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1310,Z1310⟩,(R u113 Z2506 113),Z3298,(R (R (R (R Z5285 u15 15) u39 39) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5464,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1580 93),(R Z6871 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2736,Z3759⟩,⟨⟨Z366,Z5747,Z366,Z366⟩,⟨Z1924,(R Z7691 u92 92),Z1924,Z1924⟩,(R Z2890 u88 88),Z4827⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z6194 u74 74),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,(R u108 (R u76 Z2283 76) 108),Z3054,(R (R Z5231 u15 15) u79 79)⟩,⟨⟨Z1369,(R Z6568 u64 64),Z1369,Z1369⟩,(R u113 Z2549 113),Z3323,(R (R Z5307 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5551 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1723,(R Z7151 u64 64),Z1723,Z1723⟩,Z2775,Z3830⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5798,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1975,Z7746,Z1975,Z1975⟩,Z2965,Z4864⟩,⟨⟨(R Z1117 u24 24),(R (R Z6356 u24 24) u88 88),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 Z2320 109),(R u108 Z3092 108),(R (R Z5248 u15 15) u79 79)⟩,⟨⟨Z1424,(R Z6688 u64 64),Z1424,Z1424⟩,(R u49 Z2589 49),Z3451,Z5341⟩⟩,⟨⟨⟨(R u14 Z249 14),(R (R Z5631 u39 39) u103 103),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R (R Z7501 u24 24) u88 88) u92 92),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2818,Z3879⟩,⟨⟨Z926,Z5857,Z926,Z926⟩,⟨(R Z2077 u103 103),(R Z7816 u64 64),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z2994,(R (R Z5195 u15 15) u79 79)⟩,⟨⟨Z1193,(R (R Z6456 u24 24) u88 88),Z1193,Z1193⟩,(R u45 Z2385 45),Z3208,(R (R Z5267 u15 15) u79 79)⟩,⟨⟨(R u93 Z1489 93),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2647,Z3528,Z5373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5399,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1527 93),(R Z6845 u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2675,Z3642⟩,⟨⟨(R Z299 u78 78),Z5705,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1847,(R (R Z7646 u24 24) u88 88),Z1847,Z1847⟩,Z2868,(R (R Z4781 u15 15) u79 79)⟩,⟨⟨(R Z986 u81 81),(R (R Z6054 u24 24) u88 88),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u108 Z2217 108),Z3041,(R (R Z5215 u15 15) u79 79)⟩,⟨⟨Z1323,(R Z6524 u92 92),Z1323,Z1323⟩,(R u113 Z2512 113),Z3303,(R (R (R (R Z5289 u15 15) u39 39) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5483 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1592 93),(R (R Z6883 u64 64) u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2754,Z3763⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z5752,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1940,(R Z7710 u92 92),Z1940,Z1940⟩,(R u49 Z2895 49),Z4834⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z6224 u74 74),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,(R u108 (R u76 Z2288 76) 108),(R (R Z3073 u44 44) u64 64),(R (R Z5235 u15 15) u79 79)⟩,⟨⟨Z1401,(R Z6600 u64 64),Z1401,Z1401⟩,(R u113 Z2553 113),Z3333,(R (R Z5311 u15 15) u79 79)⟩⟩,⟨⟨⟨Z160,Z5601,Z160,Z160⟩,⟨Z1749,(R Z7323 u75 75),Z1749,Z1749⟩,Z2779,Z3858⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5813,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2042,Z7770,Z2042,Z2042⟩,Z2978,Z4874⟩,⟨⟨Z1140,(R (R Z6404 u24 24) u88 88),Z1140,Z1140⟩,(R u109 Z2324 109),(R u45 (R u29 Z3121 29) 45),(R (R Z5252 u15 15) u79 79)⟩,⟨⟨(R Z1434 u12 12),(R Z6708 u64 64),(R Z1434 u12 12),(R Z1434 u12 12)⟩,(R u113 Z2603 113),Z3456,Z5347⟩⟩,⟨⟨⟨(R u14 Z262 14),Z5654,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1815 u97 97),(R Z7516 u92 92),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2831,Z3886⟩,⟨⟨(R Z932 u81 81),(R (R Z5964 u68 68) u74 74),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u45 Z2084 45),(R Z7852 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2999,(R (R Z5199 u15 15) u79 79)⟩,⟨⟨(R Z1198 u88 88),(R (R Z6464 u24 24) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R (R Z2433 u79 79) u103 103),(R Z3235 u64 64),(R (R Z5273 u15 15) u79 79)⟩,⟨⟨(R u93 Z1493 93),(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2651,Z3570,Z5378⟩⟩⟩,⟨⟨⟨⟨Z35,Z5413,Z35,Z35⟩,⟨(R u93 Z1533 93),(R Z6850 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2679,Z3689⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z5724,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u108 Z1855 108),(R (R Z7661 u24 24) u88 88),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2874,Z4787⟩,⟨⟨Z997,Z6092,Z997,Z997⟩,(R u108 Z2270 108),Z3045,(R (R Z5220 u15 15) u79 79)⟩,⟨⟨(R (R Z1354 u74 74) u92 92),Z6536,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,(R u49 Z2523 49),Z3311,(R (R Z5294 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5505,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6974 u24 24) u88 88),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2764,Z3794⟩,⟨⟨(R u14 Z466 14),Z5759,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1962,(R (R Z7732 u64 64) u92 92),Z1962,Z1962⟩,(R u113 Z2933 113),Z4846⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z6248 u24 24) u75 75) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R u45 (R Z2312 u13 13) 45) u46 46),Z3079,(R (R (R (R Z5239 u15 15) u39 39) u79 79) u103 103)⟩,⟨⟨(R (R Z1409 u75 75) u92 92),(R Z6628 u64 64),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,(R u113 Z2557 113),Z3351,Z5318⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5607,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1760 u97 97),(R (R (R Z7337 u24 24) u75 75) u88 88),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2783,Z3863⟩,⟨⟨Z906,(R (R Z5820 u39 39) u103 103),Z906,Z906⟩,⟨Z2048,Z7784,Z2048,Z2048⟩,Z2984,(R (R Z4881 u39 39) u103 103)⟩,⟨⟨(R Z1145 u88 88),Z6420,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2357 109),(R u109 (R u93 Z3151 93) 109),(R (R Z5257 u15 15) u79 79)⟩,⟨⟨(R u29 Z1474 29),(R (R (R Z6736 u24 24) u68 68) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2613 113),Z3491,Z5353⟩⟩,⟨⟨⟨Z276,Z5661,Z276,Z276⟩,⟨Z1821,(R (R (R Z7577 u24 24) u64 64) u88 88),Z1821,Z1821⟩,(R Z2837 u103 103),Z4709⟩,⟨⟨Z960,(R (R Z5988 u68 68) u92 92),Z960,Z960⟩,(R u109 Z2121 109),Z3009,(R (R Z5203 u15 15) u79 79)⟩,⟨⟨(R u93 Z1281 93),(R (R Z6476 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3260,(R (R (R (R Z5277 u15 15) u39 39) u79 79) u103 103)⟩,⟨⟨(R u93 Z1497 93),(R (R (R Z6823 u24 24) u68 68) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2659,Z3589,Z5383⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5448,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1557 29),(R Z6857 u68 68),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2714 113),Z3715⟩,⟨⟨Z353,Z5735,Z353,Z353⟩,⟨(R Z1867 u68 68),(R (R Z7680 u24 24) u88 88),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2883,Z4798⟩,⟨⟨Z1004,(R Z6180 u74 74),Z1004,Z1004⟩,(R u108 (R u76 Z2277 76) 108),Z3049,(R (R Z5226 u15 15) u79 79)⟩,⟨⟨(R Z1358 u74 74),Z6552,(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u49 Z2528 49),Z3316,(R (R Z5299 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5526,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7110 u24 24) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2771,Z3813⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5767 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1971,Z7739,Z1971,Z1971⟩,Z2946,Z4856⟩,⟨⟨(R u93 Z1083 93),(R Z6280 u75 75),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2316 109),(R u108 Z3084 108),(R (R Z5244 u15 15) u79 79)⟩,⟨⟨Z1417,Z6668,Z1417,Z1417⟩,(R u49 Z2578 49),Z3359,Z5326⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5624,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1765,(R Z7362 u75 75),Z1765,Z1765⟩,Z2787,Z3875⟩,⟨⟨Z922,(R (R Z5836 u39 39) u103 103),Z922,Z922⟩,⟨Z2068,Z7805,Z2068,Z2068⟩,Z2989,Z4901⟩,⟨⟨Z1167,Z6440,Z1167,Z1167⟩,(R u109 Z2363 109),Z3195,(R (R Z5262 u15 15) u79 79)⟩,⟨⟨(R u93 Z1485 93),(R (R Z6769 u68 68) u75 75),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2617 113),Z3498,Z5359⟩⟩,⟨⟨⟨Z286,Z5679,Z286,Z286⟩,⟨Z1828,(R (R (R Z7633 u24 24) u88 88) u92 92),Z1828,Z1828⟩,Z2841,(R (R Z4771 u15 15) u79 79)⟩,⟨⟨Z970,(R Z5996 u68 68),Z970,Z970⟩,Z2136,Z3029,(R (R Z5207 u15 15) u79 79)⟩,⟨⟨(R u93 Z1293 93),(R (R Z6484 u24 24) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u108 (R u80 Z2480 80) 108),Z3292,(R (R Z5281 u15 15) u79 79)⟩,⟨⟨(R u29 Z1502 29),(R (R Z6830 u68 68) u92 92),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2663,Z3616,Z5388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5394 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6839 u68 68),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,Z2672,Z3633⟩,⟨⟨Z296,Z5697,Z296,Z296⟩,⟨(R Z1839 u44 44),(R (R (R Z7641 u24 24) u88 88) u92 92),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R (R Z2865 u24 24) u64 64),(R (R (R (R Z4776 u15 15) u39 39) u79 79) u103 103)⟩,⟨⟨Z981,(R Z6024 u68 68),Z981,Z981⟩,(R Z2187 u74 74),Z3035,(R (R Z5212 u15 15) u79 79)⟩,⟨⟨Z1317,(R Z6496 u92 92),Z1317,Z1317⟩,(R u113 Z2507 113),Z3299,(R (R (R (R Z5286 u15 15) u39 39) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5465 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1581 93),(R Z6872 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2748,Z3760⟩,⟨⟨(R u80 Z381 80),Z5749,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1934,(R Z7697 u92 92),Z1934,Z1934⟩,(R Z2891 u88 88),Z4828⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z6196 u74 74),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u108 (R u76 Z2284 76) 108),Z3056,(R (R Z5232 u15 15) u79 79)⟩,⟨⟨Z1370,Z6572,Z1370,Z1370⟩,(R u113 Z2550 113),Z3326,(R (R Z5308 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1734 u33 33),(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2776,Z3842⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5806,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1976,(R Z7747 u64 64),Z1976,Z1976⟩,Z2970,Z4866⟩,⟨⟨(R Z1119 u24 24),(R Z6360 u92 92),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 Z2321 109),(R u108 Z3095 108),(R (R Z5249 u15 15) u79 79)⟩,⟨⟨Z1426,Z6692,Z1426,Z1426⟩,(R u49 Z2590 49),Z3452,Z5342⟩⟩,⟨⟨⟨(R u14 Z255 14),Z5648,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7504 u24 24) u88 88),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2820,Z3880⟩,⟨⟨Z927,Z5859,Z927,Z927⟩,⟨(R Z2078 u103 103),(R Z7817 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2995,(R (R Z5196 u15 15) u79 79)⟩,⟨⟨(R Z1195 u88 88),(R (R Z6458 u24 24) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u45 Z2394 45),Z3209,(R (R Z5268 u15 15) u79 79)⟩,⟨⟨(R u93 Z1490 93),(R (R (R Z6806 u24 24) u68 68) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2648,Z3531,(R (R Z5374 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5401,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1528 93),(R Z6846 u68 68),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2676,Z3644⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z5706,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u108 Z1849 108),(R (R Z7652 u24 24) u88 88),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2869,(R (R Z4782 u15 15) u79 79)⟩,⟨⟨(R Z988 u81 81),(R (R Z6056 u24 24) u88 88),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u108 Z2220 108),Z3042,(R (R Z5216 u15 15) u79 79)⟩,⟨⟨Z1327,(R Z6528 u92 92),Z1327,Z1327⟩,(R u113 Z2515 113),Z3304,(R (R (R (R Z5290 u15 15) u39 39) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5496,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1594 93),(R (R Z6889 u24 24) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2757,Z3764⟩,⟨⟨(R u1 Z408 1),(R (R Z5753 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1943,(R (R Z7711 u64 64) u92 92),Z1943,Z1943⟩,(R u113 Z2921 113),Z4836⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R Z6232 u64 64) u74 74),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,(R u108 Z2289 108),(R (R Z3075 u44 44) u64 64),(R (R Z5236 u15 15) u79 79)⟩,⟨⟨Z1404,Z6608,Z1404,Z1404⟩,(R u113 Z2554 113),Z3335,(R (R Z5312 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5604,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1755,(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),Z1755,Z1755⟩,Z2780,Z3859⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5815,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2044,Z7773,Z2044,Z2044⟩,Z2979,(R (R Z4877 u39 39) u103 103)⟩,⟨⟨(R Z1142 u88 88),(R Z6408 u92 92),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2325 109),(R u109 (R u93 Z3141 93) 109),(R (R Z5254 u15 15) u79 79)⟩,⟨⟨(R Z1437 u12 12),(R Z6712 u64 64),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u113 Z2604 113),Z3458,Z5348⟩⟩,⟨⟨⟨Z263,(R (R Z5655 u39 39) u103 103),Z263,Z263⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R (R Z7567 u24 24) u88 88) u92 92),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2834 u103 103),(R (R Z4201 u15 15) u79 79)⟩,⟨⟨(R Z933 u81 81),(R Z5980 u68 68),(R Z933 u81 81),(R Z933 u81 81)⟩,(R u45 Z2096 45),Z3000,(R (R (R (R Z5200 u15 15) u39 39) u79 79) u103 103)⟩,⟨⟨(R Z1199 u88 88),(R (R Z6470 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2435,Z3242,(R (R Z5274 u15 15) u79 79)⟩,⟨⟨(R u93 Z1494 93),(R (R (R Z6819 u24 24) u68 68) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2652,Z3572,Z5379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5414,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1535 93),(R Z6853 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2680,Z3690⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z5729 u39 39) u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1856,(R (R (R Z7666 u24 24) u64 64) u88 88),Z1856,Z1856⟩,Z2877,(R (R Z4791 u39 39) u103 103)⟩,⟨⟨Z998,(R Z6100 u64 64),Z998,Z998⟩,(R u108 Z2271 108),Z3046,(R (R Z5221 u15 15) u79 79)⟩,⟨⟨(R Z1355 u92 92),Z6538,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 Z2524 49),Z3313,(R (R Z5295 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5507,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6976 u24 24) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2768,Z3795⟩,⟨⟨(R u14 Z478 14),Z5760,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1963,Z7733,Z1963,Z1963⟩,(R u113 Z2934 113),Z4848⟩,⟨⟨(R u93 Z1076 93),(R (R Z6252 u75 75) u92 92),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2313 109),Z3080,(R (R Z5240 u15 15) u79 79)⟩,⟨⟨(R (R Z1410 u75 75) u92 92),Z6656,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,(R u113 Z2558 113),Z3352,Z5320⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5615,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1761 u97 97),(R Z7353 u75 75),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2784,Z3866⟩,⟨⟨Z907,(R (R Z5828 u39 39) u103 103),Z907,Z907⟩,⟨Z2049,Z7785,Z2049,Z2049⟩,Z2985,(R (R Z4882 u39 39) u103 103)⟩,⟨⟨Z1146,Z6428,Z1146,Z1146⟩,(R u109 Z2358 109),Z3158,(R (R Z5259 u15 15) u79 79)⟩,⟨⟨(R u29 Z1477 29),(R (R Z6737 u68 68) u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2614 113),Z3493,Z5354⟩⟩,⟨⟨⟨Z277,Z5662,Z277,Z277⟩,⟨Z1822,(R (R Z7587 u64 64) u92 92),Z1822,Z1822⟩,(R Z2838 u103 103),(R (R Z4768 u15 15) u79 79)⟩,⟨⟨Z967,(R Z5990 u68 68),Z967,Z967⟩,(R u109 Z2122 109),Z3012,(R (R Z5204 u15 15) u79 79)⟩,⟨⟨(R u93 Z1286 93),(R (R Z6478 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3261,(R (R Z5278 u15 15) u79 79)⟩,⟨⟨(R u93 Z1498 93),(R (R (R Z6827 u24 24) u68 68) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2660,Z3613,Z5385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5450,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1564 29),(R Z6860 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2719 113),Z3735⟩,⟨⟨Z354,Z5736,Z354,Z354⟩,⟨(R u109 Z1905 109),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2887,Z4811⟩,⟨⟨Z1005,(R (R (R Z6186 u24 24) u74 74) u88 88),Z1005,Z1005⟩,(R u108 (R u76 Z2278 76) 108),Z3050,(R (R (R (R Z5227 u15 15) u39 39) u79 79) u103 103)⟩,⟨⟨(R (R Z1359 u74 74) u92 92),Z6556,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,(R u49 Z2529 49),Z3318,(R (R Z5300 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5529,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u80 Z1642 80),(R (R Z7112 u24 24) u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2772,Z3823⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5785,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1972,(R Z7740 u64 64),Z1972,Z1972⟩,Z2958,Z4858⟩,⟨⟨Z1095,(R Z6284 u75 75),Z1095,Z1095⟩,(R u109 Z2317 109),(R u108 Z3086 108),(R (R Z5245 u15 15) u79 79)⟩,⟨⟨Z1418,(R Z6670 u64 64),Z1418,Z1418⟩,(R u49 Z2579 49),Z3375,Z5327⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5628 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z7371 u75 75),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z2796,Z3876⟩,⟨⟨Z923,(R (R Z5837 u39 39) u103 103),Z923,Z923⟩,⟨Z2070,Z7806,Z2070,Z2070⟩,Z2990,Z4902⟩,⟨⟨(R Z1170 u24 24),(R (R (R Z6450 u24 24) u88 88) u92 92),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z2381 u78 78),Z3205,(R (R Z5264 u15 15) u79 79)⟩,⟨⟨(R u93 Z1486 93),(R (R Z6770 u68 68) u75 75),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2628,Z3500,Z5360⟩⟩,⟨⟨⟨Z289,(R (R Z5684 u39 39) u103 103),Z289,Z289⟩,⟨Z1830,(R (R (R Z7634 u24 24) u88 88) u92 92),Z1830,Z1830⟩,Z2843,(R (R Z4772 u15 15) u79 79)⟩,⟨⟨Z971,(R Z6000 u68 68),Z971,Z971⟩,Z2156,Z3030,(R (R Z5208 u15 15) u79 79)⟩,⟨⟨(R u93 Z1299 93),(R (R Z6486 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u80 Z2481 80),Z3294,(R (R Z5282 u15 15) u79 79)⟩,⟨⟨(R u29 (R u14 Z1503 14) 29),(R (R Z6831 u68 68) u92 92),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2667,Z3618,Z5389⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19895 ok19895)
