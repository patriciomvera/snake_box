import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s24342 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 1974447) (lf 9371954881531346681884) (lf 1974447) (lf 1974447)) (node (lf 132506252353737) (lf 137999849668630) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856700463) (lf 1062968266563715094) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 900803497552822404) (lf 918839882200670272) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 516139) (lf 8855446057362144362542) (lf 516139) (lf 516139)) (node (lf 53332287348809) (lf 1099008059235991579) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798732086116386390070) (lf 8560172056890246201400) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10256777027746147745798) (lf 1144046257687216240) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1630403) (lf 8265042170506912530496) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 7969885227341442498568) (lf 8523604047) (lf 8523604047)) (node (lf 1157564759124345024) (lf 8707908146763358076998) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1466531) (lf 138548666662936) (lf 1466531) (lf 1466531)) (node (lf 8560226109437932765320) (lf 14362001486) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 8707610878401625505806) (lf 15369543845) (lf 15369543845)) (lf 3342661))) (node (node (node (lf 1597587) (lf 107212584894488) (lf 1597587) (lf 1597587)) (node (lf 31339638579237) (lf 8855301941074556616748) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995510293) (lf 1130517866820010022) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856913489) (lf 7674737337554715590692) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 774704907278172292) (lf 1144021520621748288) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362575917) (lf 105565196386356) (lf 4362575917) (lf 4362575917)) (node (lf 123709622395033) (lf 6789041405042750504968) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056427) (lf 9003074058645175894072) (lf 2056427) (lf 2056427))) (node (node (lf 3825410069) (lf 7084324427007554584600) (lf 3825410069) (lf 3825410069)) (node (lf 47834058006599) (lf 116561118134336) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345474265) (lf 9002983960264349253640) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457297) (lf 9445705857616602398800) (lf 3457297) (lf 3457297))) (node (node (lf 1368229) (lf 783712102304301084) (lf 1368229) (lf 1368229)) (node (lf 114912724082829) (lf 131955623329876) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577847527) (lf 9445669792535699652622) (lf 16577847527) (lf 16577847527)) (lf 3391829))) (node (node (node (lf 11074117765) (lf 1144000075715338268) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 9298167914032467279916) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1130538758749208632) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248952557) (lf 9076870031144286797860) (lf 17248952557) (lf 17248952557))) (node (node (lf 106505) (lf 116553870327875) (lf 106505) (lf 106505)) (node (lf 12684992669) (lf 123157382692916) (lf 12684992669) (lf 12684992669)) (node (lf 1827019) (lf 7231862342004387381256) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186634616894) (lf 9002947964452679057476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 118759605084296) (lf 7527136356769936703512) (lf 118759605084296) (lf 118759605084296)) (node (lf 44535120453641) (lf 963880277192065096) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990885) (lf 8707502790911056789516) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 9003056061838852423768) (lf 3260711) (lf 3260711))) (node (node (lf 11745468587) (lf 9371765730346996776988) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 138554572243056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145161) (lf 8560181044298291658772) (lf 16175145161) (lf 16175145161)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 918833285130903604) (lf 9597689991) (lf 9597689991)) (node (lf 35737953558553) (lf 9298023799943902789678) (lf 35737953558553) (lf 35737953558553)) (node (lf 103366625961301253300994070) (lf 1098987168514752539) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329169461) (lf 7969930279830390702118) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626131) (lf 1144030862041055299) (lf 99516339626131) (lf 99516339626131)) (node (lf 17114325175) (lf 8265042165009354391606) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 7674674271766769500168) (lf 15101305045) (lf 15101305045)) (node (lf 70927023611969) (lf 9445804930211334963268) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14899724430) (lf 9371864807339775852568) (lf 14899724430) (lf 14899724430)) (node (lf 128106595147973) (lf 116561923440716) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 8781587004781436207116) (lf 7852597349) (lf 7852597349)) (lf 3359031)) (node (node (lf 61026049777679) (lf 9298077833243826683932) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465229) (lf 1130538755527983112) (lf 5436465229) (lf 5436465229)) (node (lf 139104127639725) (lf 936849882931986454) (lf 139104127639725) (lf 139104127639725)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 16174817453) (lf 139648446742556) (lf 16174817453) (lf 16174817453)) (node (lf 131956429430984) (lf 138002668584982) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203773485231) (lf 1108015258624950294) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11476787339) (lf 107215269249088) (lf 11476787339) (lf 11476787339)) (node (lf 352283) (lf 131953073193006) (lf 352283) (lf 352283)) (node (lf 48933972287513) (lf 1153059509154873452) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310192311) (lf 7969885253729721565240) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1253401) (lf 17046986878) (lf 1253401) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 8265060184905422045248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587351) (lf 9002902895471056437256) (lf 17114587351) (lf 17114587351)) (node (lf 1157563658807279808) (lf 9076861042636729712710) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 12148121765) (lf 6641602571436743295004) (lf 12148121765) (lf 12148121765)) (node (lf 5302231115) (lf 1135030259721961550) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 9445561706144642564110) (lf 7047274567) (lf 7047274567)) (lf 3293511))) (node (node (node (lf 1409359877) (lf 10201096216) (lf 1409359877) (lf 1409359877)) (node (lf 64324987297813) (lf 8265042159511796252716) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 1130534359494672422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577380161132188991568) (lf 9445624768634053771300) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 918828892453707908) (lf 13422362691) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4094074909) (lf 918833285265195060) (lf 4094074909) (lf 4094074909)) (node (lf 1008925627771322520) (lf 6789068426640514777096) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 114852675792889672658288700) (lf 9445840952411284226104) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3825410057) (lf 94568200896536) (lf 3825410057) (lf 3825410057)) (node (lf 1035945575462789314) (lf 9298122889031309770816) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1013431976714764496) (lf 9003056017858387312648) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162391) (lf 9445777915210640457808) (lf 3162391) (lf 3162391))) (node (node (lf 1908903) (lf 7084360458003596869660) (lf 1908903) (lf 1908903)) (node (lf 121510062301381) (lf 8855446079352376918102) (lf 121510062301381) (lf 121510062301381)) (node (lf 15503777959) (lf 8707908115977032499214) (lf 15503777959) (lf 15503777959)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 954857684640227372) (lf 13221798021) (lf 13221798021)) (node (lf 34638307581975) (lf 139649520484396) (lf 34638307581975) (lf 34638307581975)) (node (lf 8117540287063797563540) (lf 1130517868833275972) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175145169) (lf 7305793449980110340134) (lf 16175145169) (lf 16175145169))) (node (node (lf 1225023080049508360) (lf 131948912164931) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 4362592311) (lf 9372026952319524274228) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 8707601867903835865096) (lf 2056395) (lf 2056395)) (node (lf 141304358953151) (lf 8707836088069808390212) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1946329101) (lf 8265006119719660945432) (lf 1946329101) (lf 1946329101)) (node (lf 48933703852101) (lf 117661166649416) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990887) (lf 7231871351402665394188) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 9076870059731589120088) (lf 3391789) (lf 3391789))) (node (node (lf 24741897609229) (lf 8265006121918684200988) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 1130484879457419272) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 8560226080294565445652) (lf 15906726091) (lf 15906726091)) (lf 3490145))) (node (node (node (lf 13355835527) (lf 1008905279020490804) (lf 13355835527) (lf 13355835527)) (node (lf 1405158271937314840) (lf 112161863598126) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 122610110881991) (lf 1071971068778758224) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576213) (lf 9076734924254977064998) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525703317) (lf 1080987068958376032) (lf 117108525703317) (lf 117108525703317)) (node (lf 1581121) (lf 12214452278) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 9002839845076273135624) (lf 14832804045) (lf 14832804045)) (node (lf 70926084087873) (lf 8560226107782356140102) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 794653) (lf 10201186328) (lf 794653) (lf 794653)) (node (lf 119310502125705) (lf 117661435084876) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564549) (lf 8707836057283482812428) (lf 7852564549) (lf 7852564549)) (lf 3309881)) (node (node (lf 11745452175) (lf 1008892084881047580) (lf 11745452175) (lf 11745452175)) (node (lf 7583965263) (lf 1130531059214909452) (lf 7583965263) (lf 7583965263)) (node (lf 139104127590605) (lf 972885277557686294) (lf 139104127590605) (lf 139104127590605)) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 3691421747) (lf 8264952087519248678956) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 138004682096662) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 7231871364596804927524) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5167620109) (lf 12886237248) (lf 5167620109) (lf 5167620109)) (node (lf 2056381) (lf 9372080992216517935150) (lf 2056381) (lf 2056381)) (node (lf 123709622509781) (lf 1153056753127964699) (lf 123709622509781) (lf 123709622509781)) (node (lf 1112522164304265398) (lf 7969930289725995352120) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48929945346069) (lf 1144052856904466556) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377247941) (lf 9371864829330008408128) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510288977) (lf 8560226073697495678984) (lf 6510288977) (lf 6510288977)) (node (lf 3547567) (lf 9076897071433748742214) (lf 3547567) (lf 3547567))) (node (node (lf 10846928735012479320070) (lf 774704903049543708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 1144046255204073550) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 9445615749340171108366) (lf 7449927719) (lf 7449927719)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 878307490923020316) (lf 2483200005) (lf 2483200005)) (node (lf 134702322573461) (lf 112161729380396) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 1130511270958104632) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074449) (lf 8781587017975575740452) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222791) (lf 112163272900684) (lf 11745222791) (lf 11745222791)) (node (lf 8389107741) (lf 1008905279020580916) (lf 8389107741) (lf 8389107741)) (node (lf 778315) (lf 882780298318888968) (lf 778315) (lf 778315)) (node (lf 139104664527037) (lf 8707755023276515573828) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101715094446217) (lf 7895990173451506008088) (lf 101715094446217) (lf 101715094446217)) (node (lf 1035945575395639430) (lf 9298167925027583557696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153045214430691536) (lf 9003074032256896827400) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3522845) (lf 9445795929609149972560) (lf 3522845) (lf 3522845))) (node (node (lf 1908901) (lf 98966515908636) (lf 1908901) (lf 1908901)) (node (lf 130306960629957) (lf 138552827412566) (lf 130306960629957) (lf 130306960629957)) (node (lf 1621357445551800420) (lf 9445804900524521013262) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3277145))) (node (node (node (lf 2617319431) (lf 1144021519279570988) (lf 2617319431) (lf 2617319431)) (node (lf 855785096552530086) (lf 8264961095818015064110) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9003002018649834291348) (lf 1130534361507938372) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 9002893904764476096550) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 138551552344142) (lf 14161191059) (lf 14161191059)) (node (lf 8523341879) (lf 7379562420672666271798) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 7305658325498614562824) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099197104318) (lf 9445705851019532632132) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 120956816359564) (lf 9371810764144247308312) (lf 120956816359564) (lf 120956816359564)) (node (lf 48933166948361) (lf 131954818023496) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 7674737324360576057356) (lf 1925315) (lf 1925315)) (node (lf 3408175) (lf 9445831971600308535400) (lf 3408175) (lf 3408175))) (node (node (lf 11611234445) (lf 9371810766343270563868) (lf 11611234445) (lf 11611234445)) (node (lf 100948774286038799349235726) (lf 1130511267736879112) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 8707908119275567382548) (lf 1941613) (lf 1941613)) (lf 3342691))) (node (node (node (lf 4899020805) (lf 918834384642531382) (lf 4899020805) (lf 4899020805)) (node (lf 106115288719513) (lf 11677581358) (lf 106115288719513) (lf 106115288719513)) (node (lf 999917878962176198) (lf 1130533263338471512) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1135041812513980596) (lf 8707908129171172032550) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516339626117) (lf 1135030259721961539) (lf 99516339626117) (lf 99516339626117)) (node (lf 17248559293) (lf 9298122883533751631926) (lf 17248559293) (lf 17248559293)) (node (lf 14832738461) (lf 7969876220142187741192) (lf 14832738461) (lf 14832738461)) (node (lf 141304358904033) (lf 9076734941847163109446) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 6510092313) (lf 117657945423896) (lf 6510092313) (lf 6510092313)) (node (lf 128107668906181) (lf 131955086458956) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 9445795892225754628108) (lf 16443580645) (lf 16443580645)) (lf 3522875)) (node (node (lf 16040452239) (lf 1144000075715428380) (lf 16040452239) (lf 16040452239)) (node (lf 6510223437) (lf 137998641578004) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368016167084) (lf 972886377069330454) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3277175)))) (node (node (node (node (lf 1204363) (lf 864774695835664408) (lf 1204363) (lf 1204363)) (node (lf 12282388627) (lf 8264961094718503436332) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1130533259848810532) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 7305793448880598712356) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835723) (lf 1135012667535679552) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466539) (lf 7527136372163099492404) (lf 1466539) (lf 1466539)) (node (lf 123709622509721) (lf 7969624018563054534664) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040507) (lf 9076734934150581715000) (lf 1040507) (lf 1040507))) (node (node (lf 31337759301641) (lf 7822122132363240767512) (lf 31337759301641) (lf 31337759301641)) (node (lf 8412634141899923931268) (lf 12885540928) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025179345) (lf 9076734907762302648328) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227913) (lf 8707836094666878156880) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120685952352403462) (lf 94568469331996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947084) (lf 117661971955796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927463) (lf 8707800029585975410702) (lf 16040927463) (lf 16040927463)) (lf 3457359))) (node (node (node (lf 10000343173) (lf 10469531676) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424759972) (lf 8265105209906579554348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237781) (lf 1130531062167699512) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419347177) (lf 8707908128071660404772) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5435940877) (lf 13690830915) (lf 5435940877) (lf 5435940877)) (node (lf 16980123837) (lf 116560312827956) (lf 16980123837) (lf 16980123837)) (node (lf 1810643) (lf 1062924286098063368) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 7969930296323065118788) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101165338624136) (lf 98966247473176) (lf 101165338624136) (lf 101165338624136)) (node (lf 57729259987013) (lf 9372026958916594040896) (lf 57729259987013) (lf 57729259987013)) (node (lf 843843) (lf 9445804897225986129928) (lf 843843) (lf 843843)) (node (lf 3260709) (lf 9445831958406169002064) (lf 3260709) (lf 3260709))) (node (node (lf 1908873) (lf 7527091322972686172188) (lf 1908873) (lf 1908873)) (node (lf 8117504253868195217548) (lf 9372026976508780085344) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621357445551784008) (lf 7674584206371291693076) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3440987))) (node (node (node (lf 4764852231) (lf 1008901984982138926) (lf 4764852231) (lf 4764852231)) (node (lf 1107989974220161190) (lf 7822284274044454305838) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 65426915254295) (lf 1153059506470518852) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 7969885243834116915238) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840614172431630340) (lf 14228414548) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1581247) (lf 8265006136212335362102) (lf 1581247) (lf 1581247)) (node (lf 8389369941) (lf 9002758780282980319240) (lf 8389369941) (lf 8389369941)) (node (lf 70927023841377) (lf 9445777908613570691140) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1556622) (lf 7896125281440327368728) (lf 1556622) (lf 1556622)) (node (lf 57729796874249) (lf 1008918473160114252) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 9076689873965052117004) (lf 1597603) (lf 1597603)) (node (lf 3391797) (lf 9076897092324469669996) (lf 3391797) (lf 3391797))) (node (node (lf 15906218125) (lf 7896125283639350624284) (lf 15906218125) (lf 15906218125)) (node (lf 100949364644899552838074382) (lf 1130533257969762312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722466349) (lf 882796790993436694) (lf 62129722466349) (lf 62129722466349)) (lf 3309929))) (node (node (node (lf 110511187370119) (lf 12214362166) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953526425) (lf 9298113871936450363438) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553951430) (lf 1130533264412213352) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135041811574325428) (lf 9445840942515679576102) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7822230218758660702340) (lf 16107462768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 581699) (lf 9371954895824997842998) (lf 581699) (lf 581699)) (node (lf 6510338127) (lf 9002893888271801679880) (lf 6510338127) (lf 6510338127)) (node (lf 141304224686273) (lf 8781623065464292442182) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 319523) (lf 9298167903037351002136) (lf 319523) (lf 319523)) (node (lf 128107132035209) (lf 14227767374) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 9445840928222028414988) (lf 15906676933) (lf 15906676933)) (lf 3522881)) (node (node (lf 1433773) (lf 117658213859356) (lf 1433773) (lf 1433773)) (node (lf 7584096337) (lf 1130531059751780372) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 1062963868517138454) (lf 1957999) (lf 1957999)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (node (lf 16174817455) (lf 131951865233436) (lf 16174817455) (lf 16174817455)) (node (lf 123159329734856) (lf 138001057775638) (lf 123159329734856) (lf 123159329734856)) (node (lf 61030076637231) (lf 1062977062656868374) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 9597722763) (lf 918841539252813888) (lf 9597722763) (lf 9597722763)) (node (lf 516123) (lf 123156980039726) (lf 516123) (lf 516123)) (node (lf 53332287348761) (lf 1108015258624950299) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798700558169410289718) (lf 9076680890955053170744) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10256777044238889312274) (lf 16912769148) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1663171) (lf 109964048269376) (lf 1663171) (lf 1663171)) (node (lf 15101321431) (lf 8560181037701221892104) (lf 15101321431) (lf 15101321431)) (node (lf 1157564759124213952) (lf 9003056051943247773766) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10773348923200854310916) (lf 139648178307096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560262138234951729288) (lf 1144031961552699470) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 9002758783581515202574) (lf 1892455) (lf 1892455)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 954846689523949592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638464533) (lf 105564659515436) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1130522264866586662) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084186217) (lf 7969885242734605287460) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 918820095354028164) (lf 918844288233209928) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362575901) (lf 9371810779537410097204) (lf 4362575901) (lf 4362575901)) (node (lf 1008925627905638600) (lf 8707502788712033533960) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2072701) (lf 9076861034940148318264) (lf 2072701) (lf 2072701))) (node (node (lf 5972893717) (lf 774702704026288152) (lf 5972893717) (lf 5972893717)) (node (lf 98531217785703672605851654) (lf 9298113881832055013440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474257) (lf 9076770936559321677832) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195157) (lf 8707908152260916215888) (lf 3195157) (lf 3195157))) (node (node (lf 11208532105) (lf 8264925057125391384604) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871749) (lf 138552693194836) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911047) (lf 8560262105793049591822) (lf 16040911047) (lf 16040911047)) (lf 3424597))) (node (node (node (lf 13221601413) (lf 1144021518205829148) (lf 13221601413) (lf 13221601413)) (node (lf 31339772698647) (lf 9371954890327439704108) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 1130512371275055172) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177937) (lf 7231952430489609371686) (lf 16175177937) (lf 16175177937))) (node (node (lf 5435924489) (lf 123156241842254) (lf 5435924489) (lf 5435924489)) (node (lf 16980091053) (lf 9298167918430513791028) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 7305649318299359805448) (lf 2056415) (lf 2056415)) (node (lf 115457138711704186097745982) (lf 9076734940747651481668) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 972878684850651272) (lf 864774696573861912) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57730333745223) (lf 1008916274136858696) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876163) (lf 8707529812508821061644) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 9076843038133824847960) (lf 3309863) (lf 3309863))) (node (node (lf 11745452171) (lf 7379562406379015110684) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 139654083887216) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080992019110461640) (lf 8707754996888236507156) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 98961281540148) (lf 11208302727) (lf 11208302727)) (node (lf 35737953542169) (lf 9371810776238875213870) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151126) (lf 1130537660177088582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936101522781667380) (lf 8707800042780114944038) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 117108525670547) (lf 14362001475) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564847) (lf 109963377180726) (lf 1564847) (lf 1564847)) (node (lf 15101305037) (lf 7969822176946659196936) (lf 15101305037) (lf 15101305037)) (node (lf 70926889525345) (lf 9445831951809099235396) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 237593) (lf 963853888912998424) (lf 237593) (lf 237593)) (node (lf 110514274869385) (lf 9298113888429124780108) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 9076734909961325903884) (lf 7047258181) (lf 7047258181)) (lf 3178809)) (node (node (lf 11142328842320922066958) (lf 9371864809538799108124) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5436465225) (lf 76967626063884) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091621) (lf 1071957873766367254) (lf 139104396091621) (lf 139104396091621)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1974465) (lf 9372080982320913285148) (lf 1974465) (lf 1974465)) (node (lf 1080987069898653896) (lf 138003205521430) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203773452463) (lf 1108016358136594454) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13624270987) (lf 954868679756505152) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558540946620442) (lf 9298239972726016966702) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287234073) (lf 1130537662861443182) (lf 53332287234073) (lf 53332287234073)) (node (lf 1144050111280365782) (lf 8560181064089500958776) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1677910037) (lf 17046683715) (lf 1677910037) (lf 1677910037)) (node (lf 97926681115941660810297348) (lf 8855355995265201438784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827031) (lf 9076689871766028861448) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 9445795924111591833670) (lf 3187075) (lf 3187075))) (node (node (lf 12148056197) (lf 6715389547731715719196) (lf 12148056197) (lf 12148056197)) (node (lf 15772262603) (lf 1144037459110920270) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 7674728318260832927758) (lf 7047274535) (lf 7047274535)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (node (lf 93089501971846011145191444) (lf 109962706092076) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530437) (lf 1130537658029604902) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107241) (lf 7969930278730879074340) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 8389107765) (lf 8855355988668131672116) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 7969660047360073564168) (lf 778333) (lf 778333)) (node (lf 114852675792889672121417788) (lf 7674737355146901635140) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5972893705) (lf 9371720692151699734552) (lf 5972893705) (lf 5972893705)) (node (lf 963880284776317062) (lf 9371909865326282195008) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153045214564942040) (lf 9076842994153359736840) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277079) (lf 8781713142954398154832) (lf 3277079) (lf 3277079))) (node (node (lf 15637880999) (lf 810733700068573212) (lf 15637880999) (lf 15637880999)) (node (lf 130306155323589) (lf 123159664394326) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266164902) (lf 9076861011850404134926) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408215))) (node (node (node (lf 1105927) (lf 1008913530458210348) (lf 1105927) (lf 1105927)) (node (lf 65424633159703) (lf 9372080991117006307372) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 1130522266879852612) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248952529) (lf 7674728331454972461094) (lf 17248952529) (lf 17248952529))) (node (node (lf 1204243) (lf 1335374) (lf 1204243) (lf 1204243)) (node (lf 4362592303) (lf 138550545711156) (lf 4362592303) (lf 4362592303)) (node (lf 1126021967398977738) (lf 9445471630853560107016) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141304358887647) (lf 8781623064364780814404) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 85837127663780156267462668) (lf 8855301930079440338968) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729796874309) (lf 8855446071655795523656) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 7674674273965792755724) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 9076897081329353392216) (lf 3457325) (lf 3457325))) (node (node (lf 59926403964965) (lf 8855301932278463594524) (lf 59926403964965) (lf 59926403964965)) (node (lf 61029271330887) (lf 137997836271624) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726059) (lf 8707800032884510294036) (lf 15906726059) (lf 15906726059)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 12080930868) (lf 13356032135) (lf 13356032135)) (node (lf 106115288719541) (lf 9298077843139431333934) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 1098992666072973339) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461525) (lf 9445669805729839185958) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516071190661) (lf 15033720928) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362592313) (lf 8265096208204882935862) (lf 4362592313) (lf 4362592313)) (node (lf 16980353237) (lf 9445561702846107680776) (lf 16980353237) (lf 16980353237)) (node (lf 141304359002353) (lf 8707800060372300988486) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6510092317) (lf 1134990677303214104) (lf 6510092317) (lf 6510092317)) (node (lf 119311039013061) (lf 8855446073854818779212) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564517) (lf 8707908114877520871436) (lf 7852564517) (lf 7852564517)) (lf 3359035)) (node (node (lf 11745419407) (lf 1080949679992717340) (lf 11745419407) (lf 11745419407)) (node (lf 62127843418185) (lf 1130533258238197772) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590573) (lf 1044942872669356054) (lf 139104127590573) (lf 139104127590573)) (lf 3342709)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 12282405043) (lf 98967589650476) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 138005084798998) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374702) (lf 7305658340891777351716) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5167751181) (lf 12885450816) (lf 5167751181) (lf 5167751181)) (node (lf 1564851) (lf 7896026217641687826484) (lf 1564851) (lf 1564851)) (node (lf 119311441764553) (lf 6789032397843495747592) (lf 119311441764553) (lf 119311441764553)) (node (lf 1144050110474928310) (lf 8707800052675719594040) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1677910025) (lf 6420169582758764707864) (lf 1677910025) (lf 1677910025)) (node (lf 117111747289221) (lf 954868679756595264) (lf 117111747289221) (lf 117111747289221)) (node (lf 8657838169) (lf 8707800026287440527368) (lf 8657838169) (lf 8657838169)) (node (lf 3383707) (lf 9445831952908610863174) (lf 3383707) (lf 3383707))) (node (node (lf 10847144912193109418018) (lf 7822194192156302082076) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 100344827939109294114947140) (lf 16912449614) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798663) (lf 7969885230639977381902) (lf 7986798663) (lf 7986798663)) (lf 3490125))) (node (node (node (lf 4630683653) (lf 85767142006812) (lf 4630683653) (lf 4630683653)) (node (lf 134702591025301) (lf 9371864818334892130348) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 1130512370469748792) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194345) (lf 9002947946860493013028) (lf 16175194345) (lf 16175194345))) (node (node (lf 95667109314694) (lf 954875276826345539) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953559221) (lf 1080962874132250676) (lf 12953559221) (lf 12953559221)) (node (lf 680011) (lf 891787497707847688) (lf 680011) (lf 680011)) (node (lf 9445872513900345131228) (lf 9002902928456405270596) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119307280490633) (lf 8264925054926368129048) (lf 119307280490633) (lf 119307280490633)) (node (lf 1646665) (lf 9371954901322555981888) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 9076861008551869251592) (lf 843877) (lf 843877)) (node (lf 3244321) (lf 9076870055333542608976) (lf 3244321) (lf 3244321))) (node (node (lf 15637717129) (lf 9297969746852769595420) (lf 15637717129) (lf 15637717129)) (node (lf 121509793800333) (lf 139652339056726) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282160193960349040712) (lf 9445831922122285285390) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342681))) (node (node (node (lf 4764803079) (lf 864786796906020910) (lf 4764803079) (lf 4764803079)) (node (lf 1107989974287311026) (lf 100067235512366) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1761367) (lf 1098986069003108379) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 9076680881059448520742) (lf 16443662547) (lf 16443662547))) (node (node (lf 115460667506835) (lf 139651063988302) (lf 115460667506835) (lf 115460667506835)) (node (lf 8523341871) (lf 7527136373262611120182) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 7674593206973476683784) (lf 8389402717) (lf 8389402717)) (node (lf 9408965512754617893054) (lf 8707908145663846449220) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 120958896808084) (lf 109961363914776) (lf 120958896808084) (lf 120958896808084)) (node (lf 57729259970569) (lf 138551887888456) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 7969885229540465754124) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 9445840978799563292776) (lf 3457327) (lf 3457327))) (node (node (lf 11611185293) (lf 109961632350236) (lf 11611185293) (lf 11611185293)) (node (lf 100949364581849158054887438) (lf 1130512367248523272) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129722712141) (lf 9076861015148939018260) (lf 62129722712141) (lf 62129722712141)) (lf 3178857))) (node (node (node (lf 4899151881) (lf 1008906383028650038) (lf 4899151881) (lf 4899151881)) (node (lf 12416639129) (lf 1135002771931119662) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568621101266) (lf 1130534362850115672) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1135041812513849524) (lf 9076861025044543668262) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117108525670533) (lf 1135030264486920288) (lf 117108525670533) (lf 117108525670533)) (node (lf 17248559289) (lf 8855446061760190873654) (lf 17248559289) (lf 17248559289)) (node (lf 16980353181) (lf 8560172030501967134728) (lf 16980353181) (lf 16980353181)) (node (lf 141304358904001) (lf 9445669823322025230406) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 794689) (lf 9371909843336049639448) (lf 794689) (lf 794689)) (node (lf 119310502109321) (lf 138552156323916) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 9076870017950147264524) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 96218744414351) (lf 8855392004271011168284) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965261) (lf 1130494775867523092) (lf 7583965261) (lf 7583965261)) (node (lf 8855504637150434525356) (lf 1044943972181000214) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309943)))) (node (node (node (node (lf 1335435) (lf 878307490654584856) (lf 1335435) (lf 1335435)) (node (lf 16308953267) (lf 7527136367765052981292) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 1130504672680280102) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 7674728330355460833316) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95118293049477) (lf 1135014321366990912) (lf 95118293049477) (lf 95118293049477)) (node (lf 2056371) (lf 864790089736650804) (lf 2056371) (lf 2056371)) (node (lf 119311441666201) (lf 8707493781512778776584) (lf 119311441666201) (lf 119311441666201)) (node (lf 2072827) (lf 9445669815625443835960) (lf 2072827) (lf 2072827))) (node (node (lf 48929945346057) (lf 8264843990133075312664) (lf 48929945346057) (lf 48929945346057)) (node (lf 8412670170696942895236) (lf 1135012667535769664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345490649) (lf 9445669789237164769288) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260681) (lf 8781623070961850581072) (lf 3260681) (lf 3260681))) (node (node (lf 12282355879) (lf 9371720694350722990108) (lf 12282355879) (lf 12282355879)) (node (lf 100344827939109294114897932) (lf 9371909876321398472788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577798375) (lf 8781587005880947834894) (lf 16577798375) (lf 16577798375)) (lf 3490127))) (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (node (lf 9002857885867424759956) (lf 117659287601196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 1130533261190987832) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856721) (lf 9003074047650059616292) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 122889) (lf 1135019264605519939) (lf 122889) (lf 122889)) (node (lf 12685058221) (lf 117659824472116) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 1071931485487022088) (lf 1810635) (lf 1810635)) (node (lf 2089087) (lf 8560226106682844512324) (lf 2089087) (lf 2089087))) (node (node (lf 118757524668552) (lf 7379517368183718068248) (lf 118757524668552) (lf 118757524668552)) (node (lf 40136939708425) (lf 138551351017536) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 9445831918823750402056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 9445840965605423759440) (lf 3309861) (lf 3309861))) (node (node (lf 15637880969) (lf 819740899323330588) (lf 15637880969) (lf 15637880969)) (node (lf 8707800064226900869260) (lf 138553498501216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257865) (lf 7969822183543728963604) (lf 15638257865) (lf 15638257865)) (lf 3473755))) (node (node (node (lf 2617434119) (lf 11677491246) (lf 2617434119) (lf 2617434119)) (node (lf 1515577) (lf 8265006131814288850990) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 1130522267014070342) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 8560181054193896308774) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 14227767363) (lf 86321931657363) (lf 86321931657363)) (node (lf 17114341567) (lf 105565330604086) (lf 17114341567) (lf 17114341567)) (node (lf 6241820701) (lf 9445480638052814864392) (lf 6241820701) (lf 6241820701)) (node (lf 70927023841345) (lf 8781713136357328388164) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1818766) (lf 8265060162915189489688) (lf 1818766) (lf 1818766)) (node (lf 57730333745161) (lf 13690847308) (lf 57730333745161) (lf 57730333745161)) (node (lf 8929278100447367282850) (lf 7969930265536739541004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473717) (lf 9445831973799331790956) (lf 3473717) (lf 3473717))) (node (node (lf 130303739076749) (lf 8265060165114212745244) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1130534357481406472) (lf 1712209) (lf 1712209)) (node (lf 68726792233005) (lf 891803990382395414) (lf 68726792233005) (lf 68726792233005)) (lf 3342697))) (node (node (node (lf 10268778629) (lf 13087719478) (lf 10268778629) (lf 10268778629)) (node (lf 864792845495992472) (lf 8855401021365870575662) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777753) (lf 1130537662458789992) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 7305793459875714990136) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 16107044931) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 614467) (lf 131953610063926) (lf 614467) (lf 614467)) (node (lf 8523620447) (lf 9076680864566774104072) (lf 8523620447) (lf 8523620447)) (node (lf 141304224555201) (lf 9002983994349209714758) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1351843) (lf 9371954879332323426328) (lf 1351843) (lf 1351843)) (node (lf 128107668906121) (lf 1135023662652096590) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 936826793187524622) (lf 15906676901) (lf 15906676901)) (lf 3547567)) (node (node (lf 12953444525) (lf 8855446047466539712540) (lf 12953444525) (lf 12953444525)) (node (lf 123709085556937) (lf 1130534358286712852) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574823) (lf 1071971067906097174) (lf 69826572574823) (lf 69826572574823)) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3473789) (lf 155655) (lf 155655)) (node (lf 1581229) (lf 9372026939125384740892) (lf 1581229) (lf 1581229)) (node (lf 131955422757064) (lf 138001863180310) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826438094895) (lf 1108013059601661974) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11476770955) (lf 105564055650368) (lf 11476770955) (lf 11476770955)) (node (lf 417835) (lf 9298167915131978907694) (lf 417835) (lf 417835)) (node (lf 53332287332425) (lf 1108015258960576620) (lf 53332287332425) (lf 53332287332425)) (node (lf 113039213249465437307715638) (lf 9445615772429915291704) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 84023517546404981246148614) (lf 16912449603) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1728707) (lf 918839882334961728) (lf 1728707) (lf 1728707)) (node (lf 17114603743) (lf 8707754990291166740488) (lf 17114603743) (lf 17114603743)) (node (lf 9482770506746634698944) (lf 9076843028238220197958) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 10773348927598900822020) (lf 9372080980121890029592) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560262142083443769480) (lf 1080987063388209230) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 9445480641351349747726) (lf 7449944167) (lf 7449944167)) (lf 3211591))) (node (node (node (lf 1089541) (lf 1008895936929988632) (lf 1089541) (lf 1089541)) (node (lf 64325255864357) (lf 9298023798844391161900) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 1130531060959739942) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577380161132323242064) (lf 8560181053094384680996) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 918828891447050372) (lf 109956397858883) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389140541) (lf 8265042163909842763828) (lf 8389140541) (lf 8389140541)) (node (lf 1008925627905638552) (lf 9076437670186895654920) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 70926889558125) (lf 9076897063737167347768) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31337759285257) (lf 8264916047727113371672) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217821732469624815622) (lf 9371900858127027437632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345441489) (lf 9445705818034183798792) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277077) (lf 9003056057440805912656) (lf 3277077) (lf 3277077))) (node (node (lf 1515687) (lf 95667980976156) (lf 1515687) (lf 1515687)) (node (lf 112713566560397) (lf 139652204838996) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 8707836058382994440206) (lf 16577781959) (lf 16577781959)) (lf 3490133))) (node (node (node (lf 11074183301) (lf 864785697394393132) (lf 11074183301) (lf 11074183301)) (node (lf 65424767508519) (lf 9372026947921477763116) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 936856480001851419) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314385) (lf 7305739406784581795878) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 663565) (lf 123151745400899) (lf 663565) (lf 663565)) (node (lf 16980091037) (lf 9371954894725486215220) (lf 16980091037) (lf 16980091037)) (node (lf 1728715) (lf 7674584199774221926408) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 9445669822222513602628) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 237595) (lf 7822284261949826400280) (lf 237595) (lf 237595)) (node (lf 48933166964745) (lf 1080973869248528456) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876131) (lf 936825693675896844) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 9076861052532334362712) (lf 3326247) (lf 3326247))) (node (node (lf 8633859947400709554314) (lf 7527136358968959959068) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523106831) (lf 9372081028500401651824) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449976939) (lf 9076689878363098628116) (lf 7449976939) (lf 7449976939)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 107214463942708) (lf 13355786375) (lf 13355786375)) (node (lf 1405154423445291032) (lf 7896107279136445759534) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 119311441748167) (lf 1130538759688732742) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724904574675183108148) (lf 8781587019075087368230) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321931657349) (lf 14362894422) (lf 86321931657349) (lf 86321931657349)) (node (lf 17114325167) (lf 112162400469046) (lf 17114325167) (lf 17114325167)) (node (lf 16980386013) (lf 8707691939896383438856) (lf 16980386013) (lf 16980386013)) (node (lf 70926889525313) (lf 9445840959008353992772) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 4362313753) (lf 1008889885857792024) (lf 4362313753) (lf 4362313753)) (node (lf 114912455614601) (lf 9371900864724097204300) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258149) (lf 9445669791436188024844) (lf 7047258149) (lf 7047258149)) (lf 3211577)) (node (node (lf 11142328850567594852366) (lf 954848888547295260) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192783) (lf 1130494775330652172) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091597) (lf 891820483057057814) (lf 139104396091597) (lf 139104396091597)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 131954281660588) (lf 8264925065921484406828) (lf 131954281660588) (lf 131954281660588)) (node (lf 5839167571) (lf 138004279394326) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788374758) (lf 1108019656671526934) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1155085) (lf 1008911876090257472) (lf 1155085) (lf 1155085)) (node (lf 1564861) (lf 138550143057966) (lf 1564861) (lf 1564861)) (node (lf 12691760790363645214744) (lf 1108019656671526939) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1144050111280365750) (lf 9076689898154307928120) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 13745439023113) (lf 17047249022) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115943859833552900) (lf 112163071557696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2089183) (lf 9445624753240890982408) (lf 2089183) (lf 2089183)) (node (lf 3416479) (lf 9076870049835984470086) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113556504708) (lf 7084324429206577840156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 16107044942) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 7969876223440722624526) (lf 7986864231) (lf 7986864231)) (lf 3391821))) (node (node (node (lf 4630585349) (lf 774708756574732316) (lf 4630585349) (lf 4630585349)) (node (lf 93091568025198314593337380) (lf 7896125292435443646508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771155) (lf 1130538757541249062) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192107217) (lf 8560226089090658467876) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5301985295) (lf 1135017070347386952) (lf 5301985295) (lf 5301985295)) (node (lf 4094009373) (lf 112162266251316) (lf 4094009373) (lf 4094009373)) (node (lf 761931) (lf 8707529810309797806088) (lf 761931) (lf 761931)) (node (lf 114852565098911132447113276) (lf 7969885260326791331908) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5973155865) (lf 7084333434206809341976) (lf 5973155865) (lf 5973155865)) (node (lf 1035937878814244998) (lf 8855446067257749012544) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214564942032) (lf 9445777875628221857800) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293463) (lf 9003074071839315427408) (lf 3293463) (lf 3293463))) (node (node (lf 1515685) (lf 8264952078723155656732) (lf 1515685) (lf 1515685)) (node (lf 114912724033677) (lf 131955757547606) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 9445795893325266255886) (lf 1908841) (lf 1908841)) (lf 3424599))) (node (node (node (lf 1006706695) (lf 11544059948) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407855638) (lf 98967723868206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 1130531062973005892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1990771) (lf 7969876236634862157862) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 639043) (lf 1543675923) (lf 1543675923)) (node (lf 8523358271) (lf 139650057355316) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 6789149491433807593480) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 9002983993249698086980) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 103914386137229) (lf 105563317338136) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 7305793435686459179020) (lf 1892515) (lf 1892515)) (node (lf 3506477) (lf 9003074085033454960744) (lf 3506477) (lf 3506477))) (node (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 1130494775062216712) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 9076734914359372414996) (lf 16040943787) (lf 16040943787)) (lf 3162467))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (node (lf 101717107974297) (lf 963865983540903982) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164807) (lf 1153035862406725659) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664330421) (lf 8560262118987189125158) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108257235077) (lf 15033172035) (lf 117108257235077) (lf 117108257235077)) (node (lf 8657575993) (lf 116560447045686) (lf 8657575993) (lf 8657575993)) (node (lf 14832803997) (lf 7305793433487435923464) (lf 14832803997) (lf 14832803997)) (node (lf 141304359002337) (lf 8781587036667273412678) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 532505) (lf 1143997876692172824) (lf 532505) (lf 532505)) (node (lf 128107132035269) (lf 123158993305676) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 9003074034455920082956) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 16040452263) (lf 10469621788) (lf 16040452263) (lf 16040452263)) (node (lf 5436448841) (lf 1098955282677194764) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 1062957271447273494) (lf 139104127393965) (lf 139104127393965)) (lf 3162487)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 12148170899) (lf 9371756731943835041836) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 138005219033110) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144046262788341934) (lf 7674593222366639472676) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95118293049483) (lf 13087801408) (lf 95118293049483) (lf 95118293049483)) (node (lf 1564843) (lf 8264961099116549947444) (lf 1564843) (lf 1564843)) (node (lf 119311441764505) (lf 7305541231908302716936) (lf 119311441764505) (lf 119311441764505)) (node (lf 9372058511608756486326) (lf 8781587028970692018232) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3825410071) (lf 7526974227183351070744) (lf 3825410071) (lf 3825410071)) (node (lf 8412670172896167502018) (lf 1008911876090347584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8657838161) (lf 8781587002582412951560) (lf 8657838161) (lf 8657838161)) (node (lf 3178761) (lf 9445840960107865620550) (lf 3178761) (lf 3178761))) (node (node (lf 10847144907794593103878) (lf 7895981168451274506268) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344237589254090412032012) (lf 17046683726) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798631) (lf 9445624756539425865742) (lf 7986798631) (lf 7986798631)) (lf 3359055))) (node (node (node (lf 4630814725) (lf 954848888547205148) (lf 4630814725) (lf 4630814725)) (node (lf 134702322458773) (lf 1008900880974069804) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319253) (lf 1130517868027969592) (lf 134704470319253) (lf 134704470319253)) (node (lf 17248952559) (lf 9076734923155465437220) (lf 17248952559) (lf 17248952559))) (node (node (lf 1006739465) (lf 1008918473160097859) (lf 1006739465) (lf 1006739465)) (node (lf 12953559213) (lf 12080234548) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608356753915930) (lf 936823494652641288) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345000124) (lf 9076689904751377694788) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119309428007061) (lf 95667712540696) (lf 119309428007061) (lf 119309428007061)) (node (lf 44535120453701) (lf 131954281152576) (lf 44535120453701) (lf 44535120453701)) (node (lf 942181) (lf 9445795890026731372552) (lf 942181) (lf 942181)) (node (lf 3178789) (lf 9445804936808404729936) (lf 3178789) (lf 3178789))) (node (node (lf 1515657) (lf 9371756723147742019612) (lf 1515657) (lf 1515657)) (node (lf 130305886822541) (lf 131956428636256) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621353597059760200) (lf 9445840929321540042766) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3359067))) (node (node (node (lf 1543626759) (lf 107214061289518) (lf 1543626759) (lf 1543626759)) (node (lf 1107986675685277862) (lf 7527136368864564609070) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 65426915254343) (lf 1107993268392067099) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 9445615762534310641702) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 1008922871206674499) (lf 1220629) (lf 1220629)) (node (lf 12953575607) (lf 864791189248278582) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 7969741112153366380552) (lf 6510321693) (lf 6510321693)) (node (lf 2105473) (lf 9003056050843736145988) (lf 2105473) (lf 2105473))) (node (node (lf 120958896808076) (lf 918817892102406168) (lf 120958896808076) (lf 120958896808076)) (node (lf 57730333810761) (lf 139651399532616) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990851) (lf 8560181039900245147660) (lf 1990851) (lf 1990851)) (node (lf 3522863) (lf 9076870070726705397868) (lf 3522863) (lf 3522863))) (node (node (lf 15906218149) (lf 918820091125661724) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929465358) (lf 1130522262853320712) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 9445840932620074926100) (lf 68727060930637) (lf 68727060930637)) (lf 3211625))) (node (node (node (lf 9740205143286557491204) (lf 1080971125167358006) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106115288703129) (lf 1144009971320078382) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108004270019068102) (lf 1098997064119549979) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1103514964915290292) (lf 9445795906519405789222) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136348821) (lf 1144037461594194016) (lf 117110136348821) (lf 117110136348821)) (node (lf 1153027620231151800) (lf 123157516910646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1826911) (lf 8707745983091911983112) (lf 1826911) (lf 1826911)) (node (lf 141304358772929) (lf 8560262136579375169606) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1297089473536032792) (lf 8855446045267516456984) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 128107668971721) (lf 139651667968076) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 9445804899425009385484) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 131403384971407) (lf 116558702215196) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223433) (lf 1130504671472320532) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368015970476) (lf 972891874627551254) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342711)))) (node (node (node (node (lf 1597579) (lf 918841536568459288) (lf 1597579) (lf 1597579)) (node (lf 8929043885775664726162) (lf 7822284272944942678060) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 1130511269750145062) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084202605) (lf 7969876235535350530084) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 112710479093893) (lf 1144019869408149568) (lf 112710479093893) (lf 112710479093893)) (node (lf 1126004373065187498) (lf 8265006135112823734324) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 123709622493337) (lf 9076428662987640897544) (lf 123709622493337) (lf 123709622493337)) (node (lf 2089211) (lf 9076770962947600744504) (lf 2089211) (lf 2089211))) (node (node (lf 48932092846103) (lf 85772107743256) (lf 48932092846103) (lf 48932092846103)) (node (lf 8412670172895966150788) (lf 1144019866924728384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345490641) (lf 8560262102494514708488) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293449) (lf 9002983999846767853648) (lf 3293449) (lf 3293449))) (node (node (lf 12282290311) (lf 6715398554930970476572) (lf 12282290311) (lf 12282290311)) (node (lf 114912724082885) (lf 8855446078252865290324) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 9002947934765865107470) (lf 15638257863) (lf 15638257863)) (lf 3539279))) (node (node (node (lf 13221568645) (lf 1134996726765027356) (lf 13221568645) (lf 13221568645)) (node (lf 9002839869819446395028) (lf 8855446056262632734764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 1130534360702631992) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175177961) (lf 9076861023945032040484) (lf 16175177961) (lf 16175177961))) (node (node (lf 5435940873) (lf 1135019269370642508) (lf 5435940873) (lf 5435940873)) (node (lf 12685058205) (lf 9371909858729212428340) (lf 12685058205) (lf 12685058205)) (node (lf 2056413) (lf 1098953083653898248) (lf 2056413) (lf 2056413)) (node (lf 70927023792239) (lf 8707800059272789360708) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 118759605084308) (lf 8264961083723387158552) (lf 118759605084308) (lf 118759605084308)) (node (lf 48933703852103) (lf 139650862661696) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892581) (lf 9445840926023005159432) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 8707908156658962727000) (lf 3162407) (lf 3162407))) (node (node (lf 1044936279761125512) (lf 7822239228152575868956) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8707854109071898132620) (lf 139653010145376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145189) (lf 7674728321559367811092) (lf 16175145189) (lf 16175145189)) (lf 3490139))) (node (node (node (lf 4764917767) (lf 1135014320159031342) (lf 4764917767) (lf 4764917767)) (node (lf 35737953558581) (lf 8855301942174068244526) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 1130531063107223622) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 9002902911963730853926) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99516071190675) (lf 14228676692) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819292335) (lf 9298023804341949300790) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 7231952413996934955016) (lf 8389369933) (lf 8389369933)) (node (lf 70927023743073) (lf 9076861041537218084932) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1818814) (lf 8855355973274968883224) (lf 1818814) (lf 1818814)) (node (lf 114912455614661) (lf 1144026463994495052) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 8560226075896518934540) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 9445840980998586548332) (lf 3506485) (lf 3506485))) (node (node (lf 8707709974640019669132) (lf 8855355975473992138780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 1098953083653939208) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091627) (lf 936839987327189014) (lf 139104396091627) (lf 139104396091627)) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 900825483422752832) (lf 110511187370117) (lf 110511187370117)) (node (lf 499755) (lf 117659421818926) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 1130538761970434152) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260759) (lf 7674728341350577111096) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47832447000599) (lf 16107724912) (lf 47832447000599) (lf 47832447000599)) (node (lf 680003) (lf 138550679928886) (lf 680003) (lf 680003)) (node (lf 6376054863) (lf 9445615746041636225032) (lf 6376054863) (lf 6376054863)) (node (lf 141303419248833) (lf 9076770970644182138950) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1368227) (lf 131951596797976) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769540) (lf 1008923970718318670) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 7674584203072756809742) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 16174669997) (lf 123155772080156) (lf 16174669997) (lf 16174669997)) (node (lf 132505178579145) (lf 1130537656821645332) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574799) (lf 1107999865461932054) (lf 69826572574799) (lf 69826572574799)) (lf 3375485))))) (node (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 1974445) (lf 138548935098396) (lf 1974445) (lf 1974445)) (node (lf 131956429430988) (lf 138001997414422) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203907735727) (lf 1153049056546455574) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13624254603) (lf 105558351306816) (lf 13624254603) (lf 13624254603)) (node (lf 417819) (lf 9371954891426951331886) (lf 417819) (lf 417819)) (node (lf 53332287332377) (lf 1130538762238869612) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310323415) (lf 7674737348549831868472) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10256777044238889312262) (lf 16913031292) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1613893) (lf 7822338327135587500096) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 8781541966586139164680) (lf 1843423) (lf 1843423)) (node (lf 1157564758318907584) (lf 9445777909713082318918) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 88255274414894044026257412) (lf 6420241642551826022428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8560262142083443753096) (lf 15033172046) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986815079) (lf 7674674275065304383502) (lf 7986815079) (lf 7986815079)) (lf 3260743))) (node (node (node (lf 872488965) (lf 10939990040) (lf 872488965) (lf 872488965)) (node (lf 64325255864341) (lf 9371810775139363586092) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 1130533259983028262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577380161132323209296) (lf 9076689887159191650340) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 918828892453707914) (lf 109964249645128) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094074925) (lf 109963242962996) (lf 4094074925) (lf 4094074925)) (node (lf 977398781112287384) (lf 9445372551661757775880) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 114852675792889672658419772) (lf 9445831945212029468728) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48929945329673) (lf 8855211858086892765208) (lf 48929945329673) (lf 48929945329673)) (node (lf 118210990497927) (lf 117660629778496) (lf 118210990497927) (lf 118210990497927)) (node (lf 9445746397716005191888) (lf 8707908112678497615880) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326229) (lf 9076843033735778336848) (lf 3326229) (lf 3326229))) (node (node (lf 1368201) (lf 9297942725255005323292) (lf 1368201) (lf 1368201)) (node (lf 130305886871693) (lf 9372081013107238862932) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 9445705821332718682126) (lf 16577781927) (lf 16577781927)) (lf 3539285))) (node (node (node (lf 13221666949) (lf 864785690951942188) (lf 13221666949) (lf 13221666949)) (node (lf 65424767508503) (lf 138550008840236) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406084) (lf 936856482887630916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248952553) (lf 7674674288259443916838) (lf 17248952553) (lf 17248952553))) (node (node (lf 663561) (lf 123158389325902) (lf 663561) (lf 663561)) (node (lf 1564735) (lf 131953475846196) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 7969732104954111623176) (lf 2056403) (lf 2056403)) (node (lf 141304358953199) (lf 8560262135479863541828) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1286173) (lf 7896071238244798824472) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 13422411848) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 7674584201973245181964) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 9445795934007196483672) (lf 3375405) (lf 3375405))) (node (node (lf 1417261) (lf 864776895597117468) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 139654889193596) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 7969930269934786052116) (lf 16040960235) (lf 16040960235)) (lf 3473761))) (node (node (node (lf 11208351879) (lf 1008905283517022260) (lf 11208351879) (lf 11208351879)) (node (lf 1405158271937331224) (lf 7822338317239982850094) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 135804250415315) (lf 1071971067906097179) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936101521842143284) (lf 9002947947960004640806) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 99516339658901) (lf 1080987066810892384) (lf 99516339658901) (lf 99516339658901)) (node (lf 2089151) (lf 1008906378532208694) (lf 2089151) (lf 2089151)) (node (lf 15101304989) (lf 8781478916191355863048) (lf 15101304989) (lf 15101304989)) (node (lf 70926889394241) (lf 7969930297422576746566) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 532509) (lf 1080947480969461784) (lf 532509) (lf 532509)) (node (lf 128107668906183) (lf 8855401037858544992332) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693605) (lf 8560262104693537964044) (lf 7315693605) (lf 7315693605)) (lf 3277113)) (node (node (lf 11142328850567594819598) (lf 963856087936253980) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510223439) (lf 1130504670935449612) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091565) (lf 936856480001851414) (lf 139104396091565) (lf 139104396091565)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 7084360466799689891884) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 138004547862550) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 1153056753127964694) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3020136461) (lf 1080969474624847936) (lf 3020136461) (lf 3020136461)) (node (lf 1548467) (lf 139649654702126) (lf 1548467) (lf 1548467)) (node (lf 12691792317210438467608) (lf 1130538762775740532) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1144050111280234678) (lf 9445624779629170049080) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 31337759301653) (lf 1144052854756982908) (lf 31337759301653) (lf 31337759301653)) (node (lf 117111747322053) (lf 9298077853035035983936) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 7969930263337716285448) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 9445804931310846591046) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 7527046286976412385308) (lf 1368103) (lf 1368103)) (node (lf 1053954476615417994) (lf 1135039055815114830) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927751) (lf 8707745986390446866446) (lf 7449927751) (lf 7449927751)) (lf 3440973))) (node (node (node (lf 2483134469) (lf 864780749122306076) (lf 2483134469) (lf 2483134469)) (node (lf 93091568025198314593337364) (lf 8265060173910305767468) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530389) (lf 1153059504457252902) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419363561) (lf 8707800041680603316260) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745222795) (lf 112155421147203) (lf 11745222795) (lf 11745222795)) (node (lf 8389107757) (lf 9371864822732938641460) (lf 8389107757) (lf 8389107757)) (node (lf 761883) (lf 747672307484508168) (lf 761883) (lf 761883)) (node (lf 141304224719085) (lf 8560181070686570725444) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48932092846089) (lf 783709903281045528) (lf 48932092846089) (lf 48932092846089)) (node (lf 8486466154191170060422) (lf 123158187999296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564909264) (lf 8781713103371979554824) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326231) (lf 9076861048134287851600) (lf 3326231) (lf 3326231))) (node (node (lf 1351817) (lf 8855247889082935050268) (lf 1351817) (lf 1351817)) (node (lf 130306155323533) (lf 9372026971011221946454) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282160193960349040712) (lf 9076870019049658892302) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473751))) (node (node (node (lf 1543577607) (lf 1135001672419401772) (lf 1543577607) (lf 1543577607)) (node (lf 135802102669479) (lf 7084369475098456277038) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 1130533261996294212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 8707745999584586399782) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 138546787237955) (lf 12013707411) (lf 12013707411)) (node (lf 4228309039) (lf 9372080995515052818484) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 7231871349203642138632) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099733975230) (lf 9076770969544670511172) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103364630315148) (lf 9298023787849274884120) (lf 103364630315148) (lf 103364630315148)) (node (lf 57730333745221) (lf 9298167929425630068808) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 7969876222341210996748) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 9076861061328427384936) (lf 3359023) (lf 3359023))) (node (node (lf 11068532865973856059404) (lf 9298023790048298139676) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100949364644900102929465414) (lf 1130504670667014152) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 8707836061681529323540) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195235))) (node (node (node (lf 1677795335) (lf 13087703092) (lf 1677795335) (lf 1677795335)) (node (lf 12953526455) (lf 1008901980485697582) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068487) (lf 1130531064315183192) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513980628) (lf 8707836071577133973542) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117110136316053) (lf 15033983072) (lf 117110136316053) (lf 117110136316053)) (node (lf 11806492703664705601592) (lf 117659958689846) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16980353229) (lf 7674728314962298044424) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002305) (lf 9002947965552190685254) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 794649) (lf 8265105198911463276568) (lf 794649) (lf 794649)) (node (lf 114912455598217) (lf 9298167931624653324364) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709733) (lf 9076861010750892507148) (lf 15906709733) (lf 15906709733)) (lf 3506491)) (node (node (lf 12819226767) (lf 1134992876326469660) (lf 12819226767) (lf 12819226767)) (node (lf 62128917192781) (lf 1130538755796418572) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 936857579513495574) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 783709902542848024) (lf 1597575) (lf 1597575)) (node (lf 16308936883) (lf 7084369473998944649260) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 1130517866685792292) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 7674674287159932289060) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112710479093899) (lf 1135012670153392192) (lf 112710479093899) (lf 112710479093899)) (node (lf 2056383) (lf 100067638165556) (lf 2056383) (lf 2056383)) (node (lf 123709622509769) (lf 7674476113383164837896) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024123) (lf 9002947957855609290808) (lf 1024123) (lf 1024123))) (node (node (lf 5972893719) (lf 702645109988229144) (lf 5972893719) (lf 5972893719)) (node (lf 7822338331541218279556) (lf 1080969471202017344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106390194929471084095537232) (lf 9002947931467330224136) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3211529) (lf 8560262142076933308496) (lf 3211529) (lf 3211529))) (node (node (lf 10847144912192639614982) (lf 8264916049926136627228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827885064449117683724) (lf 1144052852273938510) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 6912794663) (lf 7969930266636251168782) (lf 6912794663) (lf 6912794663)) (lf 3408207))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (node (lf 6936804533563976614036) (lf 116559775957036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007239381) (lf 1130522266074546232) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175194321) (lf 9445669804630327558180) (lf 16175194321) (lf 16175194321))) (node (node (lf 122893) (lf 13691543628) (lf 122893) (lf 122893)) (node (lf 12953559197) (lf 1144013269854961716) (lf 12953559197) (lf 12953559197)) (node (lf 1827037) (lf 972852292208476168) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 9445624786226239815748) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119309428007049) (lf 9371729699350954491928) (lf 119309428007049) (lf 119309428007049)) (node (lf 48933166964805) (lf 9298239982621621616704) (lf 48933166964805) (lf 48933166964805)) (node (lf 827427) (lf 9076870015751124008968) (lf 827427) (lf 827427)) (node (lf 3195173) (lf 9076897076931306881104) (lf 3195173) (lf 3195173))) (node (node (lf 1908921) (lf 7084369465202851627036) (lf 1908921) (lf 1908921)) (node (lf 8707854109071898132676) (lf 9298240000213807661152) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1621357445551800392) (lf 1062930883167830036) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 954858784151855150) (lf 2617368583) (lf 2617368583)) (node (lf 1107989974287311014) (lf 864786791201767470) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106488855) (lf 1130538759554515012) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 7674737338654227218470) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 1080980466318344259) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575599) (lf 7822284278442500816950) (lf 12953575599) (lf 12953575599)) (node (lf 6241820749) (lf 8707610875103090622472) (lf 6241820749) (lf 6241820749)) (node (lf 70927023841393) (lf 9076843027138708570180) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 990895282651824268) (lf 7822338305145354944536) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 48933703852041) (lf 963882476215320652) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990819) (lf 8707754992490189996044) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 9445804952201567518828) (lf 3375413) (lf 3375413))) (node (node (lf 12684992653) (lf 7822338307344378200092) (lf 12684992653) (lf 12684992653)) (node (lf 100949364644900102929432590) (lf 1130531058946473992) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 936838887815544854) (lf 68727060930605) (lf 68727060930605)) (lf 3260777))) (node (node (node (lf 10268778631) (lf 12215148598) (lf 10268778631) (lf 10268778631)) (node (lf 12416622745) (lf 116559910174766) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101254) (lf 1130538760896692312) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9298262528114529304756) (lf 9076897053841562697766) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822122132367603810436) (lf 1144037459110920259) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 565315) (lf 9298167919530025418806) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 8781532959386884407304) (lf 6510338135) (lf 6510338135)) (node (lf 141304224686305) (lf 8707836089169320017990) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 303139) (lf 123155503644696) (lf 303139) (lf 303139)) (node (lf 119311039013001) (lf 9372081008709192351820) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443613413) (lf 9445831921022773657612) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 8781505959233624260750) (lf 9371900838335818137628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965257) (lf 1130512368053829652) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007367613317292) (lf 1044949469739221014) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 83568118751256) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 8265006130714777223212) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 1130512369261789222) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084202601) (lf 9445615761434799013924) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 112711552966797) (lf 1144019866924638272) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362575925) (lf 8855301945472603127860) (lf 4362575925) (lf 4362575925)) (node (lf 119311307448473) (lf 6124958618387998687240) (lf 119311307448473) (lf 119311307448473)) (node (lf 2056435) (lf 9076843020541638803512) (lf 2056435) (lf 2056435))) (node (node (lf 1677893641) (lf 9371648634557661675544) (lf 1677893641) (lf 1677893641)) (node (lf 1630279) (lf 8265096213702441074752) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 8707836055084459556872) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326217) (lf 9076770976141740277840) (lf 3326217) (lf 3326217))) (node (node (lf 8486322024707295297670) (lf 7084333436405832597532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323595) (lf 123159530176596) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257831) (lf 9076734911060837531662) (lf 15638257831) (lf 15638257831)) (lf 3375445))) (node (node (node (lf 10000375941) (lf 1135014318951071772) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424645268) (lf 123156845821996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 1130537659237564472) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347153) (lf 9445795905419894161444) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 663567) (lf 1144026468625399884) (lf 663567) (lf 663567)) (node (lf 16980091061) (lf 8855446060660679245876) (lf 16980091061) (lf 16980091061)) (node (lf 1827027) (lf 6125057697579801018376) (lf 1827027) (lf 1827027)) (node (lf 115457138711704186634747998) (lf 8781587035567761784900) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 972878684850651272) (lf 100065759117336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729796874311) (lf 9372081002112122585152) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925349) (lf 6789041407241773760524) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 8781695132953935151192) (lf 3211559) (lf 3211559))) (node (node (lf 3154485291) (lf 100066027552796) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 9372081019704308629600) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638241481) (lf 7969885233938512265236) (lf 15638241481) (lf 15638241481)) (lf 3539291))) (node (node (node (lf 4765048839) (lf 864790088998453300) (lf 4765048839) (lf 4765048839)) (node (lf 31339772813337) (lf 105564793733166) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 1130533262130511942) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415221) (lf 9445624769733565399078) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117108257235091) (lf 1135023662652096579) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564855) (lf 9371810780636921724982) (lf 1564855) (lf 1564855)) (node (lf 8389369885) (lf 7305739390291907379208) (lf 8389369885) (lf 8389369885)) (node (lf 70927023743041) (lf 9445795923012080205892) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 14899724430) (lf 112160387203096) (lf 14899724430) (lf 14899724430)) (node (lf 119310502125765) (lf 8855392030659290234956) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315726437) (lf 8707800028486463782924) (lf 7315726437) (lf 7315726437)) (lf 3522869)) (node (node (lf 1433647) (lf 112160655638556) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 1130537656016338952) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127639757) (lf 1153012772662198294) (lf 139104127639757) (lf 139104127639757)) (lf 3375473))) (node (node (node (lf 13490135177) (lf 918839888039215168) (lf 13490135177) (lf 13490135177)) (node (lf 499739) (lf 9371909855430677545006) (lf 499739) (lf 499739)) (node (lf 48934106603593) (lf 1130534364192292972) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975031351) (lf 7969876246530466807864) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256632912558071889926) (lf 1135039058432458864) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1614019) (lf 139650191573046) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 7674737322161552801800) (lf 8523604055) (lf 8523604055)) (node (lf 1157564759124345056) (lf 9445705852119044259910) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1400995) (lf 9372026936926361485336) (lf 1400995) (lf 1400995)) (node (lf 7969930299079227113608) (lf 1080981565829988430) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 9445471634152094990350) (lf 16443547813) (lf 16443547813)) (lf 3293509)) (node (node (lf 1581231) (lf 9298167905236374257692) (lf 1581231) (lf 1581231)) (node (lf 132506252353741) (lf 1130538756333289492) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574767) (lf 1044953867785797654) (lf 69826572574767) (lf 69826572574767)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p24342 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38bc2b181d91c360ed405250c78abe16d2862c0bb1af9430e2da90c1a0221f4a0a6c1d7029a419285fc54f0cdd42f617b856908360c2a85dc22701b1406e1808363203542e62c3868304ca193423bc21f0ce911d623a84bf08ed42de0358b46a16b1254859c40f08e542c6328857d0ab542be20e830aa15b045470b50ab8afa10ec80e4f7b85fe3dea854c04f020a000403a50a7822601d2852c24b2121428e199835f0b6a158c70d50a18056009c6a3509f85f20c9408090850f0d42762c9845d0649426e839805321331f6484bc075212b1f0438e42578b4a0194197425584aa0a4c12b5093806e4142804c177201142460bc908ca11f05e41228197204616da846c58b00b6065a845c301065142260bc80cd021e090c0cb8105210f1d04842c7dd0e5508fe034832c847b08fc147823ca10713842818528a103142c239507f81d213b4225507d88d60ca233cc36d0ae6170a339c6790a8219ca2fbc019012e3dfa2fac5f70a7e17d283dc6f70a5941e634b84dd01261bd42ed81cf20ef20143a5c7e50e9541d629485050e0214ba839c5890b6941c63e987f920df1cf43c18195015a40b2836c1bf03c941ae2c0818c886710cc26550698bfa419e1f4870ca0cb020c05050638ca215f43385061851a417e283815ea0bb0b74128505b89ce40e282bc3e920ad41662bc83b50bed415e05686011b352d661f483f907e62d625a8c1e50d322d4282ac5890b16395a0c1c177005e07340c15053810602ca828c08301491a4e32886748d1f1a3c2a48692a083038c820504f82e605bc4a6504d81660562298c531209705bc0b68b2e8a6325340b989768a5f14c425b852ea09320543b8c28b0ef61dc2823c5a10d8e1a32822c16f208705a448e504189da054a81fd03b207b058c0b689cca07724740b3894ca073141c294491b923640de0b98169139940d64fe816312ed40ce04180a2a06309140cb502f802a156a816c59720570be41914d63818e358a3f4c7390fba1fa2814c2130539409e30a87148d971b2c30950258ff61c5a811c6150fa540863c187f90e29407e21288030f471fdc3d14f718d2e3dc280ec2ff06e6406e01e831aa033156c34f86570995405e0bb8fa5030d405616582eea0270bdc18450118ff21e0a807c17703051a9e34b86a6a01b16642e1500b8d3e194c2655009844615940188184a00f158c1a785b4a00b099439e87f90ec5400e33686b4a003057417382e30c25058628581608153143417386d0814f029c00480a89fff0b7c0ae4ffd8d3a142434486ce8cd319ac334855a8deb0abc2ed86aa8737141437a4397872e12b41cd4ffb89ba17547b846f58d3a1bd47fcc2db0da13fde5da86d7177927264e48b33165a1b5c59849c993922ee436d8bb693931b7c3728bbe9237272448d8167129127260b1816d13911ade27786b69feb1a6c35a86b70ca215dc2ad4ff3808e0c5a7f8c087074202927f7cb530f853fb62b983149fd715940c14fe9887e12927f3c64b08111106235832e886310c422084ca9fcb161430f85b69fc71a0c29a85b49fc3086c14e4fdf808e03e23b2c7370ec93f761138e32946328c44ef809313311b4e34e86d28ecf1f743b34fdb881e132a7ecc57907620c527ebc57907620c727eac7370fa93f4e2c0804906311dfe3e0877e8e6f1fec39b4fd18ca21a427e7c50f091d3f362ce8fc49f97033c14e47b18fba1ec27e4c30106553f16180832c968f0c047e24799968e1e627e3c5c70c193f162d4832c9f8705f40cf4fc187f614a27dfc4e71ed13ef61608f648f2b1e5440687c29f7703cc07180229ecb13b47b24fb989d211227dbc30106613ed61808fb38b520cc23afc80d0f291c963ee87248e231c443af4fb189ca0afc7d7c69b0d6d3eb63fd877c8f5320343d4470f8e1e1e623a4c8010e913eae1fe83b89f5313c47d3c2b702a93e963bf87c10e753dae2788f6a9f4713cc16281548fc71f8c3124fa18b36170a7cfc53d0d193e7629e853f0c193e6e2d0868c9f3317f47ca880b8c4e1f8e405880d0fbd137e38787e2855b0ab426f4f9796a61ff27cac6990a0217f435f4f9384b20a640fb4f91813a05527c7c17f03020a72126c2c904993e3638982ee9f1702c40af4f898eee1d6640087589f0f0c0c18284ca9edf3dbc3144f858bae073a26fc4df0bae1aaa3ffc1c105760a72389cf6d0eed1c3634b82af0bae18943ef87e10e261c343ca87ff0d5612ac5154f83857a3e0607381529eff05540a882bd01f10936108824c9efb15c42e14f7b8afa0c6a7bcc7350c2b1fe439e46138c26151c30a4b55902a1f3617787798e221de23aac7110ea91c2e38587cd0a752d4655386c2968f1f944084ae383ca2a9e40887538fca1d4a151c3ff07f6147427186d5168e2d44151815d058e0b9c5aa86990bfa1404361880b0e261dd455382d916052a9e163828d02ce05b417789d312a6054c16f80e715c6097455342d785ca0b5c3804f77813a03940a84f7583ca1f7c3a7c80d0e9d3dce207844a9ee318943558f6f8fc23db640087fe96a720344054a2b895a0f52151c4e31eda28ac7b589d305620a8c5a94f6d855e0a845a9cb530df62c0a7b5c09f1ed30b040aa4a31811e02445184f678a9e14fc16284f302a63d9435c80e70ce93d9607481529ec701fc0a14f5f9ebe3d865b883dd17193d7e1f283ef16b5) (q (ReplayFast.packedGroup 6 0x38bc3598e370d4a2b2a873c245200a40c23b5c76b218b06dc716476b9c4201bc716876b1c560d14862476b9c5a1dac862c1b919891dae710806f1c5a0cec70d862b0ed643127eec43b094d18ae2b9862a8ed738843b58e151c5a01bc19d8e1b0ae6385c873805f066636e409291110a9a166c71a90310e7e1fec39190a705fe010c041831b0046105c21d80cb1fba0362888ce211c5a01bc19d8e1b0ae60ccc2e1820120a6429a3f5c7450cca1dcc3f550bb8de21414296476b835238b2315c43d0c551c9e406876b05151c6e39587dd0e3514de123843b0a6e38cc393864f0ee61fd43414537882e10f421d8db91c66033485d406f80de14dc0328cc5221f01a4862510da202407470d441f824e107c24645379c5a14dc037510b8a1a057a29bc1b70a6d409e328868a8a6f06e470b8e21009633148138e2b035238546eb84570a6d43f6308854f0d21409e8738e170096375c81390fd1c29409e08c9026a207163c1e6902a8a6f0be429b502780ea409c87c50fd80ce431229bc5970a6e43e612190e8a1e304cc01c808080df01bc867ccc5037238b23b1c73d0ff21d8c13350bda062193c228c68321fa1d12226c44d097211423e7c05f2205193617f831a8a6f11b4192444189da05421b3c53f0c2106ae3fc872880df38b46eb864d088243c470b81ab1c2a0d9c71a806f217a1f3a1b3c36721f111060db8e170882193485e90cf035201d470a871d0f821d0c6eb85370a6644261218196a20f0ed418e463385fe010c31947f38f121fcc341464d8c9a044c6eb5101887a10fc8808e1a8d2707a414e464d9c42110429981a9036e385470b86930c99440e82a846d2061193602980750e2a1fe48378d7d0c9a020c853503182f240c2878c1191bad196632c829ca1df114c34750e5819a0412220c441219f01440d48e14a14f03046a347cf8b2a05e412581970e7a1fe438a80750232433a220c7cf1c4242f42208e35035238548538dd6a19f06dc70b50a78b2a05e412581970e7a1fe438a90a6a17b1674180802d21dd1f3e02984411c6a06a470a85391bad19360bc871d0f821d0c0ca860383be02ca29cc2f904964274874846da19e1e22220c1a91c2a06dc70b84411c4211b429c4441888206dc70b81a91c2a0144301864d0d27000487391031c551936028864c8c071c5c38f871d0ff61dcc3e087cf0f161d0c301902c8c670ed418c44418352385402884411c420d9c715846d0a72385c09590bd00e911b6180859b182e009401690a11c3615cc1b0832f063211b423783b387660e94265453986ce38ac028812f00ea1c5c38e87fb0f821df43a1876921e204bc02881790b36065c13285390b22087c71886930c66386c2b990e4a20b11b426550df80ea00a46dc4441835238540288e2f036e385c22090df1c5604bc03a80012207375c097859700a2115c84f50df9c5e06a470a8051088206dc70b90e70c9b04a403a44418e3a437c3e082410c990d9e180859b06ce1102880c5691c6543fe32a829ca1fb1dcc3fa50fb8c022f0a3f9c7c10fe51fb63fc87eca1f304ac71550f7888a08cc33a45138a2638da87ac17900a240c62ca9030a1cb0d842e150e385ee00b4185464d8e8643a2301c59702f206540ef82f90c0518ae17f90e48c07166c871854f0c9a14ec3018e310c56184285fd0bf0bdd43ce32886af0cdd42f638b87fb0efa43cc7e683611c3642f471a824b1bad42f617b90bca1e701440bc87170e3a1fec3e0877d0e86065c29c85951c6a3f341b08e1b217b00b418590bd083a1a4c71982331b7143c61218dd6a1df386c1b0832ca04b40943be50ed805a42f2349c02d061642f420b8e330ae21a4a875c1790b2a092c0cb50e5808e4392874c1790b2e065a873c025005a00a46dc8e1b087a0bfc2b990e586e20c6a86fc59b0b2e05e417c87170e3e1c7486f87fb0ee61f0431987cf0f161d0c71890e30b8a193429d50e385f205e42cb8197064a09042298690a1bf165c0bc82f90e2e1c7c38e87fb0ee61f043e7878b0e860c940ca845303be1a442a7864d0c2214ec2e28e30a0ab0be42c984550649174e2e9905521be33140328e21068638ac0da8e1700c742ac71980631c2a375c00380130486045486a90911b721cf4099843d0ff203e43b190e1843e099286fc0bb068e35f40348e20a0ab012c86f8cc500ca018c0308e211c2a41546be906f0ff21f4c2da50df9c5e012c05d8d7d00ce01a470a90551c42437c3fc87d30b66186430d86231c6238dc0f886cb2001437e17c81791bae1cf43c1908d214a0c941208e3508a6437634790db85ce4366286815ca0df05e483750d78fb216d286ac243044e4014848460f800e005c2be843b0635174e717804b1c36183c662802d06a602ec6be806700d2385482a8e211bae174c0899098a1a7075c0e8829c8c1f183c025806300ca41546eb8e15000243440da8e16a1a305e408a824301fe421c0cb460f9c36019471080611afa018c70a8dd720aa38bc025860ea19f1f043a1507189820eda307c179067241c42e9c17906720bdc2d986190c36188c7188e370c1e1cfc3a287fb0ee61f3c3be878b06120c9484e85d308a638d429d85a10d8e1934345460f82f2065c8528195048238d40ef85a10d8e411c2a7860ea19b07640528391076a386c0168308a193001c008855f2191432e86385b52193) (ReplayFast.packedGroup 6 0x16b4883832e824f20043d04003998a110c70a80511bae049c6dc8cc50fee38ac0cf84431c2a01bc2c5811b2132386c00185b50b6e431c2ae85610c3238bc7198331214201d438e87c10e86429487b8e34800733143fb8e2b0006046c22987d30fb21fe43e087290e3a01d40008100824f375c66287f71c56000c2218e1500de049c88c871f0ee6114c3d9841f1c661c743e08743091e429471a81ed0a25110e0d2819e83db046c328806f0052446438d80cd0e2e1c7c12087fb0ee6411c3be87230fb638c42c281ed1c36110c717855f0c3616ca221c57d21e61abc20b9063043e03620f6c2f70ac642ba0cfccc52202385c7d9806f0b5a067c03581bc833f000c03787f71c56385c7d98cc51bae3f8c71a8e370b4a110c180812f1fa23f9429985850b1616e47188e150c3207b40cf86890c253f9603790992162386a7e8c06f198a1fdc7158dd7025e1f4c3ec87f90f821cf438e90a700ea41bc70a4e3780de16b45a4c17d0379110e00184530fee38ac6628e17025e36e488c87150ff21ca46eb80cd02010cc603781d9076a41642f986af0b8e093e71b8fe51c61000e3fb8e2b198a01bc6eb804f1fa238540018e3508b2092c88e40039bae2d2466287f71c56046c221804f1fa2385412780752142009400191191b7201bc2c590991c36169486487d50ff61df4866806f1bae2d242d28fd11c2a162c66287f71c56013c08d90991c360bfc19850c985fe01bc865801b21612d263fb8e2b00de16b4710838508ae2d22127c06f0b161c7c38e87730f821f6c3a185b5214a158471a824f1c653f460d28442849f01bc1278e150b161c7c38e87730f821e2c3a1909104823f442d28e210b4f0be488b424f8b4e093c7e85099805a4264803505983b24162221c06f0b5a110c0de4fe388b23f8a837d0a1198a02ec6be8fb583d6414a221d06f00d63ed2219c443086542c6023806f0b6a431c2ae85611c5e38cc328844521620c742ef866ea0df385c7d9cdd7198a38843fb8e2b025e115c88147f7998a01bc83787f708a611ac71a8dd71fc6385c86f8fb30ee61c7c39790c8a1bf092c87050c9822642a27f1c24702323ecc3b9911a9f67161c7f147f7998a1fdc7d9805121c13ece7d98dd6a14705e40f081949fbb0bdc1854fb38fee41bc662806f1f66437c8878e150b16432471a90a50e8a1dcc3ed85b5214615842b18e331fba386a864ccc51f6641bc2d290c8a21f33147d9906f0b52432608990c89f6741bc037871f0e3a1dcc3e087db0e863ecc70a858b214a424471a82410b4a3f4471991098ac216d27d9c1a50fef41bc1808cc51f6601bc70b906f0b5a1fdc883c5a903791fde3fb8cc5025243268378301198a01bc03a802d0052428470d8db906be10f47f9832f076a43242e947f7998a1fdc880c04f1bad433e0bc81968fef1c743e087430e3e1dcc3ed906f060201bc6eb90a71c2a01ac2d487f7065e440471a50a782f2162c88447f78fee41be662806f1c420be42c4805320de114c19287890f821f6483985610ac638cc70d843b219e429a881c06f0b120be46628053064a1e0c3fc871500ea000484f50df821204d486f506fa0de375a867c043220d41be8378e351c42433c66280530a7243860d28e14a0df38848678cc51bae069470a90e1022605e4662805300de162417c8075004a00b401490a11c3636e421e91070faa1f4c3fd87f90efa1cf483790cd032a35f40ef9052a1c305e4662805300de162417c871f0e3a1dcc3e0878b0fb61d0c1919091032a090487085a11fa2443c83950e18d1e01bc2c48c171c6218042d9855d0ac2157c2b18e331c5e386c21d90f30151433e70b90cf08a6375c037858905f2331402983250f061fe438a87890f821f6408c8075004a00b401490a11c3636e421e9106a19f01bc2d681bd1c2e331402982f91bae04648708075004a000401680292142386c6dc90cf220638d484e90c1220d440e662811902fa014c17c85a72242441c3ea87d30ff61fe43be8783219a067c0f581ed1afa440c71850cd998a01bc00890c9219a174a890c241220e1f4c3fc872901fd441e17f806f0b1241cc863855d220e38ba870ccc51c2e375c08c806f0b5a06f402982f90e3e1c743b987c10f161f6c3b4909d1c6a169c839855d0ac2158c7198e1b0ca210ec34886750482438288fc57721e544762c58179032e1d143b98fe38fb61fd47f1511b8e3e1cbc854471b809e446438d8110a23300a409380748fef169418087f6a22f115c1924fb3809601447d98e14a22b01bc035860f1c2a435471947f780d60cc23d6c7ad0fee1ee2889c0691f6d44462b09072a1ef19442be90f6a21f15847195105823e01d2880c5872145433e037834705f2105c21e91011c3600b4185902500e9044606681110209431623791049c5b0ccc7e2442f885e132a2cfc05b21110cb6180832c80df167c716859d00de0ccc18090c5065b019419650c5998a167c88790c4a17b01442ca90bca18b167c03783331f9a38b23b5c30100d60cb22cfd0cf0ed6012c710806f066638b41a2833b1c56386c307862b1c6636e4888859f0b36385471a9113218a385a889c125044e439a888ce2100de0cec70d8e2d0ae60ccc2e190c50ed6005c0038e2d1c4201bc19d8e1b0ae60ccc18d831909d20d14715862b1b72183c7198c171c2e08f4113863d0c8e))) (q (ReplayFast.packedGroup 6 0x18847aa84bb83e2414a1e0c58b03290eee1dd84bb078110e62cb805f0c2a180c0ca442f887210ba2d3c05d0b4d172e2e5880c9a8f084c11b4cc588b21a0a60bc44506392d1e2a385ee901b02140e2480192fa120c5d6448fa0aa115424747fb89ca10523fcc05b214d1fde2c4902b0ac6430a3fac2e722151fc62b185b48fdf1f4c83947e5887a19323eec573063105260a489168fb70adc0a947d185b20562247c7870f62123a236c24308d91f3e10a80d28c5f18bc2e145b989e205422dbc4c10a5114ce2dc85330b6d1f2e283815a8f9311147bd47c180ca3f2216ec2dd1f251efe319856300661f547d68fdc8f7b162481546338ac616ca236c63308da1aca3ddc57906311ee67ce900c8f6f139c0a847b58b520cba3d9c05d213d1eb62c590d08f4b162c84747a1868e426a3cdc6971ff514de2c585368f2701448734791855e41e23c6c6a11ecd1e261578f8484af0bfc12b4783868644423bec245217914e602f85388ef70be484e477380be43e23b7c1771fd51bd634b86f48edb1a6c801476b89e23e42356c6970d59061e0bb8186830b05dc0c2414b828a052a186c2f70619093612e824c833305e40cc419182f20642192c2f9064906560bc8194832705e40c9476985c63e2a362c6990d891b0634c86c08d7f1a6435f42ad8d2e0ab2354c6970d511aae34b86aa8d871a6436147318ef61cc2366c7cb0d991d863e587c88e8b1f2c3d2473d8f961e6a399c7cb0f251c7e3b9871e8e5f1f043c4472d8fca1e42390c7e50e411ae640086b885172004145472b90021e32367c80d0d9d1ca640687608e471f743f8471d8fde1cca29dc7d10a7512d63df84b48e371ee425a46d18f7612d2367c7b509691b363de84b48d731edc25a428b8eda0a2a35bc5a321151ad624890828d67017c874423f860208fa344c17b20d5060e2b381828c67017c81645f78d361ada2e9c2ff1fe5173e34e8ff889530bfc7ec448d85fe3f5a233c2ff1fd907160bf81c488c71a7436644438d3a1b3a210c69d0da10e3e181838e831b05ec0c6431785fe0c5a18ec2ff0639107e35085ce88331a6c35a44158d361aca197c301065d08760c0821c86570c1420a431b8d361ae218cc2ff06310c5617f831485c30b847fe40a98d3a02a2185c2ff1fa5095e1d68318832f158c031c58b02f2144c0cb40038006069c00181b500c5044625a828b08321ef207fc05b02f20444843908c80df0c04229832a80c7375c70a805b00c601bc70b830b04860ccc84887410fba1cac07f8e2b023a041c1808257000503fe6eb8e151c2e090c03790910e821f74395805b00c6000c18d8255215a107c0998db9019a03fa20fce151c2e090c49f430b861638ac6eb80630602000c0378e17023a110c70a81790b16090c84687450ee61ecc3ed90070b6a386c2ae83632036105c246825788a6116412b8e348617000c0da830a871b168c7e2430b80de000c031831b1c6a161c1b4830b00ca385c29b8b471c290c6e1b4830108d6095a031c31b00c60e3470b44198f961dba1c6c1151bad0c2e001806f0ac2158c71990ab1c35093e3b9874480c70c2c0378e210b120be400180631c560d0c12781311c2e375c22b83250f121f043a18443214e3852127c06f1c42018c7158343061616b41c6895306fa0c6c413882b00de0d0c70b87cf1c6a108403783430b1241cc88890c7216215747198e2f0b421114879824e871b107c00140638636000c18580390266388420c833300de0ce470d843d203a12a42218e15094e140c22982ff1fe6138c2a28dd7182e385c12190a7127e1d0412a87dd08ce1cac03184cb020a0e3406580228833110c70a84190636385a20cc41900de16242da84218fa61fe439e90a71bad1066001806f0aba158c886430b86160c6e0da8002861736e40378e210b12385c1858e2b08860c6c70a4323811602ca18dcdd708ae4222185ce171b7201bc710800306160ce470d90ab1c66375c22190d51c290c2e18d8dd6861300cc17c87d50fa61fec3fc877d0f060c2418583250646108420c84fd071212d43d684628a6f40c4289d0230b69110e0d38002863736e470b8e2100060c6c20fc1a71c290ca686085b2863701bc00190a721aa1d14719877321561f6c70d856320e507b62628478833f13c42fb4003998a4404662806f00060d4c70d82ff06b638ac1a38e210666067c0f6843d008e0c6c29e857d1c660ca4229846b1c6a375c2c390df0c9e1a0c3f887dd0e82424487041ed998a36e40cf806f00060d6c71583471c420ccc6eb80cd021a07b4229846b1c6a437c082872b0fba1d0484890b71c2907b60378cc500060d6c71583471c420d4c70d8333083e01a43078d7d1c6615840f6441f80de331400183471c420ccc1a98e1b05fe0caa198c5a520f907b62e980b50af218cc6a3419f9bae3314037800306a6386c17f835b1c56067c21e8333008e0c6c2be8e330a7a0d1c7108e1703da114c2358e35048e42f43b58e1483db3314037800306a6386c17f835b1c56067c21e8333008e0c6c2bc853d0aba0d1c71085d3065d067e70b8cc51b720494014800300de0d4c70d83471c420d6c7158dd7019a067c229846b1c6a161c1238537020a1cbc39687730f821fd43b486830c9e38cc2be90b8833f000c199806f198a0d1c7108e171b7204941a98e1b06b638ac6eb911505fe) (q (ReplayFast.packedGroup 6 0xdec0d28f090602045c7a780011a66020c0348023019616a434980750e2a18540d583cb08a604047044693800234cc0278e088b53000408f8d32829b0694784862f029a36aa1e5c06901663edc0ef85a907950536020830102f601a40418023019e321c05982e3029a1a4a317c001017634ca20ec0011a66013408b8f4f1eaa1c5430a81a11ce607841e0437b834a3c240008d33005600b471e8edd0b0218bc184c35d04ad06960008d3300a63d5408b8f4f0b0a320c642837b004a010c020803f1dba38f46e98563034a16cc3df87d9083a42541848439821a01d20d2c0011a66014c0d290952209069608b8f4f1eaa187c7ae86190ac61d0c39d80330ede3a8c0e382f3041a06940ef83cb878239ca1bdc0011a660dec7aa81171e9e16140008d330b5e3cbc3c583cb005600b471e8edd0b02095c1b58b411e890f2e7aa80011a66014c08b8f4f0b0a1e2c81583cb07920c942d78f2f011a320c64284391ba6047c03a87171f5a1cdc49d8edd075a40cc82881c705821dbc0a98e3d09da160418e44399eaa045c7a78585000234cc029878b064a114c81583cb079216bc797808d190632143d08e1b1e8a10fc3e48edd12761e047d6871f0faa01d431981090c3e10e425247c986d61f2249dc5631275386e7aa81171e9e16145a0c5a71c111e867aa80011a66014c08b8f4f0b0a1e2c81583cb07920c942d78f590ac22d047a2812b0f412d0608b8f4f1eb21584797808d190632145a087d51f5a24ec76e83ad06d6385e21e85d29683045c7a78f590ac23d542c285b48f1716bc79780011a66014c3c5872f0e3e1f645a08db980ea35f60898e089683045c7a780011a6600ac01680291c7a3b746e98581075a095c18e836b088a3d143c18f588c4306b43c38ea28653161431083c306510db62b9836d04ad299602387c884af010c12b493b9fba404c26b840d07321cb436847f1844a1fc23fbc56d20251fc62b581848f6704ac03a4117822e1ec61e28d6e883f0e2c20f47658426094a392c76504c9036639280d8822f06dc75187871eaa06a47398591000234cc02881b11c7a06dc751811706ee382208bc0011a6600ac3a1909500ea0ccc08b87b11e11045e0008d33022e0cec0218edc8f630004699859d047e0dea3c3c001025234ca317cf2f0b5f00040638d32878b00040608d32822f0004699833306820cec08b437b817636aa194c329205500ce019822303090dde02d8243219d0d963d1871a80ab01543ea4363896e11ca134c53d1f89075e25f8528832f1d9c13441179e5e3b742b9825680b3166431740018fe201640008dd3037206d40d78f4f1d4638f42c590091faa36e202cc1971b56015c0008dd3036a3a8c02c8edd006606bc71e856d04460d8a02cc33303ae3cbc0cb8dab022e38f418583ad00b1045e0008dd3022e06d475190ab1eb2089c0cb8dab00ae00c42b58363830a1cd430a8e21214e382208bc333032e36ac02b80011ba63d140dc8f4f0686162c7848065036a06bc7518e3d20121cd430a819503c20e347aa4059816e35ba000c0011e8a0164784806506d243c202cc0011e8a04cc01c81a71ce601640da81b9035e3a8c12a8e091e9e38f43b985650e7e1cdc08b833f06723cbc76e87c9087a3d6418b8225075a06140178d6e822f090c08a893a80b300047a283731dba0dec7a783771e5e065c6d5805906660f143fb40018002382202ac7370309000671080551e12115c23d847503ae3cbc0cb8dab022e0d0c2c485a70f661e143c3872f00023eb43d887d906c60dbc76e856320260e441b28fcf080d0d9630c85ae86c705641718b41015a299202ac1d71e5e065c6d5805500720d940dc81a7036a06bc7a78e731d4638f485382430f5a159439f800100c61cdc1a781851dba08943e48f5883af065c05f8daa832f01840dc81a7036a3d3c7398ea31afa075c76e8363032e0d3c19c8f451e1243c470b419783ae065c76e47ef872210121b1c1d71dba0ccc0cb41d7835e38f40dc8f4f0aca06d475181a71ce6075c19983631e12017c3f7806283af00f40d78e3d03723d3c0eb8d6f005e15940da8ea3034e39cc70d8dd30f923d64704822500b606147bc90a69c3706d475181b91e9e01840d38e73007a020408481af1c7a088c80487390ece386a392c7250e7138860dc8f4e9afb162c3f8c1a71ce5065e0dc8f4f034e06d473981971d4510e62928f5c832f382402d8243032d075e01b808303ae3cbc6be81a7036a06bc7398e3d0b1610e476e834b0fe110e6751806108720ccc1aa80811e8a042409990ab1c12374c86a8f58887315942c58ea300c216cc3ea87d30fae1cdc21c876720123c246e983630f9202047ac8109044a386e13287ef84863822301c0e7057a13c40a941d7810601846eb8f550b0a00dc3f78081034e39cc0da81af0c063a8c71e8e1b1dba0bfc12b83ad0a8a424c81983170046075c8204e1b80c21fc41a783391e8a3c240998e179f9238246e984530b3d1fc601a85650b661f547d687372026403c1c881c721251fbe041806106660d941b78f091dba1fbc21c8fb51ce51fbe2b187ee8c07020c03081a71ce6162c70b83330c060dbc7848edd08721f4c3f84e1780c2020c6eb8f550c3e3d7430c84090166147470ac1ef02b9375e0f880b29b7306bc71e85650b69180e03083650c063cba6bec0610c07) (ReplayFast.packedGroup 6 0x42b602f8328a157001c7e240638486018a807c0350ada403a817c017205d425e84b873a806715b4019435d86ba0eac18546118b421842853c6490809426e2be909aa1433de4807509f867640aa84ec037014542362508499211506ae08d845703550dbe2bc803d06de423284dc36b21351d562b787550be541e60229078a13710ec18a509980a60c92848c5870b69423e2bc836b211b0eac18c50898db62b32843c61b0b6116a62cc85a8821b013c08690e48edb13ac15f876ca10713b4045808309960a440aa507d9f4600fc7ec5079846a3fea837c4d11db9178e2f185dd0ab5411e0df80ad208d41ae16f9048a0c7152429e8674a0b3142c0ad50558e1e1eba824c50b02b9411e169860516a140b616f8158a04715f4532864d204302740ab501385b20b9c383500d9d76344419d8ee8833b067412a50098b920e3a803c2c508313d3e2798f4e9fb313cc7ec500381ce08f27fec2a11ea93fee2bf818c9fcb13cc7f2444181d211027c5c2bd1f151bd626887e30de93fe620686ce9fdb181c7f64ff38046154c1c74ea38bae3a8a7f6c2e508413fae2738f829fcb039c7ec4fe389ca1414376852c9fb30b140a94fd7858a3e8c1d785f69fab18140f24fd3811a0e627e8c503093214a27c2c4e51f092b8e3028ae30d893f3e046814e8f2306fc3c84fb38cc208ba7c9c2b91f5d3e46159827505e938f671e88029f17039c0a745cd83ca17341ea4f858df63eba7b3c4dd0d553d761ff84e321753d662bf857b06353d560df81ce9e9f0b147d74f4589ba1bd2797c5e31fe21e2a784c2c51ec93b761c483989d471b7c16685fd1ce714043ea42598cf6096271ec7a3085138de16686c09b6318146d84db98a0236e271ac2ab0cc21aa23e4c7d50c4a12c43e487e09ba70b0c6e94e33831208da361c5ff0d8538c62bc864c8d9b1b344034e2f9f1a1aa2716c19d04a138ae2fe87d49c4312ec1c94e0989ce382270dc5050dda14aa704cfbf02a600fc04a80db0045374e2728dd29bb7139c0a944118822034a6e9c6f70fc936e62fe86c29b5709e403b81409afb3e8c27981d91f5d35be073823a9a67103c2384cd18a0612642954c8787120f522dbc5b707793216077823a990717fc3ea4b41880a14ba49dc3f30f351f962f38fae8fc7201c3b085168fab1f8c36147c98e560e623dfc5071ffd188634c867f042218823d9c5a521151ec63cc83ce8f3b14041c487508f17402c33a47878c0a1b0a3aac5470b851d46361879907a91c9607a81528d271e8c2124621a0921b12216c42d0995052e33f86c081af035c0a545cd8eaa1e722e0c5a5065912ee399880688970e3c26543c18896111c1c6c0470f750dee16a827105e90d861b0837b00be0174657437b86c2334402d8cb286c3013c02880531bb506ae02883450b2e01d48108324809b1fc4112872480033824026837b06c20e3478481ab035206dc0008e731d461c5430a87728003000425d81ab036e0f0475143c58c2214fc2e14001809a0dec1b0838d1e1206ac2cc80010b9a34ca1b0c1ab078a0dc47a283330d260d843d984bb83560004699802b036238f223bc59703290d8638a861503560f141b08f09035206dc7398ea30ee638221e2c1ab0b8216fc199804d0b320dec0008d331dba00b40f881b703623a8c71e856d0c22153c1e087171f5a1cdc7ee87f1030a105c23b8f5887831a4c0008d330f0e01d20d5c0011a660f0471e81ab00a21d420d5c1ab1e1201342d1837b00d238b41e08e3d000234cc25d8d6f004e188484a83c48c433d3c3108edd0ac606ac784804d0b460dec0348e2d078238f43ec85b50b161d42310c1ab1e1201341bd838d06ba1f2479744bb809a0dec03484ba8b5f033c10e41ab9e9e00046998589068e06ac012802d0052009c76e8dd31ade1ec47a78589000234cc1a383c11c7a1f6431085af1e5e1e2c70447b1878238f42c08f4f22123d6411a81d3031906ae1e08e3d03561d460d08e7283573d3c0008d33068e0f0471e87510e2a382430a8773035518861e086211c791d460008d33078b188403a43c19e9e0dec055804d0bf200046998c83190a00ac1e28f0900a60d1c3d880671ce636e42b2802b0e2e1c5439b86150ede06141e082a7037e1d423d8c7b106f612ec02643c586f6013403483c50f7d1ece00087b31a651d462c580510782433c10882cf0ea11f261bd8069009a000469980c30f7f12ec6b7475185161d440f247a18a0a110a1c6c06907191b4638786d08f17000469990950e5e01d42d3802d004e3d1476e8d6f04af16041b582568f03162c2da471f88a6422a317c97d13021b5c4c141018b0204022e6c34106763cbc76e85a98c6219e22c2c655043911a64b383dd12e91076021831686bf0d7c3f243cb8b9a07121bdc62f1b550c260168074829b034419541178a9e14fc33a410180921932026c04d0f61036623484650995013608b8f4f000234cc026833306b20d1c1ad83531e5e3c247a28edd00860eb4184830b062e15742be8e3d082e10f47ac802b1ba63824114810d019a03640c2404d800234cc080804d1b560144739804b1f6904060a681171e9e040471e856506f63d542c280011a6601d40d2d09521ad05360008d7d1a6504061bd80011a6605346e981011b5601340d28075024a06ae0d68ea2834b040420e8daa820305346e9804102f6)))) (q (q (ReplayFast.packedGroup 6 0x41e55381e28033079c5da82d91f2200645dd8a3f020e175c1108a9505a2457a110c10704412bae0df8fd48033079c16c8f9104e20dec816828f056e42f485f80670c261f5405981a70012006409c814101f6127c5a18409020e3cd20f3cbb5206a0adc895914f22da2eec51f86d70bae079c15785d70dae2a548668aeaa2db09ac560514f976a041c51f8bbb04430aac2eb8b870bfa0fa4739870d0c4a0a0405b914f0fc1079e1688e73170d040e168810283930a9c0e482250442079a117c29f045d2ac6558825d15cd445e87b9117148145ae83e9020a2c3458455f50198b4a40628b4c4c102b90a2e0df82a70515172e30283d484df3d3c3da82c50d360b648958fa31fb209bc11881ff040a172a8a5c2d504de0bd289fd0f716de29042ec8bb6a1ef44fc2ea90f6a27f452c51e43b185860ec27b1c49f1ec52a1e161829c8337066c13990bc877b13a41df8a8707793fde00c801301652a1e187840894df2cbc8b48af4845b084411641079fee2eea081c4ff227d0016083800502050f561c483e107a91e6e3ea879b150d1f563ea8a810bfa29ba3eac5ff0fa9094e10c8252a2d30974560516787d20f3a8b2cbb902962ea28b1c3330811458612e8af2a2bf39cc558515d8b3a156a3cdc79b1771456e16582d316652be632890630d19294657c8a5105a22a1a8acc5950329286650c825d143d455e0f8820c879707d41e54fd5859e17fc27f86208ee33f545c241e78ee2202435341e383ce0a040f1515585a236e28a9c01b001a028a8a4c30505fe111a119c2bf04660bd256ccaf5177a19fc5d5466795b22ccc8a48b2c8cc7199c29a8662a2a3352c67080b51b0d073e15081cea29f1d240e74d979b2e356c05a8d0ea2232d648888b6aa29b1a3c75447ff803a003c050418b83161ffa87cc2bf0cda13ac18d4b4ba1f21fd25a1cb4b170a0fdc5a14b4b87d22d2a87cc1f101512bae5738aeb0bfa43e2881d103165d452e2ed8b6aa2930b447398b148397072c35351478a9e151c3485145861e3ee25a5c3e31695450e2bb85f0a28315ec2f8513f8cfe1b1282ec1f320b939ce2fe83e91ce5124e207849309d20c3c2234fdb89d23f6a89ec007016508ce11987b4879702241e55003a27a2eea2e3c4f31e9e400c2e380a881e313c415e80f0a27b2ef436d8b2ea277287c59991399f6a2c5289bca3f177a3ed45c35135846e15fc11d45cd85a602b4302850107c20e242e64e2d85be38b2868c21321a12b8e2808ae28b97172c14e513389de179418d46f38086419216dc2db0de63e42897d12f165d3f5616980ad1fa944c62d2868c95f30b3c1698af89943030c650512f8c162ef2369c5990da508ce1198fd88f930fcc16985ff0f911d46280875083b313cc7d181d9063544b60e98236a0071a6c22180a90a1a1684801512b85b20bd2894c33919fd449e1098250a24b2d4c0a55123897e0572890d05302b1447633782388da7166c369511b806e02023efc06120a51f563028b848f3718045c541e58bfe17541f987d50f36189427a827d0fbe057c3a781e4842f0b9410b511989fe1b0a332c7e90cc9079605581e48c171b7c5da460981de08f210bc60b0c12085a88bc5d916dd44562e881cea2230f845c2510181ce3f645dd50039f0e3fd20fbc2e50a1a3e1c2ad90210c1607da7c0c29503b91ffe07582368bef17942fb47878a021e1a3b4c32708e9181e30380a885770aec1718f8b1f02025404d84b7097a1da43ff80229adf0af43018f8b1f0212dc26686a90cb635bc80182932201442e17380ab2215443e1f1832107a141fe24a840f20fd44060af804120a11ffe10a87fea04302c488044bb9e8a12ec76e40f181e24082886c08b0779441e2868ffea20b19bc11d510395ea09844bb4edd89ba176c76e43678a7a0d9a0c9c615032544060578022a1f30fa426c8f70a1ef175c51750f3877e0dac1de50ed842a008a10bc2bb0ffe3e3c10b855a8e4b13a418784c5088d067e27882bd0e4a1dac0a98769033e038401150e980860e1a872c15302aa00fc05250e182aa054c01f9050a1bf150429e8690a1af010c18e46578cae156a0e2c08903891846221861101511136187849f0899435628682e70da53b7604983e11db91d362ed874ca1a30b7c14e50cd857a1c927b7c5d507e63dbc7b344c5898a0eda7b3c5d51ecd1d3604981ce8e671ccc3a650cb857a054a641c2d3190542b686490ca9c571b74715509f867e42b27f9c3031fe50ca619f83288f5b016c3d6419f8012067a811c57d20451b0e16986c2a1231584848506f80a6427a823c3dd20dd3ed628090469adf0af46b74d7d858635f2087c10f21a9052e168814a8fef019c7da4477806a1fda02fc05f08ed38d626c8e349c370d44876472589da1c923bdc4e51c350d7e023835e86630c04198405d80ba1dea85cc2d920bd401e15b8f6483b715ec0ed4231846242e260bc57d182d3e1615c8f848f6b13cc803406b80d61ed2344c0490d11432e28680a908863ffc2d08690a1930b6482450c38a0e12742954e2b89f60f9471550c182aa41f405250bf833641720a5c4ff0295408e18a84f1204538261608e08888714341738442896b0e2426b84b4a17b0b7c12843b988120ee21d8c5ed0bed076e02081db03190e8e1d183b1099542e60678584982f011c60b50b18b461832857c577217d) (q (ReplayFast.packedGroup 6 0xc943c2872f1f5a1f648848c130cde10ec20b8c050ac6438a5fbc583036206bc26184c7219e1d043a19085212a1cbc861845308e243dc62e8c0717a6167c08c8bf721520ccc1a990ed188543de0d7832506662f241a38c0d206a167c080843d17f12f2619981af17ae2f2c19c859f17a22f24876c43d0201421e2af908698c71a6c34e8adb15fa1b6c57f4bfd97c2319419d8c5695e32f3460f833b18392a4e60d8c03186614e462047eb8fd62f5462d833b18951fae3f58bd1068a310a3f5c33706a22f4a32fcbff021e323a113c5890cbe300460f8bf31856091c22e82271525197e122865f18262fc46038561044e193c3f586b28cbf1fe43a087230cbe1174631810f17ed197e122869b0b3e2bc454986830cbe2ff286cc58106bd435e86b83390686312a86bcc5b069e310a861c69d0d1d42f63468c2ca0e714f434550698d421a7c0bd82ff0b02156a2c4c5890b16307a81acc5d189a0cec5eb50178afa3292802c563067241ca10bc69d042d3ff62838f9785b20572751c56d1d453dde7bb8f971a1911be23787b29fab40143594fa584821aca7cbceb706a23bfa7bbcf771a4a0cec7684f77866e0d1467e4f7580c20202331c0350836089433187f08b1f163c3854f73844a3b020c3c035030d3d8e27484469d47405c1864e9b80063ce41128e9a9c7b00d43f88fa506190bd6159823905e91fa668f8d250d4a3482331c7e90cc535be27190710a4d329627084911ee53216109826d190931b617190d8976f0ae437c85f6973b09741774b6b8b3a422a20fc5df083d19ae2f4866b06352d5671a86611c79076616181d88c171b843054b49856e44aa208c0df08211e1e1698786968713848614b318056000a310c2d10c41293e1688a4e965b33c41a58d1c96531a2c12a47cf81ba1f3a558c573156108ee21d823a817f031c05f8ca49647346405d8d9e95ef004400380a095e72c8c23e8b2892b70ed44ad4ae794a2299e6788a671a390cbe29e832e84730a4c146823881ef034407b4ac389e60c6a55fc3531d712ac6021864c94a32944763833b1de92a9e5288cf114cf0ce46804a51868e0d4c7564a4189a2133c5834a1989a2133c53347cf88261f3a4ffc4f31f46020c86049fb8ae619324f0c67f164d275e26a84d1099e275a4e4cbb308fa2e921dbc4f1076d270e0bd8b48936f09dc0778f62886f134c26a84d113c110b621b842c935b05cc0b489c292f33b9c78b83471a1d25d62bc831492b715e486b48f382d226da474c50f12351dc63b88b2691cf152419548c780ce449a425c4d309a22c3a3f0c2bd1f1e43b414e47d58a9214f4337418182f606042ab854522391f3626984d1099e2d8a3b8c47d1641194611d8651226a44123b5c4f708bd1d3e2418b268e8f004c00380fa8d9b15542a186748ccf084414546579eca19d22e5c57f0ce1171e2ad800f03190aa6173869d058a3e3c2e3414f813603940a74019a1b60062150c009227908867c386570995066e4d68167153900665de8019055235f40cd41e78a0202b42e5419b80320aa41108f4f0ba2079c166819b0cce1b7c739820d1fca0b1434d82e31f1e41244638a3509b60a843f046679f4602347ec80db11ce23a451e866715020b8c8b581588ccf06fc7fe87470e9e1dc2154c1e702ce27f206bc2a901ad136e7ec80db22d640b2110c19b0a61035e26d80d683cf2cbc0cdc0190572066c0f2c2d903c709e417a419b803209bc81a40199776066c12d801913922ed436682cd054a0bbc3ba8b531b722e1a0cdc019139208840f181e51662059c16689ff0cce2e246dc8e73102a1de40fc88f31482445c150860305de2b0c12e8af7205a079c0cd466783ca0064598816713fe088416689c9150a17fc1068f6b16de0fcc5c480ad0f3907960f281f903ca00644e486cd02ce184c3ea866713f91b3600c8b2e8ccf3dac88884071e690aee2788f7683cb00640f1822113920aec17190490d9a199c0b382a50ed607945738b7d0fc2052c7cb8d6e83cb0a941668db91ce620540f287cc8fc30b345738b7d15621c365aa814a8ccf287c2eb86668d9b0aec00c8221139240b47ff80ab015e12dc38681670ed61b3485f828f21ca079e0c081e68d9b212c36688c68ed7265c36689e88e1b287c8348b148577006410641e58bae43dc50c86031421078e00c81e3166205b44bc41e38442079400c891b05763dac38689c903f2175426e83f30ed629442ff81e283cb088400c891b05763dac38689c905be07e40f2876b94b605b449941e5a2b60792386cb0902da256a15dc01913921dac50f8b150576175c2fe83e90502189438687e1016e1d243c4476b82da24944b286cd87d23a8a15dca1f162a175c73942218032272459688e711d2059c0b682cd13f625d41108af30d9a3dac3b582bb2222101c8b08e9a8ed73ef45ce82c1176e2cb44e48a810e262afc0738f8b1f0612dc896829302b91c4e152825d1c6a1c4c80a46cd95e62edc59682a5139228f410682e320922e148b284bb102a2dac3bc860322c20bba110c019165a05b44ba816713f62edc4e4869920d63ffc5d484b709ea3e0c5c28abf04423dac7de8b6b2222101c5ce84dd071231b471a840d0d9908865c2902d176e23a447389c9147a3ed425d8a8116d642fc0f3c28f04321dac81041e38f9224ec31280b704fa3dd200cc2050031) (ReplayFast.packedGroup 6 0xca21aec35322510ca61948ced067a33ba194c349066e33fa14bc351052d0c96171815c861313a48a4429b8d3a14147c3429786020bfc1ab83451d550a4681780b284cb19c40778fb884af078442a4037806e43a2127c53d0a8e17ca11dc5070a55089e3368c8483630abc2eb84d30d5506b61118031030a00cc2b38eaf06de3c020d5c4e10a51068601a8fdc83333d845da4189825e1e4a092c3c90d9d043e26180fd852e0572037c69b0d3a1bfa031c1790c9e092c29d824f033100a60d081ad00510126350869f06024572014c1af0d3e0a5c34e829b04a206c40318bcf183630e460180510b16043c6208125005230c403787d90092425461983090b4a046c34a846b186d01be34f869d0c6618641b08f9b00de30ea024c58b00a21f4c3ec861520224254359832501fa0c22014c1af179e06c461c81250b16014435084c9098612f40bd82ff0b0241a480c85a1186630f401487d32022169c3de8c370786030461a825717cd00a683485a1187a130c0bd82ff097a1a842648581203230cc02481af179e06c461c81250d3e1a6c0d58c3f005206242e541ab8b1615843c1909f0b6630dc61a861b211e30ea014c689098605ec17f84bd0d4213242c0901918660a4434d829b20f22fd401481ab186e10ec328412586a60d1c6188c330b4a41a2087c1af00c62f3c60d8051180606c461c8291053642943a18615212a1f4c087812506660d6c1a98347186e30c461990d90d1208ec0804125a12230fc83c8bf5005210e2087c1b100c630e460d8c03214a18543e9858b035e2f3c10381d51876043c1a38c3308f2421c61e410f8abe306c60190a50c2a1f4c33d858b152616cc23c806f8c3630f2031c1b1035e018c194810f184a3034028859521ea04643a19095044e31340168075066640d43c9821f00de04947fd818d18f614f438f877c80df001c0228bf900de167a113c1b1184a04640928689043e1e4a092c1b103a603045f4410f80c60a6c14b8251021e04941b082271802309c123861b15f5089e09283610b0e0ca402890f50e86185484a87d3210e303c08c8793043e089c1848c4e844f0d8434481d301822faa092c5870652186410382270a6616c4199835906a60d1c29a855f04ca091487a87410e461a0435e81251892192c62c412582021a2410f879302320492132cc21183a307c1ae8c26844f1f4c3eb87d90c2a1d9c84a90f51802013c123811904ca0c2410f86891839043e031832905360a5c128810f040e082c1138c011852091c31a8c63185d089e08784c70b0e014487a87a50c2a0ccc1ac835b06a60d1c3e985390b621574113821f0f26046460886371811089e350869f02f6089c34485c70b463142087c4c706c214dc2af8c0f021e309a29bc5870b621f4c30a853721ea15ec61445378ac6014429b45639802091c57d44c78b0e18641b084c7184e3004614855f0af616d43e9901100ba158a2bdc3470ac711e460f44c78c320d842c38051206218543e9810f1822303c863834708f2301a1b0c6a10d360d82087c051206218543e98743212a161c08c8793043e043c29b80750182431c2ae8025031a07540e98bea821f04643c9821f00a240c43a1909506120ccc1ad83470a72089c23c8c510202436421d8bfb021e322a23cc6a10d3a42c2113c67b0986131c23c8c430202105c21e843b044d14e662d8c4b18e6168c8344329836206bc5eb8bcd1796162c19485630af62f6c2d18bd30a7211745e4834317a9158e85286150fa61d04391805b048a162c0d787a50b620ccc29a85630ac21a0c5e88bdf08b2040421d8bd48af71a8434d86190c362f641b0c1d522810ca685286150fa6162c0d786a10d3e1a740bd906917a2158c80285b117a61864180855b0af62f6430d860d17b5018e0d8829b052e09440d7869f0d3a0ca4031913117c1018e18086a109921a7c26184bd0d3a05ec0318c25180230b402781190b4a406483486950afe30742358c2b0612308c2c4871680c7014403185830b4a31f460a87f902321d0c30a90950fa60c2462b8bef06660d6c0808c77087a10ec32f430986a60c22031c05106021a8434f869d02f641a42ad855d0afe0d8439780630d2a11ac578406380c63052578c69f09861a74263868d08e51cbe1b0869f0d3a303463e8c4d18f6046434a802d00ea11ac38b8c6f0b133eb470d43618d3e1a741b08c7d189a1a541a8846b18dd0d8634f869d06b60d4c62b8c4b08d61a52194c1b105360a5c12881af0d3e1a74194906906c22ff457890350fd61a542c484530e5e0d1c1a98c428e5f06bc5e48bd286c30d8434f869d0e5e1a345f0472f97e22f943974bf18d3e1a743468c1497cb090c08c8be50ee61fe462e4be58d3e1a743a08743210a4254854807508a600b434a8c568e5f1a7c34e90bc865306bc1b081b105360a5c128869d0b061cbc6128bcd1802307c61683470b4230a41948715202243bc192432982320d1c060807517ca00b401481d3183a2fcc83c8c2b0ac2442419487d31842404412b85a718451cbe2c181af06c206c439785a118fa2f8460a8c65068e1fe408c87430c2a42543e98bef818201d48848bef0052323c0e9907917fd1cbe0d7836103620a6c14b82510d3a16ac5fb824317963034397868e824b04bc0928c0b087a2fc2397cc07068e14f42c1869f09861a6c263845308e2))) (q (q (ReplayFast.packedGroup 6 0x18340c785ad0042003c45388b111a60de42ea802907923d5c7a38d350bfe04ac05d885510423dbc6d682a5055607bc1e68f9110c900a62ea830105fe00a45ec8c7f18be313c60c80530bf640ac2b68f6f0f0a0aac1578737030d003e2a8854304ae17bc0d3854b0c1a063c0108303001e00742738523056217f47ab85d511460de469c80a3018235d2158c4e70b5a22fc42182b11edd0c0e2838303060a03f607e84ca84af069c2a5818f0a860fec2e141a786020bfc0d3837f0372063a0d3c329031f03d412b81a70aa2150c180800f05fe00741c1837d07f6099c2f788fd06120dbc441889b0baa0f3434e829b0792139c051818f10610f3644485510a96183445085fd1eae31fc1e4436f87f60f6c1b0836f059a0f3445e88d1071217f43a880ab015a417c171885c879b05b41e6807f10410f3615285fd127601fc40e436f922222fc46982a509ba17541c48f670976059c402885110861cb47e98fbe86c30a6c00b801d0a461fd46eb80a886131b540d3825706020bfc1c1826711fa10e4184883102c601fc40d43098dca059c41f426789ca1a6c25e4257804222ac18082ff08020df211ac6d7121906b66b880b71b59069e00b801d217207fc059418f812235c20c1c50308e103d6455802181ea06e40d690c90042060c19b82ff0686239422b8dea8307131c0c7802101ea0ccc1808017001e0bfc0c18eaf010204240da81a706de39246f287f904861d8a0d6c18f1129060e07a8333002e003c040830100420d3c0c1843b1c49060e1808021069e06b474580f50306069c72d41ad831e09e444a41838042063c18081830e721d9c084834f04ce090c6f94183806a15b41808021069e0d840c780f50aa2403c0d687f1030a071c6e08f03043e37cc12182351aaa060c780864322861abc358889506f621ea11ac00f003a028407486cc831f008423c818f079a192c1e682ff04ae11e40108235068631341e4916284af0ccc12b83cc846b08d41e6864b06660f3423c82ff0602310c1848234898f06e407a4235846a11e60108349069e0cdc1e680f506660c040dc8c5d1dd20f247f343cd81ea06d401080f505fe0f340dc8479066e0d0c76c447986020bfc75b834f1e0d10e628384e70a550f3601080f505da06e41b7c2ff06de0cdc1a18e8086df0c0417f8e8b069e39ea1b0c02101ea0c0411a8337069e0d240dc8ee8846b00840c7c0f503720c0417f818f1d5e0d54755418f86860cf475d402181ea0bfc010818f037208d20c7c0f50372063a12bc54b0a860dba0c7c3cd031e0d846d184391cda008431b820104ae3cfa21cc1a701e90f36010833905fe03d40c783611b1a069c31b82011c9a3b2c12bc3cd04ad0d861b0818f8666063c1818305080a11e420443af85c641221b0c017003a07de10080b283eb12dc0a9418f86020bfc86b8c6e804303d41808021034e3962010c30101ea07dc010861906020bfc756843b1c4615b407a81b91dea162c1b040338b220dda010c30105fe3ab4199854b0a860084773834b0b863bd2010c30105fe3ab421d8e230ada063c62d80f5066600cc0fa80211df216440da8e8903723bd41b0c5b10fa6185426441f5860203d40fa81f7836a3a220fac033060237c4121902d10e900ce180803306c23bd2010c5590aa2152c2a18021002e003c2aa801d08121014059860d09c607d40fb40338602316c1998017003a00cc6eb8ef90c3e10e2019c00f0666005c07a8301010206d474482ff1d5a10ec711856d006a316c2a18555003a131c299873f0e6e1dbc0c287f10066071c10f8efb1b7e1ffc05280e9075e19dc1848f4e8a670c04264c7f91be1131e1808d93016e354a21dc1af01e910e677f83098792102211ac2351d720ce478b4235867e0cd476340f585fe0c0407a82970666152c2a185c301ea0bfc18082970c9208d214bca51068a0d6c1a88eae81eb08d426480f50c8a0a5c29940f5899208d426382ff06021fac7bb80f508760a5c31d8303060a23bc240848511ca23742758f93112a132c370850912190a5e18082ff0a6e099619b834319e503d626388ef046a131c19980f5080508d614b843881eb0e442648543001e0c0c2aa82ff060a00741328cf10a6618ec29c821f061219bc20b84e91f7203d41df82350142331c0e380351d4514e62a185550ce20c263f4890684cb150c2aa82ff060a121424588dd10560994184453386020bfc53344c985fe0c04199854b0a86132455385c31a3913262a1854b06660c0426483370a6513262a1854b06660bfc678830119da0d0c2e18cf2898f131c2648337068a0bfc1a18cf30666150c2a585c305fe131c2648345066e0a5c1a1864919e514de6768535869e340a264c4c9098e0a5c29a830105fe0d6c1a886491d5d14d618082ff098e0a5c2648ced069e192468144c9898e0bfc18083330a96150c2648ced0a670d3c2e18d028993131c17f83010666152c2a1835b06a2170c75744c785fe0c043f5843908760c0417f8a51066619241e48303060a2d0423cc4e308f112f6181830508f3141c265443b86020bfc5538d1d08720ccc2a585430c92170a21cc30105fe10e46788d01066a343a21cc30105fe10e41a0834d1d5910e618082ff1d720cec77343c986060c1428e852309950f0e7bc87f086df19142e1436186660ca62a585430b850a5e14b830105fe) (ReplayFast.packedGroup 6 0x3d6c0958b43104d003e006817f002a006c171800e8393057c05b820d0032134c37183f902e6211415785d71ee22d2c44e85fd1109057e05b81230e1221340d686d5014202dc10681230a8a154c2f88697001a05fc00a855702f6006c2eb870105ae1a74007867102be1edc0f881cf1c7632040608d31036a3a8417581c910d507c62a285570ce235b40e7c16d025603a4413415f816e02840d6812302fe006c10682d7002a0034380869d001e14142eb86d5011a073c2a2855702fe006c00a800d0d3a003c338816d104e057c7ff81f1050243520e7c2a50d4e073c7ff865e835b02dc44840a1816e083409185450aa617c42a6800d002a006c05081ad0daa1c243068845105e175c04782ad100a1c8426f82e320be412444280ab1f6e0fa425d80c91aae357c314887f068e0a8a0d6c60d0a8a154c2f88845105e175c0478d71169616ca05bc1230d060bc40ff82b5056e15142a985f1001a006c05080150166418400c86e3035a05a405b468385b23e3c261815c8d03175c426467785c6172a277c4ef063507d60fa815c8be71abc857454f8a9e17ca088c40d09fa0e24088466fa21a02ca335c0071f91195e1628ac28acf0c6432683a987520e7421584ca88c311f42304265868a09921aec34b06b9148e36e8522804313840104227857e089a1d3c4ef0cd5061e2b68186839b0e9c2b341b18dc606c20e4c1cd0391067e301819e8c770a9c575462189fe188231ac4fd221d17ee157874c8bc70b4c571418b84ee062a2e5c69b150d171e37288908b6b3dac10645b38b8e172a1bec5d10e0e3d3a091c01b0c6a048c31d85b31f4617ec36a85b506fa0b9c2f1437d858a13cc1be45fb8246224431d85b30c6a17ec0b982e305be0b9c7f2886710b221cc47a829f04ba40543ba8b530cad19a612e8211045d16d67a785b48caf230c3c388588bc71b5400c86570bc6223a32bc6e90dba227231ac01b09ca18ec16286351ba61bdc2fb90c08c6b18d4413816d0cd118d631d82c509ca195c18d85d10cd2173c31a85b3058e23e44848e73119519a609188908caf15142ab8feb0cad197e43b825d10d5112e195844a8c8b126409e463b8c66048e34d81228c6b242436f88f88c672244306c167106d17ee0b681731049178e37089008b9f1bb43da45c98d3a0b9c7c742818a9a155c348868d0d9241fc2d9812a82af13cc0ab412b920621ac33088d882470b6415c8f8e82430484091812b025a32a2090c28119c6048465542818252047c6dd41cf900a20243a58779039e0a0417745c78b8e172448745cb912e223c36b889c8b6f138c2db40b7907a175c4164029816e00a22e4c6df11fd171e36d86e5120116d6006801b01420ec48a945b38d360b147c745b191221b9c48145098d0e14222d3c3df190d11a61fc83e712cd0fbe28783ef08d225721f7c3e507de25522d1c26519d9028e00880070145167e171905e8b1f13f41f1832107ad162617185808a13142423145878056014485090ce8b071fc432787350fda1a0a03ec07d00f2008a2c0c50702b906862b68305204a06822bfc0691f9102fe05f8b2288c3103427b846080bb017422e87f28af7010c4ad831d0afa0c6a2b3c5c9010e0e3a007c00f0fc1136e00784da833f003c0cf4563801e408210bc00f042d15860078e088ab7003c2f14559801e3eea2aac00f0cd115460078ff48a27003c2ad4023801e008a0d2c2f90b1d01562c580510aca00ac28990cf034a01d412f80550f0106962b281a48a27162c2b285128a973f142a3838e8a871bfc00c453b887a3f7a29bc4d916a9123e01e8316860b00ac027807485ff1704238405380a60d142474267875a41420d3c1a704ce29ec2fe8a7e84cf18143008bae834f2e0c53685ff16fd001622980048043103c2488446803b039c719401785be09b43b2400f802e152c2aa81a705fe14dc00784990042139c7f586cd0d161efc2838267060a3e1c00e8c8e8a6f23bc0b98536834f069c29b436f8f461e3a17fd0cd002e150c2aa8f6506de0bfa092c4ff0d32103426785170f862d4c3d486c10d7e117c1418124802f005c44a816d105514e628284628a6f005c44a44c98a1a1322299c5d1208d148e27d86c289931bbc2e744c784161bfa25ec4fb19050076483886f0cc2237200bc017003a07fc16c904c896b357c0608d1288f30b4c30280ad0ea10d8619f835919d90c1643d890d0cfe239217fc2ff060a03a41b0443b868e33ba1eac4b702b90f362f28f4e879302b41ea439789e60b147a7837d8bee0df21bfc2c30fc90df62f390c086f31be42f38f9286df0b143384157858a055a1b0c4ed089d0ca6173904886133d9c2ea88050e5a0e5a181c70700310c061528e2e85630aac7c68e3484d7084c13582d504a10a6e1ee86f484af18dc05442358d8207be7f78516831f02cc3fa40f58e6212d2007c0f5001e100429786fd031e139c44a81a782ce20ea0c7c00f01ea100481c400f801e1a6c0d383c909ca08ea007c18f0a96150c18082ff001e170c0dc837e816f02dc05d8c9a8053328c0608d40801f0d84007402189ce0a6a007c8fd001e008411a89108043003c36b8906801f15442a5860d031e16b401081a707b6095c00788ad11a2244445e83790a0217f40f7802917b60f220f7cd39005302ec31383d50e7a1f9a007c5510a86095c2f781a70a96)) (q (ReplayFast.packedGroup 6 0x3542f88862865f134c27b845305ee0bf417c82ab0b2e15343308515084a1e8c40186ad0ba219cc6358c7518c2314c1d6839d21e60cbc5f680c117b917ee46f85fb02e622622fdc4cf09e20bdc17e82f905f61f6c06a88cf0be3109c1f3879f0fa21d7c05583d08bdf0b8c15181588b2f136423f454d8d2e0bdc17e82fb09b219842a643b588be02842cb86d5079a006436a83cd09ee0ed444986e911f50ed636a8f4f05ee401c7ec8fa31fae03541da85ef0be20d9446d45f18a2a311a2f7c5151889165e22f82f705fa17745db90071fb203542ad84f711b6133c21381270f8a165c28b436585ee0bf417d84cf06c9177605088ed0b9f05cc449445f88be20a20b8c1711125172616c83d48b8f237c36c88e08b2f0fe41f388c88af30b14279857b02ae011c60b831d0af2195a197c065065e406a2bbc2d907aa1f6a22fc16f0ab50f6605485f9088619ec05082fd05f20bec46284fd08be1ebc387910b07b1156e05088ec86df0bdc17e82fb06dd155e17e82f905f613f41e7905508bd0dbe26b839506de109a2a9c4e307fe14a207fc24b01fd140617b82fb09ba38847a240a19ffa028444943eb8da6170a050c0a11172141c28083ff09c60fac83d890487d7141c28083ff09c614b42a9855b0a021bc448583eb08f6155c253857711b5154e2a9855a8aef059c36d84d908fe20e4301886c8ab7140405088b909c60ffc81c450191f623342e390db12150e4e8458fc90a7a001c18c40a1872623ec05086f10aed0f7e18c8020835711c42d2823e8143141c1ef85010aae02843f781aa8143141c1ef84e10a0202840d543df87be23842ad84e702ce20d22adc5010a0e0e4c46b855511be1b6c17d852907b6230423c858910ad1556272855a87bf0e4c2bb855507be15dc36a859709ae059c482847f10723fac43645778a0210e42bb4269862e0c54003826888ff0bdc17e8e350cc2407a1efc8db07be140417d890b08fe059c1f6904910720b8c21c885b119a1b5423c447f88fe238a2adc6f70a551406280855b1215160633d845e8ab7156c2bbc1671071156e1c9855b0de223ea2adc3eb0aa6156c2c085c91fd615dc482458189ba0fac282855308f60bdc17e82f905f63fb42e78feb07be238c46d885b10da0fb4466866109fa02b4212858107a1173e1f585530b93155c25345818ebe1e7a2bbc6f109ce42ec282869d0b9e3d3c7d190630aee177431681cd044214e22adc39311f5140628085538932165a280c47b07220fac46d84d70f7e236c47184ff0d761a642ab82f705fa0be417d868f10f219fc22f87ab024e1ae4213814518aa035441c841d0f6d0fae24e859686cb0d9421343df8aae22a21c9c39302ce18641c8855707d6172442082cd0dbe0f7c41943eb8b020b9c16386190722155c20285590daa242c2ad88cc87bf0be417d83df0a02154c6dc4393920a155c17b82fb0baa1b9426e82a51ece201439683eb072517262028fe28b6319ac18b43eb87d60f7c452456d89ca1c022abc56d080223ec46685570b62171e16686df0ab516ce0db81b5070d16c648582e70b0115b62b685570942165e0b688288ab736e43cc855a8adb15b40b385568adb416c41c456387be1d422b0c65b0d561744392455b8a020be417d85fd22cd156628384e70a59155e7fe88928aab1bdc47d45538bfa1ec22a8c4e31f811536349871a8a8b142c6994513856640a223bd003060a1b9c3708bc6860b400c59d86d9167909862f386eb1e9d097e2ef81c68493092412f82611541092649c825d12990686272831a82232b045cf8661177500b62cb856d005a068418287170e2a3eb439b8615202211dc80781850d66017c84c906f09ae0a9c0df82110492044226dc3ab12e9113e16289fe885f06fc2e643e5837e3b7439985fa8613011c32642f19b720fa4405407d845201f2175c64f198901f63328184801b003403e4049801a0122110c00d04410b5e00684da833f00340cf42a3801a158a148c00d0ab50a06006855883e300342b041cf801a15520e4c00d0aa1071e00685128047003401141ad80b643aa0c7d0ff0831061e200852e83030b4c5a8417f885e129a0bec4bf089d057e2738fd0824708e40ae401b8c8e18f47a74015857e19d2007c5d707ca134c7b8400d801e082c007812302be00340b985b102fa080444e88850aa6153400a801b10a6185c05980ad1b6105f600a801b0c0e063a0bdc4d30fc638d2006c00d11d5057e00681230e06003c00a801b0402063a095c4e702550036006882702da2242095d0390c9610e205bc5031fa21264050c64b0a550036448800d0c19007e27080b6801b141c2a28557001e154c2a6801f0036139c05b80a10932043c19584cb001a14b4323812b02a641841008290825704d409989c2801b003400a801f00360ffc7f940a18a0e028411d40b78a0e2d0c24e80a18c9614a2007c8f9001e048c481400f8142003c05b8123035a059c41b82c10b921c02050c0b70c66048c05b800f0b8e071c2a9854502fe05ec1608f6b0bde07742a285530bde2244152808d02fa05ec050821f219a06040da88b70baa0fcc7b783091c7e39d469a8035030e05b40288353212d028644880a10baa22da050c5450aae19c47ad816d02563d94413400f816e048c10680a102be072444886e50d0215142a985f10aae32240b6800f0ce2) (ReplayFast.packedGroup 6 0x3cc27982d91f4e033c0089120819f03cc279847f1f4e41f42438f83019e076c24282fb05b21f6c30981a7057207d47b281091ffa109401187d100d2019c0308dab094604d401641db9ff6076c32b402d866606f41ba837118d2319c75f8dfb1dda399468a802d0005033e23f80f305f61a6c27982d90fb641f415c848703ea3d947c18fa7012a35f406787d105e60764869806720c6161432a8b28819f008c06791210382172a242c0f309e611fc5db837906c9109621285a7175111fe242847f01e63e8c2808097094e1bdc1cb44a788fe129c2dc450181e611fc25385890b920832253c48501e611fc28384e51ed63e8c04a8b2702da129c0ec85010a5612844b845018b12436c7ec850709ca1a6c36a86af0a021e3406d838f2016132c784832a8a0325642808930894f03cc23f8dd31fb23e8c7b5850709ca101429481d903a610fc2538feb026a04cc83187cb1efa1fdc0de45c99ba6171e22787ca8b731624106409b8136008a2d3c3e916f9158627c80ad0c02169a213c16913f10bf617182c1029e17bc0fac0db03e908be7c4822e81e703cc5d842cb89421542079c4271ffa109c2c48b2702ce2c9c213848721b627e47f582cb0a0e1efc2b082fd15762e640798aee8ac33d942a6c28d02b900de01b9032890b2c9c0b389f8884f11fc17481ff084d11fe5d58173164d0b2e16682ca829f0b040a74461856e1532213cb27084e2eaa156c2ad20ee1e22213c16913f2109c243900705b2436c23f85610c06057427a848514fa11845c08fb5147515367ff854d205909e613c8b488b2f02747d4456194fa2da43c88a3a884f3dac104842688c32af44e4817b1735109e86d8461080e109c37f8613034e3cd22adc4071ac9155e27882bb0fb6036c2f7447fa1b611fa2a6c4b721c11446288809301222652288ca2d011e2762243c48712e114064b984c912c513b634f8fe085fb1b6c5d9406385fa1932006c00d00c51376006870a890f05b42438ffd164d0b2e1658a7e890f121c5d544c983ce1e643c342af89f2258a007c2af001d122e1f383f116ad121e0b78970884b0f9c212448587ce2e0223fc6d9176511861fc83f116cd117e27c8b828883158435444278dc62eb2212c3f916fd0f2e173869b0572132437790ad0796196422143d9842642fa1dac605065d0e5630283dd0f390dbe279837885fb002c19542fb8dde0aa217ccfd901b641f42f742f78afa0c52006c55b02d20032050c7331ea90036050800d11d90ac6384801884ff3e24334400d907209fc00682fb2192173a14dc3ad0af105c616282f920460bdc0ab409d812e027401140e38ae215bc32b400d801a241413f800d02e211ec7848829091622a40718fd882e3241447184830535003613f800d056205c441442b1856213b423d87db1052122c24188a901c6238a158c829090e236a079c25d0561003613f800d01e6401c86d8173113d03ce17d83291215003613f800d01e50bee471847d11b503ce47180f305f611f436c851106de05cc44588811f7a0bf4423436fa00e236a17dc483105103ce471847d090605cc0798fa90b72222c074881881e7238c241848108fa05cc28886d905f60274079882310320adc820881f08f217bc40b40f388f6236c8038f6501d221f4146912322890036079800d02ab3d941469048801b03cc36c84fb04fe11ec46d84852192412482c828d058e0b8c006839500d202cc041815509720dbc84043958db213ec23a836f8cf61b044078f6d1c6a05cc42f400da0b2039c7c587cf0276020c00688a881e720a42858f9702e1038e285840f01c603cc82c908300460c9c2a2432f837e060217ec5db0a0109fe13f88e32192177217cc04714ca38c432b42f792b6195a14dcf0910510a1e27c829a84ff20e42ad845f065e09fc17c8fd909ee09fc17b82fd01aa03a41da88b3084e049c3e282870a2e1b540b988811afa0d9622787d085f3117c197827f07e23f6406a80e91f4602341b788da84ff137413f82f90ab613dc22082f705f605cc44083f106ca145c37a87c5108e1cac1608fcf07290d9636a86d90b92227c33d80a9110e17e42ab42f984fe15da143c3e7115d09fe26e844105ee0bec06a80e901ce0f642a6808d084a13dc13f88b307e20e5439587c50a2e436c2e3427f884a13dc15b84410d2e0bdc17e82f9084e0d943cf812704fe0a1c3d487c50ed611842cb847f0a2e0fc4430459785ee110417e84270f4e1c4436a851506f60dbc4388861048e3eca212c0a111aa22d41b783e111890f6607380e90142109446a8869111a165c36a86db07b223da212c0e901ce109406a84410be205cc44545f189ee0bdc17e82f9084e1e7c09387a90f8a1dac33d85c907e2145a2e4c6d50dce1b64221889e884b028445a888111661094430454d8b923e9a26ec0a1117623c41f884dd01aa03a446f836f011a024c42782c102e605542e4889889bb028447881730aee2262220c0a109a6137445a43b581420ed446a84d7116910963738596876b133c26888b2865f117c1da832f200e028417b82f91eca0aec220828f051a025c208802321b6056403480610e0611dc75b8d0d075a031c779432f8ab613c41978f6b057621240b9888b0fb6036c46090db0bde23842e38fb510ad0cbe2ad84f70bf6134c27b84f105ee0bf417c82fb0c0605cc197885f0fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x8243c947a382d226c23cfc1691351003e4d9800f13551e4e0ea817315411dae0ea876a8f1f2b3436e8ac68db32b3436c8aca8f1703e4890422d8eee1b74116477782d226ba3a6c3f90e991cf61508f748d231f7c3e8466d940627b44cc800f140d1826044802288f305a43a541d5a1b6075211ac4831299055e302815683ab1a440b9816903a9005e33d80170dd9075611a876703aa28221f2c7610e7a28ac28b41d58ece0b647c890c905f61b5413a850f07ca082437f84790cda43e40ea860888f31ddc409876109ee12b43a58478895b11f44fa43e58ece0b647c890c905f61b5413a878b0df20f94077866d0c1206bc09c43e58eee204c3b084f70e960f9423cc517095a133c23c89e48f170b647c8850f098d1d9e16c83d587aa3e0a1f2c76708fa3ed44c942358a1e08d423b8fe5139908d64e68b3d01ce432c25b8fff1fca180c42582bd1eca13ec16983e5060a1dc42e486ed04690f9607390cb096e3ffc7f28603057a3d947c584fb10961724399905908fe1dc41f285168f133ed44e343e58f861f145a98f6d02960f9456947838cfe26fa358c67f0d611a460b487830daa413c0b78691123a08ce16c82328f0b180458e478382de260c48e877d0f0325a4264895e8efb3dac4b48fb512511dde2918a028d2705bc349476f88fa2ae23b5c16f12711da63708acc8ea30afc3a843dd87ba145a157c4f7055d1d9e4f3847d13c91d9687d8b948ec72e5c3008bc48ea319b43b691330e0d1d361f38ab28e970fe41f389ea8e870f9c4f6463d89aa18f2399c2a120a11cbe0b489ee8e4f266c0a5898a845b05a44da4211927a25ec33f896e83970844153877703961d6411641cb8d2e1dd43bb87271eda072a147c65f0e5d034e14780d28cbf1ccc32f87108e670d241aa835719e51cc66888979068633fa397cb2d1a1d1cb6023831884a30a5414c827304a10e6615381bf0731104610c84108e4b1c94094811519751c9667381131bc50f2e1e587f480830b142798f5900811c360d590588c43418c81344ab871212aa1ccc6050c4103ae166870c814302841cc40dd81ba03ac01145c792ee3ff42e347158cfe24fa385c5fd12d1171e4a6870b12ee257c2e386a321b61c5c38a45c79302374c0b385c712391c5e38b89808e17257c4bb90db12fa1c2c38ac9830b121c522b1c3890bfa158a255c4fd1ff10fce1f984aa8e3f436c181471b85223eba38bc6db130512ae64184ab0f911c5649a84c912d11c4675d8f1706a23442343c7110d0e24da2d1cae7052e168a388c6010bfe25b2385c94d0dbe260a2b5c981129a1b944be407d8ad601f2137c6f904dd1b063608a088df72b541908ad088b7281c36c8a08879f093c7e342838d320e242fe8f951b720f3c22d82830d711bb64f08ada8dd70f7415446e98cfe0492373c14b133a1e1c4f646e38f862d4c52f8b3d0f0e2c6222fc4f708bd01161d780448d5b05cc49046ab8d561ab2366c093131519665658f451425182e28786590c161ba45e1400f8c02003a364c16f12691b0636e8a02808b432402246bf82d2247a358c4fb03de1afa356cbc30dc62f1a355c6dd0db22f02354c42f122d199e16986990ccd144e049809113310e560488093130d016e1698394801f1b8c007400d80b6003200ec27700390b5616a8512897b1b7425e412588fa0492006c5950019179e055818085870b0c2f3831a8d4f143c23b46a189a2133c5af43e595ba3d1450b404582e60112154c1ef0f0d011618288e9008a05bc4a0892d1242250c21783e512a20aa44a7469d948a17545254045808a0c1436a88e902de05cc2278921128224b43c8894e82af17fc58b4045860a1b543fa816f02e62544490892d1f6a250a020c18d008a01040ab469581c6170a349c9830dba25f2348c9810db2260a346cb8d151218145e144ed85aa13b2343c5fd125d1a0e08c8df48d0312dc8384677897212dc23846758a823e7a224c03d00721122338c3e707e22aa2335c3e707f22e32332c53d168d197e1ad834f19dd196659e86dd1669131625c84c4897b0fe425e465587f20fc44ee459389f20e241ee83d080bb164c02e463d899e27d2319c4d309aa273a12bc64b04ad18b68318f7c8357142c0d590808c53070433b43f587ce0fd41fc8b448c2f2c3404889cc8c1b00f43dd45fb807a011c09d43bb813e17b41dd45e18582054a2b4cf271e4a372475d84230ad2193c03e42638bc2045c32b424984c6092456d4263849224fc1318a968bf32a8459d8661164117c61fc83f116150d8e25c83628b3714f42cd831d070510ee806835d08763aaa2f5c2cd05a6293a2e5c3e70b95026e04a809a8bbb11c4032813a8b5f133c2d745cf89a613445bb45cb87e22d722e4c3e707e22c122dcc49b0ed116be2688b648b4f0f9c1f88b5a8a9f0254011807702710c16285832521920c12280c2d11c55121e291878712cd0c16182904e884b132454d4305a0920a4c21281550652142c0b9850f0a9e09dc2d38487060a14022d3c2070e0d14060b985008a9f143c00e85010daa121c23b45019ed62cf4253cb0d14be132458c448789e63e8c7a787b5039a17ac3c5401d85820072242c5c12165041e30281070f0d1096864903685f703cc23f86fb019e109c5d541dba1ca021414e81a7846216bc32b85410a9d03e6009800701f1033e23f81ff08fe) (q (ReplayFast.packedGroup 6 0x10a432d86570ba20a1c15484bd17190a1e5448a710bfa18920f7cb1914be3ed451140d385760b8c2f7815d01b607d425f80d2836301740d8817303de432482c83af1622289c531844f0f222cfa0f7c1730362017406784f708fa0a1c00781ef099e172c1ba851702f61f0c59f8b77172e1d7c2b0820b178907be02e81b102e6033c7d1808d1fb20354143800f08fa13dc26785cb0a2e07bc3e24287881a11f427b84cf002e172c28b87c5024e0e54143817b03fe2cfa143c017142a2adc5578287159d0e56171869b1fb213cc16b82c501aa439421481c30cb60a740d3c7b50cae19040d341b182e606c48648b3c836305cc02e84f1002e033c22f89c9081a0edc00783d9072a1f6c06a81b087b3005c1db800f099e3f647d180d5011a07bc3e2851707f20f9c5c88bb7163907be2068749024e10a45248a8f0cb60a9c0df81ee876f155c17c8aa3072b2cfc21b8b1c86eb29d421b8a90845b1cac29941efa22a195a0f5c1ef13a1037613881eb04a9017686d805d02d227d202ec16909aa037402e84c1015e07be4c68789133d017606e84d5045a275c00b850f08a601744ef81ef205a09c414b4235934e3ed44f741ef88fa13dc007801703de11841ec41ef88fa13dc229800f014e1a3c504837503de1b9c3c186f9101e35e464883950cce1b3202ec47d09ee017206ec22d014e143c1d780dd091611fc17d85110406156a06ec3af08be12b426a822d13ae017406e82030caa08d206ec22d13ae13541d784ad08be017410183b680bb277c20680a7015e26344e385c90d32024c1c481250a2e037433f867d0f8640b43af86cf015618d42c9805d17c513561748226899b097407544c1a19227e223cc78314110dd64c8898f0dd6261a116c16921b627d400b850f044e43242568375045a3ffc8168271096e130410182a11fee419407d813d0272128c1b98faa886f0f9c0bd422d976e08b421b446189ee1b9c40788131eda1d8471a84610a2d08b686480f30e861e0c1164437a1922edc07984f7002e0f664da8a0b02f60f9c4f84375844e43244fc8227076e11e4138902d2192005c2878235052f0a847fb80fb0d0108d6138902d03d6095433d8a09045b04944f641ef89ee11e40f786e6844f05cc4e641b18a6e2f1a078c7870d862e3a070c47d02f5005e00b84d5099e13440d880e102de2454866895681c306c407090cd208903860d88017099a089c15e8153043e003c07080f10bdd089e26784d502de24620d8c21f001e005c2668f8302e6134426a81b113ae10dc4e289d521f2089c1ba82030ba226e44f1850113b906c611681ff002e13347c1817318da143c0d8422d802e13347c1863c83631d4431940178d3a005c827416b8e9e08d44a340dd89ee08b406e4017802e087c100800e81bb05cc47940178d3a0834636869d0a1e1c1c00b8fe5219a3e0c30184b70bea0b8c8248fff1ebe101c22f868f1e763cc40b986ed167e1dc458886f50b45005e00b80b184da0f62057c16902e6274200bc69d05c64124347847f0a1e1c1c05780b10d62005c06e89b707ea102479d40dd83621b62058c47f052e12044db89ac815f1a7428787070eda02ba00bc01702d61e0a057c27705c641240ac80af01620374340c68102791ac635886c88d7f05bc35f469d843e1b720d8c6a301e61a740d886c902d227cc57d89eb0e961ba2364c169140906c635180f303621ff44038b530ec21b2423e816913ee052c4de46c989ee1b2234ec4f70d3a204c3b0871508fa1b2238ac16913251bfe0b489988dbb07fc00746d982d2281a358c169141227b44df83f90bfa1ac21dbc3b702d228244f689bf07f21ba2364c4790a2d1a760b487268ac70b442b14681894601fc09c45a38d3a28ca256c4ad13f114d651d847d146d0ede0b48a0283db0edc34081ec852f11fc3b881670959099657385a3052e099429a445f89f6117a32cc4090d0118261a08ef48bef3d4c783845d1c0d16ee37089828b431c544c1446d9bea1174773446187ce1cba0e3c5bb0b7e071a212c3e717250f2e27b83f903de44621bac6ef0ed90d961f38a56845b07bc0a5400f82e6003c1168a4d14be05a43b389a4856b3fdc304422d801e1b220eac169134900b67b686591559003e007830503aa05cc01686d5056a02a422185a1045a441c87e42b58f1e0824550402da1b600b2116c7a5001d00b60ea87a303aa2b343b5800f02e607541828365005a1f4416c82b503ea033c7b58fbd0156184c2878407045a3e8c04d806900ce1a442bc8d7d0ede1d3427b83750bfe148c75f8dfb1a2a3994776881305e60cec1f2846d1d290dd655584c915650d9600781d502e60824016422d9ed63ef43388acd0f9a1dbc27b82a9156900b6551879f1ed6109454c400f8ed607540b9802d06ca0dd4007822c86eb1b540b98279153e1b7486d8aa286cb07543d1802d0daa07543c990db056e1b642fb8364801f1e7c1e5877702d2003c4c4402da1b61e9c3d787ab03aa1dac16c850f056e09e437f869b1fb213cc0208fa305e600b423081da805b0b643b5815d03aa1d3430982b703ea401c86481090a1e027434887d11b56019c03484a3005a06f41ba862b0d0217443de8ab70c022b223dec4bd0c0a2aca3d5c1d502d21eaa3d8c53d1f851ebe10587a68f5726244da8fb513551e9e0ea81731546283c7da8a9a8f4b) (ReplayFast.packedGroup 6 0x34c0ce90c9019d06760b790db03a20674069816f21b6143c16481b112c2101c4b684d109ee114c7d1808d1fb2436c06f850f0d1e168415d8f1f0a2e129421f87c5045a195a164d0db01be00b480382fd1ebe2f0c06f845321b6272427b85af0a2e1f0c3af8b9516ea1584547419d82de436c0ce81d18436260a0cec0d309ee3e8c046816f21b6037c0ce81b112fe0aec4b084d112da145c3e187c50ebe1cac2b09047126e17640fd892a833b114c7ec82c51f46436c06f802d200e3f9406d8271013607440ec84ed20c61a2c0ce40d382de436c06f8b3912a200b47de82fd04360c145928b1d14c62c44067847d01a61e542b042bba1b6120c4c142af940617f44f642838f861f145a9875f05050a1e1b28a6101c2296213fca5d0bfa295a129c2d909e23ea43c587da849f436c4c14235a1b62cf2070c4f701be038210dc0df1ed600b20e3c21b038d08ce1398253033a026a0f2c0df03f600b20d5c0df041200b206fc50f01be079415781aa83cb09fc127823303ca05bc06f8fe50469079612781e48467093c11941e581be07943b48aa084671a9c06fc2af050e0b2406f86d504660aea143c0df050d0b2606f81e50f1e0abe36a81e51696003a06fc1e501bd093e0f286d50c0e003a0f2c50f21b6093c0d581e5049e436c34941e583ca0aba15dc1690d810abe1278287a1b61aaa127d0db04160aec105827f0a2a436c10f86d50a1e11dc0b984f3058a1ed47a783971e123e8c1bf9063022e020c0e4812720b240b4157847f050e0714056824e84ff436c13f82c904121bfa164c20321b60b3c0b7816905921afc48a86a912250b2616481e58daa0ae40f242cf8592436c5db827f82d209fa164d0db02d2116a15dc16f04690abe54786e114bd0a1e5ca86e1163109fe4e686e1141109ee23c89f8849f190c6cf42358b7625320e2c1c5167908767e4806902b101160b781b1008a25fc400821c844f1c1c13d82490b42453210ec04502de0abc154896883df055c3c2405b94ba2ce458b805b161507ae2f58a63059e2b7a0f1c6e30a2d07565928a591626016c58341cf974e2d8c02d8a78838b114c37640d389a2034a0a5c29f0295070e23d865e83630fbc2e341ab8c1644ba0d3c5a50b35063e2fe82f0831b1a7c0c7407d86d6159a018c03100f905f67d0847482f709fc0a5416188fa2e820a5c2c9173903b60a08139093e03ea069c4f907b900b686d802d01a603b480390c9084d03b601680d308fe05540b48173075e07aa06ec495081e142c23890b50b4a1a6c7ed838b039e124c7b181ab0746058414684ee81a703740169007029600b406e90071e12034c0b98b0d163212ec59d40d3805a037480380d301d9052e0b98a2281db07bc0b98b3c81bb03b406e85a681db05a44cc816901ba03b401682271412052c4ef817b097627b20bdc2030469052e22984eb0df20ae47c9837b0c861e0c3478f3a81bb05a406e40df8406003a06ec99902d21d0c0bd9037005a13a4076801713620a9c0be84d301ba274c24f83fd08821ff45a9814b137e3ffc13884bf13da037c7da81d481bb13dc24085170f862d4c3af87a9029626fc81689ed01563ed41908635134a12cc2c080dc82fb2edc503417b82d22822076c02d0a1e03b40bd8f09200e17d4382840702fa06340b98a20831b17d40be8b7107e23cc40b985db166d05f61fc8f3102e605f450d85d5144905f61fc8f310bb20fe479881730bae2c3a0bdc16901da3d7c2878407014e2824501899902f6277c2ec809307e6357c1278fc71ac217f40ff89a082f705cc0bd40df8282112406f417b938a26344e589c70bb2024c2fe8d5f079e3582076c02d01da401c069820c81db05a411382d901da00b428781ff22d205ec81682a120ca0ef42e88a09140612f44d2417b9382262c4dd8fb5133903b60b480ed034e05ea076c02d0a1e03b411382d90572069c8b481e30d5e0ef457b912081db1a6c22982410d1e00b427480170a1e069c007822705b20ae43e8817d22d203b40ae83a706363fdc832818d097e177c0e2829d043a152488981b10386111c18783ab07ea08a66fe8f1f08ae3bc20e1c4e9093e10f41dc41b18a1e113420483f51b9a000c1148f3682fb19fc50440ed89d203b4189817d02b9069e0ff822681bf17bc06f813c82f719b44d2405d853e1332016d0db005a2de40d384fb00ba00b41f3817b219206c20bdc17302f506c63e880ab14ee1e1c3028fb5102614d41f241a7805a2e920bdca591f6a287202ec02d00ba034c0bd8a3716c212ec5bc417b805a017400b8ba3024f034c171869b1fb213cc16b82c501b643940e1829d0b0a069a016c05d0362049c01682870576003c2d3847d09f6133c0bd839515190a1e02e8127089e4164067902d005a06c42d3847d09f6133c28b87c316a6052c52982a915d100b609381b100ba0ebc0678287005a05cc2d3847d09f6133c28b817b0f862d4c0a58b3b05f204945c942f98cf62bf406e902c805b11f427d84cf002e19c428b802d0f890a1e17c805c824f06c402e80d3050e049c02e80d3001e13c40d880cf08fa10340f787db01aa14dc5468425081a11f429b84fb099e0e561548b9286eb29841548b1a824f017406981b1024e0aee0678287a19207be0b981ee824f3f6406a80d302e607bc5db866b081a11f427d84cf0a2e1f143e3812709be))) (q (q (ReplayFast.packedGroup 6 0x54c02980d50cd21d5c3ae875f0e521d141e8824d08ae10a2029c00f05823da40a9808d01aa19a43ab875b0eba1d7c390874507a2032402984288057015400c802b21b6003c17486a308ee081c89b402b80321a8c86d802b0daa09e423b402ba1b60154105800f00562cca02ac00f00321a8c86d85428033006454680551ffa1efc00c821f21b6021452f829f151e294c544825d0dbe03aa02ac00f1506006600c87bf21b601d4037809500aa0ffc2ac86d5178e017457e40558032436c0378055012e291c5b9842f1725025e00c90db00de2f1a02acf6b1f7a2f1c34c84ff16e62e8c02a8b92812b006486d806f1ffa1c0421c8559094208347b5840480df3ff410f808500dd01d686d80191ffa1efc10f81c503d601d40428b3f09fe2c6c05686050d8a20443a9870f20da0f245128f6b161d021627385071e123e8c83e86f71ba615643da8f2f1e9d01d600c8ffd167601be2da8ffd041a3f6406d8fa31e12139c34d84530a0e087c1318095071e132c195865303b1015620684d703ce17341c4879705121ae2015c02b2272287a015c00f1ed600aa00cc00f0032436c5dd800f05d2010410f845309e60b147ec8f091f46015436a83cd06fe1ed47a7857b21c2045c831902d039203c4537801b0c8602fc09981b500fe3a747418e9f069e2d3202ac00f05d2010414f821f08a601bc02a80f114de40543ba8b53002e13fc71b40559fb203547d18f09058a1a6c14f821f05be40b48908067089e1794899878d0cb6418c4069027053a0954107825b00a901be0078fd901aa3c2427982e900820a7c10f84530586196c831817b204e2bd47d182df0465015611790148083003c38f4019801e006402086d51776003c10f84f3058a3c247d183cd06fe0e5c3da8f4f011a021483185d10522063416c80971629010600790db1776003c0208055176e44ea02ac2c509e643843e880ae8083003c2798f6b06f20154015cb0909922c5200cc00f043e114c0a381090032404c03790db0a861c1c1628fd91e123e8c0fa879b0c260494020816b0d1e03c40ba8e410e3a1c640b78597009605643488e0b1e1a34dc22b802b1e92128c199807482df3e8c16284f303b505ae7d18f09205a09c43fb90530d22113c0a08e2d037a094420f81c70945049600780192026150c309879b058a07d47d187071ed6026c3e884070d22019c092868f01e234dc0638f32824b3c2409241698d460ac20b0c00f150503c60078ad881c31b540c040df8bfe18145c740d3837e178a057c00f165d02860078b8a812f003c5848a5b163e287c1f0838909ae0a9c050405b801e006202ac00f1ba60984599402d801e2eea00bcbbd001f05cc0b4800f002e05bc48e4017802e07fc0b7800f1299005e007816f126a037c00b877d049d005e127893501be1e02007c055002e273406f802d05fa037c0168f6b1f7a1a8c18280f300b6003c2e4828701c22c4c2648b0680b7436c5928b11001e0fc40704017815e005c02d850f012e082c48d4097802e037c0168209015e005c4e6805b82de016c4c0805b01be00b410480df005a3dac7de87cd060a13ec5798b0f01a60fc41ba405b84de413c06f802d05fa037c01683051f7a0dbc3b88f6b148213ec86d85c903c5005e0578017140e016c0b7898080b713ec06f802d1f7a3dac18287cd019e016c0f287d11ebe02ac04b847d0a2e1f0c0b08b5301e22a2a0b0c0df09f6145c1e58a73050629aa04bd0db01be073c5bd405b81be00b418280cf1ed63ef43e68b3715e6034c1e58a60802f05bc02d80172086015606f8205005901164ef89a5099227b200bc05b015e01540ff80df040a005c7ec8fa302de011404b82d921921a440ae82530502056449a816f01be05844b38fb5124d05860b780df090e204426f84691fb2143c2ff84bd0c4e17442d686571fd211141c1865882b301a43e8404582de003c10284f31f460ae434d90db21ca438404282d9053a184c10789350a1e101c0b781b121b6037c243880f008a0b4c34c85ff20ae319c1458922808b2574268804480ab037c01681fb01be00b418280cf1f463f6406d809b0436401c2bc90db0fa235f43488f5f0c26019c0348055143229dc54484fb01be11f428b8a69050629c2092c27104aa18840ec40558a1e101c7af84fb01be01540b086a105522e3202ac0df0a4617fc4088d151d7e3bb473284df0676074c17986270006015474a405b815e27340b784fb01be016c4a58125019e0c1428583af0d5a24b42ff81bf0bce056a092c16f00b6252c1fc82c520fa3f6434d90db01be143c229816b002e0674496822712860b8c06f85ef02b2410410c8fcb128a07cc12c8124833b05bc02d894b21b6143c1be84bc82d70b1483e8fd90d3605bc7b5894109a205ac49682e3038218a47e582a3205a08c40ec416b88a6037c0b583ca80b73f647d190db01be143c0168fbd01b63dac182809b0be2033c0698613080e016c05d819d02af055c13f419d80ee345202dc50f080e436c30985f1148213ec34c80df00b6075423e851707961f0c52a827f14ae319c25540d381be0bf401640afa1b605bc069819d015e06ac48f419da1b62f1c137823481a705bc86d850f01a62cfc5058bc5130a07941fc821b200e432454886130b9e2ddc5d38407172e117c06787630ac21034634838918ce1b42069d0db1412) (ReplayFast.packedGroup 6 0x27c7b5803f041e038425b8fa7010602cc033826b011a15dc06a82410332074c0b781c903ca03941f482d30302041c40788111906063c13e82850eb21c842af858b019204a42c3822a83331b547fe90db002e1f4416c815d007e436c7fe820f09ea02ac197816081c3078c0e781e7037e038402d403f8fa20b640ae84b71f4e15dc01f82a303d2066204fcffd05b2057415b87d1096e438404f8fa683330b640ae82d9056e12dc2618fcb0fb5027e04f805b05b2412417d801903ea05742868407022e066417981fb0c26083c74a4199825207ec309820f0d22345208bcb590331006e82581cb0036045c093401b84b6006c0f581ed024e04947c5801901ce180c0679059212604e200dd04b039602bc0cd801b033b059c074419b842602bc12d81f305da059c10a81b11ffe40b485f84f50156081c0cd819d076a070210ac21301ce0af48668fe51a8e194412a81a30271084636a805a801f003c108420f801e1e6a0fac00f0b8d0446007811083e7003c18141f1801e44fa0f6c00f14dd07ae007910283cf003c49241e5801e28320f1c00f1265076e0078b6c83b3003c4a441d5801e2c220e9c00f142107460078a9c839f003c4bd41cb801e25da0e4c00f1469071e0078a2e8387003c51e41c1801e265a0d8c00f140106ae00789da834f003c5c2419d801e27a20cdc00f134506360078a80830f003c5da417b801e25920bac00f170d05ce0078bb882df003c521405d95420174565416b940e1b945014169810642720acc4e71f0602120aac4970a0615420a7c2e50f4104ae007819a824f003c4fe8167165d0496007820521b60492074c00f13f9007603c8277003a039c10a8f8b029e153a072c00f1472283488c8a4281b71b4c33c409d801e2dbc5c48bbf085e2a12042c0790032033c00d84990a06139c2958075065241648248701051a154c87040758032033c00d85030932155403c81270419006e03a81b900ea0064067801b01b60274007805b0ce6044404284771a76003c0888673018e192479c4085801e016c1708a6f036e003c088867319d2192404240db803601d43238708803701d478480db01ca1ed4831801b0d29039603a8019019e039432b863906521c1a072c07501b63c2483186470d29036e03a81b7003205a40674075825606d400c80cf00ea02760748495027501d600780db01ca04ac12d809d00f2006406786730222045c23b8d3b1ea241ac82482c70182031c6bb8f39028e3b8c1a980751601039600c80cf02aa01fc007809d022219cc06d8019019e126c03c811708ee34ec82c83af0276083407280c1018e35dc79c83fd20a104ae007809d0032033c06d812b01d2125409e412b865241ac23b8a6f0255036e00c80cf013a0ca4381409d8032033c03c809d00b60f340b7409d9e1205640b88fd901b601e47d182c50032033c194906b20b21c1c22785e52266027457c80690c9607b20acc019019e126c7ec80db1e1201e47d1816b02620564193809d02df113c82c416b8032033c03f8169893605020acc38505360e0a0a3c3ad083901d60078a29154a2d3c03a8ae0826b0a3c0e181350e220d34763413586b22afa095c00f0ce6044475340e3801e2d3205bc00f0a8501e6102812b09ce006406780b7025601e42738019019e140c24c852b21b61c0203cc019019e04ac0f882c109ce053c7b58f651f7e3f4428184991ba615ec131869b002200640678405071e16e41938079034e0e0c07182208257003c08b8125840e0c0a08bc0190652033a029c00f15e90066029801905c60f52075c4a1030d025604a80eb0dca1b6c5e140eb966a1b5c59e409597822f1c36f8b3a80a7014c2c48018810b031c74b4053803207fc029407585560bbc18084af0395014e0298201003101be0078a3e80a7003c0b4805280ab1c2402d4053801e006417e81271775006600c80531fd629340298ffd00a63fac00c90db00ea01548448acd00de284c7da8ab480eb014c00c90db1fd601545668acb010a2b1c36f820d00df3fac7b58aad09922ad202ec6e5158d01560298feb00322a82029c00f1506006402986a321b6015416c802b098e3e4202ac00f0032015486d80530d4611dc02e86030606081c51f879116d9017600786a308ee2a545628a6f153a0a940754053801e00640294055801e3ffc25b8f831581014e880802b801e2b0200cc01900a600ac03a80e914ed006602a8019081a02540154055882e014c01584e71ffa1efc28380190d46087c16081f121b6054c0ad806700d2015402e86db151d017671a87fd151e44945294053822e014c00c802b21b61efc037807501d20172037c6d5168601ba029c453003200ac86d87bf1ffa014c351821f0d1e071408b807501d219cc2fc8b2515ae28745898c8d0731045e015801900a6103404ac09500e9025e3e5815d051a438204ac0d509ce3ff4283820d025611ec29b87cb02ba1b54146855907fe438203ac4e70a0e15340a94053803200ac86d84e71ffa1efc28386a3043e04241608f6b03e23ef40a9815b0156019c034805500a60174037c6db17490176576805d1749014e26c866109ce01bc36a86db0ab22e5457f8b7507b60e24029406f8e262bfc57284c915d10156229868f0ce617e40e28e771c1a3c4422b8f4b094204d437d82431d4900ae007802b1505014e20684fd0582)) (q (ReplayFast.packedGroup 6 0x10cc0f2c53d03ca00447e242c18456096477642bf9a3e08c477b42bd845637ba15dc1b11dd90ae63d986b705b90a261448eef1a2e08ac76042b79e46096469342b584aa098c68942b18d5e0f02155c2ab056208cc1288d1e8563341410c8ef6855b342c1318eb48557349c79e824d1e010aa669a8f0b04563b7a153c2a51a3e33d41308d26854b0a9476482191da50a9613180e31e790a8e3728b92853f0a7c6828d1f044233d214fc29f1d920934758429f81c608ac77b429d84b2094c764429b9e0a3b5c1158d2a8533000c598803519dd0a261448eb3046233e2144c25905110856323816e83cb14fc188838e8217079408f810b1971079610a8db6837f06fc7688f2104b234920dfc1bf1d8a094c67e41bf8386038c68d410383ca2c32073c22b19d502be03a802c81373ff40e540938c0a02b408187990125023e04781bf05590216105840107fa0a64057816d03ea0064042849b01ce026a14cc401015e10040ce42918e2e2532114c22908da116422a8dee83ef020c0fb428f9aa208cc6ae40cf9aaa033c6a782271aa5033e11982611a99006600c80ce851733ec10d8d0a85033b0c778822b1a31021e04382808513342410d8d16850f0074042801b8c06006a142c2850466088476b42859e86089c767428389320502140c3a1071d09fe2818fda84fb06b4125845084f7001c32642798a3210b213acd291e4a08c4781426f89ce006466880ce84db0d8c668426b99a2060e25c83630b82060a132c6f101d507be76a81c31e81019e28181a705fe05ca02ac06700a9026e17481ef03da00647c1860308fe12e425b801b0f9e026a071c35101c5098e1a980e284c30d3c071407180e2038a12fc3ed01c509761f180e284b70fdc0714259869a038a12ac34b01c5094e1ab80e284a30d1c071424d868a038a119c34301c508c61a080e2845f0cfc071422d867a038a115c33b01c5089e19c80e284430cdc071421b866a038a10cc35b01c5080e1ac80e282af0d54071409f82ae027a0b9c49902e507c6007804081bf037c3b1412b86e204aa0f6c2e90109015e02b81ec83cb2dd436d8b7283b72e5436d8b9283af1f045b58134838f15cc39641c38692038a0e0c3d709620f4a08ecf6b03e9046e08e811a8337122407140159f5e005420a418d85f611fc7c980f282af066c6ff845d1e8504ae0fa849d08cd027e6f98ef508b23c1204ec16d02ad01ce03980e28127163c071401b803601d400c80f31f1641641d787328037049c13a806f00ea034c0ef80930036029c03a807f013d006e0378075031a09dc00d820301270b6c04e81db056644ac36a879101a5006e0718093014e04ac00d83ed0806352a0c6c0e30126029c2fa81f1081607946af4181a2a206046508d3e8243050c09081f4825f418c7e241078d1a041c0c6411d823a04bc3414135826a0e1c071411d9a1e047465a41b18642038a072c27b02ce03920c0c0bd0172324a0b7c3850382038a092c64f006103c61c0818101c5035613280e280eb1a8c03380750c3203540204089918e0ad2033c2bf0d36019c13682df21a240b404488c7038602ca033c06701a6071a033cfe5024e077c0eb86a300ea186402d8fe5024a0b6437780f10d1e019c0b781b1011e086410d815d00b61b2c10782a120ca35ca10dc613041e36ba10cc0ad0141019e092861900b61b54033806e83af1a8c86480750652075a0f3c42b0989038e07181e71605038e7fe80e283cf038c174816d02ce254c0ac89d283ab422c2a485471f920044009844a838b0c6480b831682a7139c3db8153223601848304111838a04440f38938838b044449c800f02c626c2088c1111ffa07120e7c6fd01d507160e28085136107160b385f883572b1c5e08661174101d60e281cb005a01d40c3412b83aa059c0d54075841604ac10f8075024d04ae105812b038f3f94093412b80ea04aa0e2c1c52095024e2898093038d071610581868137177404d41c3853241720e0c1c1038a070c0e78d00842b044c65641fb8a8241ca0f7cf8b0109024e049808f035507ae0f583de83db164485141eb8042011c65241e983d234bc30f8d3483d3186c3118d3883cf05b42fc41e587da0fdc5b840d581aa058c0e541e38bd2097a0ebc61903e5046e6f08ce102363a420e7c1c5067e34720e2c1c103860d5419e8d0283870d641ab860883831cc44bc835b068a3ba20bdc3690f81055e0bd81571671069e25c81d68337115422b8e0483330a347c04181830210ec1ae8360831b29c42fe8a8e830310ec0c0834d066a340a0c0ccf306823aba0bdc15703de298a0bace31062e3dec277417386c63f420b0c9ed0c022692094cb190c02297a08bcfd70809041e2ff876481cb1bb40e28b2a81c314bc2b6852881ab003c07440d39ffa07fc0b040c99cbe377c22e8e78813f07c42fa809e801f0b64824800e813f101c08b84b4811b03046af403f99360314689400f8fa202ac86d808d03fe00fc06780191ffa027c0f1817b039e003c06981e6813f0b640ff815d096e3e9c34890db1ffa027c179820b0c26083c392409f9ffa082c02d408d9ed6082404f403f807e080c01f82091ffa436c15b914b0daa005c037816100cf3ed40ba403fa1b63ff415b809f1ed600fc8a586d500ce05cc0d3818d1f6a070a033c6d51ffa033c00c90db0fa202ac16c815d09ea) (ReplayFast.packedGroup 6 0x342b985bf03720b1a006c01100a206dc12e85750ae615c42de85bf001a3e741b386c703be008402580330115012e73e8e870372017a019c1b9010e0a0439a82450b2a064a010c5bd001a0d9c0ef8f9d0d760044363857504ba014400181b70ae615c42df853d0aba0cb411f8b6b1f8a0a64229804b0066008439f87410e6e1c8c0c280711d2e378474c85950c9e092c34240339c8e399c6698ddd1cd20464123804c804306440ca85951d32090c6fe400d8aea09740288003036e15cc2b885bf0a7a1574036832d047e2dac14c8453001a008405280571b0e366c0198d7a814b391c7338cd31cca37740718e61066239a42c682470b05015e02b8d151d2a43d40718f3306623c6a010ce4b1d7e015c6c5400d8e7e1cdc0c280210e7e1cdc0c280711d2e391c6708e951b0e378407185c503c2003474883311d3101c61128d1701763672036c57504ba06dc2b985710b7e01b439f87370372021a036c1b704ba15cc2df81b9014a01b403840a585a6334a036c06d1dda16441bb8dee80db1dcc65a822b1bcd00867b98e7c802316f402d81a900a206dc12e85750ae615bc2b885bd0b7e14f43fd806d00221ee404a81b901a60084039862f05ea14bc846849d05120b1c160861d035500866898d171a2a1a9406f40118b7e16f412e81b700a201b42b785710aea000c2b982db029e02940dc85bd029e14142b785710ff615d412e8051000606dc2b985bf0a7a157414c811516d63f1419880210236149c2b584e7027e1d1c10f8239030a108439a83670c2a004208ac5bd029e14142b7857100a206dc12e85750ae616fc29f853d010e1cd430a80110c2102967238e631c96399c35286631cc20cc4045c2d30372334a043c00305320a243f880719cfa3a1c02fc22b19c100460ef87fb00be00447438eeb05fe3bba008c1df0ff60cb411f8b6b1f8a0cc40108011000e012c0fc8d6f0a4e02940c884e70302365c1218de705f23514177861680db15d400185730ae214f42ae8ec51cd63a6c01a81850e6a1854036814f01520d9c0ef805f1de60cb419881be80db18542b88f390ade3cc42ba800302ee14f42ae87b91e6a16442e2805709ba3684327823f1e763bcc7d2867480a306dc2ba85730ade15c42de85bf08121014271805100da05e43fd81b9032e06a40c48b6b00e2360c6c08c9f0d4a01cc668898080e314fc08a8071199e33646668cd7011632fa038c07100e602d40718d491c8639447088c1d1bb2021c862804d048e394a08ac53d0176335466c8ccd19ae32bc84686a5022a26020c4c7fb031209020cbc1a919b602ec6c2417980da16fc2de84090ade15c40d0406d80a216f42df84090a7a08fc0368179032e14940dc81a91cb208ac66a4197837216f42df84090ade15c43fd81790a7a08fc02881b70aea06a41278189832e33646668cd7031232fa0cbc07100e608ac7098e5d1c8a08943f8873905da065a127ce5f0456336a0bcc5bf00a216f420481b70aea15cc2b7857102f206a4120c7fb1c86393c7288e111caa0626352822515960bb417a8b3a82f301b402885bd0b7e10242b9852503523932036c53d0b7e08fc028857300da05e42df857300da01440dc824d0352333a0bcc1a91c9101b629e85bf047e16f42028391036e15d42b985710aba06e4036408b8d4a198a036c0e308f6090404540518b7a16fc20481b704ba15cc2b8853d00da14940bc823f00a206e40454051837214f411f84090a4a1b5420285750ae616b402882d900e6038c1268e191cf608940a0818912fa25a47cc824e85b314f411f83910aba090466e8cc119da04b41128fd5048632c2120c2210836330c71e8cde80a315cc20485250a7a08fc2ba82fd00a233c46638d01006a1fc439a86150ee632da028c53d047e102429285750ae601c40288e1d1d5a1fc439a86150ee637a2028c0510a7a08fc2ba822b1c461fc439a861505b23be42c883771be106963638f9c82f316f42b8856f0b7e10240d0806c81170b8416e406d8b7a16fc2048ffd00d9020e0458083077d01b629e85bf060208fc2de90db0f7210242b785710ff605e42028391036e15d42b9855d012a01b412081b9055233ac69c8cfd199634342e280350fe21cd439d8615034a1dfc181805e848306e469d406d80da01c415482411dc608ac789424180a215741828e851c3e3adc3f887350c2a40c43598ee5048219d2182c05102f208ac7878e8f1c5216442e287f10e6a1cec30a84dd0efe0654181c30d0cba037a180c5bf0b7a436c3dc84090ade15c43fd81b70aea15cc0dc8301012a0c146538d891b2235fc6d9805100e6038c11582251b4e36548738302860b15d42b98571017633ac69c8d3b19fa332c02b803507850c0e1988db4860342e420442ff8d4a0bb459d42fd99c639fc1158e8885f3106c0718cbc85e32c84177cba30dca2e82170c2e119f2088468442e1849a038c75942dd9d9a3bec1158d2085b716f41cd81ff06cd068685c87f520c20684380427d8b2a193c13e42d98f720d9c36381df22b23bf216bc2d71d7233bc1268eaa85af0b5c071822b1dcd0b5e67f82211a1d0b1e1638ebc85a7392c1158e5685830b0475f42cf8ff61022164d0c50f650b1e775822b1a25053e29c814f06cd09762de82c70b7e09745c642c78b7e096a162c2c5043608c467a42c59d62096468242c38e5a)))) (q (q (ReplayFast.packedGroup 6 0xee0d4815d00d215fc171832301b100963208025006a101433280af032d009632081110be6037c04080330076048c09a80650b820092091c6410809044606f8641080a033a06fc6410076101404b40818c8200ec20280970246075a01dc60d010200ec179840501bd03ee6918f4304a23bf206fc60d007625d40bc81bf034e0ac201dc63f0c7200ea040c38d0c1a048203dca0902ce2cf201dc16f026a033c4ba40258102037c012803b007201ec00181f501f63c7c6e38eb90c9e108c01840fb833615a41308ec3024a36f205bcd53045e359a04bc1c3012d00f616b80b705ae00f4678821b1a01033e0d0839303ad02961d5839d015e1a6c5328047082a27ec071843280cf191c324811a807b0b5c11882591d59006e011831f030e065411d8545219200f4011831f030e0564033801b080900f60da803d21923dec0808187048a04f2041c2230221008e011807f032a061c864832920921c3412e828d081e029424782390e01006e0ca8187014204540d781b500ee08441d7801b20b203ec0418474804706bc0da827f00fe01dc0ca818700460884067820703f2084400d905901f611d412e8183080a020e059911f0105033e0dc827f0046088403f8187032a033c8648239075e0832067c0a71462033a110c00f02b1008e864807f0b8206d41088187044201fc127864b00461012138cb3502ce280a011c07b032a061c239836300ee104c011824f035e01fc19682450faa1abc0419058848b056407d422180fe061c0ca848482fb061c0be41ef814210120f1c1a70e19070e0e1815703c5070e0f7822d03863aba0f7cebb04423ba20f1c09704660984755415f830e057c0ca832901c1057e0c386470235037e06f81ef02ae09547664131a012132a091c18703c6046c05780a1024618e4332803504e2061c08d81e3015e028409182830489048e0f181a1050e09e40c3811b02be04d40b9911f035e03ee098819500720ebc0ad81231fee03ea143c27f02750a0e31c866500fe00d213fc187034e01fc386413b830e04ea13cc047091909c60c381e3034209c42fd85b284e312342d9426f832a10c204bc0971d723ab41178ec6812f025c77382271e2d025e10d82551de9005e04b801680af015c00b426d9f62005a135c7fb002d099613c80168307060c00b425f84de005a12ec26b002d096e1328016849f09b400b41cf839e005a123c27f002d09161418016825704ac00b415582aa005a033c067002d07160e2801682bf057c00b41eb83d6005a0a9c153002d05ce0b98016834f069c00b40e181c2005a121ccd1002d03ae075801682b3056400b42418b12005a11dc2cb002d08e62a98016844b156400b421d8a72005a00fc01f002d084e2db80168423191400b420f8476005a102c59f002d07fe21c801683e73ff400b41f19686005a0f6d08d002d078e7e8801683bf3f8c00b41d99f0a005a0e9d0bb002d074682f801683973d7400b41c98ef6005a0dfd075002d06ae3df801683531f2c00b41a58f6e005a0d0c6b5002d06768308016832f40e400b41958a06005a0c9c51b002d064628c80168317124400b4189893a005a0c3c499002d060624b801682f3138400b41778942005a0bac6f7002d058e3788016829f141c00b414d8dfa005a093c3ff002d04761fd8016823714bc00b41198a5a005a08ac52b002d03b6292801681d3148400b40e78a3e005a071c51d002d03562738016815f139400b40a189c6005a044c01713061414044408f8362250a044c2e5014101e603c80891a320954695408984c6096479340878a7a193203cced719f6080c7614075845e094468c406f978e19fc57e405b9bb6005a02ac01700f20472029cdeb1dae117475740419bce37bc1138df6805b0e0c06a402b843632ca00bc087002d006e24a8d32802f022400b804101a607c40748205042200ac0c3401780820814069805b03e203a40a2801b030e1bbc86482fb002e01bc31d8052805701bc047802c803701d407180af003601540ec401b81c6072c0578205003603a406982110056061c047806e815f00ac03a8211030e074410281d3015e03a404780d2815f01d400781d0805702bc015407580b60ba438480e3039601d40f6819c81c7058c074800f2095037e7928ec104c23c7205bc253045a070c67640b1801a3e82052c03d02e9025e7d7809703c6101204bc6f7012d01c6050800d05ca3e840388462814300341f5409789ca1c6a045ce8f01ce3a1203ccfeb00f10226883808905be022c00780e902c641ac04d8411040a3ffc138902d09ea02ac04b8211030e016c05b82fb00ea034c0ff820f0c260a8405083e9014a102410e82ba814b01fc07640a183920cbc05040978416022a044c0890117021c88381f281130b7c00780e902c6026c7ff8271205a130c045821305660b54058818b0111022e00780e902c641ac04d902d04e2034c0ef8296810f082c09382870a610166006805880e316641e2406d886a053202fc2c5058d015e2738507012d01461ce8047086627ea026c5990069012e2cc8631006b00342e1403384b6097c5b840219dc23c3c1158d38801b06a4006401185823452006c0110aea09740288003036e15cc2b785710b7a16fc29e800d1d263af47968e63006a1fc439a861500420cb411f8d131b3243d402b81a50001008612e80510ade) (q (ReplayFast.packedGroup 6 0x3f2004c0e70322061c0c48315062e150429f800900160e3c19580fc802b37441288dc2800319240018015053e00a40c380ed009a02c410e800103e60362014c01500060a7c07682a901ce0644009864900e607d44be80310d761b7c01480c11aae0e84317810f01da0b3c13682650c5900560018013018215cc1b68beb1aae09346b4819101da039c315807d1ae2350c005811f0256049c1ce83a900e200d407e8549002a0cac0be862e802700bc0018013036e0aaa018c071130500be0278d2f19ca00c4001801305560a7c025812700a200bc0448086805f3394018801300060a7c155804b024e01444be804f1a5e0db45ec85fd011e00bc05280e312d61b5c69a408f993632b40d28148810f25f4343814f05ce036a028c00300260a7c1558bd90286053c017404f8006004c15585a9053d012e0e381208093026c2b54031802604b468f402f80a2071a009c0ed1a6a039c0018d05002600bc0988031024e18dc0fa909b048609ac105818d036202a40b74031805e349c00980ed03220124018897c8093039c0c88003005e349c0768d05048606340d88b8d006340040f4402f802603b469a80e70322000c6828649036e33941768029048602c4038804d031a000469781b10d7a2e52014c029031600d4038862f009a07640924029831a026c04740138026349c0db80290026349c07681910c9234d467282ed1a5e02c403880010d7a1d940698b3c8053004c0258d268027000c2d681310026049c70b810a804f06c40b74013800616b4098810901ce06445ec8405075a0e741d484cb0216001602380d11efe03da001c003060e001415380130322039c0138bd90075009e1318c7901ce064401d4013800a000c15a82b6800b16740028647006900165b581950b3a08fc7e68029000a04542328119006a001400380fd040e3fc2002c0d50142028a001c02f000600c40028049009e42dc7388087027a0cc47018001049606b439f87410e6e42140098453032a11940c5810d076604046e88d6b1c720d7c013855d0a7a06147e2821f01f1004e04380131e4615fc05e8da8810f42dc73880a11e7a094c7918087000202d40c684591c0502d62ca84531c06092c0d68741210a1c8c08682eb1ba229947a6404f809200bc001803116d63f3400389fb048e0e740d0404980063b4c2ce802f037e000c769859d047e363c00280bd1d7900be0018031000a01247698b6b214e3af4017829c80930e4c0ca804f038a00240038fc50a9614f418a843103d500c663c8c4f0ae60122017c187046607d2002c00319ea349c2b9859d000a42ac18c40058b3a15cc5ec8b6b1f9a08fc0038ca30c9a091c1ce83a51a2602e464d4003800633d45ec80051a3e055c689802f1a62299465680b50142021c85b800119ae00c422980ff197102d62be82f70632002400383930a9609ba017c0051a3e055c6898bd9005e000423780870b4a1ecc0278fc5000e0712043c0a1073a0b22017c0051a3e193c01780a1216e335c018845304fa32e2018c18d08b232e2017cbd9061633241348417006232b41c98195009d00160028e17021602ea002c005031604046648565197211ac0008465032a114c5ec83b3193642dc0178cd7035a1cfc39b8185043e09f4698860f025d00160358cd70726004c689857f19460cc435b8cb9000234bc12581e1078e2ba415c8a70800700140398002809f0b0c2e94003840608640018f19009e0e4c2bf83ad1b4a02d46b4404f8432080c0018f1918e206540278179081e132c1ce81e506320024003854a809f09a485b8e6f028e35a42298c7101420e7486280011c02092c0d68741210a043405a8dcf1b4a011c043823e8007080c05d8013027a07b4229818b08d604040008df900062cc485b804f0aca398c12581ad0e7e1d0439b9085030a0434082821f1b96032c29d41ed8176004c09e806b1cc615fc19886b71b3237e40008f2b03c2092c49a82b9127d04f60c3818903da3f2429e827a817707d40c481870b61004e0738191073a04f407e84651f92422c00988e6800b080c2d682a51d7a03b476f82331bda02ec0fa8127216e0cc44be8e4f0002187c12581ad1db61d0435b9085000902ee2d682a5030e15fc05d8d8e826304c47698cf504a23ac2098c13104c6089c68242339bda044c67a422b86e6123a111c2851df908466e2822f1b99077e7ba81a883b70ab4113825119f501d603a8d0b04063bc20e1c1c31a1608cc69541c3849a086478241bf824e00d20dacee51e2a08ac69e41a785020a2c12c82311d69066e78382031a19060e0d88968816f02dc6ad417f829a046a0b7c1db1631056e0bc80a1083904f60bc8191085603f2098cf010456349a092c53d0a92142400a80948247167401a40df81be3c1c75b82631a19041e038809481bf037c113825119f9022e124808a81bf34b41158ed8804b190401240d9803206ac0724069845e37aa012c069004a064c07480ed021e00cc06f812301b201643aa80350cca077c092801103f2041a092c7bb03f20a82091c0df006601a4012819301da18340dc81250bea113c70a8122824b183403480df0372009403090f1006603a407685e103f2048e39e81f321b6061c0d580e50d1e04467788f27044e3b0a06fc0250326056a06cc0f112ea1eec215800902610206099817e80d300940c980e9021e) (ReplayFast.packedGroup 6 0x254013803b01bd009e1128405001e0254084800702460134010809d033e06dc0454025822e0892011c16b1399007610d8cf6801b07cc86d8102801707cc86d818701b205dc000800b006a1524091800d0162005c0c4801d01ce03b40c88405004606d408383b1064a0832011c063006100760f990db030e03640bb80010016048c0588017034e18ac0db8138801707cc0c3800b0322005c0bb81ab21b606a4192815d01b21a3c2bf828d052a01440bb818903e6000408084db028e0774106400b830e002c0d590dc801707cc0c38177002e436c06c800a802f053c19281f30002083400e814f0352018419280b30132053c19281f3000200740ae90db002e009c2f68700803b053c0ae828d0352005c00e8169005201fc01280228053053c19281f30002083200ec0d5003a4382013c1f300020834011c1af0331005e12081f30046000403f8029002e02bc05080e7006606ac86d868f01b2025479d40178052008c0bd8029026e04cc0c4802300ee01fc0f9847f0002053c0d590db02ba1a3c06c8293051a00ac04a8419005a184c00b85ab20c606cc11b4017823200047d78419080a005c3298026805b068c7e1823720c500ae6ea8ea91c1e3c5406681b90bee089c3d68ee501921ec480e4029841e046c03f800103dd008e0c3802304860c7c33b400b801600a2013c191073e03f200fc2af1411006623a802d0cea0c2200ac03f000225a400a800302ca08944f64015800205344b4816d1631002600780ed04be000c4be816d00062cd2002c0d5000a011c02d85e102a2099c0ce40038006049c1038056800f054c01c81de8007082c0008127207a07d2000c00100fe000412d805f03561a3c042814f02ee08e407581cf0c8e05640bb80d9017e00dc0298d631939000602f800701e60004001810f01ce06440c4805f024e075400086370416000c076805f0032049c00480a703fa00540d580a916322cf456d809314bd002600086370416001c00180ed00be006409380090c2e28c40fe801582ce06ac05489ed141226fc04989a48013000431b820b000603b402f8019035602a434780e5004d001e001800101ce064407686430a9a3eba001c0010c92017c001857f0351000e00082570356017c347802b000600040938007003e123a003c28504463ad41308f048007017c00081ab0416095c34780d9038603ea000c007000205fc02f811b02c6000c10a847f04e606ec347802e8007017c5b587c100be000408d8003026a002432082128013033c2d840078002002400a805f00d63f248458b6b0f82001c29e8207037a04fc32680ef0d1100be04f8229045e055c06c8efc802b005400080a1032d005600a805f0032081c51840158002000c00a81b9016e0a3c11681571aa9005600a802f1aa2093464b402f84a608b464a40159ab6354c1188c988013017c00081d7012e06e401e400183560004320805f0006010c00c80010012058c347819301d205340c4832503520104030866f045500260b1868f029a191c07280288003017c86d868f00860624084814f0232082c05780a108fe010424784a902560bdc000800900520054017404180be036402f804300d206e4020404380be2dac025805f00ca04f4021404b80be3f22017c275005e09441178d16805f34241018eee8007019c0c48003156200bc02f804f0396012c105806981b206ac34781a68097012c0d4404f800606e4033800300be00640538209021204ac017805f003206ac86d868f01ca013a017c00300be2daa001c067000604f4017805f0087082c00c81ab21b61a3c0728078805f000c033805f02f5000e001802f00be00640d482070de500be02f820b005e11fc22e81ab21b61a3c020400380be0064001820b0356436c34780e500830104088400380be043c033818902b6010c7bd864d083a04040e981fb074a000c02f818902ea05340c980d900523c147888e27010204dc108823d01063a32033c06900ce025c0ad819680d3017c00c820715ee3f2202fc069030e017c325824309721c32034c05f030e078a02fc15504b602140d0817700fe05cc0d5805f0cea04d42fd831c80bf02140e7815e80a703140608d1880a3076c14d404f82ee19240d340279af2009c6ac404b80c207da020c47f01b20104117821b00a5010675a82551e09002e0bb8187027a002a01fc20b163100be020803f005e3792023c043008e0692009c0131bce0af465a4013802608c412c8de4807f095410d8df280630e7407e402f80d20102015c20b01b100a603a8f271a5608c478240158d4a01ba009c02b1961002e5b587b300f10026005819b001208c4696400b9e523bcc1288d1a801308bc0cd4003829e0462000c0010012000c02f801313f6010c005808d0462030c6ab40138002002c0098231049a3c640c4807302f2062c0c1818c8027002c0018001018e3baa005c0011a26002c001805f0012341411682bf17b2004c02189fb03ce053c1d94013800200fa005c0030002017c00487dd008600fa004c001000600246828d13045e349a004c009040608c478040099e46094477540018006004c00082ab0262002c00a800903e900561d680150182355a00ac251018235aa002c10f01ce064470b8047087a0eb41ce807d01fa150400280d1030e0caa005c0e70322042408f80151c2e10f41d6839d000a))) (q (q (ReplayFast.packedGroup 4 0x288c86d807b1f6a0c9452f4001a1b60002003c12902ce0582000c14f000607cc00b8055207e002c07083db035601ec00a80a1023a0024380800716322cd456d85fd05a245540c788110b5a1c3c0fc8a5f012602b423f81c101ba000409d831f0031001e00181f3002e015481f81ab00f6059c1668a0313da26fc6dc88150ef2052c4d88277000d00560a7800303e640fc00580e107b606ac03d827100360814055801502ce0b344f6801f0f3a277a00acb19002a158c56d401b808a059c253401782da40f458c8b3d1ed6090458684c914bd00160018004802b07cc58640138ca601b2000c00100350026005820e800f002c004400384160004009894d207a004c0a7800301aa046436a90db167a00545868241000e297a00ac14f0006035408c86d521b62cf47b58b1914463ed41008a5e8027004c000816d03ea40ec0e58f6b13060a4400a89291f6a080449a4013829e000c0578175023100460a2840d01ea035a004c0170281001e2648014800b06040ca80d50016001c007810f00760044112802521b6009c0048005012a260c06f804d0e160082008c00f021e065406a803b0016001c0c580ed21b61c040b8824101e20164009801103ea0eec1064011813a044c008801d1a0d009e007810f20d60424003819501aa089401290db000a) (ReplayFast.packedGroup 3 0x1b540104007800a114c00086d501aa003c08790db00321ed47a78fd91f46004c0e68006800b07cc002402380020a8c58c4005800a000400c832901e500160f9800508fd0086004903e800b000436a80af001240fc00281fe8007000c011401f8006012200ec00300b9006e00182f08033000c04a40178006184200ac00322ad002e0018b34800f053c265400183e6001c11a81f30002001c5118b191f6a090452f4007800e00040b6892912d2436c4c18fb5048224d2003c003000207cc0058221002a059c50189ed1332005c03d87f5039202ac50390670482001a00bc2211f6a09044d24015829e08840f980011632)) (q (ReplayFast.packedGroup 2 0x6417386d50152001400f800903a202840018014800b001c81e40038002003c0038003000a059c00540058002003c36a801908860014229800d002e06ac8a3400d800a003c01184fd0002001c001800d01221b5400c80a90886114c0d590df042e00740b3903f167607c434b80110035003e05780070002) (ReplayFast.packedGroup 0 0xf98001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24342 : (runProg 6 (evenMask 217) (s24342,get4 s24342 0) p24342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h75 h79 h80 h84 h88 h103 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s24342 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5186,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2073,(R Z6244 u75 75),Z2073,Z2073⟩,⟨Z2797,(R Z7378 u75 75),Z2797,Z2797⟩⟩,⟨⟨(R Z189 u72 72),Z4519,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u29 Z1474 29),Z5577,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2247,Z6677,Z2247,Z2247⟩,⟨(R Z3021 u60 60),Z7691,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z534 u15 15),Z4718,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5712,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2396 45),Z6849,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3312 u124 124),Z7782,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5054 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1867,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z7102,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4092 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1309,Z5460,Z1309,Z1309⟩,⟨Z2154,Z6420,Z2154,Z2154⟩,⟨Z2846,Z7531,Z2846,Z2846⟩⟩,⟨⟨(R Z294 u72 72),Z4552,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1502 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2286,Z6737,Z2286,Z2286⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7724,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z577 16),Z4955,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1770,(R (R Z5735 u60 60) u124 124),Z1770,Z1770⟩,⟨Z2473,Z6866,Z2473,Z2473⟩,⟨Z3395,Z7802,Z3395,Z3395⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z5107 u103 103),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1954,(R (R Z5847 u60 60) u124 124),Z1954,Z1954⟩,⟨(R u113 Z2612 113),Z7151,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4187,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1360,Z5501,Z1360,Z1360⟩,⟨Z2179,Z6528,Z2179,Z2179⟩,⟨(R u88 Z2881 88),Z7562,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z4623 u103 103),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u93 Z1534 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2319 109),Z6796,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3234,Z7745,Z3234,Z3234⟩⟩,⟨⟨(R (R Z616 u75 75) u80 80),Z5003,(R (R Z616 u75 75) u80 80),(R (R Z616 u75 75) u80 80)⟩,⟨Z1825,(R Z5762 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2508 113),Z6896,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,Z7820,Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1070 93),Z5137,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1976,(R (R Z5869 u60 60) u124 124),Z1976,Z1976⟩,⟨(R u84 Z2673 84),Z7259,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4435,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1419,Z5540,Z1419,Z1419⟩,⟨Z2211,Z6589,Z2211,Z2211⟩,⟨Z2965,Z7605,Z2965,Z2965⟩⟩,⟨⟨Z491,Z4671,Z491,Z491⟩,⟨(R u93 Z1592 93),Z5667,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),Z6831,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3274,Z7765,Z3274,Z3274⟩⟩,⟨⟨(R u79 (R (R Z776 u75 75) u77 77) 79),Z5028,(R u79 (R (R Z776 u75 75) u77 77) 79),(R u79 (R (R Z776 u75 75) u77 77) 79)⟩,⟨Z1847,(R (R Z5799 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2524 49),Z7012,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572⟩,⟨⟨Z1167,Z5163,Z1167,Z1167⟩,⟨(R u8 Z2034 8),Z6024,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2769,(R Z7345 u75 75),Z2769,Z2769⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1242 88),(R (R Z5191 u60 60) u124 124),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6264 u75 75),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2828,(R Z7390 u75 75),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z232 65),(R Z4524 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1480 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2257,Z6688,Z2257,Z2257⟩,⟨Z3044,Z7698,Z3044,Z3044⟩⟩,⟨⟨Z565,(R (R Z4726 u60 60) u124 124),Z565,Z565⟩,⟨Z1735,Z5720,Z1735,Z1735⟩,⟨(R u109 Z2420 109),Z6853,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3316 u124 124),Z7789,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u84 Z920 84),Z5089,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u45 Z1873 45),(R Z5830 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2578 49),Z7127,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4111 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1327,Z5468,Z1327,Z1327⟩,⟨Z2159,Z6436,Z2159,Z2159⟩,⟨(R Z2866 u24 24),Z7538,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4579 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1506 29),(R Z5617 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2294 u124 124),Z6753,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3181,Z7732,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4963 u60 60) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1812 u103 103),Z5741,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2483 u80 80),Z6871,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3422,Z7807,Z3422,Z3422⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z5116,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1961,Z5853,Z1961,Z1961⟩,⟨(R u113 Z2617 113),Z7158,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4343,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1377,(R (R Z5507 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2184,Z6540,Z2184,Z2184⟩,⟨(R u88 Z2885 88),Z7588,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z4635 u103 103),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨(R u29 Z1554 29),Z5649,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z6801,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3244,Z7749,Z3244,Z3244⟩⟩,⟨⟨(R u16 Z682 16),Z5007,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1829,(R (R Z5776 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u113 Z2512 113),Z6961,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,Z7828,Z3528,Z3528⟩⟩,⟨⟨Z1101,Z5143,Z1101,Z1101⟩,⟨Z1989,Z5964,Z1989,Z1989⟩,⟨(R u113 Z2713 113),Z7266,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4451,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5556 u60 60) u124 124),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2220,Z6615,Z2220,Z2220⟩,⟨Z2978,Z7610,Z2978,Z2978⟩⟩,⟨⟨Z498,Z4696,Z498,Z498⟩,⟨Z1606,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z6836,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3284,Z7770,Z3284,Z3284⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1853,(R (R Z5804 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z7017,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3586⟩,⟨⟨(R u88 Z1177 88),(R Z5167 u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u8 Z2040 8),Z6080,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2777,(R Z7355 u75 75),Z2777,Z2777⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1255 29),Z5438,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),(R Z6280 u75 75),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2836 u103 103),Z7491,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4542 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1488 93),Z5586,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2269,Z6709,Z2269,Z2269⟩,⟨(R Z3049 u124 124),Z7705,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z569,Z4732,Z569,Z569⟩,⟨Z1755,Z5724,Z1755,Z1755⟩,⟨(R u16 Z2453 16),Z6857,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3339,Z7794,Z3339,Z3339⟩⟩,⟨⟨(R Z957 u20 20),(R Z5094 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1924,(R Z5834 u103 103),Z1924,Z1924⟩,⟨(R u49 Z2588 49),Z7136,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4148,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1343,(R (R Z5478 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2170,Z6496,Z2170,Z2170⟩,⟨Z2872,Z7542,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z343 79),(R Z4592 u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1510 29),(R Z5627 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2303 45),(R Z6769 u75 75),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3202,Z7736,Z3202,Z3202⟩⟩,⟨⟨Z605,Z4973,Z605,Z605⟩,⟨(R Z1817 u103 103),Z5745,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2487 u80 80),Z6875,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3458,Z7811,Z3458,Z3458⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5124 u60 60) u124 124),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1967,(R (R Z5860 u60 60) u124 124),Z1967,Z1967⟩,⟨(R (R Z2650 u20 20) u60 60),Z7169,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4368,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1407 u75 75),Z5527,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2188,Z6556,Z2188,Z2188⟩,⟨(R u113 Z2921 113),Z7594,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4644 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1566 29),Z5653,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2331 45),Z6809,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3261,Z7753,Z3261,Z3261⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5011,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1833,(R (R Z5783 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2516 113),Z7001,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3538,Z7841,Z3538,Z3538⟩⟩,⟨⟨(R u88 Z1124 88),Z5147,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1999,Z5992,Z1999,Z1999⟩,⟨Z2734,Z7278,Z2734,Z2734⟩,Z3774⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4479,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1445,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1445,Z1445⟩,⟨(R Z2237 u75 75),Z6636,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z2994 u124 124),Z7618,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z502,Z4703,Z502,Z502⟩,⟨(R u88 Z1647 88),Z5696,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2364 109),Z6841,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3298,Z7774,Z3298,Z3298⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z5044 u60 60) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1858,(R (R Z5811 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z7030,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3596⟩,⟨⟨(R u88 Z1184 88),(R Z5171 u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u8 Z2045 8),(R Z6172 u75 75),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2782,(R Z7363 u75 75),Z2782,Z2782⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4079,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1292 93),Z5449,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,Z6384,Z2145,Z2145⟩,⟨Z2840,Z7522,Z2840,Z2840⟩⟩,⟨⟨Z283,Z4547,Z283,Z283⟩,⟨(R u93 Z1493 93),Z5599,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2275,Z6724,Z2275,Z2275⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7710,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z573,Z4914,Z573,Z573⟩,⟨Z1761,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1761,Z1761⟩,⟨Z2466,Z6861,Z2466,Z2466⟩,⟨Z3353,Z7798,Z3353,Z3353⟩⟩,⟨⟨Z962,(R (R Z5099 u60 60) u124 124),Z962,Z962⟩,⟨Z1948,(R (R Z5840 u60 60) u124 124),Z1948,Z1948⟩,⟨(R u113 Z2602 113),Z7147,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4179 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1355,Z5494,Z1355,Z1355⟩,⟨Z2175,Z6512,Z2175,Z2175⟩,⟨Z2877,Z7552,Z2877,Z2877⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4611 u60 60) u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1530 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2314 109),(R Z6774 u75 75),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,Z7741,Z3209,Z3209⟩⟩,⟨⟨(R (R Z612 u75 75) u80 80),(R (R Z4988 u60 60) u124 124),(R (R Z612 u75 75) u80 80),(R (R Z612 u75 75) u80 80)⟩,⟨Z1821,Z5749,Z1821,Z1821⟩,⟨(R u49 Z2497 49),Z6880,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3493,Z7816,Z3493,Z3493⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z5129,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1972,Z5865,Z1972,Z1972⟩,⟨(R (R Z2654 u20 20) u60 60),Z7207,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4402,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1412 u75 75),Z5535,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2199,Z6568,Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z7598,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z483,(R (R Z4662 u60 60) u124 124),Z483,Z483⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5658,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2335 45),Z6815,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3267,Z7758,Z3267,Z3267⟩⟩,⟨⟨(R (R u79 (R (R Z771 u75 75) u77 77) 79) u80 80),Z5023,(R (R u79 (R (R Z771 u75 75) u77 77) 79) u80 80),(R (R u79 (R (R Z771 u75 75) u77 77) 79) u80 80)⟩,⟨Z1837,(R Z5791 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2520 113),Z7007,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3564,Z7846,Z3564,Z3564⟩⟩,⟨⟨(R u88 Z1137 88),Z5159,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2003,Z6012,Z2003,Z2003⟩,⟨Z2750,(R Z7322 u75 75),Z2750,Z2750⟩,Z3799⟩⟩,⟨⟨⟨Z176,(R (R Z4503 u60 60) u124 124),Z176,Z176⟩,⟨(R u84 Z1456 84),Z5570,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2241 u75 75),Z6656,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z2998 u124 124),Z7632,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z509,(R (R Z4710 u60 60) u124 124),Z509,Z509⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5701,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2384 45),Z6845,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3305,Z7778,Z3305,Z3305⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5049,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1863,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z7036,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3619⟩,⟨⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5180 u60 60) u124 124),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u8 Z2050 8),Z6212,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2787,(R Z7372 u75 75),Z2787,Z2787⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1236 88),(R (R Z5187 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6252 u75 75),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2803,(R Z7383 u75 75),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z221 65),Z4520,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1475 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2249,Z6681,Z2249,Z2249⟩,⟨(R Z3023 u60 60),Z7695,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z535 u15 15),(R (R Z4722 u60 60) u124 124),(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5714 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2409 109),Z6850,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3313 u124 124),Z7784,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5055 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1868,(R Z5827 u103 103),Z1868,Z1868⟩,⟨Z2575,Z7104,Z2575,Z2575⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4095,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1321,(R (R Z5461 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2156,Z6424,Z2156,Z2156⟩,⟨Z2851,Z7532,Z2851,Z2851⟩⟩,⟨⟨(R Z295 u72 72),Z4556,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1503 29),Z5607,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2289 u124 124),Z6743,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3158,Z7725,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z578 16),(R Z4958 u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1788,Z5736,Z1788,Z1788⟩,⟨Z2475,Z6867,Z2475,Z2475⟩,⟨Z3413,Z7803,Z3413,Z3413⟩⟩,⟨⟨(R u84 Z1018 84),Z5110,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1956,(R (R Z5850 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2613 113),Z7152,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4188,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1368,Z5502,Z1368,Z1368⟩,⟨Z2180,Z6536,Z2180,Z2180⟩,⟨(R u88 Z2882 88),Z7578,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4630 u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1535 93),Z5645,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2320 109),Z6797,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3235,Z7746,Z3235,Z3235⟩⟩,⟨⟨(R Z617 u80 80),(R Z5004 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1826,(R Z5763 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2509 113),Z6912,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,Z7821,Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1082 93),Z5138,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1983,(R (R Z5870 u60 60) u124 124),Z1983,Z1983⟩,⟨(R Z2675 u124 124),Z7260,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4439 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1425,Z5541,Z1425,Z1425⟩,⟨Z2212,Z6592,Z2212,Z2212⟩,⟨(R Z2969 u60 60),Z7607,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z492,(R (R Z4683 u60 60) u124 124),Z492,Z492⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5669 u60 60) u124 124),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2357 109),Z6832,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3278,Z7767,Z3278,Z3278⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z5030 u103 103),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1848,Z5800,Z1848,Z1848⟩,⟨(R u49 Z2525 49),Z7014,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3581⟩,⟨⟨(R Z1171 u24 24),Z5164,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u8 Z2037 8),(R Z6037 u75 75),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2771,(R Z7349 u75 75),Z2771,Z2771⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5192,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R Z2082 u72 72),(R Z6268 u75 75),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2831,(R Z7393 u75 75),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z233 65),Z4527,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1483 29),Z5582,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2260,Z6692,Z2260,Z2260⟩,⟨(R Z3046 u124 124),Z7699,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4727 u60 60) u124 124),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1736,Z5721,Z1736,Z1736⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6854,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3318,Z7790,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z923 84),Z5090,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u109 Z1905 109),(R Z5831 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z7129,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4112 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1328,(R (R Z5470 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2164,Z6440,Z2164,Z2164⟩,⟨Z2867,Z7539,Z2867,Z2867⟩⟩,⟨⟨Z300,(R (R Z4580 u60 60) u124 124),Z300,Z300⟩,⟨(R u29 Z1507 29),Z5621,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2297 45),Z6757,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3182,Z7733,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z583 16),Z4965,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R Z1813 u103 103),Z5742,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2484 u80 80),Z6872,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3427,Z7808,Z3427,Z3427⟩⟩,⟨⟨(R u84 Z1024 84),(R Z5119 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1962,(R (R Z5854 u60 60) u124 124),Z1962,Z1962⟩,⟨Z2626,Z7165,Z2626,Z2626⟩,Z3718⟩⟩,⟨⟨⟨Z88,Z4352,Z88,Z88⟩,⟨Z1380,Z5508,Z1380,Z1380⟩,⟨Z2185,Z6544,Z2185,Z2185⟩,⟨(R u88 Z2886 88),Z7589,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z406,(R (R (R Z4638 u60 60) u103 103) u124 124),Z406,Z406⟩,⟨(R u29 Z1555 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6805,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3245,Z7750,Z3245,Z3245⟩⟩,⟨⟨Z696,Z5008,Z696,Z696⟩,⟨Z1830,Z5779,Z1830,Z1830⟩,⟨(R u113 Z2513 113),Z6984,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z7830,Z3531,Z3531⟩⟩,⟨⟨Z1102,Z5144,Z1102,Z1102⟩,⟨Z1994,(R Z5968 u75 75),Z1994,Z1994⟩,⟨(R u113 Z2714 113),Z7267,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4458 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1440,Z5557,Z1440,Z1440⟩,⟨Z2223,Z6617,Z2223,Z2223⟩,⟨Z2989,Z7611,Z2989,Z2989⟩⟩,⟨⟨Z499,(R (R Z4698 u60 60) u124 124),Z499,Z499⟩,⟨(R u16 Z1612 16),Z5688,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u109 Z2361 109),Z6838,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3292,Z7771,Z3292,Z3292⟩⟩,⟨⟨(R u16 Z793 16),(R Z5034 u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1855,Z5807,Z1855,Z1855⟩,⟨(R u49 Z2531 49),Z7022,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589⟩,⟨⟨(R u88 Z1180 88),(R Z5168 u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2042,Z6084,Z2042,Z2042⟩,⟨Z2778,(R Z7356 u75 75),Z2778,Z2778⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1281 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R Z6284 u75 75),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2837 u103 103),Z7492,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4543 u60 60) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1489 93),Z5592,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2270,Z6720,Z2270,Z2270⟩,⟨(R Z3050 u124 124),Z7707,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4907,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1756,(R Z5725 u103 103),Z1756,Z1756⟩,⟨(R u16 Z2454 16),Z6858,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3341,Z7795,Z3341,Z3341⟩⟩,⟨⟨(R Z958 u20 20),Z5095,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1945,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1945,Z1945⟩,⟨(R u49 Z2589 49),Z7138,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4159 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1349,Z5480,Z1349,Z1349⟩,⟨Z2171,Z6500,Z2171,Z2171⟩,⟨(R u88 Z2873 88),Z7543,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4595,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1527 93),(R Z5628 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2306 45),(R Z6770 u75 75),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3205,Z7738,Z3205,Z3205⟩⟩,⟨⟨Z606,Z4974,Z606,Z606⟩,⟨Z1818,Z5746,Z1818,Z1818⟩,⟨(R u49 Z2490 49),Z6876,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3471,Z7813,Z3471,Z3471⟩⟩,⟨⟨(R u84 Z1031 84),Z5125,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1968,(R (R Z5861 u60 60) u124 124),Z1968,Z1968⟩,⟨(R Z2651 u20 20),Z7171,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4378,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1409 u75 75),(R (R Z5529 u60 60) u124 124),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2189,Z6557,Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z7595,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),(R Z4648 u103 103),(R (R Z455 u75 75) u77 77),(R (R Z455 u75 75) u77 77)⟩,⟨(R u29 Z1568 29),Z5654,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),Z6810,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3263,Z7754,Z3263,Z3263⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5018 u60 60) u124 124),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1834,(R (R Z5786 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2517 113),Z7002,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3540,Z7842,Z3540,Z3540⟩⟩,⟨⟨(R u88 Z1133 88),(R (R Z5154 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2000,Z5996,Z2000,Z2000⟩,⟨Z2737,Z7285,Z2737,Z2737⟩,Z3793⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4494,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u84 Z1447 84),(R Z5564 u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2238 u75 75),Z6640,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z2995 u124 124),Z7625,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z503,Z4704,Z503,Z503⟩,⟨(R u88 Z1650 88),Z5698,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2365 109),Z6842,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3299,Z7775,Z3299,Z3299⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5046,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1859,(R (R Z5814 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2551 113),Z7032,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨Z1186,Z5174,Z1186,Z1186⟩,⟨(R u8 Z2046 8),Z6184,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2783,(R Z7364 u75 75),Z2783,Z2783⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4080,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1293 93),Z5455,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z6408,Z2150,Z2150⟩,⟨Z2841,Z7523,Z2841,Z2841⟩⟩,⟨⟨Z290,Z4548,Z290,Z290⟩,⟨(R u93 Z1495 93),(R Z5600 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2277,Z6726,Z2277,Z2277⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7711,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z574,Z4916,Z574,Z574⟩,⟨Z1762,(R Z5730 u103 103),Z1762,Z1762⟩,⟨Z2467,Z6862,Z2467,Z2467⟩,⟨Z3355,Z7799,Z3355,Z3355⟩⟩,⟨⟨(R u84 Z967 84),Z5101,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1950,Z5842,Z1950,Z1950⟩,⟨(R u113 Z2603 113),Z7148,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4180 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1356,(R (R Z5496 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2176,Z6516,Z2176,Z2176⟩,⟨Z2878,Z7558,Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4615,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u93 Z1531 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),(R Z6775 u75 75),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3211,Z7742,Z3211,Z3211⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),Z4992,(R (R Z613 u75 75) u80 80),(R (R Z613 u75 75) u80 80)⟩,⟨Z1822,(R (R Z5750 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2505 49),Z6882,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,Z7817,Z3495,Z3495⟩⟩,⟨⟨(R u84 Z1035 84),(R Z5130 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1973,(R (R Z5866 u60 60) u124 124),Z1973,Z1973⟩,⟨(R u84 Z2664 84),Z7241,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4411 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1413,Z5537,Z1413,Z1413⟩,⟨Z2203,Z6576,Z2203,Z2203⟩,⟨Z2946,Z7599,Z2946,Z2946⟩⟩,⟨⟨Z486,(R (R Z4663 u60 60) u124 124),Z486,Z486⟩,⟨(R u93 Z1583 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2336 45),Z6817,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3268,Z7759,Z3268,Z3268⟩⟩,⟨⟨(R (R u79 (R (R Z772 u75 75) u77 77) 79) u80 80),Z5024,(R (R u79 (R (R Z772 u75 75) u77 77) 79) u80 80),(R (R u79 (R (R Z772 u75 75) u77 77) 79) u80 80)⟩,⟨Z1838,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2521 113),Z7009,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3568,Z7847,Z3568,Z3568⟩⟩,⟨⟨Z1140,Z5160,Z1140,Z1140⟩,⟨Z2030,Z6016,Z2030,Z2030⟩,⟨Z2754,(R Z7323 u75 75),Z2754,Z2754⟩,Z3800⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4504 u60 60) u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1462 u124 124),Z5573,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2242,Z6664,Z2242,Z2242⟩,⟨Z2999,Z7688,Z2999,Z2999⟩⟩,⟨⟨Z510,(R (R Z4711 u60 60) u124 124),Z510,Z510⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5702 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2385 45),Z6846,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3306,Z7779,Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5050,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1864,(R Z5821 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2555 113),(R Z7060 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3620⟩,⟨⟨(R u88 Z1229 88),Z5183,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2067,Z6220,Z2067,Z2067⟩,⟨Z2792,(R Z7373 u75 75),Z2792,Z2792⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5189,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6256 u75 75),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2807,(R Z7386 u75 75),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z226 65),(R Z4522 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1477 29),Z5579,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2253,Z6683,Z2253,Z2253⟩,⟨Z3025,Z7696,Z3025,Z3025⟩⟩,⟨⟨Z536,(R (R Z4723 u60 60) u124 124),Z536,Z536⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5717 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2411 109),Z6851,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3314,Z7785,Z3314,Z3314⟩⟩,⟨⟨(R Z907 u20 20),Z5056,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1869,(R Z5828 u103 103),Z1869,Z1869⟩,⟨(R u49 Z2576 49),Z7106,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3644⟩⟩,⟨⟨⟨Z35,Z4102,Z35,Z35⟩,⟨Z1322,Z5462,Z1322,Z1322⟩,⟨Z2157,Z6428,Z2157,Z2157⟩,⟨(R Z2864 u24 24),Z7533,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4559 u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1504 29),Z5612,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2291 u124 124),Z6746,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3169,Z7730,Z3169,Z3169⟩⟩,⟨⟨Z579,Z4961,Z579,Z579⟩,⟨Z1789,Z5737,Z1789,Z1789⟩,⟨Z2478,Z6868,Z2478,Z2478⟩,⟨Z3417,Z7805,Z3417,Z3417⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5112 u60 60) u124 124),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1957,(R (R Z5851 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u113 Z2615 113),Z7153,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4326,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1369,Z5505,Z1369,Z1369⟩,⟨Z2182,Z6537,Z2182,Z2182⟩,⟨Z2883,Z7579,Z2883,Z2883⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z4631 u103 103),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u93 Z1536 93),Z5646,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2322 109),Z6798,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,Z7747,Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5005,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1827,(R Z5764 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2510 113),(R Z6924 u75 75),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,Z7825,Z3506,Z3506⟩⟩,⟨⟨Z1091,Z5139,Z1091,Z1091⟩,⟨Z1984,Z5871,Z1984,Z1984⟩,⟨(R u49 Z2682 49),Z7263,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4440 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5545,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2217,Z6596,Z2217,Z2217⟩,⟨(R Z2970 u60 60),Z7608,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z496,(R (R Z4684 u60 60) u124 124),Z496,Z496⟩,⟨(R u93 Z1594 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2358 109),Z6834,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3279,Z7768,Z3279,Z3279⟩⟩,⟨⟨(R u16 Z789 16),(R Z5031 u103 103),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1851,Z5801,Z1851,Z1851⟩,⟨(R u49 Z2526 49),Z7015,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3582⟩,⟨⟨(R Z1172 u24 24),(R Z5165 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2038,Z6052,Z2038,Z2038⟩,⟨Z2774,(R Z7353 u75 75),Z2774,Z2774⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5426,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u45 Z2084 45),(R Z6272 u75 75),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2834 u103 103),(R Z7395 u75 75),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z247,Z4535,Z247,Z247⟩,⟨(R u93 Z1484 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2266 u60 60),Z6701,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3047 u124 124),Z7703,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z567,(R (R Z4728 u60 60) u124 124),Z567,Z567⟩,⟨Z1737,(R (R Z5722 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6855,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3331,Z7792,Z3331,Z3331⟩⟩,⟨⟨Z934,Z5091,Z934,Z934⟩,⟨(R u109 Z1906 109),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),Z7130,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4130,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1329,Z5475,Z1329,Z1329⟩,⟨Z2165,Z6444,Z2165,Z2165⟩,⟨Z2869,Z7540,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z310 8),Z4584,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1508 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2299 45),Z6759,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3183,Z7734,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z584 16),Z4968,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1814 u103 103),Z5743,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2485 u80 80),Z6873,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3428,Z7809,Z3428,Z3428⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z5122,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1963,(R (R Z5857 u60 60) u124 124),Z1963,Z1963⟩,⟨Z2628,Z7166,Z2628,Z2628⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4358 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1383,(R (R Z5518 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2186,Z6548,Z2186,Z2186⟩,⟨Z2893,Z7590,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1557 29),(R (R Z5651 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,Z6807,Z2329,Z2329⟩,⟨Z3258,Z7751,Z3258,Z3258⟩⟩,⟨⟨Z714,(R (R Z5009 u60 60) u124 124),Z714,Z714⟩,⟨Z1831,(R (R Z5780 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2514 113),Z6992,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3533,Z7834,Z3533,Z3533⟩⟩,⟨⟨Z1114,(R (R Z5145 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1996,Z5980,Z1996,Z1996⟩,⟨(R u113 Z2720 113),Z7270,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3765⟩⟩,⟨⟨⟨Z141,(R (R Z4459 u60 60) u124 124),Z141,Z141⟩,⟨Z1442,(R Z5560 u103 103),Z1442,Z1442⟩,⟨Z2229,Z6625,Z2229,Z2229⟩,⟨Z2991,Z7612,Z2991,Z2991⟩⟩,⟨⟨Z500,(R (R Z4699 u60 60) u124 124),Z500,Z500⟩,⟨(R u16 Z1625 16),(R (R Z5690 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2362 109),Z6839,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3293,Z7772,Z3293,Z3293⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5035 u103 103),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1856,(R (R Z5808 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z7028,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩,⟨⟨(R u88 Z1181 88),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u8 Z2043 8),Z6089,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2780,(R Z7357 u75 75),Z2780,Z2780⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1286 93),Z5442,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R Z6288 u75 75),Z2133,Z2133⟩,⟨(R Z2838 u103 103),Z7493,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z281,(R (R Z4544 u60 60) u124 124),Z281,Z281⟩,⟨(R u93 Z1490 93),Z5593,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2272,Z6722,Z2272,Z2272⟩,⟨Z3051,Z7708,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z571 16),Z4912,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1759,(R Z5727 u103 103),Z1759,Z1759⟩,⟨(R u16 Z2455 16),Z6859,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3351,Z7796,Z3351,Z3351⟩⟩,⟨⟨(R Z959 u20 20),Z5096,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1946,(R (R (R Z5836 u60 60) u103 103) u124 124),Z1946,Z1946⟩,⟨(R u49 Z2590 49),Z7144,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4163,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1353,(R Z5483 u103 103),Z1353,Z1353⟩,⟨Z2172,Z6504,Z2172,Z2172⟩,⟨(R u88 Z2875 88),Z7544,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u8 Z354 8),Z4603,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1528 93),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2312 45),(R Z6771 u75 75),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3207,Z7739,Z3207,Z3207⟩⟩,⟨⟨Z607,(R (R Z4976 u60 60) u124 124),Z607,Z607⟩,⟨Z1819,(R (R Z5747 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2492 49),Z6877,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3488,Z7814,Z3488,Z3488⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z5126,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1969,(R (R Z5863 u60 60) u124 124),Z1969,Z1969⟩,⟨(R (R Z2652 u20 20) u60 60),Z7172,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4392 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1410 u75 75),Z5533,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2197,Z6561,Z2197,Z2197⟩,⟨(R u113 Z2928 113),Z7596,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,Z4655,Z459,Z459⟩,⟨(R u93 Z1580 93),(R Z5655 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2333 45),Z6811,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3264,Z7756,Z3264,Z3264⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z5021 u103 103),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1835,(R (R Z5787 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2518 113),Z7003,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3543,Z7844,Z3543,Z3543⟩⟩,⟨⟨(R u88 Z1134 88),(R Z5157 u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2001,Z6004,Z2001,Z2001⟩,⟨Z2748,Z7292,Z2748,Z2748⟩,Z3794⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4500,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1451,(R Z5565 u103 103),Z1451,Z1451⟩,⟨(R Z2239 u75 75),Z6641,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z2996 u124 124),Z7626,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z504,Z4706,Z504,Z504⟩,⟨(R Z1655 u80 80),(R (R Z5699 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2382,Z6843,Z2382,Z2382⟩,⟨Z3300,Z7776,Z3300,Z3300⟩⟩,⟨⟨(R u16 (R Z800 u15 15) 16),Z5047,(R u16 (R Z800 u15 15) 16),(R u16 (R Z800 u15 15) 16)⟩,⟨Z1861,(R (R Z5815 u60 60) u124 124),Z1861,Z1861⟩,⟨(R u113 Z2552 113),Z7033,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨Z1190,(R (R Z5175 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u8 Z2048 8),Z6192,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2784,(R Z7370 u75 75),Z2784,Z2784⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4088,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1304,Z5457,Z1304,Z1304⟩,⟨Z2151,Z6412,Z2151,Z2151⟩,⟨Z2842,Z7524,Z2842,Z2842⟩⟩,⟨⟨Z291,Z4550,Z291,Z291⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5603,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2281,Z6729,Z2281,Z2281⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7716,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z575,(R (R Z4918 u60 60) u124 124),Z575,Z575⟩,⟨Z1763,(R Z5731 u103 103),Z1763,Z1763⟩,⟨Z2469,Z6863,Z2469,Z2469⟩,⟨Z3357,Z7800,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z970 84),Z5103,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1951,Z5843,Z1951,Z1951⟩,⟨(R u113 Z2604 113),Z7149,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4182,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1357,Z5499,Z1357,Z1357⟩,⟨Z2177,Z6520,Z2177,Z2177⟩,⟨(R u88 Z2879 88),Z7559,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u8 Z360 8),Z4616,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1532 93),Z5642,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2316 109),(R Z6776 u75 75),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3216,Z7743,Z3216,Z3216⟩⟩,⟨⟨(R (R Z614 u75 75) u80 80),Z4997,(R (R Z614 u75 75) u80 80),(R (R Z614 u75 75) u80 80)⟩,⟨Z1823,(R (R Z5751 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2506 113),Z6883,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,Z7818,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z1039 84),Z5131,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1974,(R (R Z5867 u60 60) u124 124),Z1974,Z1974⟩,⟨(R u84 Z2667 84),Z7249,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4416,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1414,Z5538,Z1414,Z1414⟩,⟨Z2209,Z6580,Z2209,Z2209⟩,⟨Z2952,Z7602,Z2952,Z2952⟩⟩,⟨⟨Z488,(R (R Z4664 u60 60) u124 124),Z488,Z488⟩,⟨(R u93 Z1590 93),Z5661,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2337 45),Z6829,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3272,Z7761,Z3272,Z3272⟩⟩,⟨⟨(R (R u79 (R (R Z773 u75 75) u77 77) 79) u80 80),Z5025,(R (R u79 (R (R Z773 u75 75) u77 77) 79) u80 80),(R (R u79 (R (R Z773 u75 75) u77 77) 79) u80 80)⟩,⟨Z1845,(R Z5795 u103 103),Z1845,Z1845⟩,⟨Z2522,Z7010,Z2522,Z2522⟩,⟨Z3569,Z7848,Z3569,Z3569⟩⟩,⟨⟨Z1146,Z5161,Z1146,Z1146⟩,⟨Z2032,Z6017,Z2032,Z2032⟩,⟨Z2762,(R Z7324 u75 75),Z2762,Z2762⟩,Z3823⟩⟩,⟨⟨⟨Z182,Z4515,Z182,Z182⟩,⟨(R u29 Z1470 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,Z6668,Z2243,Z2243⟩,⟨Z3011,Z7689,Z3011,Z3011⟩⟩,⟨⟨Z522,(R (R Z4712 u60 60) u124 124),Z522,Z522⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5705 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2393 45),Z6847,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3310,Z7780,Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5051 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1865,(R Z5823 u103 103),Z1865,Z1865⟩,⟨(R u113 Z2556 113),Z7087,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩,⟨⟨(R u88 Z1231 88),(R (R Z5184 u60 60) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2068,Z6224,Z2068,Z2068⟩,⟨Z2795,(R Z7375 u75 75),Z2795,Z2795⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5190 u60 60) u124 124),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6260 u75 75),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2822,(R Z7387 u75 75),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z227 65),(R Z4523 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1478 29),Z5580,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2255,Z6684,Z2255,Z2255⟩,⟨Z3042,Z7697,Z3042,Z3042⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4724 u60 60) u124 124),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1712,Z5718,Z1712,Z1712⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6852,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨(R Z3315 u124 124),Z7786,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z908,Z5088,Z908,Z908⟩,⟨Z1870,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1870,Z1870⟩,⟨(R u49 Z2577 49),Z7120,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4110 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1323,Z5463,Z1323,Z1323⟩,⟨Z2158,Z6432,Z2158,Z2158⟩,⟨(R Z2865 u24 24),Z7537,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4560 u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1505 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2292 u124 124),Z6747,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3180,Z7731,Z3180,Z3180⟩⟩,⟨⟨Z580,Z4962,Z580,Z580⟩,⟨Z1800,(R (R Z5740 u60 60) u124 124),Z1800,Z1800⟩,⟨Z2482,Z6869,Z2482,Z2482⟩,⟨Z3420,Z7806,Z3420,Z3420⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5113,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1960,Z5852,Z1960,Z1960⟩,⟨(R u113 Z2616 113),Z7157,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4327,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1370,(R (R Z5506 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2183,Z6539,Z2183,Z2183⟩,⟨(R u88 Z2884 88),Z7580,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4632 u103 103),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1553,(R (R Z5647 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2323 109),Z6799,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3242,Z7748,Z3242,Z3242⟩⟩,⟨⟨Z671,Z5006,Z671,Z671⟩,⟨Z1828,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2511 113),Z6951,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3527,Z7826,Z3527,Z3527⟩⟩,⟨⟨Z1095,(R Z5140 u103 103),Z1095,Z1095⟩,⟨Z1987,(R (R Z5872 u60 60) u124 124),Z1987,Z1987⟩,⟨(R u113 Z2708 113),Z7265,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4450,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5552,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2218,Z6613,Z2218,Z2218⟩,⟨(R Z2972 u60 60),Z7609,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z497,Z4694,Z497,Z497⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5682 u103 103),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2359 109),Z6835,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3280,Z7769,Z3280,Z3280⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z5032 u103 103),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1852,Z5803,Z1852,Z1852⟩,⟨(R u49 Z2529 49),Z7016,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3585⟩,⟨⟨(R Z1173 u24 24),(R Z5166 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u8 Z2039 8),Z6060,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2775,(R Z7354 u75 75),Z2775,Z2775⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1254,Z5432,Z1254,Z1254⟩,⟨(R u109 Z2110 109),(R Z6276 u75 75),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2835,(R Z7397 u75 75),Z2835,Z2835⟩⟩,⟨⟨(R u8 Z261 8),Z4538,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1485 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2267 u60 60),Z6704,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3048 u124 124),Z7704,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z568,Z4730,Z568,Z568⟩,⟨Z1749,Z5723,Z1749,Z1749⟩,⟨Z2435,Z6856,Z2435,Z2435⟩,⟨Z3335,Z7793,Z3335,Z3335⟩⟩,⟨⟨Z936,Z5093,Z936,Z936⟩,⟨(R Z1920 u103 103),(R Z5833 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2587 49),Z7132,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4146,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1330,Z5476,Z1330,Z1330⟩,⟨Z2166,Z6448,Z2166,Z2166⟩,⟨Z2871,Z7541,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z340 79),(R Z4591 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1509 29),Z5624,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2301 45),(R Z6766 u75 75),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3195,Z7735,Z3195,Z3195⟩⟩,⟨⟨Z585,(R Z4971 u103 103),Z585,Z585⟩,⟨Z1815,(R (R Z5744 u60 60) u124 124),Z1815,Z1815⟩,⟨(R Z2486 u80 80),Z6874,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3430,Z7810,Z3430,Z3430⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z5123,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1966,Z5859,Z1966,Z1966⟩,⟨(R Z2649 u60 60),Z7168,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4363,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1395,Z5521,Z1395,Z1395⟩,⟨Z2187,Z6552,Z2187,Z2187⟩,⟨(R u49 Z2895 49),Z7592,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4643 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1564 29),Z5652,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),Z6808,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3260,Z7752,Z3260,Z3260⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5010,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1832,Z5781,Z1832,Z1832⟩,⟨(R u113 Z2515 113),Z6994,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3536,Z7835,Z3536,Z3536⟩⟩,⟨⟨(R Z1119 u24 24),Z5146,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1998,Z5988,Z1998,Z1998⟩,⟨Z2731,Z7273,Z2731,Z2731⟩,Z3767⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4460 u60 60) u124 124),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u84 Z1444 84),(R Z5561 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2232,Z6632,Z2232,Z2232⟩,⟨(R Z2993 u124 124),Z7613,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z501,(R (R Z4700 u60 60) u124 124),Z501,Z501⟩,⟨(R Z1628 u24 24),(R (R Z5695 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2363 109),Z6840,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3294,Z7773,Z3294,Z3294⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5042,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1857,Z5809,Z1857,Z1857⟩,⟨(R u113 Z2549 113),Z7029,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3595⟩,⟨⟨(R u88 Z1182 88),(R Z5170 u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2044,Z6096,Z2044,Z2044⟩,⟨Z2781,(R Z7362 u75 75),Z2781,Z2781⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4067,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1287 93),Z5443,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,Z6372,Z2136,Z2136⟩,⟨(R Z2839 u103 103),Z7514,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z282,Z4546,Z282,Z282⟩,⟨(R u93 Z1492 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2273,Z6723,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7709,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4913 u103 103),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1760,(R Z5728 u103 103),Z1760,Z1760⟩,⟨Z2456,Z6860,Z2456,Z2456⟩,⟨Z3352,Z7797,Z3352,Z3352⟩⟩,⟨⟨(R Z960 u20 20),Z5097,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1947,(R Z5837 u103 103),Z1947,Z1947⟩,⟨(R u49 Z2591 49),Z7145,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4178 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1354,(R (R Z5491 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2174,Z6508,Z2174,Z2174⟩,⟨(R u88 Z2876 88),Z7545,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z4610 u60 60) u124 124),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u93 Z1529 93),(R Z5631 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2313 109),(R Z6772 u75 75),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3208,Z7740,Z3208,Z3208⟩⟩,⟨⟨Z611,Z4978,Z611,Z611⟩,⟨Z1820,Z5748,Z1820,Z1820⟩,⟨(R u49 Z2494 49),Z6879,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3489,Z7815,Z3489,Z3489⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z5127,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1971,Z5864,Z1971,Z1971⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7183 u75 75),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4395,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1411 u75 75),(R Z5534 u103 103),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2198,Z6564,Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z7597,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,Z4659,Z478,Z478⟩,⟨(R u93 Z1581 93),Z5656,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2334 45),Z6813,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3266,Z7757,Z3266,Z3266⟩⟩,⟨⟨(R Z722 u77 77),Z5022,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1836,(R Z5790 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2519 113),Z7004,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3563,Z7845,Z3563,Z3563⟩⟩,⟨⟨(R u88 Z1135 88),Z5158,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2002,Z6008,Z2002,Z2002⟩,⟨Z2749,(R Z7312 u75 75),Z2749,Z2749⟩,Z3797⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4502 u60 60) u124 124),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1453 84),(R (R Z5569 u60 60) u124 124),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2240 u75 75),Z6648,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z2997,Z7630,Z2997,Z2997⟩⟩,⟨⟨Z507,Z4707,Z507,Z507⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5700,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),Z6844,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3304,Z7777,Z3304,Z3304⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5048 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1862,Z5816,Z1862,Z1862⟩,⟨(R u113 Z2553 113),Z7035,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨Z1200,Z5177,Z1200,Z1200⟩,⟨(R u8 Z2049 8),Z6200,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2786,(R Z7371 u75 75),Z2786,Z2786⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4091 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,Z5459,Z1307,Z1307⟩,⟨Z2152,Z6416,Z2152,Z2152⟩,⟨Z2845,Z7530,Z2845,Z2845⟩⟩,⟨⟨Z293,Z4551,Z293,Z293⟩,⟨(R u29 Z1501 29),Z5604,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2283,Z6735,Z2283,Z2283⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7721,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z576 16),Z4920,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1765,Z5733,Z1765,Z1765⟩,⟨Z2472,Z6864,Z2472,Z2472⟩,⟨Z3359,Z7801,Z3359,Z3359⟩⟩,⟨⟨Z988,Z5104,Z988,Z988⟩,⟨Z1953,(R (R Z5844 u60 60) u124 124),Z1953,Z1953⟩,⟨(R u113 Z2605 113),Z7150,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4184,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1359,(R (R Z5500 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2178,Z6524,Z2178,Z2178⟩,⟨Z2880,Z7560,Z2880,Z2880⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4620,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u93 Z1533 93),Z5643,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2318 109),Z6793,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3232,Z7744,Z3232,Z3232⟩⟩,⟨⟨(R Z615 u75 75),(R (R Z4999 u60 60) u124 124),(R Z615 u75 75),(R Z615 u75 75)⟩,⟨Z1824,Z5752,Z1824,Z1824⟩,⟨(R u113 Z2507 113),Z6890,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,Z7819,Z3500,Z3500⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,Z5868,Z1975,Z1975⟩,⟨(R u84 Z2670 84),Z7258,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4427,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1416,(R (R Z5539 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2210,Z6584,Z2210,Z2210⟩,⟨Z2953,Z7604,Z2953,Z2953⟩⟩,⟨⟨Z489,Z4667,Z489,Z489⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5662,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2339 45),Z6830,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3273,Z7762,Z3273,Z3273⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R Z5026 u60 60) u124 124),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1846,Z5798,Z1846,Z1846⟩,⟨(R u49 Z2523 49),Z7011,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3570⟩,⟨⟨Z1148,(R (R Z5162 u60 60) u124 124),Z1148,Z1148⟩,⟨Z2033,Z6020,Z2033,Z2033⟩,⟨Z2768,(R Z7331 u75 75),Z2768,Z2768⟩,Z3826⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4518,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 Z1471 29),Z5576,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2244,Z6676,Z2244,Z2244⟩,⟨Z3018,Z7690,Z3018,Z3018⟩⟩,⟨⟨(R Z533 u15 15),Z4714,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5706 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2394 45),Z6848,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3311 u124 124),Z7781,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5053,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,(R Z5824 u103 103),Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z7094,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3639⟩,⟨⟨(R u88 (R u84 Z1232 84) 88),Z5185,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2070,Z6228,Z2070,Z2070⟩,⟨Z2796,(R Z7377 u75 75),Z2796,Z2796⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24342 ok24342)
