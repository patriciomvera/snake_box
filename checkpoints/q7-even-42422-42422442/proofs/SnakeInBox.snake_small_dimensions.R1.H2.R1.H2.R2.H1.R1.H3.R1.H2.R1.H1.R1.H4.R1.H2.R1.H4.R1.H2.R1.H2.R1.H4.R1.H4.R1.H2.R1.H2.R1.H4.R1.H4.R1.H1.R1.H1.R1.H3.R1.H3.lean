import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s32818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 9076861048134287851600) (lf 57349)) (node (lf 1843393) (lf 9150548917749667250206) (lf 1843393) (lf 1843393)) (node (lf 12953559217) (lf 792718755695558664) (lf 12953559217) (lf 12953559217)) (node (lf 1621361843598311496) (lf 7674593209172499939340) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 9731907719) (lf 94569274826796) (lf 9731907719) (lf 9731907719)) (node (lf 59926403915789) (lf 98967589650476) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 747682760227078164) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140204310192311) (lf 8781397854696597929998) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745222791) (lf 1116985076229275664) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 9298167915131978907694) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 96765278093360) (lf 121510330671253) (lf 121510330671253)) (node (lf 8120967233) (lf 792716001547780118) (lf 8120967233) (lf 8120967233))) (node (node (lf 7822230220957683957892) (lf 8264961085922410414108) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564861) (lf 123158187999296) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1130533264412213352) (lf 6241820749) (lf 6241820749)) (node (lf 3391789) (lf 882802288551723056) (lf 3391789) (lf 3391789)))) (node (node (node (lf 80273610948740) (lf 3342703) (lf 80273610948740) (lf 80273610948740)) (node (lf 11342749829) (lf 11544100908) (lf 11342749829) (lf 11342749829)) (node (lf 13758963909) (lf 1130534357481406472) (lf 13758963909) (lf 13758963909)) (node (lf 16980484301) (lf 882782498684698636) (lf 16980484301) (lf 16980484301))) (node (node (lf 2885804043) (lf 864791188510081078) (lf 2885804043) (lf 2885804043)) (node (lf 8707709974640019669132) (lf 7896125292435443646508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712331) (lf 738675561106538518) (lf 1712331) (lf 1712331)) (node (lf 8121131097) (lf 882783598196326414) (lf 8121131097) (lf 8121131097))) (node (node (lf 10035389090457605750796) (lf 8264961079325340647440) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 33538661720085) (lf 7822338320538517733428) (lf 33538661720085) (lf 33538661720085)) (node (lf 16577650899) (lf 1130538758212337712) (lf 16577650899) (lf 16577650899)) (node (lf 3178761) (lf 6494001601647080685604) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 7896125283639350624284) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548349) (lf 138551887888456) (lf 1548349) (lf 1548349)) (node (lf 9298167940976408625308) (lf 7231754255613330292744) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3178809) (lf 1098975073886994480) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 100066833784966) (lf 1135007172930797622) (lf 100066833784966) (lf 100066833784966)) (node (lf 57730333810761) (lf 85221547114508) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727597867123) (lf 9076861010750892507148) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 112709673787531) (lf 1135019264605519939) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524477583) (lf 139649520484396) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513262256791060552) (lf 792723702625468452) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2056315) (lf 7231799298206673846292) (lf 2056315) (lf 2056315))) (node (node (lf 14026940557) (lf 138548129792016) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 9371810780636921724982) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438565960) (lf 107760394633284) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277077) (lf 936838888352776228) (lf 3277077) (lf 3277077))) (node (node (lf 1269899) (lf 138548935098396) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 117661971955796) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 7231916385199915925512) (lf 17114587295) (lf 17114587295)) (node (lf 3195205) (lf 127550328864824) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 9664225296) (lf 1122439) (lf 1122439)) (node (lf 1044931881915957384) (lf 1117010366607327318) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7181279307) (lf 85221681070094) (lf 7181279307) (lf 7181279307)) (node (lf 136905641074869) (lf 675618015336906766) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 25839664226315) (lf 756690508969115664) (lf 25839664226315) (lf 25839664226315)) (node (lf 35737416622097) (lf 9150485876150976970798) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916691) (lf 137999849816102) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 7674728321559367811092) (lf 2089087) (lf 2089087))) (node (node (lf 29139004465171) (lf 7527046286976412385308) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974220161174) (lf 138550679928886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810587) (lf 1062963871671484496) (lf 1810587) (lf 1810587)) (node (lf 3473695) (lf 936839987327336486) (lf 3473695) (lf 3473695))) (node (node (lf 10551816850382935736334) (lf 95668115193886) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 9372081019704308629600) (lf 12953575607) (lf 12953575607)) (node (lf 1941669) (lf 1071931485487562760) (lf 1941669) (lf 1941669)) (node (lf 3408215) (lf 1071964470836396100) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548869) (lf 3178857) (lf 1099005860212703320) (lf 548869)) (node (lf 1351717) (lf 9371954882630858309662) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 882790748243132424) (lf 680003) (lf 680003)) (node (lf 15638012073) (lf 7674638245168773726220) (lf 15638012073) (lf 15638012073))) (node (node (lf 9731907717) (lf 1116987273641484332) (lf 9731907717) (lf 9731907717)) (node (lf 90673421238059478307602444) (lf 9150404810258172526636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301381) (lf 882790749048438804) (lf 121510062301381) (lf 121510062301381)) (node (lf 136356019486902) (lf 7674638246268285353998) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 9346855575561) (lf 7527046280379342618640) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 139649654702126) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 936845489918836784) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 9076590800270807924758) (lf 3195139) (lf 3195139))) (node (node (lf 30238650327047) (lf 8265006121918684200988) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056381) (lf 136352327729216) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 1130538761970434152) (lf 6241755165) (lf 6241755165)) (node (lf 3408175) (lf 1098975073886732336) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 963865989043896366) (lf 1368103) (lf 1368103)) (node (lf 1761481) (lf 698139315498287116) (lf 1761481) (lf 1761481)) (node (lf 138554371571884) (lf 9076680866765797359628) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 11476787339) (lf 1135007169977540662) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 9298077842039919706156) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730767) (lf 936833944711200790) (lf 16040730767) (lf 16040730767)) (node (lf 66528305946681) (lf 936826793724870670) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956877) (lf 7822320286348798918672) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 117659824472116) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650839) (lf 8255111224) (lf 16577650839) (lf 16577650839)) (node (lf 3293449) (lf 7231916400593078714404) (lf 3293449) (lf 3293449))) (node (node (lf 1237141) (lf 9371864809538799108124) (lf 1237141) (lf 1237141)) (node (lf 8389140541) (lf 8265096220299510841420) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 9002641686692668473352) (lf 6510338079) (lf 6510338079)) (node (lf 3359035) (lf 9076861030542101807152) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402149) (lf 954873083440300104) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101532530700077006856) (lf 1062934733606715404) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 68727597867061) (lf 6493920524759159963662) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112711552868493) (lf 1135023662652096579) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218744414351) (lf 7527091332868290822190) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 1130511269615927332) (lf 14027432137) (lf 14027432137)) (node (lf 1007723) (lf 7231871355800711905300) (lf 1007723) (lf 1007723))) (node (node (lf 114910844559497) (lf 8264852999531353325596) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424633159703) (lf 9371846809433940754486) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900407449987481672) (lf 1062957274601717828) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3277079) (lf 9002947946860493013028) (lf 3277079) (lf 3277079))) (node (node (lf 10478164998020038606868) (lf 864783498035593246) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091037) (lf 138552693194836) (lf 16980091037) (lf 16980091037)) (node (lf 15101305041) (lf 1062924286098341896) (lf 15101305041) (lf 15101305041)) (node (lf 3342661) (lf 1099005860212703288) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 783712101566103580) (lf 11208417415) (lf 11208417415)) (node (lf 3154468875) (lf 16912810108) (lf 3154468875) (lf 3154468875)) (node (lf 1679437) (lf 936833944174329870) (lf 1679437) (lf 1679437)) (node (lf 16443416757) (lf 6125057700878335901710) (lf 16443416757) (lf 16443416757))) (node (node (lf 25840603750411) (lf 9150287701274697891856) (lf 25840603750411) (lf 25840603750411)) (node (lf 1369129474381414416) (lf 112161863598126) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 48933972369477) (lf 1130517866820010022) (lf 48933972369477) (lf 48933972369477)) (node (lf 1148555360443547838) (lf 8781587009179482718228) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10182981046450943836164) (lf 9150359765465805717532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136309) (lf 9150485886046581620800) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826971) (lf 1130537660848177232) (lf 1826971) (lf 1826971)) (node (lf 3195173) (lf 882796792335859750) (lf 3195173) (lf 3195173))) (node (node (lf 10671546511) (lf 8264961087021922041886) (lf 10671546511) (lf 10671546511)) (node (lf 12819292319) (lf 107762542403652) (lf 12819292319) (lf 12819292319)) (node (lf 1099008067021340836) (lf 9076861008551869251592) (lf 1099008067021340836) (lf 1099008067021340836)) (node (lf 3211609) (lf 9003056050843736145988) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548871) (lf 3309929) (lf 1108015258624950360) (lf 548871)) (node (lf 1315075282931302404) (lf 9298275992726942973982) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 46734143692805) (lf 85221278679048) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315742795) (lf 9002803818478277361676) (lf 7315742795) (lf 7315742795))) (node (node (lf 13490004101) (lf 918829986596020270) (lf 13490004101) (lf 13490004101)) (node (lf 97318390243469) (lf 105564659515436) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 85222083985428) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528440393817) (lf 8781442890692871716878) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 44531361898505) (lf 7379481334988652527632) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 7379517383576880857140) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 138000521166896) (lf 1761367) (lf 1761367)) (node (lf 3285391) (lf 1044917583901818902) (lf 3285391) (lf 3285391))) (node (node (lf 10671546515) (lf 9371810766343270563868) (lf 10671546515) (lf 10671546515)) (node (lf 2056383) (lf 7822338331533634011208) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 1130537662727225452) (lf 16980386013) (lf 16980386013)) (node (lf 3211569) (lf 8560172052492199690288) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 954862088324022324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14362935430) (lf 792710503452598284) (lf 14362935430) (lf 14362935430)) (node (lf 1648386740300103782) (lf 9002947933666353479692) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 42334217674763) (lf 1135012667535679552) (lf 42334217674763) (lf 42334217674763)) (node (lf 34637770711055) (lf 9298113870836938735660) (lf 34637770711055) (lf 34637770711055)) (node (lf 1826959) (lf 1130531059885998102) (lf 1826959) (lf 1826959)) (node (lf 66527500640313) (lf 1044913185855569934) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 97316511015049) (lf 7822338300747308433424) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098977826827436180) (lf 136351522422836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882133) (lf 129752774836280) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 8707655926492527198244) (lf 3162383) (lf 3162383))) (node (node (lf 10067542152) (lf 9371900838335818137628) (lf 10067542152) (lf 10067542152)) (node (lf 4094009373) (lf 117661435084876) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 8707529810309797806088) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 1071964470836232248) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 92368640958480) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 1008918477992099916) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490495625) (lf 698139315632504846) (lf 13490495625) (lf 13490495625)) (node (lf 13724936103172250681396) (lf 8781316789903305113614) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 6346382602072256233604) (lf 1144031961552699459) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 100067235512366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027399313) (lf 90170356072484) (lf 14027399313) (lf 14027399313)) (node (lf 8389566573) (lf 7231916391796985692180) (lf 8389566573) (lf 8389566573))) (node (node (lf 1543675923) (lf 900812294920405020) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 9150539923744552026166) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778315) (lf 1098986071620747332) (lf 778315) (lf 778315)) (node (lf 3391773) (lf 1098968476817227812) (lf 3391773) (lf 3391773))) (node (node (lf 12684861581) (lf 7084324430306089467934) (lf 12684861581) (lf 12684861581)) (node (lf 4362592287) (lf 9371954913417183887446) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 8560172030501967134728) (lf 843843) (lf 843843)) (node (lf 3440973) (lf 1108019656671526968) (lf 3440973) (lf 3440973)))) (node (node (node (lf 40133315338247) (lf 1008892084880957468) (lf 40133315338247) (lf 40133315338247)) (node (lf 95669055742090) (lf 7527055302971760164908) (lf 95669055742090) (lf 95669055742090)) (node (lf 59928551710733) (lf 1044920335231418382) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826975260727) (lf 738668410120208398) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 9961448981879698046982) (lf 774711504548495376) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751783081) (lf 116559910174766) (lf 106114751783081) (lf 106114751783081)) (node (lf 64327135043605) (lf 1130531060959739942) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523849825) (lf 9076861015148939018260) (lf 8523849825) (lf 8523849825))) (node (node (lf 14295408787) (lf 8264925057125391384604) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058262908980) (lf 9371864829330008408128) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 2056395) (lf 129752774836312) (lf 2056395) (lf 2056395)) (node (lf 3326245) (lf 8781587019075087368230) (lf 3326245) (lf 3326245))) (node (node (lf 1581215) (lf 109961766567966) (lf 1581215) (lf 1581215)) (node (lf 17114325151) (lf 698136016694919176) (lf 17114325151) (lf 17114325151)) (node (lf 7986864231) (lf 7231799293808627335180) (lf 7986864231) (lf 7986864231)) (node (lf 3391835) (lf 1062963868517204048) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 9076861061328427384936) (lf 1204357)) (node (lf 95119098552453) (lf 810742502201393196) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953832472922519257092) (lf 1130531058946473992) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 68726792233005) (lf 1044912086343680012) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490266249) (lf 1144009971319988270) (lf 13490266249) (lf 13490266249)) (node (lf 6936768500368374268044) (lf 7822320301741961707564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 1062934734143586324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528440295513) (lf 78071231610894) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 44533509398541) (lf 9297942718657935556624) (lf 44533509398541) (lf 44533509398541)) (node (lf 33538930286613) (lf 8265006135112823734324) (lf 33538930286613) (lf 33538930286613)) (node (lf 12617996333166656897046) (lf 1130533260654116912) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3449251) (lf 8560226081394077073430) (lf 3449251) (lf 3449251))) (node (node (lf 14429708439) (lf 9150485866255372320796) (lf 14429708439) (lf 14429708439)) (node (lf 1400987) (lf 117661166649416) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 1130538762775740532) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 8781587024572645507120) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 96218610196615) (lf 918834390816620598) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120437257) (lf 882790748511567884) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718383) (lf 1098955282677694476) (lf 17114718383) (lf 17114718383))) (node (node (lf 42334217805837) (lf 954875276826345507) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 9298167914032467279916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395977) (lf 1130538756467507222) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712122612) (lf 8707908115977032499214) (lf 16712122612) (lf 16712122612))) (node (node (lf 9731940489) (lf 9150539902853831098384) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 7379562420672666271798) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287332425) (lf 138005219033144) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440913) (lf 882795691481956388) (lf 3440913) (lf 3440913))) (node (node (lf 221203) (lf 9150593952646429409308) (lf 221203) (lf 221203)) (node (lf 12953559213) (lf 136353133035596) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 8707601867903835865096) (lf 17114587351) (lf 17114587351)) (node (lf 3473729) (lf 1062963868517138488) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617368583) (lf 900799095143686160) (lf 2617368583) (lf 2617368583)) (node (lf 792726454291169416) (lf 14228455508) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107132035269) (lf 747682759824424974) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104933028053) (lf 6493929531958414721038) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7527046286980775231620) (lf 17046683715) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959233624260750) (lf 9298023799943902789678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1008921229187940496) (lf 1071946881670430756) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1139548161054703804) (lf 882786895388934164) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013723795) (lf 1144006674798854172) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 9150593966940080570422) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 114357464399952) (lf 1827037) (lf 1827037)) (node (lf 3522845) (lf 7674638259462424887334) (lf 3522845) (lf 3522845))) (node (node (lf 8117414155484147122316) (lf 9371720695450234617886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 136354475212896) (lf 8523341879) (lf 8523341879)) (node (lf 1908933) (lf 8707800026287440527368) (lf 1908933) (lf 1908933)) (node (lf 3375445) (lf 8781587035567761784900) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205138888510980100) (lf 1144000075715338268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 95669054717996) (lf 59926403964965) (lf 59926403964965)) (node (lf 59929625468997) (lf 1071941932995690510) (lf 59929625468997) (lf 59929625468997)) (node (lf 113039213253971785714155574) (lf 7231871352502177021966) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 11745239183) (lf 900812294115098640) (lf 11745239183) (lf 11745239183)) (node (lf 797232803100295312) (lf 9150548926545760272430) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726246480931749908) (lf 1130537658029604902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523620417) (lf 6494001593950499291158) (lf 8523620417) (lf 8523620417))) (node (node (lf 12147925125) (lf 98966515908636) (lf 12147925125) (lf 12147925125)) (node (lf 499755) (lf 9298113881832055013440) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 134148203937819) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 1062940778773020710) (lf 3260711) (lf 3260711))) (node (node (lf 1843357) (lf 116558836432926) (lf 1843357) (lf 1843357)) (node (lf 4362575929) (lf 1130485978969063432) (lf 4362575929) (lf 4362575929)) (node (lf 1621361843598311496) (lf 7231862344203410636812) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3375457) (lf 8781695128555888640080) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 9076870055333542608976) (lf 90117)) (node (lf 1008911880251736208) (lf 9371909846634584522782) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 106115624304816) (lf 1130500272620437512) (lf 106115624304816) (lf 106115624304816)) (node (lf 197920146923592) (lf 747674509863337996) (lf 197920146923592) (lf 197920146923592))) (node (node (lf 92918464454791) (lf 136350717116451) (lf 92918464454791) (lf 92918464454791)) (node (lf 90671650296583557193433100) (lf 7379517379178834346028) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947084) (lf 792718756500865044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654621749462) (lf 9076545759876487626766) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 11745353871) (lf 6420241635954756255760) (lf 11745353871) (lf 11745353871)) (node (lf 3691421747) (lf 9371954891426951331886) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 138000520904752) (lf 134704470204565) (lf 134704470204565)) (node (lf 1729451534465302592) (lf 7231916392896497319958) (lf 1729451534465302592) (lf 1729451534465302592))) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 9150593972437638709312) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 1071984265065775208) (lf 8389369941) (lf 8389369941)) (node (lf 3457325) (lf 936845484885475376) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 1116987276863143980) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295867589) (lf 1130537656016338952) (lf 14295867589) (lf 14295867589)) (node (lf 16980484269) (lf 8560172032700990390284) (lf 16980484269) (lf 16980484269))) (node (node (lf 9597722763) (lf 900819985864613942) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 8265060173910305767468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827025) (lf 1130494776001740822) (lf 1827025) (lf 1827025)) (node (lf 8121131065) (lf 8560172033800502018062) (lf 8121131065) (lf 8121131065))) (node (node (lf 10035389090457605750792) (lf 100065222246416) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987297813) (lf 112162266251316) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134423) (lf 138001863180344) (lf 14430134423) (lf 14430134423)) (node (lf 3211529) (lf 7231871364596804927524) (lf 3211529) (lf 3211529))) (node (node (lf 118209782145171) (lf 112160655638556) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 139651399532616) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 7674476113383164837896) (lf 1826911) (lf 1826911)) (node (lf 3211577) (lf 1107982273275953200) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 100067236438150) (lf 954868685393788992) (lf 100067236438150) (lf 100067236438150)) (node (lf 48933703852041) (lf 137998105247756) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727329415253) (lf 5534689832924518449166) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112711552835723) (lf 1144026463994478659) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221927) (lf 7822230230848925761582) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396644407632368042000) (lf 1130500274499485732) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1024123) (lf 8559964871516177481748) (lf 1024123) (lf 1024123))) (node (node (lf 114910844559501) (lf 139647641436176) (lf 114910844559501) (lf 114910844559501)) (node (lf 65424767508519) (lf 7822320307239519846454) (lf 65424767508519) (lf 65424767508519)) (node (lf 12691900407449987498068) (lf 138001863344196) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3326229) (lf 8560226089090658467876) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 139648446742556) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 123159530176596) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 792708307113869320) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 129749620555832) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 1116971880478695440) (lf 10134610055) (lf 10134610055)) (node (lf 1044931881915941000) (lf 15033761888) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1679563) (lf 137998239203342) (lf 1679563) (lf 1679563)) (node (lf 16980549845) (lf 8559964868217642598414) (lf 16980549845) (lf 16980549845))) (node (node (lf 17043571204103) (lf 6420169578360718196752) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737416605713) (lf 7822338317239982850094) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 882796796832153638) (lf 14430134419) (lf 14430134419)) (node (lf 8523800687) (lf 882786896731209748) (lf 8523800687) (lf 8523800687))) (node (node (lf 46731190509587) (lf 7895981168451274506268) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107986125593821334) (lf 139650191573046) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827027) (lf 1130533262801600592) (lf 1827027) (lf 1827027)) (node (lf 3490079) (lf 91265371144230) (lf 3490079) (lf 3490079))) (node (node (lf 10551960965571011592206) (lf 9150368773764572102686) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575599) (lf 138555109113976) (lf 12953575599) (lf 12953575599)) (node (lf 2007237) (lf 8707908112678497615880) (lf 2007237) (lf 2007237)) (node (lf 3424599) (lf 1098986069003272260) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 90119) (lf 3211625) (lf 1108013059601662040) (lf 90119)) (node (lf 29140078338053) (lf 136350046027806) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 1130511267736879112) (lf 1613893) (lf 1613893)) (node (lf 136904835670185) (lf 792710506137124876) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 92918464454789) (lf 1135001672419401772) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318390292621) (lf 7527136367765052981292) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1130511268542185492) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654554370230) (lf 792711605648752654) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 26939175854093) (lf 94567664025616) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148170899) (lf 9298276001523035996206) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 936845487771353136) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3219847) (lf 882787994900561942) (lf 3219847) (lf 3219847))) (node (node (lf 47832447049751) (lf 105563585773596) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 138551351017536) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 1071986464089030764) (lf 8389369885) (lf 8389369885)) (node (lf 3457327) (lf 1107982273275691056) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 11678318638) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646727) (lf 738675560435449868) (lf 1646727) (lf 1646727)) (node (lf 1957999) (lf 936825694213242892) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 1144014369366499382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 9371864818334892130348) (lf 61026184060967) (lf 61026184060967)) (node (lf 1958091) (lf 1130517865746268182) (lf 1958091) (lf 1958091)) (node (lf 8121032793) (lf 8560226076996030562318) (lf 8121032793) (lf 8121032793))) (node (node (lf 97316511015053) (lf 8265042144118633463824) (lf 97316511015053) (lf 97316511015053)) (node (lf 846776247694688404) (lf 123157382692916) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108007568553951382) (lf 16845045816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 7674638258362913259556) (lf 3326217) (lf 3326217))) (node (node (lf 10134659209) (lf 8265096193911231774748) (lf 10134659209) (lf 10134659209)) (node (lf 4094074925) (lf 116561923440716) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 639585917635510280) (lf 8523604055) (lf 8523604055)) (node (lf 3391803) (lf 936856480001851448) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3178881) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824393) (lf 13423149128) (lf 97318121824393) (lf 97318121824393)) (node (lf 12101532535098593320968) (lf 1130533258238197772) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66528305913909) (lf 7231790287708884205582) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95118293049477) (lf 14362001443) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015105872015) (lf 7822239238048180518958) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206733) (lf 936838887815544859) (lf 15101206733) (lf 15101206733)) (node (lf 2072827) (lf 7674593213570546450452) (lf 2072827) (lf 2072827))) (node (node (lf 14027202705) (lf 86871887822876) (lf 14027202705) (lf 14027202705)) (node (lf 93694038668630720082395158) (lf 8265060179407863906358) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761931) (lf 1130533261996294212) (lf 761931) (lf 761931)) (node (lf 3293463) (lf 9076734923155465437220) (lf 3293463) (lf 3293463))) (node (node (lf 10478164998020038606860) (lf 11275583518) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 139652204838996) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 1098953083654176776) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424585) (lf 1108013059601662008) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1237127) (lf 864776894858919964) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 17047027838) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 1130517865209397262) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135043461982617780) (lf 6493992582353198022670) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 25840603750407) (lf 6420178585559972954128) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318524526761) (lf 9150503890549486485550) (lf 97318524526761) (lf 97318524526761)) (node (lf 64327403610181) (lf 91269867700262) (lf 64327403610181) (lf 64327403610181)) (node (lf 1148555359906676926) (lf 9002947938064399990804) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10182981059645083369476) (lf 6715398554930970476572) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 7822338327135587500096) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728715) (lf 1130538760359821392) (lf 1728715) (lf 1728715)) (node (lf 3227941) (lf 936839987864404006) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140077751713934) (lf 100066161770526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 129752774959212) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 639588116658765836) (lf 7449944167) (lf 7449944167)) (node (lf 3277145) (lf 9003074065242245660740) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 1108019656671527000) (lf 77978150488493595035746308)) (node (lf 1315079680977813508) (lf 9372062969021915398174) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 46734412128261) (lf 74775045799944) (lf 46734412128261) (lf 46734412128261)) (node (lf 1941613) (lf 882782497342423052) (lf 1941613) (lf 1941613))) (node (node (lf 110512261111941) (lf 963865983540813870) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915728511117) (lf 9298023798844391161900) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 137998642118676) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528440393785) (lf 9076590795872761413646) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 44533509398543) (lf 7527055287578597376016) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638579237) (lf 8264961099116549947444) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254355) (lf 1044931880975925296) (lf 65426915254355) (lf 65426915254355)) (node (lf 3293443) (lf 7674728322658879438870) (lf 3293443) (lf 3293443))) (node (node (lf 12282159251) (lf 7822320292945868685340) (lf 12282159251) (lf 12282159251)) (node (lf 1466539) (lf 112163608428616) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 1108015261108060268) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 936845485422542896) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3277175) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 12080971828) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 792718755963994124) (lf 1646665) (lf 1646665)) (node (lf 13503584176538450182190) (lf 1044912086343942156) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 24740957921293) (lf 1144019866924638272) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 9371900847131911159852) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958031) (lf 1062934734277804054) (lf 1958031) (lf 1958031)) (node (lf 136905775554793) (lf 1062927584633487374) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 114908697059465) (lf 112159850332176) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 138550545711156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 138004547862584) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 8781442902787499622436) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 123158993305676) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 8707538817509052563464) (lf 1843423) (lf 1843423)) (node (lf 3375425) (lf 1098986069003108408) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 774698305241579536) (lf 1543577607) (lf 1543577607)) (node (lf 128104984289445) (lf 13691584588) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638077641) (lf 698140415144149006) (lf 15638077641) (lf 15638077641)) (node (lf 13724918087124272185396) (lf 9076464695083194810382) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 7526974222789667537028) (lf 15033172035) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781442908838841073806) (lf 9297978763947629002798) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206673) (lf 1044925283906158628) (lf 15101206673) (lf 15101206673)) (node (lf 8389500989) (lf 7674638249566820237332) (lf 8389500989) (lf 8389500989))) (node (node (lf 82814444134824463330082835) (lf 954855490448949276) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 100617327796375) (lf 9371900852629469298742) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 1130537660042870852) (lf 680011) (lf 680011)) (node (lf 3440925) (lf 8707908128071660404772) (lf 3440925) (lf 3440925))) (node (node (lf 14832607389) (lf 7527046288075924013086) (lf 14832607389) (lf 14832607389)) (node (lf 8523358271) (lf 136353804124246) (lf 8523358271) (lf 8523358271)) (node (lf 13060808272824844697634) (lf 8707745983091911983112) (lf 13060808272824844697634) (lf 13060808272824844697634)) (node (lf 3457357) (lf 936856480538820676) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133315338245) (lf 10469531676) (lf 40133315338245) (lf 40133315338245)) (node (lf 1417261) (lf 7822203208151649861676) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 1130531059349127182) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826975031351) (lf 9076536752677232869390) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 96216999387275) (lf 783718703803252752) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524493969) (lf 9150539919346505515054) (lf 97318524493969) (lf 97318524493969)) (node (lf 102762974726248130400632900) (lf 1062940781927301158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523849793) (lf 6493992586751244533782) (lf 8523849793) (lf 8523849793))) (node (node (lf 10537312389) (lf 95667980976156) (lf 10537312389) (lf 10537312389)) (node (lf 1405189058732695606) (lf 8265096213702441074752) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1663131) (lf 138004547862616) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 9002947947960004640806) (lf 3162407) (lf 3162407))) (node (node (lf 1843359) (lf 9150485867354883948574) (lf 1843359) (lf 1843359)) (node (lf 1581121) (lf 1130481580922486792) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 7674521151578461880332) (lf 7449927719) (lf 7449927719)) (node (lf 3490139) (lf 1098992666073038928) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 9076897090125446414440) (lf 1138823)) (node (lf 11611218085) (lf 900814494748966956) (lf 11611218085) (lf 11611218085)) (node (lf 11953868501719538221060) (lf 1062934733338279944) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1639378441399517260) (lf 1062926485121597452) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 7379454313395251101828) (lf 12080021539) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709976289488486564) (lf 109962706092076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 1130533258775068692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528440295481) (lf 1044913185855307790) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 44533509398537) (lf 7379508356586416799760) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638464533) (lf 105565196386356) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1071953478740197424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 8781587010278994346006) (lf 3482023) (lf 3482023))) (node (node (lf 12282159239) (lf 9298059818845317169180) (lf 12282159239) (lf 12282159239)) (node (lf 2056363) (lf 123158724870216) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 5534653800828964536328) (lf 16980353229) (lf 16980353229)) (node (lf 3359031) (lf 9002947953457562779696) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 100616656707719) (lf 954863187835650102) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745221) (lf 1130511268005314572) (lf 57730333745221) (lf 57730333745221)) (node (lf 17047609518) (lf 1107962482066653196) (lf 17047609518) (lf 17047609518))) (node (node (lf 81000834017446539126980612) (lf 963882476215304259) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510375) (lf 9371954890327439704108) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388905489) (lf 747687708499165220) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905708437736) (lf 9076842997451894620174) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 97316510998665) (lf 117657408552976) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772796951) (lf 8265006136212335362102) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769429) (lf 936856485035114564) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457297) (lf 936838887815708708) (lf 3457297) (lf 3457297))) (node (node (lf 1286299) (lf 9298167905236374257692) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 138552156323916) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 747672310840082440) (lf 14967038111) (lf 14967038111)) (node (lf 3506497) (lf 1071971067906097208) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617434119) (lf 963849490866397200) (lf 2617434119) (lf 2617434119)) (node (lf 1044931881915957412) (lf 1117009267095699540) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912455598217) (lf 1130494775464869902) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104933028021) (lf 675618013189423118) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7527046286980976582788) (lf 1135043453861691459) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1450033) (lf 7822320302841473335342) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1098968479434702884) (lf 1728595) (lf 1728595)) (node (lf 1139548161054572732) (lf 936830091722686484) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161207443) (lf 6420241642551826022428) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 9298167919530025418806) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 138002668650576) (lf 1810643) (lf 1810643)) (node (lf 3359007) (lf 792724799788285990) (lf 3359007) (lf 3359007))) (node (node (lf 1302559) (lf 7822203200455068467230) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 138553498501216) (lf 4228243487) (lf 4228243487)) (node (lf 1908901) (lf 9002947931467330224136) (lf 1908901) (lf 1908901)) (node (lf 3424597) (lf 9002947964452679057476) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1188989884648439812) (lf 10603749406) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055082509) (lf 9297942734051098345516) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 1130534357884059662) (lf 59928551661581) (lf 59928551661581)) (node (lf 140204444672215) (lf 7674593210272011567118) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10671480971) (lf 918826692624613392) (lf 10671480971) (lf 10671480971)) (node (lf 864788446912544912) (lf 9298122879135705120814) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 1130538757541249062) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389599329) (lf 7231871356900223533078) (lf 8389599329) (lf 8389599329))) (node (node (lf 14295408773) (lf 7084369465202851627036) (lf 14295408773) (lf 14295408773)) (node (lf 1007677) (lf 8265105220901695832128) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 134150821412952) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 1107976775717814310) (lf 3309863) (lf 3309863))) (node (node (lf 15100780689) (lf 9150539910550412492830) (lf 15100780689) (lf 15100780689)) (node (lf 4362543153) (lf 738675560167014408) (lf 4362543153) (lf 4362543153)) (node (lf 197920146923622) (lf 7674584201973245181964) (lf 197920146923622) (lf 197920146923622)) (node (lf 3408225) (lf 9003056057440805912656) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 1062977062656868440) (lf 155653)) (node (lf 303139) (lf 123155906297886) (lf 303139) (lf 303139)) (node (lf 565315) (lf 85221278416904) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 792710503989641228) (lf 16712016073) (lf 16712016073))) (node (node (lf 11342520455) (lf 138549740404803) (lf 11342520455) (lf 11342520455)) (node (lf 90673421184014633310388236) (lf 7822239236948668891180) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114897932) (lf 792714906532446228) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654621749430) (lf 792711603501269006) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 6420178585566483398790) (lf 6641602564839673528336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3557187603) (lf 136351119769646) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269653364932) (lf 882802294390292528) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162371) (lf 7674638250666331865110) (lf 3162371) (lf 3162371))) (node (node (lf 30238650327059) (lf 7527136358968959959068) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 9298167925027583557696) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 1130534363923857512) (lf 6241820701) (lf 6241820701)) (node (lf 3506477) (lf 96762929283120) (lf 3506477) (lf 3506477)))) (node (node (node (lf 872488965) (lf 3195253) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 1144008874627416108) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289221) (lf 1130538755527983112) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 8707745985290935238668) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476770955) (lf 12214362166) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 1958097) (lf 1130500273559961622) (lf 1958097) (lf 1958097)) (node (lf 66528306077785) (lf 8707745986390446866446) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035389090457605734408) (lf 105562780467216) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93089501971846011145191444) (lf 116560312827956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577716439) (lf 138002668585016) (lf 16577716439) (lf 16577716439)) (node (lf 3227913) (lf 7674593222366639472676) (lf 3227913) (lf 3227913))) (node (node (lf 118209782210711) (lf 9150503880653881835548) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 9298276015816687157320) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 630578720528236552) (lf 6510338135) (lf 6510338135)) (node (lf 3277113) (lf 9003056039848619868208) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824421) (lf 12886278208) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 1044920335097200652) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727329415221) (lf 6051198666989325418510) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 95117487743109) (lf 14227767363) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015240155279) (lf 98967723868206) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513254010118275088) (lf 90170355810340) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1040507) (lf 6493992585651732906004) (lf 1040507) (lf 1040507))) (node (node (lf 11879456905) (lf 6420178592157042720796) (lf 11879456905) (lf 11879456905)) (node (lf 65424767508503) (lf 109963377180726) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691900403601495457864) (lf 1044942876092203076) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3162391) (lf 8707800041680603316260) (lf 3162391) (lf 3162391))) (node (node (lf 10478020865789331144716) (lf 783718704742776862) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12684992669) (lf 9371954912317672259668) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 8560081958509419560968) (lf 6510288977) (lf 6510288977)) (node (lf 3260741) (lf 134148203937848) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 1134986279256612880) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 1117015864165466208) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 882790748645785614) (lf 13758980235) (lf 13758980235)) (node (lf 16980549813) (lf 8781325797102559870990) (lf 16980549813) (lf 16980549813))) (node (node (lf 25839664226311) (lf 7379400270195359711248) (lf 25839664226311) (lf 25839664226311)) (node (lf 1369121227842879504) (lf 7896125293534955274286) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 117661972979858) (lf 1130511269750145062) (lf 117661972979858) (lf 117661972979858)) (node (lf 115457101795695841518534718) (lf 936830092259754004) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 29139004465157) (lf 8264916049926136627228) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107989974220062870) (lf 9298276005921082507318) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827019) (lf 1071971070926241872) (lf 1827019) (lf 1827019)) (node (lf 3522847) (lf 1044926379994841126) (lf 3522847) (lf 3522847))) (node (node (lf 10551960982613777399830) (lf 9297942726354516951070) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 139654620758136) (lf 17114341567) (lf 17114341567)) (node (lf 2007205) (lf 8781713103371979554824) (lf 2007205) (lf 2007205)) (node (lf 3539287) (lf 1107993268392230980) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 155655) (lf 3228009) (lf 1071986461069115480) (lf 155655)) (node (lf 10773132750418740527108) (lf 138549069316126) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 936833943771676680) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355079848104) (lf 8560081960708442816524) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 110510650499205) (lf 1144008871808360492) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125901) (lf 7822284272944942678060) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 936833944576983060) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039929) (lf 8560081961807954444302) (lf 2039929) (lf 2039929))) (node (node (lf 44531361898509) (lf 9150359758868735950864) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388627) (lf 9372062977818008420398) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1130517867491098672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 936831191234314262) (lf 3252619) (lf 3252619))) (node (node (lf 10256777031044682629126) (lf 9150449837458353291292) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564843) (lf 139650862661696) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1130534364192292972) (lf 15101305045) (lf 15101305045)) (node (lf 3506479) (lf 7674728336952530599984) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3162487) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 1116988376374771758) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430052487) (lf 747682759690207244) (lf 14430052487) (lf 14430052487)) (node (lf 69826438324271) (lf 8560226075896518934540) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1155085) (lf 12885426211) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 8265096202707324796972) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663119) (lf 85222218203158) (lf 1663119) (lf 1663119)) (node (lf 8121032761) (lf 8781587005880947834894) (lf 8121032761) (lf 8121032761))) (node (node (lf 114908697059469) (lf 109960827043856) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098981675319574692) (lf 9150593965840568942644) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287348821) (lf 127553751547960) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 792723700276658212) (lf 3195149) (lf 3195149))) (node (node (lf 1237129) (lf 116558702215196) (lf 1237129) (lf 1237129)) (node (lf 4094074909) (lf 9150539935839179931724) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 639585919782993928) (lf 6376054815) (lf 6376054815)) (node (lf 3473723) (lf 107758045659192) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7231862348606289805445) (lf 702640711203520528) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289447) (lf 1117002670025932872) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027399365) (lf 1071941932861472780) (lf 14027399365) (lf 14027399365)) (node (lf 68727329169461) (lf 7674512145478718750734) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552835717) (lf 14362001475) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384938639) (lf 7896026214343152943150) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 936838892849070116) (lf 14027432081) (lf 14027432081)) (node (lf 2089211) (lf 8560036929110215540756) (lf 2089211) (lf 2089211))) (node (node (lf 7674638247921714299016) (lf 774711505353801756) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93696104730989123407855654) (lf 112162400469046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007709) (lf 1071964473856475204) (lf 1007709) (lf 1007709)) (node (lf 3326231) (lf 1044925280483475492) (lf 3326231) (lf 3326231))) (node (node (lf 85837127663780156267462668) (lf 1116985077168799774) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 9298276022413756923988) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 7674728314962298044424) (lf 876647) (lf 876647)) (node (lf 3375437) (lf 1099008059235991608) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1368199) (lf 918820090991370268) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 1135043456814514296) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162635) (lf 85221681332238) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023543) (lf 7231862345302922264590) (lf 2023543) (lf 2023543))) (node (node (lf 81604190059559036492267526) (lf 86871082516496) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 106114751783085) (lf 7896161322331974303790) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 137999850078246) (lf 48933972254741) (lf 48933972254741)) (node (lf 9408965512754617893054) (lf 1062930883168370708) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10537312403) (lf 7822203199355556839452) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023605) (lf 112163071557696) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056403) (lf 127553751547992) (lf 2056403) (lf 2056403)) (node (lf 3260709) (lf 8560226090190170095654) (lf 3260709) (lf 3260709))) (node (node (lf 1302685) (lf 105563719991326) (lf 1302685) (lf 1302685)) (node (lf 12819226783) (lf 698134917183275016) (lf 12819226783) (lf 12819226783)) (node (lf 7986815079) (lf 639588118806249484) (lf 7986815079) (lf 7986815079)) (node (lf 3342681) (lf 9076861041537218084932) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 8781713156148537688168) (lf 1106053)) (node (lf 10773132750418740527108) (lf 9372080983420424912926) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953868503918762827842) (lf 137997836812296) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 68726792478797) (lf 936825693676175372) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11342585993) (lf 1116988373153112110) (lf 11342585993) (lf 11342585993)) (node (lf 130304007577741) (lf 9371810775139363586092) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1044920335634071572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147481) (lf 882783596854050830) (lf 8121147481) (lf 8121147481))) (node (node (lf 26939175837705) (lf 7822203192758487072784) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579221) (lf 100067638165556) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254295) (lf 1130531061630828592) (lf 65426915254295) (lf 65426915254295)) (node (lf 3318163) (lf 882787996242837526) (lf 3318163) (lf 3318163))) (node (node (lf 14429642899) (lf 8265042150715703230492) (lf 14429642899) (lf 14429642899)) (node (lf 1466523) (lf 116561655005256) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 1130538762238869612) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 8560226095687728234544) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3342711) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1116991674909655092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 792710508485935116) (lf 48933703852101) (lf 48933703852101)) (node (lf 1648378493627318318) (lf 1062926485121859596) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 42333143965709) (lf 13422362691) (lf 42333143965709) (lf 42333143965709)) (node (lf 91276186993368266130636814) (lf 117659287601196) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978771065159822) (lf 1130533258909286422) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 136905708437736) (lf 1071934784022446094) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11879456911) (lf 9150503874056812068880) (lf 11879456911) (lf 11879456911)) (node (lf 1098981675319459988) (lf 139650057355316) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 66526963769431) (lf 138004682096696) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375377) (lf 9002803831672416895012) (lf 3375377) (lf 3375377))) (node (node (lf 237595) (lf 9371909845535072895004) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 9298167931624653324364) (lf 8389107741) (lf 8389107741)) (node (lf 17114603743) (lf 6493992579054663139336) (lf 17114603743) (lf 17114603743)) (node (lf 3408193) (lf 114355115524152) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 819734301515366416) (lf 2617319431) (lf 2617319431)) (node (lf 128104447385737) (lf 1117004869049188428) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027399305) (lf 1130485979371716622) (lf 14027399305) (lf 14027399305)) (node (lf 13724936103172250435636) (lf 6051207674188580175886) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 7527046280383705464964) (lf 16643981379) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 8265006131814288850990) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556937) (lf 1130531060825522212) (lf 123709085556937) (lf 123709085556937)) (node (lf 114852565098911132447113276) (lf 792714904183635988) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10134659219) (lf 11275567132) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 117659958689846) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007699) (lf 1130538759554515012) (lf 1007699) (lf 1007699)) (node (lf 3473693) (lf 9076861023945032040484) (lf 3473693) (lf 3473693))) (node (node (lf 103914386137229) (lf 8264916051025648255006) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 138552827412566) (lf 4228309039) (lf 4228309039)) (node (lf 1941737) (lf 936823495189987336) (lf 1941737) (lf 1941737)) (node (lf 3244369) (lf 8560226106682844512324) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188959098322862084) (lf 1116978477548462108) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 7895990184446622285868) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1062934733740933134) (lf 44535388872717) (lf 44535388872717)) (node (lf 113039213253971786519461942) (lf 6494001589552452780046) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 96216999387271) (lf 810740301567524880) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751766697) (lf 8265105211006091182126) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762089264516544363790356) (lf 1130533259983028262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523817057) (lf 7231862349700968775702) (lf 8523817057) (lf 8523817057))) (node (node (lf 12147990677) (lf 9297942725255005323292) (lf 12147990677) (lf 12147990677)) (node (lf 1405189058732695604) (lf 116561118134336) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 9224371956932425629850) (lf 130852286480472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211559) (lf 9076734924254977064998) (lf 3211559) (lf 3211559))) (node (node (lf 1286289) (lf 112160789856286) (lf 1286289) (lf 1286289)) (node (lf 4362592313) (lf 698139315229851656) (lf 4362592313) (lf 4362592313)) (node (lf 7986798631) (lf 675616915825278988) (lf 7986798631) (lf 7986798631)) (node (lf 3539291) (lf 1107999865461997648) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 9076870070726705397868) (lf 1204359)) (node (lf 99517145063557) (lf 918828893258481708) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953868503918561476612) (lf 1130533257969762312) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1639378441399517228) (lf 1098955282677432332) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1138699) (lf 12080144436) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 9371846803936382615596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 1071941933398343700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528440164409) (lf 1107963581578018830) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10035244958226898321416) (lf 98965710602256) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64325255864357) (lf 109963242962996) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856315822102) (lf 1098975076504469552) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3514795) (lf 1107967979624792086) (lf 3514795) (lf 3514795))) (node (node (lf 14429642887) (lf 9371846795140289593372) (lf 14429642887) (lf 14429642887)) (node (lf 2056347) (lf 9150593976835685220424) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 6493884492663606050824) (lf 14832738461) (lf 14832738461)) (node (lf 3408183) (lf 9076734929752535203888) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 12215189558) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 936833944040112140) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986913395) (lf 8707908114877520871436) (lf 7986913395) (lf 7986913395))) (node (node (lf 81000834017453136196747268) (lf 13690830915) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318524510351) (lf 136350985551916) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750395921) (lf 792723697592205339) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712122600) (lf 9076861011850404134926) (lf 16712122600) (lf 16712122600))) (node (node (lf 114908697043081) (lf 123154966773776) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638441930775) (lf 105565330604086) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426865737) (lf 1130517868833275972) (lf 66526426865737) (lf 66526426865737)) (node (lf 3358995) (lf 7674728330355460833316) (lf 3358995) (lf 3358995))) (node (node (lf 1302683) (lf 9371954881531346681884) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 139651667968076) (lf 16980123837) (lf 16980123837)) (node (lf 2089183) (lf 8707610875103090622472) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 1098992666072973368) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 1008885487811190800) (lf 9597689991) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 1135023665605214292) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595131529) (lf 792718756098211854) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712114389) (lf 7231799294908138962958) (lf 16712114389) (lf 16712114389))) (node (node (lf 1171471) (lf 1144052852273938499) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 7896107279136445759534) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 792724804284579878) (lf 5839167571) (lf 5839167571)) (node (lf 1139548160517701820) (lf 1044916484390191124) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7748434236364146507923) (lf 7084324429206577840156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 9371954895824997842998) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810635) (lf 1044949473161969744) (lf 1810635) (lf 1810635)) (node (lf 3408159) (lf 9076590809066900946982) (lf 3408159) (lf 3408159))) (node (node (lf 34636696838159) (lf 7895990176750040891422) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 139653010145376) (lf 8523341871) (lf 8523341871)) (node (lf 2007277) (lf 1044909887320686600) (lf 2007277) (lf 2007277)) (node (lf 3539285) (lf 1044942872669519940) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1188989885118226438) (lf 1134993975838007326) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 59926672416805) (lf 9371729710346070769708) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 1130537656418992142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140204444672183) (lf 747675609374965774) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11745222795) (lf 954855489643642896) (lf 11745222795) (lf 11745222795)) (node (lf 864788446912512144) (lf 123156980039726) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 134704470319253) (lf 96760781733915) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389599297) (lf 7674593214670058078230) (lf 8389599297) (lf 8389599297))) (node (node (lf 14295670933) (lf 7379517370382741323804) (lf 14295670933) (lf 14295670933)) (node (lf 417835) (lf 117660629778496) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 138005084799064) (lf 8389402717) (lf 8389402717)) (node (lf 3326247) (lf 8707908129171172032550) (lf 3326247) (lf 3326247))) (node (node (lf 1581201) (lf 9371900839435329765406) (lf 1581201) (lf 1581201)) (node (lf 11806208975238779568176) (lf 747682759421771784) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 197919140266056) (lf 9002749775282748817420) (lf 197919140266056) (lf 197919140266056)) (node (lf 3473761) (lf 9076843033735778336848) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286725) (lf 3342691) (lf 1071984262045827160) (lf 286725)) (node (lf 319523) (lf 9298167906335885885470) (lf 319523) (lf 319523)) (node (lf 614467) (lf 137997836550152) (lf 614467) (lf 614467)) (node (lf 16712016041) (lf 7231916387398939181068) (lf 16712016041) (lf 16712016041))) (node (node (lf 13490004103) (lf 11543273516) (lf 13490004103) (lf 13490004103)) (node (lf 90673421238059478307651596) (lf 100067101294636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 1130500273425743892) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144050661371592886) (lf 7231916388498450808846) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1187857) (lf 7379472327789397770256) (lf 1187857) (lf 1187857)) (node (lf 7717953587) (lf 138550143057966) (lf 7717953587) (lf 7717953587)) (node (lf 990909030104334484) (lf 1130511270421233712) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3187075) (lf 792716003695263766) (lf 3187075) (lf 3187075))) (node (node (lf 47830836371475) (lf 7822284264148849655836) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 9371954901322555981888) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 1130537662458789992) (lf 8389369933) (lf 8389369933)) (node (lf 3359023) (lf 1044931877552980016) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1409359877) (lf 1409359877)) (node (lf 810742502202318980) (lf 900815594260594734) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 954875284611965060) (lf 698136016963354636) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 139104127393965) (lf 8781532961585907662860) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624254603) (lf 1116992771199623222) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 9150503889449974857772) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712271) (lf 1130511268676403222) (lf 1712271) (lf 1712271)) (node (lf 66528306077753) (lf 8781532962685419290638) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 79724190736521) (lf 7527172381168909221904) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 9150539922645040398388) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038103) (lf 10402594872) (lf 14967038103) (lf 14967038103)) (node (lf 3260681) (lf 792723698129174564) (lf 3260681) (lf 3260681))) (node (node (lf 7896026205551422750854) (lf 9298077833243826683932) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 9372081006510169096264) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 8707493781512778776584) (lf 8523620447) (lf 8523620447)) (node (lf 3309881) (lf 9076843016143592292400) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 918844286421270600) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 1130531059214909452) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727597867093) (lf 6124985643284297842702) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112709673787525) (lf 1117009263874179139) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403519221903) (lf 7379517380278345973806) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513262256791027728) (lf 882795697320525860) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1007731) (lf 7674584206371291693076) (lf 1007731) (lf 1007731))) (node (node (lf 14026940553) (lf 7084261378811794538524) (lf 14026940553) (lf 14026940553)) (node (lf 30239992635415) (lf 9150485880549023481910) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987498056) (lf 1130531062973005892) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211543) (lf 8781587017975575740452) (lf 3211543) (lf 3211543))) (node (node (lf 10478164980977407000588) (lf 819747501761806366) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091053) (lf 136353669906516) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 936823494652919816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293509) (lf 135247849783352) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1171591) (lf 1143993478645571600) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 16644374648) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 1130511268139532302) (lf 1663115) (lf 1663115)) (node (lf 139104664330421) (lf 9002686725987477143566) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 25840603766799) (lf 85771570872336) (lf 25840603766799) (lf 25840603766799)) (node (lf 1369129474381430800) (lf 8265060175009817395246) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1744981) (lf 936839992360697894) (lf 1744981) (lf 1744981)) (node (lf 1148555360443678942) (lf 8560226080294565445652) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 46732801187861) (lf 94568469331996) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 109964048269376) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 1098992668690514000) (lf 2056415) (lf 2056415)) (node (lf 3178789) (lf 7674728331454972461094) (lf 3178789) (lf 3178789))) (node (node (lf 10551960982613777399822) (lf 98966650126366) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 139654889193596) (lf 12819292335) (lf 12819292335)) (node (lf 1613989) (lf 9003074032256896827400) (lf 1613989) (lf 1613989)) (node (lf 3178841) (lf 8707908145663846449220) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286727) (lf 3260777) (lf 1099008059235991640) (lf 286727)) (node (lf 1315079681447600162) (lf 139648580960286) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 42336097181701) (lf 1130517864806744072) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449976939) (lf 8707655913298387664908) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342520453) (lf 819750794189783086) (lf 11342520453) (lf 11342520453)) (node (lf 103915728511141) (lf 8265006130714777223212) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 1130517865612050452) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528440393833) (lf 8707655914397899292686) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 26939175854089) (lf 6715398548333900709904) (lf 26939175854089) (lf 26939175854089)) (node (lf 100067639189650) (lf 9372080992216517935150) (lf 100067639189650) (lf 100067639189650)) (node (lf 1098999269653250196) (lf 96767425839152) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260675) (lf 82469278122006) (lf 3260675) (lf 3260675))) (node (node (lf 10256777044238822162438) (lf 9298023790048298139676) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564827) (lf 9298276011418640646208) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 1099008061853302892) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 882802289893998640) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3211639) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109418018) (lf 900818892795478068) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1761415) (lf 1130494775330652172) (lf 1761415) (lf 1761415)) (node (lf 69826438291503) (lf 8707800028486463782924) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 15944059559947) (lf 12885450816) (lf 15944059559947) (lf 15944059559947)) (node (lf 25841409253391) (lf 116559775957036) (lf 25841409253391) (lf 25841409253391)) (node (lf 1958111) (lf 137998776336406) (lf 1958111) (lf 1958111)) (node (lf 8120901689) (lf 9076734911060837531662) (lf 8120901689) (lf 8120901689))) (node (node (lf 9731956873) (lf 9150485859658302554128) (lf 9731956873) (lf 9731956873)) (node (lf 1098981675319574676) (lf 9298167918430513791028) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48934106603593) (lf 138004279394360) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 8560081973902582349860) (lf 3244301) (lf 3244301))) (node (node (lf 1220745) (lf 9298113862040845713436) (lf 1220745) (lf 1220745)) (node (lf 8389107765) (lf 9298113888429124780108) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 8707502788712033533960) (lf 8523603999) (lf 8523603999)) (node (lf 3506491) (lf 1062957271447273528) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 92368640696336) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 954875282463555660) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012101) (lf 1130537656284774412) (lf 15638012101) (lf 15638012101)) (node (lf 13724936103172250681428) (lf 8707529813608332689422) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 112711552966797) (lf 1135024762163740739) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 8264961095818015064110) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206729) (lf 1130517866685792292) (lf 15101206729) (lf 15101206729)) (node (lf 2072701) (lf 792714902036152340) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 819747501627588636) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 116560447045686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778323) (lf 1130534361507938372) (lf 778323) (lf 778323)) (node (lf 3375389) (lf 1062939679261392932) (lf 3375389) (lf 3375389))) (node (node (lf 10537312397) (lf 6420241643651337650206) (lf 10537312397) (lf 10537312397)) (node (lf 4362592303) (lf 123159664394326) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 882780299661443080) (lf 942183) (lf 942183)) (node (lf 3391821) (lf 1108015258624950328) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 963856087936163868) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 1144050656069271672) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 137998239465486) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528440148023) (lf 7674584203072756809742) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9961448974183116652550) (lf 9371657637358869921808) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524526737) (lf 8265096203806836424750) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327403610133) (lf 1044926383417786406) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523849849) (lf 8707908119275567382548) (lf 8523849849) (lf 8523849849))) (node (node (lf 12147925139) (lf 7895990175650529263644) (lf 12147925139) (lf 12147925139)) (node (lf 1405158271937331252) (lf 9298077853035035983936) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1728667) (lf 138004279394392) (lf 1728667) (lf 1728667)) (node (lf 3309861) (lf 8707800042780114944038) (lf 3309861) (lf 3309861))) (node (node (lf 1302673) (lf 9371810767442782191646) (lf 1302673) (lf 1302673)) (node (lf 17114325167) (lf 1130480481410842632) (lf 17114325167) (lf 17114325167)) (node (lf 7047274535) (lf 7231790286609372577804) (lf 7047274535) (lf 7047274535)) (node (lf 3359067) (lf 1044949469739286608) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 9003074085033454960744) (lf 1138821)) (node (lf 99517413531813) (lf 783720904437121068) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 1044920334828765192) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68726792478765) (lf 76971719983116) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13490069641) (lf 1135002771931029550) (lf 13490069641) (lf 13490069641)) (node (lf 130303739076749) (lf 7527172396562072010796) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 1130531059751780372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147449) (lf 936826793187803150) (lf 8121147449) (lf 8121147449))) (node (node (lf 44531361882121) (lf 95667175669776) (lf 44531361882121) (lf 44531361882121)) (node (lf 29140480991253) (lf 7379562419573154644020) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856315822162) (lf 1062946279485440048) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3350935) (lf 936831191771381782) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 109961632350236) (lf 12282224791) (lf 12282224791)) (node (lf 2056371) (lf 9150539933640156676168) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 1130537662861443182) (lf 16980353237) (lf 16980353237)) (node (lf 3424565) (lf 8707800048277673082928) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 100617059377319) (lf 900819992307105846) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874309) (lf 85221546852364) (lf 57729796874309) (lf 57729796874309)) (node (lf 1648386740300103726) (lf 1071933684510818316) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 42334217707533) (lf 1117002666804314179) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 123156845821996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 1130537656955863062) (lf 1712209) (lf 1712209)) (node (lf 136905708437736) (lf 1107963581578280974) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14026940559) (lf 116557896908816) (lf 14026940559) (lf 14026940559)) (node (lf 1499191) (lf 9298276004821570879540) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 138005084799032) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408145) (lf 9076590807967389319204) (lf 3408145) (lf 3408145))) (node (node (lf 253979) (lf 123155772080156) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 9371954907919625748556) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 7674584199774221926408) (lf 1827031) (lf 1827031)) (node (lf 3440961) (lf 1044949469739221048) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543626759) (lf 900799095143424016) (lf 1543626759) (lf 1543626759)) (node (lf 128104984289417) (lf 1135019267558703180) (lf 128104984289417) (lf 128104984289417)) (node (lf 15638012041) (lf 738675560569667598) (lf 15638012041) (lf 15638012041)) (node (lf 16980582645) (lf 6124994650483552600078) (lf 16980582645) (lf 16980582645))) (node (node (lf 7527046286980976582794) (lf 16912449603) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715618958) (lf 105564793733166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724066449) (lf 1062939682415673380) (lf 114912724066449) (lf 114912724066449)) (node (lf 1139548161054703836) (lf 9002803822876323872788) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14161191059) (lf 1116985077034582044) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 123157516910646) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 114359611883600) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490077) (lf 792724797640802342) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 94568603549726) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 139652339056726) (lf 4228309023) (lf 4228309023)) (node (lf 2007273) (lf 8560226073697495678984) (lf 2007273) (lf 2007273)) (node (lf 3293521) (lf 8707800059272789360708) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205138888510980100) (lf 1134992876326379548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 8264925065921484406828) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 1130533258372415502) (lf 59928820162573) (lf 59928820162573)) (node (lf 113038991888536552793096246) (lf 747675607227482126) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10671497359) (lf 819747500822282256) (lf 10671497359) (lf 10671497359)) (node (lf 97318390276241) (lf 117659421818926) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974726248130400632852) (lf 1071947981182058534) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523817025) (lf 7674584207470803320854) (lf 8523817025) (lf 8523817025))) (node (node (lf 14295474325) (lf 8264952078723155656732) (lf 14295474325) (lf 14295474325)) (node (lf 499763) (lf 9150539929242110165056) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 138004682096728) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 1044926379995103270) (lf 3227943) (lf 3227943))) (node (node (lf 1581213) (lf 7896161313535881281566) (lf 1581213) (lf 1581213)) (node (lf 35738222010417) (lf 698140414741495816) (lf 35738222010417) (lf 35738222010417)) (node (lf 1908841) (lf 6493992581253686394892) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 8707908152260916215888) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3309935) (lf 9076897092324469669996) (lf 1204363)) (node (lf 12148088997) (lf 954857690277511212) (lf 12148088997) (lf 12148088997)) (node (lf 117111747322053) (lf 1071941932593037320) (lf 117111747322053) (lf 117111747322053)) (node (lf 1639370194860736556) (lf 7674728317161321299980) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 1006739467) (lf 1116991671687995444) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 7822338316140471222316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 1098963531162615828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121131113) (lf 7674728318260832927758) (lf 8121131113) (lf 8121131113))) (node (node (lf 10035389073414974177288) (lf 7379517363785671557136) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325255864341) (lf 9150485879449511854132) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672278) (lf 1130537658700693552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3547567) (lf 9076861016248450646038) (lf 3547567) (lf 3547567))) (node (node (lf 14429905047) (lf 7822338307344378200092) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150015983770) (lf 136352864600136) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 630578718380752904) (lf 16980353181) (lf 16980353181)) (node (lf 3424567) (lf 1044931877553242160) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 95668787273862) (lf 1116992774421282870) (lf 95668787273862) (lf 95668787273862)) (node (lf 57729259970569) (lf 1130517865075179532) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007157) (lf 9003056020057410568204) (lf 2007157) (lf 2007157))) (node (node (lf 95117487743115) (lf 1117004865827602499) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015240155303) (lf 138550008840236) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750363153) (lf 792723704772952100) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712106216) (lf 9076870019049658892302) (lf 16712106216) (lf 16712106216))) (node (node (lf 11879456909) (lf 136349106503696) (lf 11879456909) (lf 11879456909)) (node (lf 65425170178103) (lf 9150449851752004452406) (lf 65425170178103) (lf 65425170178103)) (node (lf 66526963769417) (lf 107762542116932) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195157) (lf 8781532974780047196196) (lf 3195157) (lf 3195157))) (node (node (lf 1269907) (lf 136349911810076) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 9298276018015710412876) (lf 12685058221) (lf 12685058221)) (node (lf 1826975) (lf 792708304966385672) (lf 1826975) (lf 1826975)) (node (lf 3178821) (lf 1107999865461932088) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 9663963152) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 14362673238) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044949476249731208) (lf 1130500273023090702) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712114357) (lf 7674521152677973508110) (lf 16712114357) (lf 16712114357))) (node (node (lf 17043571204107) (lf 5829873768000938803216) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941189365777) (lf 109962840309806) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430150867) (lf 1130500274633703462) (lf 14430150867) (lf 14430150867)) (node (lf 9335178535360133824700) (lf 1098959680723943444) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1220629) (lf 7379472334386467536924) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 136351656640566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 1130531063778312272) (lf 2056413) (lf 2056413)) (node (lf 3440927) (lf 882796790993584166) (lf 3440927) (lf 3440927))) (node (node (lf 52228882882575) (lf 8264925058224903012382) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 9372063005305799114848) (lf 8523341855) (lf 8523341855)) (node (lf 1941701) (lf 1062924286098604040) (lf 1941701) (lf 1941701)) (node (lf 3359063) (lf 1062957271447437380) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188989885118226436) (lf 1144001175226966046) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 59926672416781) (lf 7527082324569524437036) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 738675560972320788) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905775308983) (lf 8560036925811680657422) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10671480967) (lf 11275468816) (lf 10671480967) (lf 10671480967)) (node (lf 864788446778294416) (lf 9150593962542034059310) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 134705007206597) (lf 96767425577008) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389402689) (lf 747680007421476886) (lf 8389402689) (lf 8389402689))) (node (node (lf 117110136348821) (lf 7822239228152575868956) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558540946620442) (lf 9298122889031309770816) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 1062977065811017832) (lf 6510321693) (lf 6510321693)) (node (lf 3375405) (lf 9076861025044543668262) (lf 3375405) (lf 3375405))) (node (node (lf 1843345) (lf 117658348077086) (lf 1843345) (lf 1843345)) (node (lf 12953575601) (lf 1130494775062216712) (lf 12953575601) (lf 12953575601)) (node (lf 1621361843598311496) (lf 7231871351402665394188) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3514795) (lf 9003074071839315427408) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p32818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c0008e531ce63a4618d8e8f8bfe084c72bcab1101520060278051094e3a1c62f8c5d0e0f113421884a1094619c629185750913172424484d88c6717c4008800f0c1e17fc40487071002206c2e986710c6526a63fb87c6817b02f419b811700a6015402789a91cae090c77e4e578352045c038810700aa014402782431cf63dac7658f6103d2041400f81a70a2214a4559869d1ee926a619b80bd1352014c02a8051009e090c593c4a71cad26a60d489a8956713b4006800115651e660b587990a892ac641d8768935301c4083805500a2013c12184a1094e12942518e7d18b631647238e771d0213b47478e7f08a63a4205ec0bd066e045c038805300aa014402789a9057a256425384a51cae3994120824d048a398c72a8e5b0e2e1dc63588e608e2f17ac007800120ea17fc05b881304221c3638b8770857b26a40d49073057a045c038805500a2013c00680010e1a3b2c7b08f6b09da10c42888529164e3dd2386c04f05860b047568e4d1d2e3aa412084ed049a3a3c75542bd8816045c038810700aa0144037804f001a000422f84290e1a339c73d8ce91d963d847b582c503d20af425884ad09da069c0ac815b073e15d40e982030b861abc2a48ab120d541ce4d480ad20e642460d4840b00e2041c02a805100de013c25084a70946423c73b8e471cfa316c62c84ed1d2310c428885290a463a44741508f857609042188245032a01340109079838202aa839c1a9135202b483c81bd02060644205807100aa0144037804f094212942299073210b0aec12080ab048a01340105079899e041c0568203037601c402a8051009e128425384a5094610a422981a702b2056c4ca855f03a64184839ce771c8e39f473f8e8120e313b47475061857e0aec1cf49a9822a045c02980511352045408b807103523924746c05500a2013c008800d00023a247ac8ed31f063e4c25984ed1f3209047478f95049241847954e4983523a347245061863641cc20d4e8f802200042f586b11d1d392608a8071020e014402784a1094e128c62f8c5d1d0a3a2c72484ed0862144429485231d263a462ba869d0b92418423484d89d1b06a408a807100a2004400084a7094a114c7428e8b1c923a3474886b109da17ac747c5ff20a6106a593c69d156715148308ab18fd220ec05a873f02d12aae2a2905f08352aa605a80b712cd2a7640e87ea933b0c7c59349958aea0e240ec49599cbe0b0477e470d849a090205ec115022e01c4056899d017a02d4386475b8b1e118c26584968e1b0f8c19b805300aa0144027870d0eb626544ac8201153a2a8a4cac20107c62654231840b15523c1424b81a90b3616547698f9309da2ab43788ab09553132454d4a9d8de2100c1de8aa8936b1bc455f475b80a2014c38683e3066e0154027875b12b241f4555475b87c61d6c4cac3b904d60a644ca8d0d1a123a247828f59073e03f40ac824113630864010499584d6257e253908e8eb7118c1f1840b0eb613247828497035216547698f9309da41f4559475ba0fa2a72397d0850eb51c3617682f1144102f64ce8337022a045c03880530022003400081f7017a265423d872f0e1a3c140d48ed31f2613b40b487410e221f1420d470d83ee1cbc386895912bd1c3602a805100de013c386495987c641e2397c2ed05e2253205ec1f7133a0f8c08a811700e2256405e847b136201444ac840b066e0154037804f0e1a3d64120860908bd1c3622984a71cea3a3c12085e104c502f64ce80710022002c00080bd0e5e1c343e18418936341e44af499d822a045c03880ad016602dc4ca899c93533c144cdc4a71cb1265684883e3040207dc4d489950de2100c1de899a9353014c84889b103ee26a24d8c011001a000478281a91da63e4c276816920e2105a4d4c4c9134526761f181f7135241f44ce49a983ee08042059091135218e42de83e3212526a64d489bd0992118c24b84290b2a26d47c9852d1361424e36686eaa1230bc40fb895492b30bc41f181f720fa2562847c4a505a9423634c85ed20ad422e1608e5ca11302ac010508787720bd42015085908e1fe2841c17102f60082840c5950a0d41fe2ca850ea0fb1b342de86390dd541ee3e0883b0f4541e61dc8402a0ef20c439750758bd6415a839c16b20e31f1482ec81d0e81205e41888168f33417439f471f8e3e1e62837c3c320db1b2c36e506b802200042a4905f082d41a641d87c08fbf211c3ef47e3a08a1fea3c0c83f0f011c6638c87e2a0cf0bc420150658f8e1fdc3b750638c16117a830c0110002105c2a2905f8f82417641d87e8a0b71e5c41b8752a0b3182c35e50578022000420c90558bfe414e3e0883b1015414613582d090831c74420504f87260b62826c92d05c62a6a825c6cb078e189c36f5049879a40da38dc71b0e760482823c7b5208b20fc3a85043842e0efc14c50418a62137427b503f89ba146a066c0cd04460a8281ec309207709ac1df839ea07306d42c581c8a06f0c0c1a750358ece40ce41c8772a0631c1c40085d28f17208c3c54787908e1e1a817c155004140b626f8508907b20fc41e502b8f6640a6423875a8ec71ffc3b14845908e2112813c3bf05351c7638e8756a04b06d405981cb154f048449ac751107e1cda486c935154e02d44864935816602e449a5023836a15fc1d381c8a04306dc2d483d103c9) (ReplayFast.packedGroup 6 0x39ec7b08f6b0d5e3dac7b081a91d96013c14785231eda10c42278f6712d2176c792452389663dc431990711e4a179c7b344ff8b2a126a147cf6b1ec206a47658ce919ce14442938523033e2acc7b38429095a15d427f8b4309de178c7b941d3809a0154028804f094e39dc73e81d30d3a1ac47418e7f0a5212220e9c04d00a201542538e7d1cee06a47238071009e074c2528e81091239fc3199071051e39a2244c45308610a3e2f38e7883a701340288055094e39f40d48e4700e2041c2888527156639e4250867082b715d40e9839e809b1c1c1a9835706b6056c02680bd022e01c4028806f009e003c00081a9033e065c21884891d2e3abc7268ea90d3a0a3c11f824d048a3aac4ca8e6e851f01441ad8eaf1d2e3aa434e81a91c9a013c0cf843105863ab4147844f1d3e25a42ed8e6e851f01440378eab08be0a3c2f38e6e8913041c027800f00020b04259823f020a093412281c10152117c40d848920063d1c7748fbb1ff226562f68e908913206c08384889037206c7da8fb70d323efa40dc81b1fde1a747fe481b8d621a6c7fa4489801e000440d8f3b1a4a3edc1cf85eb0bfe100440582fb0e1609cc244481b801e000440d8ee5132a3d0240dc81b191e333c3198d5e9037003c000839f08020bec139881b1dce3d0c4cac31b06e2084c4becab10f45206e2f5800f0002178c2ff880b101e1c2c38887690f4a08441b88ec7063e3d22383c15b009a045c0388051009e090c12082c1058609341228e971d5a3aac737828f835239343198ea882b7013408a811700a23a240ad8f8d051e0d6c1ab804f033e10c425984b1089e3e6462f8f9d1f063e4c34e86bd0dc62f92147c04d022a045c0ad8f8d00a23a2405e807100de013c1218241059a0b2c7cc881b089e10c425885291f3a317c3718b4882b7045c08a804d017a01c4037815b06b63e0c7ce840b009e06a40cf8ed31f2610c434e845f12d2176c795415b809a045408b807103523a32026c07100a2013c38384a7009a056c121823f049a091414744898ed20842147c04f0352067c21884a5089a3a9c74a8ea31d4239b43198e4a82b70134083870700a2013c0ad8353046e129c0cf81970862133c2268c6718ca418420082ff078a080a0adc707009e0904175804d020e129c05e8071015a014403781a90942128c0ad84311506423c29180b3091225f40dd8994809b1c1c253804f1c9210c425084a50992114c1478243047e0d6c122804c92d3004400084ed0636106c83d8370809b102c0388107015a0144037804f0352064c729804d1c8600840e080ab04da0bec0fb86bd057b24344d280b712d10a3e0278e490862114c25284a10e0e129c15e8353046e0d6c2058071020e02b4028806f009e004400081a90326394c7218e4f051e17b42ff8eb51ca2202c276870b0f82106a147c1070e2e39146368c6f1ce24184147840105fd393e15d8c7118e602ac83080210802013414782fe9c8b17c40088001211a1c5c2ff847b10161c2c3e0841b09da39142f08e4e9ca73aec75b8e9d1d7e41c472942bd809e1c1c12082f10579392638380ad009e39240cf82429c9310a40cf90909c87390c758869b1d31390e34e86991d35317e36686ec8e0f04540838051009e129c62f8c5d1c921c1c7434c61901e064640e87a4817b045408b80ad017a064419b805300aa01440278c611e0a3bf44ac824298c30cdc038810700a601540288b27058b014c028804f04860904630844d0862128425384a50946266c62a8c531cca0aec12682450156398c72a8e5b091215d427180211cc20124162831b1c8531868458f0283a7074c2e482029053012c010479989be15d2319c31b058b003c00085eb0d623a3a0c8c0bd066e045c038810700aa0144037804f0322090c1628f671cf607a4082801f1ec23dac0d3852908523dd434e85e30bb2179c35d825f14990b1619b8243020e20a20c8c191017a0cdc08a811700aa01440378c611ece3d6473d8f611ed60b14319907d0bc617642f386af0d161aec12f8a668c67015408b80510322045405e8c611cf601c41528f671ec23dac7ac82c71ee214a47ba869d0bbe3dbc31985d91ed913fe27384ff0f320c7c7b94c61820e0154028804f1053129c73c844d0942128c2188671889a316462d867083230cdc0278241017a045408b807100a201bc0078001035206444148e891c9a3aa474b82c3049a09147568eab1cde1ac42f58e9090530b047c688290bb23e523ccc00d00021e6239fc83b0e7d20a61608337009e09042fb881b8bce098a400c83910351c5638a882883230cdc0278241017a0454083805110020b04126819118e231cc3838ea28917128425185230ae9064619b804f015a041c08a80bd10020b040d4805100de1284251815b211e10c424485230322318c63085748323013c0378051015a041c19b80bd022a2004160815b086214a40c8869b0d623ada0c8c051015a041c0388115017a200416182c103520cdc0278241048a1284251806f02b6423c24484310a4631ec29482a50322122a63dcc7b18f215d20c8c5eb0c6639ca0adc4a30942090417882c10352133c2268c6518ce42140ac815b032241842ba81d30405122e25184a10482093417582f1058206a405681990a4610a48478489091613640fc86bd121a2662245c4cb0916080c63a89949ce7)) (q (ReplayFast.packedGroup 6 0x20d2801c83b1006174a38ac7150f8d20b641c882c9fa3391403b4fc1800603ba782c041027e073c052828b01a1396e00f80d886af3d0c2ea8356973b3d1c2598e6e8cf3081c02a807f8bea396a03ec07d000201fa1abcf431e8a0d5c7928f3b00aa3d0403e87230e5220ec3fb87c1104a1dec3578679173a0d041a18ef71e9614a48354b9d840e08cc2e785f51e961acc7a486d10c9e13ac4ccc5d91e7919e633c8f4100aa01f4391883b0f821abc5ce8ef713320d0c7a585290d1126664cc8b46973b3d0402a807d0e4620ec3e087290fee1abc39088390e8a1e9c39587b10fda0d041b88311200519e67a0805500fa1c8c41d87c10d5e19e477b907513333fe47e043f78a523bda1abcf3b1e8a0d5c73f8fd10c0e41cc77b83571cfe093479582431e8201bc66583f7089e3cf4015807f0e4620ec3e084051e090fde218892f033203e44f9814d015a07f40ff81f516d22e744cc83f7204215fc0e5907ba08a1d72839c3571cfe09347958243054a014c03e82e78e521fdc3ca82e686af3d0419b8fd10cf23bdc1a9835720e63cf42279074a0e700ac839807f1c8b39143e05075833e10c2839cccf199a1014015841b083213b403f84e708f63b1c3948dfb02aa1fdc02087a700420dc40528311073e41c60ea81808cf30cdc7a0805300fa1c8c39587290e4220ec3d887f710721f043f688350f4e1d141b983710622400c8388f4b0a2a151c37c86758cf2173c33a50718cfe41ae35984311e92113c79e906180563c6a801c0531e8201bc8018ff91e79400e0c1844f086224bc28881b10a8a063c0fa804909ce053c0c04ff980563fd678d85d71e913f463578f409f83113c79e42e787f60b9a725c2070682392c03e4fbf855208c2782c41b09da3c127ddc2c30a453e9e35585fe9f47111c7a04eaf9d5e1df27cecf7500f53e662f783410d623a3474d4f758e561ec440985fc85270a4c145839e9ee7159424a4f71804e3c127b0c1d51ce53d6615582309e371014275841a9e0b06a47634f038b66080a3d0c1af00da11442188f491d8e06b42888f4b1dee3cec3d085d91e853bf626f852a8f4317b4347863d063e0d1433b882d10721e841b84ee99e82018404c84310a221ac477485450fd21fac41d881d104a203c0d78ec70bc63d2418f86530b9e17fa774c5e31e9213bc765c1af1d8d3afe276841a9d77014c0c7800500f53ade0e78e609d6b0d2474d4eaf8f62204c2fd4ead805200946fd4ea78fee1ca21b2c06108610d8e1b1838b06c93a8e01c812701a93a7626f850a933708144cd4e9b840e3a0a748c20706863a3e1198e8d9a4a1802744c7770e6720c43994e87840e08c4724807a9d0717bc02d82329d03081c0a883410466063c3bc8335903a1d22198c33507060cc273fc06d048139f61f7907c9cf7157c2ac83eb0dd139e602182268f07208c3c14e7784ce0ae227dc4fb0ae939ce05180d09ce30f9c1ae4e679cce39cc7388fee9ce7399c7db4e718d523fea734c7b110250846102802f05020842733ce671fe61a9c7da4e678d621a947de4e658146041206ac0a301a9398e187839e8f3f20dc3cf4e618146034a72fc1c10376034a05ec83b104902ae05580bc9cbb09b40104e5b868608ca72ace550d4e1a947e34e559fa21ac48094e538eda209e40e88269ca30c241cf4e4f8d261a447e04e4d870e0e6414c4e4b8466392681987209c8f01e43b4c7691c8b20ec391480d901a1e4e41887929c8717f41188d25a06620223ebc7f70fad1e3e41c878e98a709ac16747db906e1f6a5a4c0130ece20e43824215840a419410a4b43880a1062593c02f006e37ba541c2050421269620284370831266e18d80330425265621d85fe92d309ac054810492b3199c36d46eb833216ec0f540db8b820fc437540d781ae005c06d481b897a04823b8c595083e125a38bc6cd0b721a0437444858b2219c2240c4810a961212388c6cd07ca1baa385c51b0e131c643af470797022f743798bda8dbb166c36e46718d961b6c2ee86dc8a4f012421342c58e460aee009870b0e11056e0088001155502f67cf8f870d3a3e9a055c0ab1f0a1a6c7d140ab8d621a647c5404d87de317a007c04d017a045408b807100a60154028804f01563c1472f8efd12b2148c11f8f19048a3bdc78686ad001e12cc78d400f9e3217ac7868107001e000429340ab809a014c02a8051164e02ac026805300a2129c2528e64815701340298051009e19c405585230576129c0ad42bb8ce2013c055823f048a148c02680bd00e2041c0298051001e00042538e631caa396c2f58526815719c4026805300a2013c16080ab0d1a0aec11b815b057f114c30642bb848209340adce630ee2396a055c67105820b1411b804d00a2014c6298c5505760afc0388107015a01bc02784a1094602ac0f58e610362056c38380211cc601240bd84531cba292427585d71ccd1c1e026805100a60b0462982bf03d602b415d80ab18aa01c4083804f02b6008402480470e0e39720adc2bb057e0c340ab90610802056a162c671009a04540388107015a014c028804f058a090412682451cc61c1e38b8e548ce3013408a805300a2266a319c5c30405149e2ff880b101e1c2c38887690f4a08441b9827307e60bea291c24d047d0a3e2f5860083a71e94388880f0bfd013602680bd022e01c402a805103a6) (ReplayFast.packedGroup 6 0x41ca7a1cf411b6e3cec7a18ef71e8b01ac2184f4382b6111c029843100da019c7928e6f0bde043c7254eb78b1a172a740c2071eb139a63fb87a720e529061ad8e7e933317bc3c744918bd617f2243c049199e333408781151cde37ec03280a31d6e0084248848702ae421248fcccf199a04546fd908d1d6d20ce734872a809b18e4026482f9c8a01ea292c5252115209603a827f0e520b943fb879490071c8403a47c1896215d23d0c06b0a5210c23a1cfc100e9193e087807482b73d0c2eb8f491e82176479e84eb0baa3d1448f860702b610cc4cc8061086216dc79d87431e4a0b2c6678ccd0c9e17d42f98f4b1e8e148433f84ab147615d436885971481193e7a185d71e923d042ec8f3d09d610142ea8f45123e1a3479d87431e4a056c219899900c210c41658511040e1e847a5863d0cee20bc419883b103a200c3e088250ef2174c32782330c2a000420e47a19e761d0c792815b0866266403084310a2214a43d08ef69057016c74047a180b62e5a3a1cf3b1e86056c219806d0862247c3468999049e090433f8f4b212a3d2431e81af1d8e0c7c3d08ec71e923d0479e907f1056067c3d88ef70e86228a84ac5d71e85247e7a18f3b133217642eb8f491e821aa40d7891e93333d0c0ad8db71e8210f44cc481590762052844c4630ae941fe27886529feb03bc7dfc8390e61332e13f847b0c6d2e5e7408eca956718d4410c77d0f6220823d4c8470f520dfa3a4c749103a1c9a0adcf4302b601846db804f1fe92aae103810f055201f4724822c91470544276803502d51e3e1038fbe8a1f16cc2e5415b9e86056c6db878f035a115c21885111dee3d045cb8f3b020e026c287803f007600e479e8ec71bf6228c559868d15552e5e79d8f4108ae10c41278f25059606bc5cb8e9d16892e5e22b8aab8bae1d024cec05b0bea3a0248fcf411e7a3b1c2768f3b1e920cc4285899c8a1f0cdc1a0850e8e833b1c79d8f4906621aa43a048a38d5e332a3c7c15b1b6e3d0c22b84310f1e3d0483f8f3b172e1a3428881ab033e3b1c73f8f250596228c55589988f1f41fc5cb8457035e10c479d90891e4a3a74165878f123d42262188ec71e8216dc666823f1cfe0f9c33f83610a560e4c186856b09be422404d8929007e13b479e5089811204e40979088a0ff3cec5cb84570862093c79282cb035a41fa847ce8901dd41fe1278e9d2043025448f4ff9a0421df274ec67f06c52e5e79d84570862176479e85d71e923d0435484eb172e06bc74e450f84823c92285c50b0ab6143a555c4ed006a2aaa665c15109da063c2a2874d0f621fb23e3c18f02a23b2a3c7cf25028a04bc7958e6f055228dc5138e7107ce0e4c1674741863e2c7a376c78f0ee5106601a84ed02a2106c0c787bf06af20e43a2415b9e86056c1ab43f7868208ca0e8c4630969056e0e883f702b63cea1fbc05500a24254792415ba11e056c03d87290fee1dec20c8f4b00fe3c9484b83f71bf501fe103807e87ef056c847807b08323d2c39487f70f4e1cac3d8883507ee07443468107199e333412085231f760cdc1f38f4706e60fcc7a086ed1dee0d4c14982fe8ddb1a3428a86e30ce91066391883b0f82423c3598f411e923c6c4cc43f78c0e056a165c34306820fdc7a541d18dda3cac0ad868d1e761d047a587c7054a423c1658f250482074419b83f306e61e8c41d87c11e8210644cc42cb80aa17d474341d18f8e056c37687411e56043c737824105960b2408a8dfb211e043c73781d11dee014c03d872310761f047fc41d1822a37ec0878e6f02b61a340838ccf199a07a41a98f41073e07442ec82031e7a06a42e184191d8e207e3e084ed10761fa42a447c782b61bb43a08f4b1e763cac08a8dfb021e39bc34681071cca07a477b8053068a423c03d87290fee1e9c1b9875185c228aa3a0cf3b1e5604546fd810f1cde028c08386b31e823d241fd8a450e820f8c20181d1076e0ee406b80d1008a010479e8ec709d60c7c83f8a308e83041c3a046ed82b6182c79581151bf6043c7378107199e3cec37687511e9612cc2588f470dce1b8c5d1475180de096430586b31e921d0479d80a30596100c0e883b707722c74068831f103d1d060f88e648ddb0fec5b346378c1e187a318c6e30c610cfe0a8818e82b7041c6678ccb0c6e3d2c7fa805500a601440078f251dee39bc6fd80a321223cec7a08f2b03d2399416582cd09621bb42ec8f3d08321f1c3e087c50fee20ec40e87a70fd21d040ad8ec706330104817415b8d3a003400084ed02b605a40b5854903860c642e1857f0406072c1f9875106e620fc19f86730eba07845094ff5a11e3fd284bc11502123cac84ad0911cdd3fd603d85d91e7a1c8c41d8f410f823fd2848c2c10a453fe60518f4108323cf4022844f004210c425884e30a5518de2ea86371e4a3fe4847c02b1331423624884870ae93fe67a0805500f61c8c41d87c11ff22662845c5210ae942162db8574903f010476346379e8a3d0431b82410bb20d6c79e8ef70056014c03d872310761f047fc46379e820934795810f1cde176479e802b08321f1c3e087f71076207c391807b00a63bdc1ad8529048612cc34382a51e8e1b843078636883300ac20281151bf6106420d846909da3b1c75bc041020e043c75b8e6ea0fb20ec3e08f1aa0e70fec1b9506b86aa0d641cf50218f62))) (q (q (ReplayFast.packedGroup 6 0x1b2c36f404d8b7a01323d2c06521211c5e1f5871681b71b3406d474180da090a258c59b2095056e21d84b08007000c0d6815a854717bc1038e8e82b73d041518ef70e82015c73784b31e8e3cec0ad86b10bd6000c3e38f3d0bc63d242fd880f103a1e941b8831f1d951f1e0ad843b14990a8e0ad8f3b1dee1d047a086b100ae39bc2598f470bd6003400082a30f8e10ec7638f3d0bc63d242fd84ef063e202c39f816a8547056c79d8ef70e821ffc001805f05460d147a58f410d62015c73783370486040c0c48ccd13e50a8e77b874100ae39bc25982a31e8d2e5e02f824b058208fa151c00308a23cf47a08433149a3cea14ec29d070a0a8a3a0cf4100063b2c3a0815b08763cf479d86b10bee057c2f18f4906620c7c35f8b30916f1be459a47f3826204123a4c55706fe1d243f948138876074a3ffc0031dee3c9402d815b0bde3cec3a08433172e1d3400147419e823bdc0ad8f3b0d621d0479282070bde0d047468e828e9b14441b247419e823bdc79d815b0d62000c030874d049639fc11f833705860b043ff84310a2216dc25a856b0a5619fc45b81af1d8e1d0420c85e31e791ffe3a680031e76114479e815b00060184125823f05863d1c2f58f410d62204a3e3c1af00051d367a08ef71e76056c358800300c21ffc218851118c233347a58345211a1ec43a687c6999b000c030843102b63cec33f8e7f1dd23cf47a0800302b617dc35f865d172a06bc2768ec698c3056c7a086b1173d1ffe0ad8f3b1e563d043588003013239fc19b87fe949b056c35880030bd6204e2588eca8fff0fec1b98c610c051fae01a81d28efb007c068477387ce40f23abc75706fe1d263ff87ae8e8b07a408247318f621df2394c46309351a1e10382ab1c85180669285fc896300d44ca905303a512ae34d8e90800736dc0ad8fa300050b2e09a810483a7101475f40f1805601ea001c0031e82074c7958db702b63cec35880f1009e015402980511e4a3bdc737852905823d2c12181a5211a1ec4395807d020e003c7328dfa81e312ac0d48f3b02b63d0435880031b6e17dc77b80f11e9612c4216806d1e4a097c1658a4d0cfe28da258c15b1e823cec35884ab0c06056c6db8f411dee1ac4001851103a63cac404880f102220e440e87f70e8a1dcc3f5872907ee151c03d807d1d763c942e180051d5a041c19b8e7f048606340e782f1095f076c10144ab9e763d046db815b0d62000c7638e690e561ec440981b10a523d2c2f686008803411c1fe4003800606a46db84011e4a01540ad85ef1e823cec3588ec7213239a2200c00300d63d046db8f3b02b61ac42fb843108be10040288e6f09663d1c2578ec702aa012401084ab014620446fd87f7001e1ca403e44af800601ac0e98f2b1b6e10040288e6f0582090c19b84b31e8e056c2fb843108be3d0479d86b10956203c40e87a506e20c7c2f18f4889570a3c0ad4401800636dc7b8815b08023d2c2f68f411e761ac4243c72b0f6212c2200c15b00063d046db8f3b0d62074c7958f431fea0b047a38e6f0bd6014484c8f7080073d046db8f3b02b63bdc0788f4b00061d22078c515090d000e0ad806d1b6e3bdc0298f411e761ac40e98f2b199e333484b8e6900f601f47638ead020e3c1400190950bd63d1c161824306b20d54835829308020bea001c80f103a1e9440488390e6236dc7a08f3b212e01f40838ef700a601ec7568003004639a4763815b0bee01b4218845f0d62074c7958ccf199a073c2558687095e427473f8243054a0b0417582f11cde034407880a703b63c0c25a44af8a061afa255c06d058612bc255824309f64272343cf05039e1fac3d2806d08621a1c835909d0802426a343c06d1cfe090c34382c105d616f406880a70969427619b835906aa0dc4149831101a2007c0c0509b839e139c0b8841f0a92008473085c3014e12d42df8202a1331cac3d888132129425e39587b11026056c7a08f3b0a031ac430144fb8a0213ea84ac5ff02b5121e34d8345090e42362f684b0a117081c1598230a0e713c420dc405083508ce103823287ef081c2f783f69feb0b0c7a14fc1821201e27a1c06906b6090a48fc00300f112c640985fe890f1ec4395874d1d75074e6db8f410962056c22382db0bee3cec13186b1090e3bdc2948f4b0bda074c73f8f2500aa3a420e9c15b1e76121c77b85291e9617b43588447066e074c839448782b6111c24387499f323c92243c0530a22056c2238e7f066e1d24763891f00fa01ec243802b1e79247e19b815b0d62247a3a4c0531cd21d2419f4e69804e01ea258c15b1b6e3d0422382db0bee3cec13186b11e86117c7e080491cd23bdc0358155096201540288f251cde08fc5cec0fd004112c60aa806b02b62e747a585ed09623a4479244b1809208fc01082a5013a03f42588e6f0e42043c7fa4b9d94823c945ce8f719ee201ea5cec15b0e561ca43d887f710261dec1478999173939a60ad86b1088e014c8458e691e49422e0ad84471f3139a673f806d066e12c448fce690e5112c6024807d00f6043c7568e6f014612c40108157123d3f060ad85f71e8236dc79d86b105b6098c2238ec7036201ac7e0805500a23c947378e7f047e0b3419b8f47051e203c40e87a520e53f06013815b00f61cac39487b10fee204c3bd87a7051e3d1c2598e6f13323c9473f8f59866e) (ReplayFast.packedGroup 6 0x40440d78ef102a200b47e78099028a3ea4085809f00ae213c22b9018909f1ac44288a4d109e1c12526c4331b6d117622e908c90a70e3414f445d805a3c7c0a881451f52042c04f80571f9e11747aa803d10a627ce030809a90a73f3c78f824704aa3dfc1b19019068217bc4f9445d805a02b4104820504f60c6c14e885308b72d241064145972e3af40d78ef1028a3dfc02f824b08ba10cc526814908b6026c7f6803d00723d547208205013e404473f8431033e3c7c7e7805706362012526d001202242a422e445b807e116c04d445d828a3dfc737901d0496017c0d78ef108ba390401c813b0136114422b8fed202240642f587b120d2202c848445d828a3dfc1258e7f066e017c0d78ef1172e3af404f802d08ba052422a84310136144401f803d033e3fb47aa8f1f080a081402b8151149a063a22ec1451efe39bc0d78ef1172e3af4800810d08ba114422b8fed202240647a387b088bb017c21885b7035a40942954145828a06b48589019215e404485681af1de2018422b845d08623fb42db84ed0a56137c524506b88a241aa858c5ef202242b40d78ef121623d547e786b102b642ce2f38feca16340447d3899b1f9d3e9e2f78ab110163e9a857d011215a06bc778825704a240647e78f550bde266c72b9090a15b42ac800814908662e5c75e8059035e3bc480890ad203217bc21d8fed00c200fc04d82511f9e3d544cd8767206608c415984a5203942b680890ab200205242198b971d7a016410381af1de2095c8568fed00c2026c01e80390bae3d54720901f0646027c84a8805806a10140a88805114542b6855900104ae0524030845ca1574044854c441086a406484cc5d91fd9425e030909aa11b06bc7784b97a11a095c80c8b971fda425c21b90a4a12f2e5c7f6908d04ae426480c4b97a11a09447aa82572032425c720802f1f9e092c7bf8b971de2178c0d5901f1e3e0c7402d8213206a0fda5cbd08d1f9e095c80c901104a23d545cb899b1562202c84890a7888242962539000a14341743b6508d8262017480881af1de2428480c845d1fda00d4846803d1eaa3f3c18d82130eda41744519094a11b04c402e809b0866423222ec03f08ba026a850d0a11f9d428e355815aa1432e5c80881af1de21ac40ad8fed00ba04c401f909f88a2026a846c13100ba423480c82572137115c04d508da11a2e5e2f78b96a11b425c84d908d2001426e098805d08aa426c04d509d8d623f3a84dc24b04a23d547bf8fcf0bde426c778899b1562202c35685fea13706ac8088f991e3d425e25390012136092c1288f7f1eaa17bc84e8fed086e425a84ed09d0882404284ec5ef1f9e17f4405880f156206444cd8ef10bc6407c72a81ab063a0dc41a08f1ea13700e4098805d0136426c2288feca137017401c8131013610cc84cd08f172f2e5c7bf5097806e17f4405906915622d0c541846904e63a8a84ac1ad1e3d42467e786b10bfd423e2f785fd10162024834903320221ec477881ab1f9e3c1478f508d9e963902835cfed20223af402c85ef1f9e1ac4763815b06823bc40d58f1e9dd317bc774449f80aa39a224cc4990aba127a20bc035082d0b361668242a0970b3411f41a1804206840824f4b908e20da146c28d1e9541263c1873ca07b0c2419550258ad612d2810d0530c053fd640585f89f470ab431a4f718b7e07aa7a5c0a504e13d2641b8f4788ea393a7a0c4731349393e72784c4882f13b420b4f3d8b1e172a79dc46309293cae1f5839e9e4b164436b4f0580b60fda781c7ad0e9d207e40f87b09def16342834ee98c0220ea765c58f09293b1e35882a29d7f1a9c2ff4837806220da756cf2d0a2a3cda748c5bf07d207aa40ec2a910393a3e847822c9d1b093c02f809a9d13248c0c5893a9d0f13b45c84e8388c6125a737c24b00be201a727c7d50f85390e1a09021146d37ee3b285569b6f20243014ccf8bbe1ca2666c5c103d531862da85ca964f119483c4a4d866a004a4f9c20710aa08cc389877a933311d45a149598e0a1efa423d0530bf920fe2fe8035101641a420d483b80b2266241cc5ef046120de23a89a490631a9c30148239e861af240ec0ef1d1208c2403c2c3047d201682e80128fff183c55947f780aa3a1a3fac3b120491a1e2f78686895717bc25547f180a226623f7c68f1c9d1fae3658958839306d40e441e1836e07820f3c1b703cd1b5636186d4841f0814107420d840a0832109c2050425072e0da81ca839b06d40e641c5836a07120e3c1b5038d10562028414882f101420b441d880a10723dec367209107960db81e483c706dc0f14235840e08d2116c207045908c61038230845f081c11746e58d8a1b923d8c43b0fd51d963de87648eb31ef43ac472b8f621caa389c7f70e251d2e3fb874a8fa7208c3e9473b90461cea3e5c8370f951e5e41b87968f5720fc3d5470f907e1c3a3e7c83f0f9d1eb642387ac82a7211c0a9479b908e1e6a3eac8310fa91cb641d872c8e0b20e438245d3900e174a3d7c8050ba5155e3fa85568f5b1fbc2ab47ab8fe2155a1bfc7af06fd1cf63d6837e8e1f1eac1bf41538e7a054a009c70f00251c1638280128e271c4c00947c780662c9a375c1bd0dd51b7636586dc82bb06fc0ae46e78d9a1b9a374c6cd0dd107660dd81d88db71b2c36d46d98d961b6236bc6cb0dad07ae0de81ea8dbf)) (q (ReplayFast.packedGroup 6 0xb46f484c700aa3dfc0288ebd00a63c7c0278155203212b47aa8319203a17ac6ca8d931f9e06841318e7f047e17f41f383530592202c408839f15623a9c541899b00fa09cc778810700823d820d0c02d1bd2131c0288ebd014601547bf80531e3e013c0aa9019095a3d5480e85eb02560b043a081a1008a01047f68ef10bfa395c5cb44c782aa406418c901d0bd600b47ce8de8895b0c640168de9095a3af4028807b203a055480c85eb1ee912b60948043094e12b42638fa905220354739859d214b179c24a44c7a03a055480c84a7200200b46f4811b125a10a449d9011023601f43928ea70faa20442638535051d42367ba80788e870acc41c4319805a37a4014802b21663d52173c5eb0bfa0afe4088ea700f905560168de9057e3ea40aa811b2002129c173415585ce00b46f484a72002055400080531e3e4044221807d0e4617648348fed094e40040168de92022110c03389990e86390477880a30631055617384a7200200b46f4908d02a9409613d82e482ab00b46f481551de2009c03a872320d217647f68743805a37a4013902482ab0b9c2539001005a37a4855874305ce129c8008067005a37a403c87210e4a40cc3c987d5214e39040518041214a00840aa8f1ea14f131423a9098a14b060c80e82bf1f523a047bf82e7094e400403380a300824294121823f0042092418681cf06c20e041c6829b098a11a406c47c1895a1f02740c5f31d01429602082bf1f520b9c15282e504e6073c0948e7285cf3af41738fcea14313143ea872485cf00b46f4874305cd425618e821285cf0afc7d4901d055a00b46f4810f00a20b9c01680751bd141ae2348b428e8b17cc012810920d50afe808802d1bd21d1484c802d1bd20afc7208025212a20bc0168de9057e39040128f1b0bae407a721c17d065d1fde23a813511f51dde0848e4320010afe0168de9057e1d0e01485db1ea90afe3a19095203a0afc7bf85f3094e3af42ed82b31eaa1ddc11842bf9f9e1d0c3fb9095005a37a4850807b0e4e064415f8e7f0bb61a3419b8f550bae0dc418e901ea14310cc30685db0d1a3d542eb8e7f203e0cdc84ec31d042625f64be8370a12b00b46f4805500a23dfc3d28ebca11f42840b547f7a03a09347bf85f3005a37a402a82531eaa1d0c3bb82310566390a3bbc02d1bd200a43bd8ea700f640443a2c43d21311d0e0168de92002423480e8743049a3dfc2f9802d1bd201541298f5500523f3c80090851d7a04ac051877700f61c8481989051e3e018c3a24777805a42546f44743a0021d0c7bf87a51d7a00b46f48111027e23fa3a1d01d005a37a402a85f30fee3af408882b304621ddc3bd87331d4e1d0a3fbd01d0be600b46f480551f9e04ac05190ab211e019c2278fed005601ec3fb8721054a40cc082890503d23c7a847d08f03d2028c0168de900ce17647f6802b020a425615287f6a11f08a47e78f1f06c60d0451b508d88864042842c5f300aa0444835c2b300f23924118502583a640427a3cfed005a37a421e90109c87129c75e4db7896e11d424c8a1c9a4b00bc13d8a82972f00d418d8212920b016c1a08232901b0c241f3836088b70b944068602828b1564295402d828a025c0164145828a292c22d8f55120a176c80c4b4982fa40b2482c45b1eaa404421d90b2883306540ae414588b63d54016901104aa40640a28441083105160a28fa9005a116c7aa8255203240447e786b1048e3dfc3018809206620ec482478f8f1e34944ca4905825e3af2440cab110a3202c2fe445b805a04bc22d90948ef3137c842445b805a04e475e8057040a082401681451f52390414e802f04f6027c0d78ef102a202547e7831b1102116a22ec03703a60c6c3e4870d042510660a39000805b06b4016437592fa0dd2016c1451f523c7c0168e410072117475e805700c2106480c84571d1a10c47bf851105523f3c1a0822d0ef20cd419f908c8833117475e9011028a3ea42fb84190bd640747e786b110a2129480084410226180c4978b490d76178c7f64851a0223f3c358843308a23fb45a48602883311748088419120a3dfc428843308a23fb42fe8b49901641a45a449058a220184482843088333c7c20c8f7f035e3bc44158fce920b10cc83544199e3e117475e80572022214421984511fda101404c8e7f066e1064846485180c200b47208039202210c404d82470b6e3f3c7aa852b09be24147e786b1007221442ff8fed0882109c246900096931ec48464851a13a265222ec02d1c8200e402e845d013621447bf843308a2115c7f6908f2031214602e802d1c8200e422e80a31cfe008411f83e7109f0c341b0445da0223f3c3578f1f08ba213c3d18ab110a23d52427cf55109e0cdc5a483412032093c7bf4b499eaa01740a285f704b60b3480e85eb0bf624164058ab110a3266c846484f86e20c6c846445d848e09547e78f7f2032016c2f783f70d6240cc4048995216500b678f9011005a3af422e88511692213c12382551f9e3dfc1b19019214e390a427cb49015a05147d48f55053a09ec483884f1fda3f3c0d78f551de20c6c48285e306612d260a28fa902324292526ca8320ca106a428c05d015a05147d4809b007e00f47f68f55053a09ec50d884f886a429222ec0ad08ba114422a8fed2002126423a893288bb05147d4811908aa4002016c45d1e3e) (q (ReplayFast.packedGroup 6 0x1dac3b7907718f1439623d8a1c98f33a9c626811521ca04dc3278c78a1cb43ec62649d3989a008c108876b0ede41dc75389a913a600fc60f811521ca43ee6b2847721f543962b985690ac215bc32790e4a1f702ec005807493a7313401185730ac206f424e8d4d08f629c44e98b4321f6023c60f50fb8ae615a42b0856f022a10e405d8d6501d243962538c7a956743ac1c38399053e15cc0df81bb0ac215bc0e08829008e12745598d4d189a327423d827f12c2287410e8a7f1903059c2838a9e956715842b981c1037e20a424e90eb007a0e1c1cc829f0c1e32048728bed156608fc61650f988f62a92872c27f14413206023803d038206fc4148023043a439413f8c811812045487c8ce30ddb0aac2f9805505ca1bb411850f9838206fc41482491a8a17ac87b85fd1066003a87bc4471a7d320613f81bb08f6332c538896114fe206415589a9168610740b38c8117ea092421f8c94a1cb183c01e81c1037e20a40118c3917da2acc6168249188a10fc2f590e50bfa30f440590691e812ace15585f300aa2acc11850e7a1ee439c62450f784f609fc66b50f5a1ea0ab41548cf6a1eb15cc2b485610ade31641558c7aa1e7338c1548c64a1e3392403c50efa1de11dc2398c38a1df30f423d8d3aa1db04cc08250eb837e43a60e08020a1cf09f461550e5838206fc4148c39004600f45f6843f0bfa204475390e38c9e129c61347eb8b2e0f0c3f550e18172072a86fc23704c124be29c853b125d43762ef85dd0a091ede3cf87b6a1b7169c36281b50afe1eaa1bcc26f05a90a262bf90d8850b0a241bc8284a1b30ec405981ca93df169c2d489eea1af0f2436d50af8b3e42ba862c3a505ba431280fc385070208e480f50d584720962869c55308d613d216bc67b0b721ba2169c2d7071a0b4a868c67b009943161338286968f08dc1b14b1f8d024312588cb47163e0dac5884b4786da0d9c5a350cf8b6a0fbc84950cd85e604b416a50cb8c9a0c9a864c4e302b9431e1de906ca18b067c1b050c38b721c42860c46720f142fe0568282a17b177483650bb8d9a1de285cc275064942de85882b8a16b16f438850b38cfa1ba2858c7630f1942be1e4906ca15b08e4010451b89ba14c428d50ab8cb61b6a11ec23d1ce142a62c880c5878e19c205fc0c5017d429e13582ef01f218e41f782d4a133085c19540bf817e008238fc71f0fb942461e3908f8b221b6a1a6c2290699412e3cf875ea05f13840ae501f81ea0b3a80ec7590fb9406614f85e1053140460ba832ea003085c1964fed87160cba7f5c06500413f3e26f85049f530e3414d4fa78aa2120a7bfc61913813dd6339818b069d3d5618187a89e3f3c7c23f4f4782ce073278fc7d30ea93bc626f85df0a093af611b82ce903702dc07382df03ce206c734c73b0ec1395e22b83649c83175c2ec8fea8c9f014432741d7808206040dd81d70ae937a6031902e9243046c03e42cd80ca0b3239ec0290e461c8455890331506084c41c83ab04ce1cf2417c029022a391c692400f801e01ea39ec5ef00aa20e439e823282ab1e2415c402d805a12cc0aa473d86060f5415c878b0e7912b62f785fc890f16d437443f7805620bc78d4373804e39a4722881285630194825413f8bde1ac44ca402d86e63f3c243802d1bd23af402882b11fda00ac77880790e4240cc3918ab120d212b47bf89211e3e0d041fb822d155640645a182a51f52407409f814b1c8211d480049218352395a1b9c3f31f9e121c0168de91d7a01441588fed00563bc403c872703221c8c8348e57095a3dfc0fe81a90402404478f8363068224841b9853b08353bc675e802d1bd2044484744879e8e0ac62439010855f00a42f780510e461c8455890331506084c3f8883904660c0c1d582af05621ea43bf8286890f3bc42438e411cae12b47bf802d1bd23af42238f75020e043c0888fa92002073c24680d704e60a447aa80291f4e2a0a7bacf75095a3dfc0168de91d7a014439090330bb240642f79090890f12b47bf8ebd005a37a42ec90190bde178c80f9011088e1a9424381a0a12308cc7e784ad1efe395c1a081a91e3d41c6013843d03a53bc62ec90189caf3af40168de900a23bc401390712002044403a872320d240442218e57005a37a477880271f9e3af402890712002044403a87231562266c2f38f54841b0c6c106508fa00241c62528154a03b0bf417d825304e62a0c7aa4fc19d4e01d272bc1d31fd912b62569019213200b46f48ebd1cae3ea4087805100563f0480f80750e4641a4808843d1e353f0625685d720313eee2de86e8895b3af472b84ac8eef010483844ad9f5200b46f484ad021e1ddc03e4f9d808a109a7bac02d00fa37a27b0cea71022180a739c79305c9395e0aa8e57203201b47dd4e5782aa3af40168de90eee395c0168de900a239cc7aa802900f539ce0168de90bce03c47f6477782aa00b46f487771caf111425290008eef1ddc7e7488187d61ba23bbcea710221404808415782ae1392263c5eb110234920d0c02500a23f020aad01103423a9c40884c7203a055480c85eb2121068626381a11c8200b46f48777001f003c03e4777898e00b46f481a11c82009403c81170eed365601285eb022e4232256c02d095a37a2263c02d1bd2055425690188343055480c802d1bd20684256c44720210c6684782128343) (ReplayFast.packedGroup 6 0x2ac40258d051e36177468e404b837e0704025802088bb1e546898d0f19fe002c48490eb007e00f401d8d05197e117464149098876177c682404b8096012465f899b1905209632c86da8f2b175400546ed89da293a005d0eb0016345c61986ed1a0a00fc600804b197e008c6878795088634242538c5d00a204245384795807e30040258cbf00461e5410846ed801630cc68b90eb00461bb41408cbf007a011c6008c831a1e10f483887c90e56003a376c5610ae6102c24e800b1866345c23d90eb070e0e6414f86ed008e320c20585610ade320468746ed8ac215cc205849d001630cc68b847b21d6008c1c38399053e1bb46008cbf08f608443b789a9168610f468746ed997e00ec64186ed063633fa376c387072a29fa20bc40b08661bb410a8b428177046423a89088017002c1c38399053e43ac4128d49082e306c01e90e70ac215cc24e8c49017612cc63a810b198a12946b08475152e10d46b84cc5811a115448484751ac132862538c748177002c8758417183600f466b838707320a7c4128d49189234943b590770046439c01d8c991b1632841c785610ade33146b084a712be31d415680bb0a0e10345394cc5811e36da650ca4d09da35c220bc00b070e0e6414f90eb104a352462480231942335c02384171afe10fc66284b31b1617ac7a58960998b002c1c38399053e43ac4128d49004631246508cd7008e105c6bf843f193231d402883731ae1105e6a48417195310f46b8441799521c8c8348c991a9206ec2b0856f1ae2141c20b84ed08ea35842298a990172264a650cd250ede3a9c007864f08723282412cc490046012c01f804921ce335c60d8c99104a32a66b8800f0c9e110c650cc7512c3129c6b048258e462ac41068d30811310cc03e400ba1d60e1c1cc829f0ae615840058825194209fc654803f093a0224046896108aa34ec87781191211258613f90f8811315bc2b0803f0076141c2b9849d007a328413f808908f62a5c54f8961192210d42528c8c92c306ec4b08387072a059c53fc32b14fd022601f827f094a34ec8778119011132a61c38399053e43ac00588251942129465440bb813e042c05d4ca9982209fc1c38399053e15cc2b485610936303423b85cb0b8a2a8a650c5730ac22fb401f803d0076127487384a521de30a461c85610ade3104640c50709da2a7a559c4ed17292096005882521d6008c0df81c1094a30f408d8ab3105230e487784391c9e2d0a559c825001643ac0118ab30ede3a9c25990fa9567439c5418c2a904b002c252882494e308447e0876e904b002c8758023104a11dc877804b000634943b78ea70966193c63448258ae6158424d811504fe01bc005838707320a7c48484b30299206669287958ede3a9c00746ed837625842b0856f190118767e88b4285d32064172c9a91685002e1cc82e9054a43ac0118387053e002c172861d0e5a09f4541876b102e1bb460f803f1a991bb6396827d07320e3c307861f0dda00fc4af90ee8ddb0e641c787948c3b0e1c1cc829f054a0b941c782d50ae61584205849d0c3a1bb43cacbed0232257c60646ed8ac215cc205849d007a439c3768c2a8c3b008c13e8a830ed6205c30e8c4d183e1bb623d808f14391876205860f0dda187a172c0230c3a1e545f6803d21ce30ac1728a830f232ac43c8479584fe0b943c888151562332c108872d8e5a012c01f8bfa8e5b302401e8cc68c3b15cc2b08c4d183e09fc01f849d1a9a11ec044400b87320e3c17482d5054a43ac011800b21ce1874541876b0f260b941cc838f0e59002e1cc838f05d20b54875800b0e5b046c08a895f1879002e02381c1037e20a4152802300161cb441287948e5b07040df88290e5a01e2005c1c1037e20a4005807d0e5b1c8c39290690f260b9413f8c39185241c4620400b80161cb43ca49d3894e35923cacc390872129c61e472d84fe0b943c8872d01761bb625390ee8c3b008c8738c2b022a0b943c887950e5a3a9c03a800b017611dc65442e9a1d60e1c1cc829f1566439c4e98a7121da18745fd811505d21bb465d42e9956629c430e90ed17f6045487590e70486331465087250f260fec1744ca18046003c08a8023086601d40299075194132a625380028c3b43b4538838707320a7c8758ab313a6183c87381c1037a08443b588170f26187c63c84770c3a303487e8bf08c3b43b41c38399053e43ac55989d30c1e439c108876b102e187c23b879318f218743b7811505ca0ba415590ff195244048774ca9822a439c875802322061d046548433089e131c6ae4ca99d4e10c40cf807500a632a2881c38707320a7c880c90b09a61bfc55b50ff838206f462c8ce721fb04dc08250ed94e20e1c1cc829f21d62acc4e990e717da183c615802315061dac40b861f1562202c3b78ea721da31142ec90e321dd43ee3278c26a1db17ac2fe8447188129c61c38399053e43ac55989d321ce29c4615803f0c1e008c541876b102e187c87790e5184e0ab40478a16a1cb07040de90ec94e315842b990eb007e12741c38399053e2acc4e9860f21ce07040de8a7104221dac40b87931996187c8778c7921da319263cc2ad02160b92538c03f038206f4663847b14e22874156808b020a315a044c0891211274e87385730ac2313466c89d318f2307c01f849d21ca353263cc9d3189a008c08a88f10422))))) (q (q (q (ReplayFast.packedGroup 6 0x79a3dcc1c1037a01743f9800a8f2b31b4846479180da08fa396c7830f71131e48688e8895306ec20bc1bd04050b962b98569096903be00780ef00ce2fc208cc27f08ee2a92077cc01001e01b45fe806b17da027c046804f180a0aa45fb83411d1d023604680bb01de042c0878bec81df003c0778067184d03be05d808d022a2fc4033800e81770184007408d801e30cc0338c5d02120184600404b894e3142007c00b001e43ac2ef808f070e0e6400790eb007a0a6405d808d009603bc01d80230376051c08c8c291912324413d8d25087623c44a6876f016a0b9208cc56f0ac200ec283803d023204bc13d8c41087613b40488a4882330e1c0dd8395143e25340b3832b143103be01d803d00de06ec2b0856f0e5a30ac63f814719a2141c2768a1f12a602cc47e40bb801e42843ca8d4501763114025800f011a12a4638810b0ac215bc0a381af1ada141c64a84ed126d02ee3ca8c45011a003c02580bb094e0e641c782d5047d02ee6c18399071e33bc16882ab21ca31c4085814711e5023600781bf038229fc0468c3d009603bc05d84c7056231a4085800f214234ec00585730ac2125c1cc8387037615bc14c881921d6287401d88e11436103450f85dd0a19023600781bf038202340478020811b012c20b85730ac2003c8508497011a04641cc81bf070e0704010803d05321e447a4803d037604bc4708a1a8f2310dc0978a20882f002c2b98561001e428424b85d5009602341cc81bf070e07046a284750062008401e803b0532334c64a827b082e2a5c21a8d6c811b002c04685d51889023602580ef0176131c158800f037e070453f90a1187210dc6138113037e0704010803b185230ac1c38395186e0cac18d8a2f011a23d2263c00f011e43aa05dc00f01de428402581bf03761e544818247098e02ec6158c45189a30e461b8037086e124440590691562106c109899b09ce0c44614803b030102ee025800f01de42843ca8903048e131c1c38399053215cc2b084970232091c8508573037e06ec2b481c1037a00840458093120e12d408282a50f2202ec21b9074898f30f469d8d651aba000c263843b1aad240e3ca85730ac2003c07790a1092e012c1cc81bf070e06ec0e08927120630f411f8021054a00f414c80031a4a253450e876b016a39ca481c00f037e070453f804b001e03bc3ca89270ae61584850849707320e1c1c7829921d600ec11f82a505aa240c08c879101f202ea3c8ccc71f821e446924903988a30e421b8902924f3f4440c90a1025e249c21b90e3988a41d613d8cd2924f428409781bf03820084011803b1206046413d847519a6393c4d24903988a313461485eb107e13b46204819987a09ec001412fa0ea30e2077c0ef14e203bc097800e81df2064077800f0096002c49389030baa315c83b8d250ede26a4850883721e541de63882a919dd315e65d82a918ad240e077804b124e04641c78399059e0e1c40c8299001e002c0df81c1214241dc01085d5120609ec663843719a5240e481808b142d42860df81c1007e008283bc0ef0096249c08c838f07320b3c1c388190532003c2b981bf037615840e0849700422384483808b144d249e077800f0096002c0df81c1185a309c010803f124e17547748c44924f30e42ea84371889241e49388e50172241a470c093011a238447d80b911e141d613d8cc69fa306fc0e08a7e81df003c0df81c101de29fe01e802081df03bc6738c3d001e012c1cc8387071e0a64001827b025e0b3c63482a9142e022c87540ef987a012c5388c69021603ba538c399071e07040de810509660b42077cce7187a003c0258399037e0e1c1c781c1059e31a41548021007a0a64001827b1205003e077800f009606fc0e0802100461e546228c171aba29fc414804919a6325413d8fd114e21c8c558820d1a593f462218d6c94ff012c00780ef0f2a305c6a281c1037e00840118c451aba11d421c8a7f1fa13d8621c8f60a04b172c20182029fa3428453846ed8a0e1bb27e0d025198d3d86692906513311cce2538c7081df012c0078795182e12942538c4518e2027c6c182ad00a2045401280ef0e661c943274d75922e249468ec2dd1215207602c881c98f340d4118479380520094615400f8f2612940074c6d98da10fc2228d3a98db303421b8c088f271e4c007c00f18da30342208c1098db111c2228d568f27003c0258d1d0f26111c6208d75094e3344636827b1a4a1e4463c47939a3a012c5f68c1f17f609ec692876b0f2631e42538bf09a3b003c0258399071e34745f68c1f094e2fc416a810b055a07040df8021037628ac48b8973043229e405c84cd15d136de05c89029a3b07040df882919ff10fc87b4cc5892235d222ec05118d9003e0078c4108ba20662f0800a88bb012c22e8819001e334240cc02510313206338866a94ff046c08a8c3c88bb3044007c04b037e070422e800f17da30244148bfb1a4a2ac440586ab0c05003e3558a7f001e30e253fc04b037e0704414800f185600a430188111d4e29fa007cf61004a003a53fd0e314e301f4007811b1879117602586ab08b92426194818088bb1174405860288bb06fc0e0906915621ec430188111d4e11745f68bf51a4a2fec023802088bb00ac03e800f0236438c61e404b801630cc3ca8d131a1e33fc22e8c01004a111c007872320d2) (ReplayFast.packedGroup 6 0xbc66b802b009e00540df81bb1ae201ec39190691562106c0e9821309ce32641888180812700ec6548c1a80770184017c0931afe00bc6a4803b087635c201dc7a5189214340178d4921d6012463a809f006210142b08573093a0e641c381bb0076306c084890711ca215c15080470446326448d816702c2106c0288958807743ac0178d490ac215cc3d2849d18920e641c381bb0ade00ec01e8d710a0e326415084ed13262e4405c8a98805f06fc0e0802f004101260458960805f1e9462481c1037e20a466b850d012635fc0458d61037600fc0248c1b1932204c21284a718ea1fdc0288109013e00bc10281a110b22394494872302c60aea409c03f18360e643d28387038206fc41482a10a1a31240498d7f011635840dd84a718ea042448387f7888e35c2286c50d0f4b022c6b08141012635fc0458d610dda35242528d8b21d6008c01c80411836326421f87a5102635c23d2c5eb108d1bb6022848d1cbd193e1cc83870376070406980d700860a6a286c00b058f022c0a58d608127022c6b086ed0126306c16382ca8127024c2868cf3011635842ec8d4907320e3c25384a518ea362c16c82b31952289a286c0930dda17646a483870ac20e542b787b90086010466b8c990bae363c199850d064613c451840938116358437685d91a9200ac3d28d170fee32640498cd71a622e5c3b78ea70c9e3282474c4a51b15238602180208fef06fc0e0804100411e960458d610bb2352401581bb037a050c1298cd71a621e943b789a911c20bd43fb8c990082397c265820291c317646a481bb0382238406847a5837607045418b9704e6326402080d08ddb022c6b084a718ea31243768c1b0212002c2b98399070e15842ec849d1a92176c150814b037632a448346ed80160e641c382c702923f4437682a109b2080417f46ed8ae615842ec849c859704f401c809a858f0e641c381bb0382095412b800f053604f401c80d0811707040df808b18921e9402282c700c20082163c08b18921e9402282c718ea0b2c66b8beb0366306c014811100a21ee467986ed00f20abc2ec8d7e8f7306fc0e0806d00411e961658cd71a9200dc25b85610ae612541638c75011631240dd81c10f4a041c3dc8c1b0872014403c873d0e4609cc83480d911c3010464c87f7a0e235c23dcc399070e06ec0e0803902760a6c06c47a5896e15842b984951a920b1c63a82cb19ae022c624842d1cbe09cc01c8c1b022210e4028873d806e17467238a82858f0b2c66b808b189212dc2b98561038206f42e88d17025610b413980670e7a04146a48495054a0b1c16080371cbe362c67980390be6306c02a8c7915051cf60458c49008a06fc0e0806700411746165808b189212dc1cc838705b60a6c094842d8ae606ec2b081c101ae034402284948597022c62481bf0382010c010804f05961cf4679808b1892010c25b8573037615840e0806100ce01ac60d8c75196604442168d49092a00ac06c82911a2e0aa403c8721206623a4116442d80d632cc0338c7500c2306c02782cb0e7a33cc0458c49096e0e641c781bd0f4a17441488d17059e0aa44e28a27085a28a40c58aaa8f4b31d40888cb305961cf467987a51afe17bc7258d308f4b32cc63a8cf307320e3c1ca844f04a6345c1678d3106ba0aa41a08ac685971bb403082ca8e7b01b416545d1808615cc0dd85610382429406c42cb81163124049c04321d5022e056808b18ea0b2c3d2809319e6019400582450f71024e16580931836045c0458c75096e15cc2b080ad093606fc0e085d11afe019c005882904a61fdc6a445d18126306c08b802500aa01e439190690596022c63a81bf038220dc6a4806710510b2e0498c1b004a045c0458beb0366335c2e88d7f088a0b2c67980551b2a01e4417873c8597022c63a80ad038206f4032800b05820b2a3dcc2c10f21174666b85d10bb235223d2c0930ddb238460d45d18126306c0128117011631d421c8f611332345c3e487a50e5633cc098c05500f1024e0458c75096e15cc2b080ad093601743dc800b058e0b040988d8b19e617446a484750dda35fc12b8d71086a426c6b885d11a9215842b7803b1932024c2838e868ddb17cc281c4371e95024e01d8c990ba235242b0856f01261bb46b8408b8a06306c0568399037e0e1c0e0806111e2022c010803d054123c62818c1b0ba2352423a810d0866115c6bf8e4f106d022e25b85730ac202b424d8503183617446a4847500c204340df838703760e542b781c1004200ec01e8c9919ae022c6bf85d71b1e0ccc286832309e22c82045c475086e291c04589068ba301848504503815a1744281806d001d140e06e84b70ae615a425a8d310ba200940df81bb11c223c412281a119ae1c8c8348ab10426266484a899b062235246c78c990092140c0c048f185861e422e8c8e10342392404f810d00a233cc2e88cb3004a12dc2b98561015a126c1c7839503421c8c3909069156203b41548d1711d23a6c6bf8d3106ba23c466b82530bb228e423a8d4891e3266484a8e4091d30d0469845d199e6009402888e103421c8c390906911d240cc11983370ba123a62f785f51afe364c3d0844f13323522470c4431ae1174602881bf037a01ac0d38529005a01fc6984077886601da076c2071f7e40cc118822d01da17440c28704903317bc84647f38b5e)) (q (ReplayFast.packedGroup 6 0x4bc03e8d6d0e4604e68349070825f046c08787331ab903660e98d6c8163013c6a2802b001606ec0e0808b00f21cf43918273012741a483580d88117041c08d802f1ab9013e00581bb0382011424980d91cbe09cc14b8cd3009e1ee4677404f8052041c02a85d08097002c0eb80b10106012c02781dd0f7201142528d3a809f020c058804b009e1ee40228d3b1a0a097408784a718c9013e04180b10096013c00585df19c6068402a8d0518ca043c03c8d0521ea024a027c00b011602b40d981bb03820054027806d00ce036472f8297020e177c663807917d2338c1578c64809702c4041800b03760704025812f002a013c0338139091e129401780d9020e09cc14b80790e7a32fc62b80928273342409c8ce6825f012c058812f03bb1294673805505b21294259813998d2043c87887f0825f012c20580b1010604e466e805521d601040978c828273068487a813900a2024c087807881271c847539033102220e4049413998b204e402a8686834301bc06e8a710272041c09685eb19ce01543ca404b8162020c3dc80410086077c17281dd021e06840258c8c83bb01bc1cc838f1a12129c16341a185ca041c3dc8043001606ec087813903ba17ac4058811107e41a45588ea709da068403d80d708ba09cc2538a8300050b9625984a51a12043c63441df81061ee402080b1057e077c6468491094a32720efc083057e02c4005807d0e4641a483981df094a17746b342d9894a34220efc7b9008601bc1cc838f03be0b1e16a82630f21077e06e81dd892204e62b985690ac215bc4e98c7a8163020c0ee81df008a010405881390966097415f8491193a03b43d88cc484bb0b9c6a64139808a02c40218041001604e46638c8918ca014403c87231562084c19185dd1aa104e60588043008203b409c82bf1562106c005860304ba31fc109864b0bba327a12ec6030d1a2ac420d84e7001641cc3d8825d04260c441c38561190235ea12ec5dd19b504be1b98d0e8163002c0dd81070236044462e84b31a3617ac2fe880b20d22ac409780b101ad077e04181dd03be0b643dc82c704b90b6600581bb0382041c08d80d101624194097425d84ba01e2163c00b092611a43918ea720d220444d284ad19c509760df81c1009e00820efc7b903ba020c0dd81c101b2397c139810703be2a0c3b78ea700f20154028812918b1077e72f8107001607040dd80d9052e1ee465d80551031077600581d7805600a42ef85e1198d06862348b43011504e6391807c825f11a424784931a12269468240b1801609cc14b8a83197d022e24784931a75020e046800f00de01b4033808304ba022c0a688fe811701bc007806d010609741c7806707320b3c027800b094a177c0458cef1976337461680b119c5022e007804f0116346c6c18cd9189a3534058c43f105d022e3c98e4d001e013c04680b10ef63a9c03c808b0566285c09c812f087e438a09ccd13087e3412058c5f31d0208c41598c5c8107003c036806f04c2020a049ccef092233da045cc71087e3192041c00f00ce023403780831a26022c68482e5088a024a045cc33001e019c62e806d19ba013c0458745094a346a045c43f0bce3412041c00f00ce01b4046806f010641dc87a808b0127019c21584a5029a23e2045d0f5088a129467382a918d1020e1c7800f00ce0e6403682cf1455020622984b480931c5483f403b82720204007402f891e397a005c02f01163584049803b1a92012466b8037005e10cc041807b0106068464c804919ae022c6b0802f1ae200ec6a48037040a10142198beb073a15cc0df81b3037615a42b781bd0e4641a4558841b1686084c54184e70b0213a418883ab0302075c00a8c49001609dc05b846f017202c415d8305094e31d416388df03ba06a465941dd83ba077c3a440838116020c6b041a18116358401784531afe35c401d8d4908660dcc041c0511941012601d8d49005e10cc0458d61010600f40238c1b1932114c6b88d7f0f620124076c7c90e5601f2024c083007a306c0218c490212012463a4083805e022c6b0808308a635fa041c02f01163584041809388aa306a041c03b1a9200bc21981bf0376070401580211ae2013c1b98c9900f61c8c834841b20c2139c4848d8e8077022c6b0844d005f00bc01d809280d70c8c18c403b805e1e940358d49010600ec60d80290bce335a041c06b1a9200bc0458d610106041c3768c490212204a041c1a1005e02140458d6100d6352404186ed1892027c3fb8cf3005e013c60d82d90e4220a407642d9805e013c03a408383421fdc679806b1a9200bc027808b1ac2020c60d82d91892027c0a58d17055203b440142d98bb2050c2f3825c834300bc409806b1a92022c6b081a1020e04243768c4883431fdc06e8cf3011635841cc838f0342211c47984a505b1211e0458d6110530acc47441a1858e03743fb8cf300d635240458d6107320e1c1c78d17059e0aa44798141053e179c8738a168127019c63a406b805e01b40d08d1719e600ec60d802b012600bc027808b1ac20e641c7806700d631d41678cb30552043c03c89110e420504076809f1891068601781a11027018460d41a1834233cc3fbc06d005d068601781a10f4b01ac659450d8a0e2aca0d0c183012635c40d08229005e013c1c783951a620d741a08a371d8e094c6bf41a18126) (ReplayFast.packedGroup 6 0xac433286ec88032a8c20b89271546100455987eb10ae39f45ae89bd15762f141e683a707fa411c215481b82be05f40e481c50b0a02cc5564401975210043a4c6230e9110065518417080226da20bce7d16ba0dac5ef4401877e249c5a58aa3175206ec08384171cfa0e9c5db881b08012fae1d38b5717660f34200c40103652ea64938bda95472ea4493894d11e62f6c4db83a7154641143da8be107f92a8e3f58961956e10ac5e148398b36165c55142cd92c20b3441c4ba9975226da5f4c0b5154d2ea61df892717b606ec5d48be196ae0dac5ec4ba9874e253447983fd0f6a2e768228b9183662eca5a5c6cd0d962f8258fce7d16b92ace73e8be095570ff422e83a712c92a8e1d388e5036610ac5514a99874e06ca54bc5850395256630586be924f2564367892694ff12ec2068480893b156c2b5849c94ef0a0c10483308333066420d477388f63eaa254c4a90ee5256636789590e0d28de06e8f7093530efc112865f06590d1e0db90290f0e0d1c3d448f18b5e23c24acc9a912b1289e33e8fba92b3041c53b82fb129a0ea44798a97107e2bf45ab8a05156e23d40db8267153229fc0ba8a370eba1e244ac867b144d28de1e086c30f021c3c3d28301146e2eca54cc3a90d861d3c822871d0f0e1ed40944a97820e29dc17d83f10b8220fc06d82cd14c6087c303825a94ff2adc3f889b693530fac2de90b3107d23d64d48afc819f033c47a4a77907e29dc0ba8a4c94ef28ac1f8883f149a05bc0bc8a7181fe2432526c2250cbe0cc2524c5bd212528de195859d041242fc0ec471b8e361d824c9c6130da903fe07f8992945f1bf457f4a2b820e080a514c3db03cd289e1ea80e703c20ad41a483411f1504060808b9c943b06fc185903a9437088c0bc83309433039c1ed8828942f43144f4c7830ea9274e06e812e938b26040d98b4a84e325c40d98ae681f703ec138423f80d208fa4d5c197083521662ca88589353039c5024999815a43124c9c0fb004125867a1824300ca04ba4accafd140a2d5c5e780e711d125361708afc859b0b34121806903d5249e73e870692370e4c1c2832c92230264131404787260e14137832f065a011c0b780208093012401a490d8b8224260d481ea868f0ad41a381e0920f40a40f348f58b3a07622b9c17d108d126e16888f505a910b62b08573085a126a481c3d1079a27a247cc2e105c629da479c3cf11e523d6032824091e70f3456748f181ce079a474c18b03c123964d581b31751238681583fc91bf202c558820e910316f43734859883e125242bc2e3156d211e20f850a8e930efc16d82e114c62bf410b8748907f1bf45ec48398b820fc462f482f82fe07623d2c6190f4920a62d681e6903f13243b8481b879e0f34581877316b920660c588138b5a0792401c17d0a151fde10f82628fe3162c86c47b987260a82321c64320051e9605b82868f2b0ae43c387b28f2702643c7c21704c51dbe2db84b48e9309ac14d474587b6206a3a1c5ef0f1d02ee22380ba8a97152c869473d886e3ba2399c43b103d0e66231839885cf1694173472185c2347238ac3eb163d1c2e1e090108ddb0efc800449f888e127a106c033041906e602a874282a706e40a9450d876214320eac5b303a90abe1e182ae83bf0ed40ef41dd8b1e0772058c06101611a66179901e8d1f10f48304035806a41ca300c60f0c69174672a868f0d361a647e2441b8b7e106a2b7c59f21ad15a603684308a1b162487044e98b1210048704493878605f4333832e891f08dc738446f8b6a220222ec3a505c60ff2215c58521b106ce2c481b288370fb408181ea873b14842184399999e125a1b9c1a51d210ce638581e48247079c7348122863312d42ae85ca85cf14b481f42e587ce3af216cc5c107e21ba2163c19707d20d72157c65b0db1097616882d501463faa0efc58b0395077623184cb0935075e33d86b883ab163c26585ca83a7019c25a41bb8c4e1b720d9c0b50395069e1f28b6680cf019c73241a195be2d9c170892c825f0fc46664129879a0b7413383fd06fe0ce415a40ef8082075472d877681b3015441c40bba0c21a9482a40b188aa0b2a049c59508c61de2031c3230425013e300823080970d04151404580c6069a01dc34300fe3fe433a402f809e012c0178c110126303460b8441180200ec5f880450f723ba45fe40459822303460b844101de15842b780450082302422f850d17e9024e00585d50126012c0178c1101de002c60b84a5183e17ac3dc85df008230248518bf48127012c017803b17e230440058bfd00b22ff460085df094a302460f80930baa305a049c43b0d0d00ee033803b14e2129c01d802f0096304407781bb181a1ee401180450082010c6048bf517f610d42768a4d083609cc3e180d70faa11a42e284c08077012c017812901dd00be01d80bb0016024c0178387037615a41c78561037a4092049c0150072003a017c13d005d022e01b8a82810715a41c790928097012c027c5d50015012e005804b0bbe33fc025800b0bbe351421e8d6c8097012c0d08cef00aa020c689804f1a8a00ac00581bb0382036400a808b016201e46698723052e024a06cc04b010606fc0e080d911c2334a06cc0830342012c6778d1300aa013c6a2802b025e01e439190690162010406c8c948343012c0418d13009e35143dc8041192a))) (q (q (ReplayFast.packedGroup 6 0x2cbc4b28b5b06060d9c1e68ca109d21ecc3da8bb5208a43642a687a904ce040c58042c784ce0f3c15a870f04520c041634cb3861a123a64fc1f114c626dc6028c9f18f532a6270830e993f327c6548b5706ce2e02654cb57156e0c0c1da87f10ea641143cb87b50c0e32346508c8916e532861e6845c993f2594383437f8e9e1d4c3d4879721710df63a787550f521e0c189c37d06260a0a1a6c66d069909d613a837e86a70d4c167420982be082264ec29f04ca1c3a64ccc570ad61dc2648c19f0b6e3bf23dbc7b70f7932360b390ca8f6f1edc1fe4c898cba1afa641c3ad0b0a059c0e4481987ae2062640c7530f2e0c921a7c18b0b5a0d3c82581e498ff416c1934c7b80ca2caa421c58b076a210c0ef4c798bca0a6a63ace151b8e042474b4c019c0a30047424bc588521362032c065178931c670b86ab1c3131b67548e2b02123752634c9e90db131962d783df03c91fce1ef87f298bf308c3688c1c98bb18645d941038b82040c20d84630c72013425a84c90f4130f61e683fc80cb30f403282f114c531662ed85d70661215e42b8b8098af107c8404c5184de4302626c101059e43048564c458ce61b9261ecbc500ca2ff61db8bfc986f09041674c33878642aa602c65317011e662ca8798945f28bc5804b038b3e19c256ac59b0ce12a8e0c189d2945f28bc56a490d89c615d247cc3e9121920e619585e5065d08260c1883880cb0824032820917010ffe47c83ff15a908260fb8208951f1c5c5674a078ec60dfa4f4c5e106591c5631590b6841308244db43ff85c20b7c547420987fe2bf410483c30e2a1fac36c86db0c26166c55b83b101660b7c1338c450eff27a41434209936e2a8c10445a384ce0a0a104c1b50e2a0ffc2d18b8515aa2a3c36183b30fe202cc16f82670e9e1d543c1828304120cc40bc816f0efe0cb41c081071809206e33e83608eff0c0418487a907aa2cea2d1c1f107fe2bf4616881b07ca0edc38a8c3704ce2c0c3bf830914ee281c07385a294ef30f4502481b95fa07c4619477f81660ec41ff874f0efe206c53b4b0381660ec41ff832d065e0824615881a9213307c5c047158e2a2f122ddc309121107ae2ca8494834b16ec0d281ea8e2b199438a45a387b640a43c381e70572168c5814c45876210ac472471583e230dc5028afd18662f6c62283090e2a26dc624c7f10e9e40a450c8bce988b0ffc61689b7187b0ecc36183db01ce099c3f8874f068e2d5a61bc3ff156d0b16162807a98670ffc5ed8bf1956e282450289b70fe21d3c8148bf0985b0b7c55b4c2b93d20a0a614c66d0d79210e3ac8842984f0f942014a0987b60f74504433b86761ea260fc9df17b9306e3378c0d89ba0ce62d68338980b08f41014a97874e2a5a5efce65002a398211ec1a917bd066e0cd823c980304246df43ff978a0efc53182f507fe2ff61f1840297f70f8c176840297ef0efc33286230db12fd605a81c697db0ed40d94ba9876a40e21ffcba907c21d041ff8ba907162fb45314bf191e22f725f6c3bf042e09640d7832a87ff0ffc5d44beb877e05d40674be186120d72421c8430da92f7e07f8f7097532ea45e2caa317012ea65d483bf0805017602e809b002e04125dbc62b216904760ef893502392ea65318aa305ea2e025aec6070d7d2d2e184867d06bd2c0e315909286a3412c1a84abb9c16370c0848e8a956710cc2ff4aad84c6096c02f824295470fcc0324a1b8ca6259633e82d8921b19fc484c1a506c120be2cc882e907f057c5514653907e2f6a20bce530ca50b362e083f105990a1606d890d0c56037415c42398d02317a032c2391752167c48480648473105c42b84170e922ea4032810712ca286c06b89df12121fac1578ab7136e196c2ae8613016625843aa8783050e0a141328209066205bc0bc810120f2008411c8a62943701945d4859b12112596484859713be0abc55b89b715fa184c0598a1712c124261e190ab13bd1d261d383a512c9105e20b87491751105e5d483c30d9601941e98aad0cb612c436d89b7176615641d381b30e9e411481488450f6a0ff44848a050b5e23c43f981e515fa0374135841716ae0d1453186e50dda0bac315838b05a9242650d8a63042e1bb4198838b061603fc4844aad93be0192551c0ad038927164c083a7138929c65f589b693bf1bdc5ec49d58cc205f419849bd8cda249e31586e48f730efc3dc832a907301bc0d8472d8c261b6211cc239010a175412f406580ca12a673e8bdc8803175435f42958cfa39ec36d406580ca0a545d482c98cb615ba14ac0651752196c1e18295137a2c0c07d8abb01660abc36d8613142e20e214acba900ca196c08382af052a05bc0bc820307e229c214ac5e1066103ee31182ae80cf197c10f833080cb03ec1e0817500ca0c2438585e5065501965ee8e7d15fa2f8447980fb02ea2ea40f683c10b3e076405690af0c260194164810705f6253407380671d0901965d480fb215e05d40f683c10b3e076414a829717c22bf44a68107140a039c7428e6500ca017412c8a628593277c4ea845d0e5a431207dc9271696100407d8ab317ba0c241e181070591105e08384a88593080c1f381bd032e0b1c1cf82c9025d03ee200892716962ea420b8bdd020e0c241e1820307d606f40cb839f01f604ba20bc40117522f7408382030612065c16380db025e) (ReplayFast.packedGroup 6 0x40c0ac878902aa2e041e3894d143623cc1c085c121261ba433683a116ae06ec0c184b3025d06ee1b387b682ab26dc3c48107040623e43c4815900ca06ec59583a704ca05541388753208a1f6c3da8ae70b121ddc1d386710efa165c57f8aef02ce192c4bb904106062a3c57a415585c20f3c13283a700ca19c42cb85ab208a1ed41fe879b124e05523cdc3a7079e0b8482287b507fa0db44b28bd884cb0e9c1328271208a1ed4517877d92ca23cc4a6877c84cb286c4c041bb98f62bf40ac88f90376019417088f3074e2d5c47287b30f6a1e1c3cd9045190609945e141bb91f2056408189650376194a4bbc3ad12ed1e7606e879c92ef25dc64149278cae2d7247cc78917011ef633d8efc84cb16541ea85c107e206f436680db05b218ac33687bd030604bc06e82b904ca0e7c654908891cb0d9c1fe478994c60564081841b87720bd461343ed87aa3d52187c6811df906961d68c8320b632320acca6311ca0564515415582aa2c643c48b1282ab06943c48154834b2e0c1b48b3a82b3040c4728159078e1c1a0acc103034a23941f681bd05d609ac38386cb073e0c3c14c821902b10c3e38389ab00ca0c3a0acc3ed08360564626430f837a0fb413586cb073e06ec083830f0033007c00c80d291cb0694081831587720a120d2ca6317ba26dc57e8315034a040c4728a0911e21d7482280650a462ecc0d983ad165523960d28a048b570eb464188e487ff16ac622431597ba31ec0d2810315fa041c47c8203136e0eb418a8a09140a23c45ce875c862b0bd41dc8403071a0ffc6418bc30b2a2f6c6418bc314122814478875d107a0eb4362858b03be40e418a80ad02be249c14f902d1327184c31f86d4862b20f41d6858b20720c5418f8992924f282450288f10ebe1e7c5ab8bcf06063dd21ffca090e9e40a41ff48f9820e249c10141a594c607c40d289088f831b2c2cb84df0f81069657e88f9034a040c4dc83c703760194595898185c226045ab48f983e22e020d2c1a517b9148e1e381ba8477411c64141a5820626e41e38825037608ec0f889bd1702065c1f48523034a23e474e89c507260c34127824901fe06c402082988477040c16d81f113720f1c0dd88251702065c11d852380ca2cac1d189b717662f0c5e781b50b1202d40d981670e9e1d543a9873b0fb62aaa11dce9d138a08ec2914aab832e1b141f485ab09ba1eb47b880dd024212ec2358b9b14e313e431f895893a7065c7b846458c8a400a18ac1b5075e41140ef9039015a0c5464e49c58cfe1af24dec94d170126e60f88706904b165c41249898c7e1b624bbc16718fd249e1dc82f50a99215e01c80d28f130d9c1b58b2c82ab0db45ac41038f120554493810310ae2e040328b2b12ee26061b38a7092ef019458989c5208a1ed44bb8b1e82071e240aa81031cfa1e14484497787a625da3c2c59b0f0925de555897186ce2d5a4b0c6590d71249e3c48107040626ac0aa479d832e04ba3c4c15502060ef41428a6282a705840a9428587c6419a0aacab7050a041c0aa82028f0b188432b86d684730fac11c454d87c2100a0aac54d02aa26da2a6cc2d15f905560328b2b02aa2bf2193c1670c960c9a0aac2850a9a0f942de90930c5623d40aa83db140915365ee8267050a28242a6875d07ff23c45024285850a2ada163c6590d7d0a1e32c86d682ab099c2a68154850b07c41ff8065020e0bec143828512ee25c44c482c706da0d9c4dc896513010b1e4c483cf04ce01944bb83ab19fa340422e87b30f6a1e1c3d483031302065c4e982c6850b0194595828515f91df61fe877786da0d9c57f8965159d15360599045124e153486c4285850e07c408382fb07fe0a141e78b80850b0b6433680db0c56099c05983b1036a0a1486c81c50a9a249c3c4879d0f6a0ae406e812f0306065c53b83fd206e2cea142c26707e21d3c3aa87870f060a14141877d06360c5c68087a8850f019459581f1020626dc57e80b3036a041c17d83ff04ce25844de859b0f0a1ddc1438c3506fa38123bbc96104ce02cc0da83ab21b207142a689270f6a1ddc53bc31b062a4124141477792c211745c04287816606d41d58065020e1d5482287830f6a0a1c14186130dae242432c87770efa059c18d845d16e51df67678c8506f91dde020877d0eed26f64b08267016606d41d5810701ae30d47028b9106fb0eac1be4961879e0f745c3478584ce02cc1d583ff0b361b7436d8613050e1e1438e89610cb22422493c3b1036a41143c0870f038a0c5c141410382062f6a424c3df0b5e0bc41f18237124e1d8c424840307060e141af89bd05a1040e08189b69377182c130492785e20f7c2d787f303ca03741a6c18304532c041724103956e040c53189bb045239f457e82df14ed08a65f88a050e0e2bf417883e308060e145ab822907ae1fc43a7884520522f742d787f303ca03741a2892705a908a63f8874f205220645e785b718f60c0c3a98797076a32345ee822903060f5c3cd90290fe603745e182cf069a3bf2114c3d70f3640a41a581e10452037416749bb82062ae44dd4b018726123a55cc717157239f457e4a2787d6289a55ccc49140926ee3f8874f0206298c5f88a0515fa1c1c1f3902905e2100c1c18385091e0b940c180dd03c61fcc2d6819f17a1040e64f8ab903e22e144dd87070ca60b8c1d881b500ca)) (q (ReplayFast.packedGroup 6 0x18142ea80ef0c3e07ac3868bf1148a1dac52f852f0da51c36386840d0d6618142ea85d90c0e050c077861f148a294c37f81d514c51dae33d87c88e1b176c30381eb0da7275452c41eb8c0e28cc302860714961b4c35985d90a1618142ea8607028603bc30f8a450e1a1dac51e836703d61b447d7843d035e37223b5c6070286291435986050baa176407787d90c3d1c363038143148a176435986050baa03bc30f870d06ce1f6451e470d8c0e050c52285d90baa1acc3868fb30ed6294a369c6b30c0a17542ec8607028603bc30f86d3148a296432687d9147a0d9c7d9876b8d66175430285d90c0e03bc30f81eb087a1daa3ecc67d0f931bcc535476b8d6618142ea85d90c0e050c077861f1b961bfc72b867b03aa1c1a369c6b30c0a17542ec8607028603bc30f86d314b107ae0f58fc28e1b3f347e28fb3086a10f423d8fbd1b9602c470e46d38c9a2914529840d17e23ecc297836714be19fc51e40efa15e0abc14389b90db21e1436b8591149625545198a591442294c531853902ce02e42068ee301de388230fc60714d108ee11d83fc8ad715ac2ae85048c232abc30c8baa82470f6c07385a9024510462c6850506eb158c2e5433d867a24b425c8932867b12fc25e8b9286771bc45e54279876e2a4c2014215842a10720f5c6d11f89050e30385d90baa176c30286b317a2050c0ea86b30c0a176c2ea85d90c0e2f440a18a6303d6296435985d50bb22f4430386050bb6050c5258b9d17e2104423483f30cda1a343788a6b0cfa19ec51e8a5f04f219343688f4f1f860dd4109427989ba16942be86c30baa176c8078d791ea23f14369870d0ed6205c19e84f70fb21eb419d861104f2187a19ec15f06363164519433b8fbe0b9c19e833a8e1b13745cb8213011613dc18182790fb21f7c3d4833d05cd07ae5258a63173a2fc423484e70b2a14142b581eb0de229ac5fa900f1ea200dc20e87c90e1a022c139827d17363e825fac6d11e9e3f0c01b909520ca10725cec5390a6629645ce8a5e828708045258a63028614cc52f867b0de229aa0a1ca5317ea29645f88a4b14c612e43788a6b07ca30b430c86d108f628847f98e39077213640a18402985b403c7a78fc3063a27545194bf594a6292c531840d0a722fc67f186d11fbd2f4630386b30baa2e445344bc58fc6171a5dac58f1ee6172a5cec5951f9d2e6e73e84cd05f12e461de86d8970f16348164b85975241ec0f24b838612390a5bcc62113012dce2bf88e696df170c2574b5d875a07225adc58917e9277e37c89de876b0e9c1da49b9878e26e2474c3d711d1018e019806281fb03f4628478d8052000a094c78d025113a61d884e896b3373c21b8ddc96770ec40e54b2f87020d821dac3b107690c2e0b7830a9407169c2d485a5140523be2d385a911dd28a60738a28965b159c2b884b4963f2de42968b7e95772aec58f8dad022a37b258fc10b021e36924e9c3e913a52a4e1c5838106591b7e2cf86de876b0ed4549482f878220ba58cc43f1fa52c4e2bf87f496030e9c0e54aff8af615e45b5430b89c60c2a4a8c9510a7e255a57ac27d04f638ba500c57d0af22de24fdcf0f1f8e0d247b149f78afe15ec2bc899e93a3274429a853b13ed27464fd852d140105560aa8202939317ac415494793a214344a340c7818e008220cc30907d60d72185c30b0831269e2be857f0af6269a4d7c57d0afe15e44d747738ee63ee24e3c9c9139a0dac4e34aef80c200f404d4ae78e5e0792567c6cd06123caa55cc17902de03fa4aec0b512b92aae2508778925f15f42bd8b6e925324bc49c853f125129de7ad83411e0d28be2d285169457320c504d07b103126f600e8015030126062cb86630dad0a1e2cb828686ff06d40b3837f190525de2cb86630db523d60b38c81190516ae3258976877701a449e4103846e03e4167406994c601a416d81030b5639f41dd89bc80d301a454781028f6f0f947dd406980d2040c0fb8c04873f3ed43518ff280d316ac73e80690f36040a034c39f14ee23d43db898116ae28247428e9306860d1473a8e5900d2090a504c5ab0f6e16f425986e68f6f29dc1cf85ab02060eec33e867b16ae019433687b687770eec613439f8b5639f41cf47b7941228ba1cfc39f14ee23d21cfcab914562aac032839f13021af4305825717022e6c3db8e991b5612942218e96957312cc5554a09940a062c5e7404594120112555c5ab110228ae1cf810705f6040c51583c5137128ae2d5867b130229dc5ab8bcf1456062c5024a2b873e26045ab866d00ca28aa547c3c9160529de0f68102945f2d5c515cb8117b60ea45c08b2b03770f340dd4a1b8bca178436c4a09803e007408247118b7a129438849b98c46195c36c4981944e16aa4b8c31d06363b5a10ec21d011e09624a6c303069f0f5c1a74949875a16147a34927836a06dc4a4437d832632ca0e6c1b506fa29dc0e640cf878a033a1ffc3d907fd23c6073812287bb0f7447848f9877a1532479c30312ed1dbe1de88248b5716ac60f876e8f6f25c459545ab820616ac3cdc6570add0d2e153834a8f13138c0ae83970ae91df613383ab0e1d1dde1d786d48edf0e7c5c045c1978a1dba065c0cb03b116ae383839f83ee040a138cbdb18ba2ada132c36711c105661e3839e8207056473e810282ab06b4097410394c61e24083820318f6) (q (ReplayFast.packedGroup 6 0x67c0fe81f70e82035c626407f833e01fa2e6cd2f1a4634dc05d8d2a8a0300ac7a0422f8a020afc1518001048a178468c822f0bf9140600082490a290afe1518001048a09240ad85e70a020afc28ac5e11b010afe0008249048a0a8c2f3815b0a02145408d85e11a660afc6c84515800209142f08d188a03140c3fb85008a07348c6a38d071aa6046c15fc6a7057e180a280c571096e157c30984950b9a00ac2398b430f8641a440b87d51016186c28186030a0234dc3588d7c8a03191c32485008a07345408d84c48a03157c2b6850516410a8e00082450492056c60c85e70bc2179410d822105463072174c8150c86186a151cc0718461a9c301880f0322202c8348c0b00da305441884eb1e36303c20a803108d22fbc2528c21181e300c31582a31eb2090a151c39b07220b5486680d4845f046c15f41c78d9a1a1209fcd530d4a350a095c759038d012e2fe88330261011602a84a5094e361463985f31d02043c3bd881d1d4e247a000c04b0bb6000435e85e512b21e82000c5db008a0004174804b0d9a179c6a384050bc2179410d8d811b0e04ac2948682825733c410383910d960e5c1af8d890bea0d0c33c86930c7a1cc45b28a890c2e174a03fcb1116722c5c1b48b68808b00040ad85db18310006174804b02b60e441cb85f704c2179c1518bff181617bc03f800100b22fcc09f835f184a1a6c1a185fb02b630942f7880b101241a4819882d045e0a9402285110cee18f42f28c22808b056c0958045181d04ae0ad8503134a2fbc234804380860a4409580d4827f056c36685290f421a0c21984a70bc21a3482b8c0f08e6307203fc15b0bde1b3409f8809206601fc1198c25066e140209fc15b027e3052151cb970bce0ba4025870d19ca01542f7851505452e4e2f08d4a85471b346aa85290f421a2c219833705451c365cb843f20422e5c2f2843f17263a9c408870d17352e4e2f28b93173733e43478cec972f1ab41744b9380aa03c2410c6b10d4e35f2174c82105d2176c69742e999c2012c0ad8c0700aa0ba469c85f5087e2e6c2fe42e98d9a1e8429484330d161a0c30383370d1a0a8c697404b82b60ba4129804b180e338469780550bde2e4c2f38d23172e17f25cdc055172f204475380f0972710fc410c5e71a4512ae23d8b4280970ba4129804b104212ac67880550cf21dd43bd8ea70bce351c202802b00f610e46af85f5040e17946c385e10c7a3604801860f094a361256dc4a718e512ae174804b10422b6c255844719d92b6e34d85ed104214567578678895717b434d85fb0a2a0154255451590223a9c404835719460d1428a8eba8fb3179c3ec482184a6056c60c8bff17f23ad481988090d3617bc2fd4545894a3082025c2e904a60e5c1c8835d02b61b340258c1917fe2fe461285ef1e0a40cc2f386851012302c34689951829012e0258cf11946014c2f385e519ca33e40788ced10421c8a078c43f01e1012e02a86cd0bce17942a28adb00962e4c345404b99723664353804a972717bc02a85670d9a15b429586850d1a012c2ff8ca7196e32bc410880a95b715146a38d87107700ac03d87231ade2086834868e8a8b15146a38743887a35ba2a2c447087e350a174c15b0bb609820adc3910d9a0e5c123825102b615140d6835d1042179c34285e10d1a1ffc25284a705d2318c6818ce11a56348c02c87428fff20ec6a184371ab50ba61748ced1a2232bc6bb8d730bde3c1415587fe85d310ec2208ca719ca341c6a58d4f1a7a016c30784a705d2319a410c1ad1042056a41dc43b088234f2410c43300c2159c2b6852b08611f662528d3c8e9b2af458282dd1711151612882551a2a091c678815b035a15146788d2f196210cc3ec84b30e991f666788d2f19620d041cb839106ba10cc1cd82cf0fb21d366c281af192e17cc3a6882a8fb3157c25285e71abe351c2f08f3b1b0211cc5644545855615120adc255048e09440ad8d15104240cc6978cf10fb206b465847d980b60d04740822d0a8b1f646c2415b904240cc128824702b61f244059069035a15142f7883b15b6016c4828e8118c612cc69a4adb98aa32bc2f385e10bca329c65a8cb71062129c6554545835a091c6518ce1072e0e441ae88210f92203c54e882d15b6179c67285e519f21a9c2a28cfb068a18f433b85158a2a33b22a2c6cd0d1614442a24adb8d9a17b42f38cfb19ca1794345868519f21444346854599da13ac2a245018a521a2a0add03307220e5c66f8d030bde3c14652850106be34841a18d031a421a6c688815b1a0e11445a2415b82b606ac6434501a066340c280880b20d23c146528d110f42179c22a85e10bca341c6868d191062347a410c25104aa20244108d151a0614062808d10904320243df82470f922082418c4eb08e61052410c255048e33c4128839b0722157c2b685e71a8e17842f2821b1ade14146c08d8709d63c6c20a803108d211cc6238d5f1d4611541678c7305522b6a3ecc2a9096631ca3e4c7c9095a33823e4c5e50bfa17bc4188cf880bf017c01e824701351dae2f18b868e1b17bc2ff404f8bde013a1a9c39306a51b4e077860c8d670f0c2c890aa872b0f943744137872a0e3c1ae4045826e07a4022461f89de28c2174c2ad0be608c44108fa283d711ec01882e91995050e18e8fda81df181c3028a4b0d66176c2ec86070286) (ReplayFast.packedGroup 6 0x11d45d541198bca09fc3528248817b157c2b685e50a09011628a8007806a01f40038045017a351c2f28d871ade20c43e2905d035a06bc6588c971a5e0c7c45140bd817a353c2f28d5300fa00042af856d1a86141408c8ce51a463e6465381ab1a460e241cb8c8b10720c7c30f41198bca04fc01a80010f2239bc15882a51a0e319c0898d07007a01f40008389072e116c1398227035e0cba076c80701b30b0459640bd806a11cc03fc5e5006a12dc05880010ace157c365856d14ae14142e586bf149e294452a86470a7635f2022c0450069001e01a8007008b302c23984b7016200045294007806a12dc058807d000200f403f8007057e0b6c030862b07360e441cb856d008a02ec16a8c670f223ba467240bb824e028c730802102da06b40ae404585b6184c1cd8389053e046461d400780fe17ac01a860f096e02c403e80010bca01140038d53027e0a3c4058809102a200405d8c67008630ec23b86d10c3502ee31a82a505661e44672400780fa00d425b80b10bca011403f85eb000e02f440580bb0bfd02f603e8035000e02f4239803d096e02c40008397102a41a431b883704e6313c113813b029102f60968830800f15b42af8505006a11cc20285eb0c1e12dc058807d0d9635f4003841511722ebc3df90692062202c32085fe800f11cc20285eb0c1e01f469586a7051e202c83482e9000e3d02022c55f0ada341c68f8473008a344203fc5e51b0e00d46a38473096e02c42af86cb0ada35bc28284eb0da22eba022c50509d62eaa01ac03500fe01142ed80d918310116022807f0bb6351c2ed807d017a33c402a8d6f07ee17946c340bd8bb601f40008791058217946398d8700a220ea022c5db00fe00d403e800107360e440768d15008a33c203fc07f017a1f646a740bd80fe00d405e80d90a89013e02a804e817b01fc01a84a500fa179469a8d771b2e1a3c358902081771a943588d3680ff00d42f5807f01b202f46838c031a2202ec2f28d1e817b00d406c85eb017a04c48348133027a01f42fe88111d4e051c2f28d52828f01f4117807d00562d0c23480f100a21794627804318f904ce01a813d0bd6036405e813120d200040998d230d1e34aa099c63f0bee1b2c35386d10d7e29b2098c5eb00fa214205ec07d180e02f440585f90d62305205ecc0b027a184c03e800120d202f41178bef052239e42f28c150622308c35884eb18be1952096d0690d4a202c14740d98002051a03fc035027a184c00080d9007a018422a8aef026601fc21840d9806a0b6c2f5807d00020e6c1c8812d181617f4404903301b203b467240d985560362096c035027a01f40f5800109222024400812d02620a941558791185d04c62f58601027904b603e84911012200401a85eb027a183c000812d0c6a0a94155879117fd04b6000807d006a04f4248802b0c562044753812d11fe043c40488010bd6183c16d839b072218d4253895f05560a8a096c2db07360e44083812d026201e416a805105471e4462d42259c8a04c209ec5db0a2a129409e414788aa051c577413d972604f42f08d8c827b01f400085eb149611542f08d73183a02ec09e40ed92be1e4201ac2a3095608942ed8d5f0bca35a424a8d3d00fa0004301880b102241a47538035191e15c42f785ed19d235ac5208cab01da06bc60745719ad234f483484050abe1b2c2b68d5b0a0a3c6c2758007082a297451886150c8912ae00085e50bc2358c0588d691a7a157c365856d1ab614142758a4f143e186452e4049806a012483485cf1fe912563528d5a857f11cc52942a38bc2358a13fc5e11ae509262f08d90845f00c4255422180f21c8c834868f1ae5056e23985e11935052638580d6827b17946c840d597421bcc5b340b18ae2157c2f0849480fb10cc000807d027a0354577815b0162052411040b1886604f406a8001007a0184577839b0ae208bc058813320f20084124830b06c90926000839b0712089c2f0829e845f01f40ad82218bce1ffa0adc5db02b504f609e85db00fa056e2f38d46827b01f422385e71a85035603e85e7181501f603e843b087e102c21987ff01aa018460a40d581aa00f460a40d58862129c2f08c1500ff00041cd857107122bbc058814920f20a7c010830b044d01f62ed843300020e6c1c483910e86306457785e11b0201f42528133027a05246c28c73188e34544af829f04fe0ab453c407d9abe10d46b7400182b60004124807d0bce01fc06a87431831035621f843b182901fe6058d47088e350a03ec22f0bce01fc1518001048a09242f085e50436088406a807c81db014c07840d581aa34546af810f15b50356083802b0ae2157c0768115021e0afc24a8c3f01aa31aa15fc5cd057e129c63145cd894e31f215fc02b0d4e180c405906916861a3c2348c4301aa31ba076cd031a3e1a9c3018d1120fa202a03ec00104920a8c2f2822f00fa00ac6c38d6f01da3c6a03ec02b00fa34dc69586a520423c6a03ec07d1d4e20444108602845f179c03f82a3000209141248d3d1a46351c68385e51aa61a9c30188111d4e01f408784a718cd01fe2f282a300020914124815b057e08bc2f3821b0442087c03f85cd0bfa202c40890691d4e14044908d068b9b34546a38cb1023600ac23980530c3901fe25b806d0ae2184c2af849507360e4422f87a108621aec2e6807f032a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3752322c8b90c8a237246fc201116119162da857703f221dc2c48645118122e62c586fd10d707e4100886a90a30f0c32d8294907f0c2441c413b861204ea41dc40708121eaa41bca9317c109ee57a827a85cb0bac17248338b2220c62ef85e30dad20b62d385a913f920862c487f4882f0e2c82743238646105c109481d9c0e383c2398e0880d713bc019806a8ed31da4031473d87461cf240dc0b9142e143240bd0290ba520561de8ad4901f054402b87048ee30c34864406b82a201aa2b2c5650ac61dc441f8c56901303bc64446df8b2e201a1e4c3c90dbd201e2eb85d50dad200e0a88345031d0c3e2dc830e8fff19fc648427b84f63822255c52d0955183e1eb860e83c7059c0f1435387160d4a187c19f061d040e1f3810280ff163403f47f78b1a143a3ecc3b917f51f262c68fce8f8b17f44c147bb800233223d2c00119a90dfe0008cc286ef0ec41bf41cd876207321a3c3d5068d04a63dd812882070bcc08141bb874606ea189c37706250ece1d987a4865f025c19747c38dea29aa3dfc3bd0ce11ef60bb80ce8e8b0b7c34347438cda1eda0acc6cb02b11cf61e8826510311cbe05a86868e530b8434347238b521d12386c3ad03651c2e5f48a988d2702b4343c5d301ce1c6a342c4dd02d909de0da87b30f6a1ea48228277167519de16e83fc8c1f062c307466785ba13a2323c3cf09d1140e53b8f848a03191c28185011e01140e1a485031ead191e7c585031e110d3e339834e834b0c0c0d2464589aa172a321c18318c919060cf8e9c8c6f16e43de4635863625f44cd461f87020d7230ec3671299186e1b388f28433023c10c82588c2f199c5a442ab9cfe0aaa30ac01b002a034a307c531183503b607685e713a915c636185830f5515b659e86ff0dfa2d5c5af85fd13062cf42b88b5513d607fc491860f143215b2307c75d208a2a640ea8b4c8ae316d433d8395167a17f44c182d913d60e9c16b83ef15a20f2c2b881ff1246039c2fe898303aa17e45a68183036641ec0f04601899a1ca22ffc6ff16c117f60fc8b5703ee2cf437f8a8f16c117ee073818303c117e62d9852b094a156c2e545d38b5228a22e6c0b30efe0a222b8c5b90dcd15b673e8ad08acf1644287c4cf0a1d157e2c8854b850e1964778415b82b607222a2c3c30db505b62c2816702d914563798b628a0b291453586f314d1140e1a283411eb9140678483431df113de04880870041134605180411bd113165318a450dfe29a2256c3c30cb631a2022c67d08dd00960288025008912ae26e85a50a3112562d48ae70b8d12463448acf0d05116e2dc867b0dcd105601f842687ef1df43da41418282035a1cdc6bd147d0a7e14f829b014626c2063c393070a0caa060c0c1018d0e5e1cb839b1c5611cc710439b88ee11ec7e943979fe238d423a8fde865f134422f42e981ba241a16ac7db0fa10afe2da86e685630fac849428f87ca0a3a155c3e305da414213dc28104f63e5a151c54b0f5909e632d827885232f140e5428f877a100a058c2ed016109fe1db8402849314b4117cbc51905089e0c58c0c844b1f4c3fe422187e20b5a10ac72f0b8d07ae1ed88f083c71614325904082db320c0add01d09ed05260f2907b1905051e1f282d6827f0edc096413d8b3630ca09dc3c3065d04ce18483eb103504c618183690cde0d3a096c309065d046e10b8330823303740f140ed8cc2200a06cc3eb169502f671c84f116b502ee2c88c6081630f8c629407f8b62172a03ec1ad1e2d01e613e808a80eb0dac1b388df0bf5015601b8214809f0c241df909880970bdc10b829c809302d478f4045821201d2021cbcb17921bcc5ba403d94d61bc45344035927e001e25e8bb88003179c0008035096e00f43c8806d01da000402285db000e01bc01a84b7016201f4021847300f1010e01a85e50bb6001c03e8502807b01142ed8007006a01f401e80430092341c6728ee900aa319c34384b31a9d012601a804500fa001c2ed803d0092010e6a38d1519e200ac239811b044a2d0a01ec0450bb6001c01a807d007a351c015847316861f0c3ea84c50bb6001c01a84b70162044408b8c730086311a01ec045000e00d425b80b100fa1b340258ce5095a013c40482a5206600f423b8c3b0086319c0dc863b1a9d01e622f8a46809701f40038045006a0126280906910161f22022c5db000e00d425b80b100fa00f42f08d4b1b0200ac23a8c4b0bca36440228cf50bde01540248d19008631dc08880791d4e204475f8d32809317bc08d804a808b17840228d8d0bca36440038d4b005600d403e800100da201c1588d1918ee046c0288220808b1784003803500020e6c1c8862b008a33d43c880491a320b5408d80f911fd01262f08035008a33d400087910c5612dc06c40458bc200d401e8d4b08ea312c2ed8d81000e00ac25b80b100fa0154842868718ee010c68c403d800e01bc2ed8035096e117c01a84b7016201f40008a46800f176c0038045007a178460e403d806a12dc058807d00020e5c2b6803d00c22e4c08c85e10bca364405e8c4b017631dc03f8d1902261cf467a8791054a0124113827308b5012603e8311009206bc64d407f9726178405e8c4b0bca364408c803d006a12dc058807d000204ec148822701ae01fc18881750092056a05ecb930bc235cc2f28d9109d602f401a84b70162) (ReplayFast.packedGroup 6 0x11f23e8c3bf13a62ae441f47ab8f562f3c0f8847d127607dc03489b30f5e27fc2d48af7156a28a43e6d07b05111ebe20d8a5e8f57155c5bd479f832e04ca3cac795016e02d44b14795954202cc4d04777816a199a210c4211e750026004880e858b002416240138012004a382c0090e091d6600487ae8e6b0024801471380121c4a15dc00905751c6e3798bd68e231bf45e9459f816a167a34fc1dd0bbe1d6a2c1c5830c9a1dda1d9c2df04ce0eca333caa703bd191638d87f28b3f039c09087350e6e40a43e78fa71451161e1e68acc8acb0b841e782670f2a11722abc6ff16f9147e1768bfc89e712f45d8447d8de22f5a204c125055a047a203c5d301ce0f6c13387610f162edc15c44058de22f521a5c61310350b563ae875f0e1e1e7c1a5414d812a0532004c5570012160432240098f5600242cf853b118900262ab851f0c8a0ef44bb8405118e00245c88665109a227a004c6450aae0ef44bb851f080a231c2c380090c46178431085dd111222fc05c82d502be059c198889e880b19142ab83bd12ee161c00487ab0afe101420484070dea23642b288c50cce2e4430985d50bbe11f43e887db09e61a7c3888fd48ccf19142ab83bd12ee2314332884d113919163d5859f0df6235a2cfc51f11a9161e2ab87ab0c8a15962ab851f0f56235445e86fb102a235a2abc51f0cce1eaa28fc51f0b3e1f342ab88dd0d8600243d5857f036a102420381fd10ce161c44687f10aca1d3a2c3c0090f5615fc0da8409080e07c43ec887f0fca22622abc7cd0f56147c2cf80090812101c37890db0aae1d743ac81fd0b0e0a2444581f10fb221f42e988968acb15943d647cd8a3e1f343ac88d90aaf00243d5857f036a102420386c50b4e155a3e6c59f0ede231428f87cd11b115962d485648f9b0024641859f0f5615fc0da84050812101c36285a70f5a1f3444e82af1866184c2cd88bd08fa191625e81fd10c1167e28f86450f56167c45947b787ca16f440486e88a3f1f8432288af028e23343db866d0a3e07c443d451f8f561694204851e8f6f19143db88ae8fc3289c45246458f561be446c8645101a19ec3f0876511391f8632287ab0dfe1be441d884d0a7210a445a46458f561bfc46b88590f561be40048409119a231446c85a50a5a213444e8c3310a2166c45288bd0c8a21ec16c866d145e1f844dc90450a1a221a426c7ab0012320c0b387530fb6213242cc80d10ab20244b0483b91b20b5c1c088d7104a231240fc4cd03a11d9632d86b88b57118c40f456b86060da42d5437b8b2a0dea004c0090ad620ec4384709811e0df404280208993132442c456b8ad621ca2b9c6610ae5147e0c588190e12147a2cfc6f9115d15ae3b288d70f36167c3df86668793175c2ea83c8892f107c26b856b092d213620284090af213d241dc06903ea2172340c59f0f7d16ee1f886810b75203646b80090dfe234a3f2c5a91bf6174a375c3f10dd51eae00488d28ecb07dc37f88ae8ccf22bc38088d48b0f219437888668b03165c3df42d5880a1024203858108fe0b5427a400984020024457456583e221fa283c3c309090dee231877909be07040df842f0093420c01084250a0d002600481d51179002600488b503f221cc1bd84bb009114661b58666802b109c00a843088df16442e5416d8c9605b2004c00903e621ea024c405080e2a642c480488013159c004437b83fe2182008c5af0dc900261bd851903fe07e400480110b6a1b0c0db8409080e11bc3d687ab0e9e1d742b2886117da28a40ea8e7d112115964268a2910d218e4867446f8aee162c2c385cb09aa21b2008c37b0a3200240fc81ff0aca1bcc36181b70812101c43388790b161eb43a78bed03aa230a004c5af0b5a002421488d0801316b40ff85650866170c3b2868d0a8e1fb43958433002200240ea8e7d08de10a442d88bb112602d407382e100f604723b2c6fd11a9159610088ae8a3307fc0fc820110ca21dc45883a70a3223740ea8e7d1182225c0d9874f2052286421488ce8a3306dc20484070d8a16bc3f285570eb22a640ea88c088df07e4237437b86f610a4466446f885221ba1bdc46f0b5a06dc0ff81f904021464822837b0aee15942c5858710d621b426a86f318c221e22b2c57710ca21dc4588a990b0a0e9c46088c909aa15942e5437ba08a101420484070f561b0c1bd8d4110ca21dc0e5844d08a2356408b8c128a3308040ff85ad08121d743f088190a32145c0c1866d0eca22a442a88a11452223c02686f311551d963ae87650fcb15dc287476583fe1d944328a29112e2d1c4424765808a07e40ff81b70812101c36185570eb21af430587650362057c5d4886b0de621e23b2c091212d11be2d681b70812101c23788db0d861d94453883b0eba1f8428c8517030619b43f285570eb207fc0fc886310ea28a45f68ba903be225445f815f015a203426a8c99113e320c46347e58fca236a41dc8db0d8606dc41d87e58b1607e443a47658b5a1916204818b0a321f943b2881888df1024237866f07ae062c19c446f88de22a410086fd114111be23786ef0dee237a237c5ad036e1024203864511721b0c3d587e10a2e19b410086fd08de22ca45cc64511ba16b420481ff03f208044328877116222e428b866d08dd22e61e881b7080a1f843f2904510761d945808d4103ce0434084844d08a2)) (q (ReplayFast.packedGroup 6 0x29a2017c02f011a184c32747718af615e45d645e98726057472e4007897a001c37a8bbc84db09b483c42398b6e129411c42598e820962130c21b0bd1068e0d1877084b309842ed825881a7024c1dc8bfb1372034c312c809112116865de8b35141e2c244e185d320f61c32069c09307722264201838d01a6228435f862518f1090e5d086f11745034e04983b91132100c1c8838f071a170c449854d028e168401e90190c2a090c10c80d308ce149444844f189e23e8244cc9b9113122860778890913f197435c489d8de22eea44cc093028e0bd401e433b86762f2244bc1f10125033631280cc855712cc15542158b5208542e94895960e1bc4584489383ee024a448c6b90bae1af2446c4bd15d1221e25e8a5290fb0ebc1d6898e845f15fc29c822e85fb111c21d8dcc8127024c17e8869924a0dce380893e85fb024c4dc8265924a1bfc4a0409384ca148c04981a7912205ce38086ff17c5033e44680c38df21bfc5f3409384ca148c17e888d0d9a088416b845b071e030c2148093135e21f40d340c388c616dc2ce80cf109a05cc21784b301850bf613285230df21bfc5f387170442434416b8b61141a2c1c1e582e10ba621ec8148b330f660e8c472426586e6099417e85fd11210bf613283730f562234868867b05ae0e041c6865d0d6a181c2ea85db05fa0a6a132c3730e021bfc1328be30bfb0f1c4bb42658dfe1be41b987ab17ce088413285fd110d09961108265110d0dce1b9886911262fdc448489390d20dcc44980fb1119224e43d886986e621a444587171122224c58d8b8916ea262c2b58b3c91270f14581489197121bec5c5486986e621a44dc888d971a1bc45c5486990d20dcc57f885b034f39f416b888d0852069a446cb7513da21fc29c85a9042921a61b988691116036c25986ea90d30dcc42d81ed15fe22342d38b1b16ea262c43490450ff6171c29c888f88522d9a446c2211719222e5c686f517110dce38086f90dfe0dcc44785fd111a221c44545fd8dfe1c042fe8be30adf19942b745fd8dfe1be443d85fc911f223c5fb8be2911f0884445c0fb17cd17f61648be686e71bfc37c870106e617f4445888d9772001c50589bf17ca02d473e87291609222e4fb8887166a2f2c5078bbd1386320c2d484bd208a1fec2e38539111310a45d148879cfa26e44e08b071776283417083468bfb0dcc37c8701110e2cc45058be507460f4438b8e7d0bfa2184582836711c2174a443c3730dfe1be413289b917cd099638b8e7d05ae17f41e58a8f160e2ccc50682e10ba60e8c13243738dfe1be438081ed03320dcc38b822116be2f1c5988be3137e2216311861b078e26221b9cb3517962ef44e18b090746320c25e80b505c20f3c3aa90450e761ed409083fd01ba0d9c1b98b6290ff2b5c2e989ec8c2f165c30b487d897e2d9a066c3bf019921ee2db867b0dd20e2c4d4487981de1afa3c9c60b0f2521de170897290eb12f44d148738b3641ba438c57d0afe263a437c57f0af2261a436c5e7053913c676a84f11f1d21ae311906c90d31c345ae816716d521360df890c834b0d9c0d240c3909a030c01048679ed60d047da48658e82097c17e48638a762bc2430c2e11609217637f8bba90b712f45b641458ab60512426c84d004112c632d84b090b32bc429d8b04909b3974593483f85d6085c04290d4901f0674407483b977e2e942068bcc901f0654010480d92821bec49f47af941a1bec505471b941e1bc450645878b0e284c37d8a148b0f1bc437a8a108a9f250c378894084f309e42a787af082509e61348413077a2fec49d84130e3609a4291880d136627fc3b7858717822bdc16d8a5f0ba61d748228c831652085c13c480d83e2104a38dc1f70825153e5e986f517ad104e20981d50e35104e5be871b04d224ec2a78e7d17ae2ec420986f717a5104e73e8bd707a616443598b2903f226cc54c874f208a40a43da81f313fe31940c1880d1372104a406c3a307fa0d9c52f8b550fcb123c3f0c3830ce11eae1e388248a9f2df438d82691276153c5d88af7079e07e44d983a715321d3c82290290f6a0ff43d58bd306da141c59447ab8d662ca41b38b5503e601144ff83dd17ad08962bd8539081a171c11284808e3724ec034871b0e211cbe10587588e3709a449d871b1cfa153c5be870113662bdc5e983a713722ad41448267208a173451387b50c262d5465082af06ce2ca238dc26916fa1c043cd8bd2866b063c19a80128e232df437c8bd68b0f2bdc4d98bb1068e27fa23ecb7d0e022f4a134c26917a9104e2c38ab484d311f410082691276153c209447d979e24ec209847d0fc2199e57b82df156911f65e784130cce0ee416d8c2708f9199e2ab8bce8b0f0b8c5be454f95ee0b845be4413823a2f521d9c3ad03950d1e25e872e823b1eac100811d04d339f413442c581ba0c6208ec11d04d31c6c5be411d8fca1eac49d8b7d0e2226cc0ea804516aa161c57b83a917622fb43aa90450f061ed41d983fd156a0d9c5948a5f042e27545e0811d03e627fa08eca5f17da1d4c3ed874f205202d42c588cb0d86039c51481e1068e199c08e854f030606140c48269097601bc0d882c51732057c2098a708fcb07e43d547098e12437a3d5c7ab00d224ea2c3c3cf0b0d1eae37f87aa8847108c28547ab8f5624ec3f080688eb31c4c3ac47e19cfa) (ReplayFast.packedGroup 6 0x184c28c421b8c0e086c1314219875a0c9a07ac949203a078a079c2ef046e0df417280f501e6086401040bf85de09ac05f4519855e2caa0bcc5d5058d05be0b78179004102fe41f80be8953137c46a427184e22e021e3ca270f8109c60fa83c704e226dc38381ef03ea249c8538a050b422bf45ed84a916ae14645e787c105ae0e2c3298bc3034a26a459546538cf6227a28ccbdb0d860e9c2d6881903161d745c2904502be261c0568a6300962cac39e830306ce0b52254ca270ca509c65c08271136e12a455b881b15f90f1e5c083c712ee266c28c89b90bfa2f0c5ec8b570ad62fdc595451993360f1c4bb8bdd03de240c73e89a10a31269637486651fd9268616b867b0cae0e0435a85d50db125de38b8bdc878f0f1c0fa81ef136e25dc4dc8bcf03de2f645028b570c1e04c45e187eb165525de5e78ab7140a26645ab4519956e2f645ab851915f90f1e1e38a2717b90f1e5c0899b179e07bc4d083c717b22fdc4bb8b2b02da2f0a4d0c9091cfa2f6455b85a115fa0b7440d84e90c260db419e8b2a933707d44db4999941214320b6c4dd0a6205b2111c22300410d3e181834e9323103470f498f817230ac28643f7879e0d9c18183f70ced07362c480b9039a13a24c4c2dd0e79261e2c48b0093071284292459f9faa3fbc21e8dd6866716242cf404b877e0bdc10b904300960e4c19945f98cf617e415f497d8cf60afc0c185f8857f19ec15f485d90ba2db2489c88d1225258e37c8b6c92b7289c5aa495195a222ee40d8a868cef0e941e786768deb2cc437a8b348aaf22ec4e1423f9cfa2b12099c55716fd036606c823f026525364df86fb138124a673e86228fbb270c37889c0880b10145eb412b82561f72490c1cb1ae9247e3088bc8921b09bc464431386261df209dc65b0275241e592876f166123ce57d8aed0ede2be2390c72116d923c649990d91549239637a8bb891bf0d7c49248dd9cfa22fa46dc70704421f0246cc98b0e0226fa46bca910e022af246ac59721ba260245ec8bd141d234e56088d18df22a42467c9b51581233656086f51579232e83d90d886bf1be44a1435393ae18645064119846e2d1c1af818302320d4a464c3e71ca1231e1e98a12918b27b437c8a0e9187282c38089ec91832cf43808b5e917f170c44589df0e022f92201c403132122f637a8a0a91771bd44df48b9897a245a45ac7e30c6122ce28684b91789224e4498b0491632abc2b58a86914b184c45248af8df62ee23bfc50d01721dfa455cabf0df62af2454c1b50eae4362453c4b9045d226644c89a6914b18fc5c848998ede27da44bc4b9174521f6473850d1215208625e89428ffb1ff405a80b712b51ff66db88e28f1306fc3c444978b2a125a12cc2e31041072e12c8107039518d635886348f83069c6024707819e1c1a3ccc3a310f909e6049827885cb09ac172402f820e00ba13bc3b104ed01d62f5807482530e9409443198b660c622e6c3b10b9918c62bf85c68be317c431847218e022ee22d0c3cf07a227822c3c6131331100e2868a9487c71c04582438d8fd62c6a19ec3c30cca1b6205fc0bf20850aae2bd87370e761f3c3fe84830aa2171a12ccad705be2a420e5c72105c629e2058c3b50395024e04983b901620bb4142854d07c60bb4135842f055630da069c5d1201102c606980b111fd034e0698093210e0e3c1f2833d0f82096219ec38d0162024c0f881f7210e0f9447783cb16e6034c06e880d11da148c0f390290ff210a4494833d0b8d0e36049908707ca02c44dc854e862b250c37a893e84b302c42a740d38162034c291880d01a6024c0588523028e153a069c09307720bd42e180d3011e02140d681af08060e2c1c683e52192008486080a70c761702069c09307720bd412c40b18126034c17683b901620c542a682aa8163034c04982ed077202c418a854d1cfd0c56049831501a5048e2d088a881a7034c2c381230a4602322d0c6f50df62f9a08acdeb022a36aa2c3c1230a46024c20d80d3112e10a423185b707720bd40fb8403071e0e443cc89af0b0e090c2c084bf0a72168410a88aa8b431bd437d8ba7161e14fc10a41238b42024c09188988b43024c09185c3210e0e2c2d088af1161168604981f703e2421c1e5838d114e00bc09190c301a62f7c82180dd114a168450585a903ce1d7482287c1137e2cc4641870d1755168637a85a0914b168437a88a49163024c45383b904b3153412c48ab91562c32457c1ad035e021404790c90042119c2e048ab8de22c2a311c623160922a65f186f117c9226685a889880ab11ec02a48a78126048c85a82f51131048e25981228667177419948a58de22f8a44cc0d30f85048e31d809302460ee461348938dea2c22389c0b51c3d193e1eb84948c471bec583428b81c6037c389412381a6024c17a87c3012607c409182db01a607dc14580190c9e1c5c1f286cd07721efc5fb85611cc50a2e04983b90c46286c145462381260ee415086230517034c16d809303e2193a091c63b012607c414582db01a607dc0918bf70c9f1ebc32786fb13822c1c1a38bba8c9f2ee45828347137d16065e386fb1791048e049871703e20bd416d80d30b86221c046858108521364449806f0c9e27340918a2c912731b463a89510d5e2734516834714a91f0e3e18a668c9f28cc4aa8a3d0ad62962046ca670df6))) (q (q (ReplayFast.packedGroup 6 0x3fc08e89e084ff0f5c0c58494823b051c1f2827f05b604744b98a79122e1fc43a790291032289c56840ff852204fc0fe81f7028e1a3401a80ff059a15fc1b988f307c60fdc86c874f205220641e9828c87ef24643b7891487c729ec3b78a7286e704fc14881f703fa00d407f82cd07ca09fc17c85a906e60f8c1468851121e0f9413f81fd05f207dc2e182af0cb604f4428895901ae2b2444685df158e13643fe899087c714b41eb818b0e8630321b9c1fd028e2bec49d8a75055e196c09e80b30c262564572822515b90b360a3897511c625bc1668373027a21d41eb818b0af214b424a40ff828e27944e789dd128a23ac3b7813d0b4a15fc86c89db111a03fa1e9c76f10a22b2a1b9c9750ede25b2166c97510a225aa148c2cd0521053606e814c859b1bfc56b4291827e0b344dc8290859b04fc01a82cd13c20a4415786130786196c36d859b15ae0fdc53c897315d221440eb850d12a2282457b422589720892180c3c110490b3609f82c905230c9c56c413f806a02f44f08623027e1fac42c413f8522224c58281fd051e1fac5788af70c1e2b4409f82cd17ee0be209fc1a90cca04fa166c3b706120a3c20c82450cca0cb2148c1f70b52185c148897303fa20540498ae91172171c3fd90450a1a29e2148c57f0af225b2146ca2715a502f61f18ad6806b02f401a81f115ad08763f18288817b02f401a81f11635082625e8b2283d32cd43788b3282ab0b7c54040ff8a5a22d205ec1ef03e2055401a8209017a1fac2e183010f8102f649280ff082607a429a868d0b4a0efc0de85c30b7e1f041b982d90e42216c5ba8665016a18c424886d90ff6184c14690450f9e02f424041e986022e220aac1f10b86082401a815503d20c244e98ab90f820f0c41c41e981fe055434482d882ab248417d80ff0f3e0b340f680ed02aa196c43c82d882ab1e7c209898b04ca05542968b7482ab0ed443785a502aa07a42818b3c82ab170c0aa8abb1d16370c0568111052103fe04981f105f616ec16686eb061603fc10e8a4486e70f4c3e0420983de0822155c0cf0b360dca104c035041207c4445420983e200d45c686010afe169c1ff80930fa2104c06787eb055e12c44928b3d16ea184c4b1885b0ce614b405a85c705561fe43fd88450fbe411410443ff8c02248406788d1055e13fc492420987fe0b9c5ad82090811187e4338f168c0307c42dfc1ed1315168e2cd8c33062915862cd8523186623321a8c2df06a1146625f85c689ff099c1d2c6130b990c361df830c86e730cc067434b85ba259a061c3a505ba168a01ac1ef006a030c1f14035818600d40b9c701166100d6061837302e60f0c061834b04f22b543f581ed0e021dc42d283f30e422f1c01a89bf153214b45e2434b82e6030c38081ed05c20f0c1f988d7137e0d44332872c82e7030c0b9430585f62ab2061c3051372030a182c305122e0c14061891d03da239c1e1890b15aa0abc1a58932860b030c1828ac503da25cc1f9857f09fe104c2d28a79051241143fd8c330fd6166c578888d084113fe11083f78df22c22182c0c305de0c1406182ef0df20b841e783f307ee104c5408b3504ce0a241a8896501b60b643a790450c262c54315866d0f0e1f7c3da8981056e19dc592834105cd108629685c687ef088459a435184ce1732193c6ff160d0c363308b830d161ae2061c0c3060f1bfc599430583da25e2061c0c306030b6417ec65f10f105fe330817f02350ab606e8b1281d316bc36283db04ce0eac286874f205221143d48c650fe60c04183830503060d8433686e50c5e18b415680e88093165402442f388c6165427f85df1d0509d60c9884e843302fc383417182e2082e10582fd0b3d082e21a8441088637420b8cb591ba903ce2b08670817f03cc0b881fd017d05c606486270b3618020adc3830c3d03ae1868171205d03a613383ab131e1fcc10580eb01d21d62079c0f303fa2e0207cc585061240f4196815f0c7e056a07bc18b06a22062079c2f3176609d407982f301f22eca079c2f317660c9c07980f7140903ce1938bdd0d8a08641798bb30b3606dc1fb80f2864f0bcc5d98ab715fa08645ab83270f0a2f641b586770f6640a440c8399179d086610c832783de281210cc2f31766086413ac785183d086610c83c305e62b545d9421985e62ecc57e8275156e1e145ec83cf074a2cac10c836d07f908661798bb315fa1c5c5e785ad079e1ecc81481e503060c9c56a40f781ee16fc266863b03a1078e0f1871f04310fde6198c1e87a7188443943998b72166c3658463099a2134060c42f01820e621bec8e9064b42c473b40f98b7a03e41924327899a0e0c1f5859b06ba15a43108420864b18e440f42f387e611a405f427585ba2ada138d0290c86123a10dc34b055d02fe05f8bb283230bcc11440bf84e21b8405f87068027064400940f395fa2adc59583f716ad02fe5c08a6303ea09c410d827501e626dc5ab89df017e0c9c59540bf8cb620fc05f811b003e05ba13ac2f3012a0f4c0f781f5124e1b143a489df156e28144db80b90b5e162459d874f205231940f3818301ba08a45ab81b102be09d459582ef8cb6100415742758b1202e459d87530f2e1c741b38303064a09d4274421b812a07d413889df05de0bdc10d43278f5622145e142ef87a61b1455b89b715fa099c16e881b039a) (ReplayFast.packedGroup 6 0x25e0fa898b009607bc4f68819012e1d74822878516da26e41f8409790321d7c38c818b0b4a2e24337851b02620e345ba406787b60df2025c5c30e0e0f1c03381f50c5e069c2e181ef07a618dc40c875d208a012c29981290192408c5d0815f012e131417b860b0362208c4dd40c98252012c2998511163e2d9c0d385c3019104a6025853300ce069c2e186ff16ce025c3a084c505ee26ea064c65d12b21312025c1ef07a618dc40c875d208a019c0fa862f0afe170c0648b8b20462c04583815f015a13140258b33056a0d9c69440c983de0f4c31b818b03ea18bc2bf83d7092a019c0d385c30b4a1bfc1468b1b14562dd426280c90cba256415e40678b861c1c1e3863b03ea07bc1e9862f0afe18dc40c875d208a02c428680ad10ba052c0fa85c303de0f4c317857f0c6e20643ae9045016202b40c583d7026a18ec0da8495096e019c5c58b0702520534262406783ea170c0f783d30c6e18bc2bf83d7076a20643ae90450392057c31d81b5034e1b0c37f8ad704ce1c3c1818b1b00ce131209ac5c30e0e0f1c0fa862f03de0f4c31d864310ba15fc31b88190eba411405880ad026a052e299852d02962f240ce8ba082971bfc5b3819d16e904d631d81f50b861c1c0f786370296020413383d30c5e0ed42bf88190eba411405880ad20521fe43d9875f0e321d843c5818b07ae190c42e82db0b4a171c25b81350b7a074431582f3056e1474255834307fa2dd20a5c1f507a618bc2bf88190eba411405880ad0c76190c42e82db14561cf45ba814b05e5190e1e985c30e0e14343a7902910320f1c31b463b95221bfc55f46378b861c1c2b68b608c5f262c37f89c08b8b1b0c3be42d58afe22ca15ac819031606dc1d1873d06ce0c0c16a4129903240a43d987610f161d8c0c583d105ba099c33b8129056a155468583430b8a0ce226bc2ab1635125e5ba822f1635107e5ba852d16f90af65b684b916cd032606484cd05e5067626b841f092e177424c419589722ee2024c6cd0b72137c31b8195033a0af4024411d8af20472155c2ab117d18b61d688f48c4f0ec44c74617912e2ef21c3c8bf12110ba628882e881e70e1c079429186220a4216ac3d505a918062ae8670864700cc191449d883e2d741d9815f015a211c2ee849c84f709ec00145cd9ed23f747828f148b2b0c0c3e241498b520522270cb77081a2da2263c619171511962968535178d108e305891087e3143454841939fee3f5423d8e2c81d7064c07543a58606281c40c42bd8382119211ec2371375036606c89e0837b0af4263417b8cba06f42ca83a509c20fc4211817b0479127624e908088cb16542ba8465009110967dc827d1f0505ee0bd84250a150d2e18183d51151078e181836903c50cb61a58972808f0c240cd865f008e0cb22e0c5d50d6d16fe16482028b7721e435c45598ab226ba2b1c7cd14310c0618085628b47035c07e45638ede080a096c1750782197c096455983ee280229fc9f90a5a27fa09dc3c30d9604ec0b7c309033605bc29dc1c1121914262b185590a11100e2018b708a732e7c37d8ba08a33129416944c988c6132210ec21d0c610cb618488c900020cb2240c3c3104911f61718a2088130edc14243ff96c21bc45b143a58d9a16f4844429185220e940fe8278874b020401a829105d227fc1ff8ab50e460e921ffc29105d20ffc40a8bb087ff07f413443a583fa24ea174c291074a02041ff840905d207f423e854f0e46233a174c1fd0a7211a430b81f70b5215ec28c8481055e30cc32d86130aba18ec174890b155e02d41128a9b12b22882174c3db0b5211a42e1850d0e9e0ba42e0453983ee0a3c0fe82db012614641a3890b04ce0ec419e86130efd1466473872312cd10260fe809287ff0a44040803508120ffc3d7440983ee102445e81fd055e03ec476861312960d444eb440983ee0a3c0fe88ed05b6024c4eb826712961734309833c874b1024148808103fa0e92281c89d177913fe4728bbc89030c5446680e7000e0b7c3fa43a5874a024c0fb84810e9e40a42e989328903268c2bf88f0874b024c2d481f709020e942a78a29119e1d7482282890fb90e961db85610b4604f436e826705be0e942ab44d989b22f1c29f8b9489b314ec29c8b9e89630b7c73b4481902a11f60a3809307b616a440688ab218628a4073826705be1c52204c291006a11f420489f488fb27d440a87ae881304f41ffc1470e350fde25f821486e7028c010429181020a441b98b7d0dfe2f5409e82af05922ec430989b310360f8e4dc8ab486e70bbc1b943d393da1bfc5064373819e0b3632f81d68523020401a847d0b861f04461829106e61c040fa89bf059a1c8419e861310360f4a1b9c5c30f821fac5ba8b890af214ec0fa898b059a1c841b9850d07a72fdc46b43738b5241143fd85c70972223a166c5c30f820e6445f42918b86080c2e1856f0f8104fe2bf8579135903664f682dd13ad0206562813f006a0a4406c8080844f19cc1134081810226e444a411d8a72146207fc8b9122502060fe89e101fe2254619865b027a15642ae863b122e170c08e80dd096a136404086be823b15fc5848a7911961fca07fc1f712e50366148813f006a07dc0fe80ff083604744f0897304f2036456885a507ae062c146cb8502be293208ec13f01fe26e458340ff852204fc0fe81f7006a)) (q (ReplayFast.packedGroup 6 0x2d7a112c131147906460a487d90322252c0248195029209e4505816d0bfa27e20c8c3e50292421c5338191032a0524024852304f20ef429a87bf0bfa15dc113822505b61532113c875042a25ca112c16d15e20d1c5d54191809205240ca88e7009209e449f85fd0449052673e8149032a0644340894a8323052411381950d0225cc4b387bf0e46166c4d141499cfa089c0ca827f0f7e165c2cd814913d6282c2b589f8829315fc0e180490b5205240c881bd07661d3c81485d315e62bac453842915c1064602488b1051206443a7881701fd06462d480b3043a1d1443141498292199c0c8427f8e2e089c0ca83bd0a9a0b6c3df85970b3606444eb89d1047608742d289fe847712f44fa4191838605243ca84f30d0e2bda0a4c5a902920644446870d208a1fec318852d0a6a2bca113c1950092089c34088e6844f065402487bf0b2e089c49d8717127e0124117c9370ad6248a113c049127e0896024816d126d0656024880d0f5e089413c85a91cfa188c2e981950eba4114024880d0afe320c11383b30e1a160425f80ad0a7216ac4578bba844f40a43fc875d208a0124406857f0c621c3464185330a6a160429c849d115e2efa112c7af03cf22ac4948049101a174c07383db0ec21e2c5db84b0832b07dc4a64149945241ec0a4419195d605b45714149875a06cc2b1813b99062a7a07bc30307ae03da099c2670695040e296827e81f7012431940c18b860f1a025c3a3187901260fe85c300920e1c060804900961c045e985c30f820e64024804b01f6030402485c30f8207d446c804b0e022f4c0f788c30e4215ec25485a9178e320c82287fb085213645cf81950b8d0306060804b009203ee0b988dd05210306025804916fa1c5c2e187c103ea030446c88c10ad612a45ba40c19712012602480c102761be40818133116e0b2415587eb055e07bc07d828d177a2f2c30988c511a616a405c8225111104ce0248785020604ec37c80c100922ef40f788c503ea0a340a48133179505262d48429112e08bc5d1413b8182012409d810309ae2db458d82c90fd60abc0f780fb13162dd430988d3017227bc112888e827701243c2810303ea03041888049131607bc4f78429057a0b54099c5970a95040e06089a100910306025871101822ca473e82908183012c38880490182040c094c7851761040e0818e7d15ed040e0fa89b307c60f3c16e84e906ce256a060c04b16f9012602585c30e0e040c86880490522086a024c1290b861c1c02581030182236c38b8637009207d406c862f0c3618fc0eb41298b861c1c025810301821bfc46d83d30b5221742148ba1097207d4317822f0ca62f22060c1290b861c1c025810305ae0f2c46d83d30cf616e40248b7503ea18bc0a48183028a14ac27184cd018104a62e187070096040c46d83d30b5207d43178429057a2d9c117865316e9040e09986ff17a9012e2e1823b009607f41c3404b83fa08ec067804b0206052c09d87eb03ea08ec14680cf03de23140c886f907a22f2c0948b62832314445c6841f16ea2cf41ef8226829722dc58d41038476033c3c2823b0096052c0678659104a144408186f914d6256434c8430820708ec025814b019e1eac412838503de231446981f5051a2db4286874f2052206459e81031489052e0fa823b051a033c02585a503de23140a586f907a22f2c0a481291906060c5b1874f2052079c06e819114d5052e0a580ce85ab125c5b3428d93861be44c5423b9cfa012a0b9c1731635086e1838b1a829b17fc59e40d996ea1bfc5e4404b83fa012a064c13114cd025e32681d08097012c0fa80970df2036458489c3079e05345e581ef118a04a45b1821b019222da10dc4dd0a5a15fc2e183870df21694641816703a21d543a990450c7e1e0c3ed87fb09ea171c20584b70436166c2918e831e76161c469421b8c2e2564535412989ba14b42e183871456062c45b8129067105360fa86f91386170c1c387ab050e234c309881b0f0a2ef206cc0970e02012c0fa80d9160a26fc0a68b5f07d616f437480c90cda2cc410d8bc7130217f43098621157a206c390421b8b4a14b426e8c830e9e1f7c28b414d812e1c0406c81ef141607d44df804b10321d74822902302be05345e387eb16621cf42fe874c829b16f440c875f0e32062c51582e7166219b41e189a481b3025c02581f503de1e1451389b910aa030e2d0823b034e0364061814d055e196c309821b0a5a17043368c0d031622ec5a6421b955e206c5d5414d96462c544cc8a80818705343a78755208a40a43c187b510322d345438b4f017219dc0e8831d0185036606c89f50436275a11dc5a10f8a26b44a5832d031614b439e8c0d025225e20e8c52d0d09072628889f90a7e1a144f341a793c22b440408a2b15e105366418b4f13122aba06cc3a70b4227ac4fc80d913ce0d9c11d41298cda1d9204bc04b03ea170c4c58ad7012e2cf4094838703de27b40a68b1b061212b20cec95916cd05365c685c3070e06d4456814b0f5620943c28a91070203a45b6414b971a1b142e183870afe06d42d2851116ea107c26e8c8302ce1d3c3a990450f5a1f6c3fd84f50b8e11ac3c28962826b0e0c5974129812e2cf40fa898b009616945138b890a6a032458d816d16ea260436f86210bbe2db419785fd16ce0b5454840c986120f0c19e866513d1) (q (ReplayFast.packedGroup 6 0x59c09d90450ff61d4c3ed874f0afe06d403385a9023a28943628a9b154a03042148ab481ff02f407d87d9012e1dbc1de8285029a04ec82287fb03e203fc4e5817714be16a408e8429149505de443812881ff03ec04b876f077a0a1452c40fb812e0ef414280670f8503ae05e809700ce012407585570ede07c44d6857901f621d44b9894b13460854391852d04f2259a07dc09700ce03ac3c2855681d702f404b8067009206d42bf80eb0ede07c40a6817b02ee059c641874f0ea641143ed87fb03221b142d380fb13ae27d4060827881f7320c3a790290afe174c07f80fb14f1064664190450ff615fc0c8823b13b2024c13c8a0308410646641874f205215fc2e980ff14fa03ee07d827882ef019c4168af117561c343a7902902ed05ee0338289208a1fec0bd8191047604a450785a7023a27c421489fe83230a2482287fb0e9e40a402485a90ba6047407f812915be10a457b417b85121d3c8148067105a2bc40bbca2913f103ae05e8097077a019c44980eb09fe1c343a790290ba604be0f888bc81d7019c36e85230c260d4446640bd83ee025c02483bd017a0a1447f40bd8092019c04b831503e223b4473876f01d6320c82287fb0ea61f6c3a7816716e606dc47780bd029a24cc097827901f603043628820825f012448540bd817a01240338097062a07c4476876f01d6320c3a783ad036e250c3628917025e248a0a6c815012d03ae0248936817b0124033809703e223b41f088f905b620544998943009202f448b409783ee019c3ee80490a9e048c0f8871b0b5205343ec88cf05121d3c81480970a06035c07583ff10320f5c13481e50b6e060c0bb833b114e10a4121417790123bf2075c0670092153c0f880970a0612f40a687d9119e1c6c2d480eb0676229c094824302a710a413440eb80ce048c0f8814d0092153c3ec88cf01fa0a2482287fb0afe03ac3ff84050266090c27b803d05e208f204bc0670092153c0a687d9119e0a2482287fb0e9e40a438d85a9012e0ffc40c82690852090c08e833b007a0dec1c48284812f019c024854f029a1f644678289208a1fec38d85a902a60cec08e82430852101404b8be7109229a20a9c0670092153c09187d9119e0a2482287fb0afe1ffc2028133048613242f0803d05e2108a0a6c0670e3616a42bf80490a9e2254514875d205241143fc870d05120ecc6418503119e02b419d8279026616ac121414992ba2a2a0a3c1990825012e1b3804a82531694094413b8e1a0a2409d41338b4a12fc29985c6825f099c1f640c18a5a137415185c6817b06dc13380e9040a189a033c0c1017a019c16c80ef0cae1afa033c0c100ce02f407bc0490b861e6c10140e180922492060ce7d018207b405e80c100ce0b6402480e104f218bc07b86ff012e20245ba40f780ce18bc3cc80bd018225940a6804904ca2e2c58382e1079a0d9c1fe87b5208a320c38680d902f62172060ce7d0181032602482028183019c1e9804901c209e40498265017a170c09786c30afa1bfc1d7887f15ae1d7c1ed8719018218dc06484c5026603dc336814707ee41645b34147913e107a07bc0e1078a012413c818b00ce099407b82e7054e2dd43de859902ee216c34981d8826701240338632825f019c1e9804901c209e413285c317162c1c170873d078e0532070ce7d017a04bc4b28067029a036c31582d90cda18ec0248265124204cc37f8ad701c207b4317413397162c1c1b381bb15461592097c06707a604bc31b8e7d00ce18ec0248265017a24840a3826908b618ac0728132828f0f5c18181b700ce206439e875d1716171456b4133864e2b5a097c067018104a6296821c80cf07c40fb806681cb174c07383db0649019e05e80671372019c1dc8c27083604a44aa80bd009209e40728a0d012e1edc4fc40e5817a0bb40248279083603943db81a70ba61d748228c8314b104a651380bc80cf39f405e8a27017a04bc1de8c2705b61dbc36780e5028e0fcc34686e10e06212c40081291366259c4a589730f8a26b40a480e707b6062c29686c900ce17c460641298ede051c09989ff15ee0d1c09441338622069c09989d7039222941a841338ac6054a097ce7d009202f40a3826901ca04bc361857d075e289c0c889eb1296275c09989e083231b0c3db81530292069c4b94153950e2abc51589668293174c3ae83db036e158c2ca877c825f2afc50689c10ac62c1a07dc5a50491039602480e5083623fa072ce7d03ee012447680bd028e24ec47380e5077a1dbc49b8a2b03a2248c31f829481cb012448b88ed017a051c49d890b04ce0f6c1d589410d8603245138922819306dc1d240bd81f601242e180c90f822a3c09784130e2e039446c827901b618ac46b88c101c2237405e412f9cfa169406485c30f822a3c46c857f01ca04bc29180c50e42165c25e870d08ca2f12097c0c90b861f0407d8a8f11b2036c31580e50092248446b82890e9e1e1c0978b051712038413383cf11821e7415c412f8b4a032407285c30f822a3c46c87010a6a05b410e8b7516f2216a07dc5c301921f0454780c901f50396024886881c30f5418183ad036a0a24059826705be1d3c3aa83ed0f0e1e0c2aa86c70d9212c415b828301ba03840728207045604bc397818302a503260f881950d020f940a49087139606441f281490092421c13c82250192) (ReplayFast.packedGroup 6 0x1c5e1413f800e2d5a09ec00717b104ee003892a8267039c258412f800e0804595412d800e07cc5954129800e07e459541279fba022c7a640d993821bf44df40cf81b2030e06780c28147028c093885682471854165411d8d3e149a081c3ef090d03fe12382d081f70e0442940f7800e2e02079c0071702001c0ff80bf17b6001c07b81ff017e03cc0f789b7179e2cac50280fb078e2d5a07dc0070b5a0f44361818b034a0ad430e8b8517862bf4336815f07de1ba432e850881ef001c0ff821881e703cc0ff87c081e7001c0ff80be80d3001c0fc806881db0fbc31c810106f1034e07680d30ba23f2434e901a81db18fc3f785d120161aa47e540eb85b608a449040e5891a3e72070c171041603842cf84391fb903862228b1881b7036c7c386a91f3d036e35386a51f0903665f18b890de62f92067c6fd0dde2e32064ca690dfa2912061cbe70dee2e2a032c00700ca24f2060c007127901ee219807a817b1bcc507409782be13e2049c2e1079e238450c408d83f2020600383ba80cf001c034404995322c8a023c731046500f631c83ef093500d61df853b02de0c2481e819b0445001e2e18067000e011c0678387006a0b240a5403580ce00f40038047118a00d42e18387019e012404086f906be22dc14682ab0fd60abc2bf83a7177a2f2c30981b3104202d43aa90450fa61fec2418551033203ac2e34081800e011c06785c3070e26e400380471316019c04680cf0b860e1c0408b1b0fd62dd401e88c5006a01244698129028d023600380e0808f011c04682ef007a019c06d408d807a001c03380c907a5011e01e800700ce230c46e8034807b001c03380490b86076c01e80cf070e011c2df88b6808f019c01e80071636170c1c380cf0592023201ece7d012600f404b80470102076c00380670092170c3cd8785144e26e44d082090602030c2094081800e019c42d813d1635011e01e8097097a12dc0ed800700ce01242e1821b10ba080c1e08beb0b3a05d431d81d90b7a39f4231808103a618ac02340978126076c00380490b8609942df8096807b024c0ed80070092170c07985bf007a039407980bd000e21742bd80c10c5e39f4003806701020a4410a87290a5a02b441780d8818302f4003885d007a039403380c0807b03cc049804903b6001c2e185bf0092039407980bd0126076c003885d125e00f407b90d1025a03b4209863702062dd207bc00700ce170c04082910e46085431d852d16ea05fc26240c1816a0302079c00700ce086c04981db01ed039604980070092099404b8c3310a2120432d857703ae04ec20940bd8126001c033804901ca04f413280bd007a0f042ce817503b202b4060c729018102f602480e5000e024c09e826500ce02f41e08beb0b3a05d431d81d9015a03ca05ec04901ca001c049813d04ca019c317887101f618ec13c80bd000e14b42998b750ae62d9a07dc04901ca001c049813d04ca019c05980f38e8a0302072c093000e019c3c2821a8127024c01e40bd842a0302049c5c3000e1f04033856f02e5023602484ae808f0b7c072403d80922dbc003c007007a0bbc05e4007800e011c0974007817a00f41778047017a00f43f5806700920c540fb8093119a15843ec8279000e02340404093808e02f4024831503ee155c03382890e9e40a42e9808108121f0a023c03d017a0bbc023408d827e119410a404797ee39f405e803d00920a3c03382e905f20f9407983b70b7a19943748491043e246a01ec08d007a07c438d403d817a023409180490a9e0fcc03380470126147c13c830d0102156419d852d07ee090c01e82f50f2500f6046803c808f012405e808d0a9e16a409188cf01da07dc19d87dd085641143fd811d0486054c02480bd011a153c09188cf01f603b419d81f70fba10ac3a7902907620edc29684dd0252206425b84bd07fe140c02380f90bc210b207dc049017a02342a78067052202042b181f70fb9023604681f101fe1eba046c0bd01f604cc1f29087011904ee49b89231d1214b4327413383ce03fe05e80fb8b7a0bf41ca40bd817a019c0f889e681b7279c064c0db0c7200d205ec067009203241de809701f602f4291827901fe14b410481f700ce226410a8bfb010103fe06480fb0d1a019c48340bd817a032403383bd050a28ca07dc0670dea39f404b80c900ce012404080bd0a4609e459184bd0af608542968535120d02f604b80670102174c3ae9045019202f4144868112f1032603381e90192106c51940c980ce07a4060806703d202f404b8155080d030673e8080817b019c540409780ce012448e4067812e019c05e88d3019e170c4dc8386817b019c04b80c1118a03ec06480bd00ce025c06088c50756170c1c380cf0afe0a2482287fb02761b1437c85a7029a2cf418183d91152099c56b80ff10b608740cc8711083e04cc32c819c829b04ec37c80bd00ce025c06088c504e6012407f885b1356274c49082ac827702f414490450f6a019c04b80c1118a2e34171804b16c6065c1f480ff177a12f451b825881ff019c2e18097070e1e1406740fb83da0a32075c52d0e2103060338097019e2a3c06040c980ce025c53586f9148903060ed85c3012e032205ec09700ce012446f409783ee02f404b83bd01d60a144aa40bd812e0ef40758285017a03ec3b781f10fb2053407f89d7155e))))) (q (q (q (ReplayFast.packedGroup 6 0x1140818bbc833705340228bbd03331acc081c6f3177503a60a68199029a01145de80e900261acc0b78bbb0de62db2074c19f029a16c433f8efd175619040f989f5008a2ef4641874f20521fcc0a681f313ea294c11b8ae901ce05b2060c14d0182004c0748bbb03e627d40b78b6d07a2040c2af81f903fe2eac4d1819b0171040e0ce8103169906760a681f913462ec40f989f50182004c3128a2b1755040e0b78b6d0182004c1d1814d01d22eec0f989f5176207fc05c809315d207e44d183d102062eac0cdcc83208a1ed422e89b91549040e0a68045177a0f4441287ab07062a9422e87b304e2294a074c14d04020304009814d16da03a402281f9169a268c3128103175506660fc89a281d303a45b640c1829a07e44d1816f01822db20b7c201029903a63798bbc818305343598bbb074e07fc0f980b913ea0f4407483fd0f661ed481490450fe22a940a681f313ea1acc5dd86f3177a011443d80c11699040e0a681a51906186c5dd90450c7e1ed48488aa5194205b2074c2db029a1acc5dd80e901720b8c1708aa515d2294c10b83bf04d60a6481380ad0c261bcc4218bbd0c7e21e4081416d83fe02e2098cb6d169a2ee40b680130dfa2eec0a681f313ea04c42548bb082db2db45dc87eb028f1bf45dd40eb83e627d2074c1ff0299030640c8bb0817302e447681f3018102e60608201124a02e44a180e90dee24fa074c1471282023447380b912861b1449283d102de0304074892306ce0d3c49d855f126e186c31f80eb2122242a075c367060618b42c2837704ee012a074c1471282023447380b9128605bc0db885f01d624dc41287ab0f0a0e0c1c0890b126621f4074874f11fe09c448b40eb8182051c4a08591011a239c05c894302de320c3a7902918ca1fcc0c180dd1372242c47f80eb02da1f9448b416d811a239c05c89430d8a24941e8816f0182099c0e6819a828f02e44a186f3124902e6492816f01821b342da80b9127605b449f804521a219ec0fc82d71246239c1c78367033a06644a08147126e163477e848b00fd066606082d707021644435416d817224ec492816f011a239c37e89410e2e12a411740b9818216d4492816f011a239c0cc893f0dfa0db40b68941126e164485485cb12162de44998141100e02e4638419d921624941e8819d0181066604688e7018216d40b7804512461874515866d126e1ba40818381122e209415a86c3128105be0b7893f0182080449281990182141c009419d924213a40cd41998dfa25020bfc5910a8905be00981b701821acc4a0816f124a0ea40fc88e70b161bcc4a18045124605fc3ae904503be066449d85ad0b7620f406086b3128218fc33086d5126e13742b8847103370754499419981821acc4a0816f124a1bcc0bd894282ff05bc492881912761bf449f817b8cf622420b8c5d70d7105be10080c082cf08045b6414787e6069437e86f316c62d7c110856c827f3da47f082b31d4104f66f08dbb056636b2099c5df10d904be0b3812f03e6275a097c13315220f440978967074e2ad42d6816703fe242c09f8a87008a04f456082ff05f60f9c11b86f3157e16440a3874f205207940a5c1830fc20d720a3c1b3028d04fe1d3816710321d7482281b303aa2a9209ec90b15220f440b38045158204f455f86b30026288409f875d208a1c340a3c785154904fe2d6882907ba079406e834d14f104f63798a90826708040b3412f811a07ec0b3412d82de40f2094c3db01ce0c9450c40f786a627d2079c9671efe268a05fc00703fa1f0405f80df8cbe16ea05fc1f503fa001c079817f029603dc00986fd027a1c1c38b81d7027e069432e8146812f12842ba40738d62065202ac28100a9012621d87b120be05ea009c013025a279a009c0131652025c599804909522c92024c171012e2ccc2c880731662004c59485b1033224740948979025e2c6c1d383d10b0a02fc59a8717162a0dac2e584b701be2b1417080e707fa1fd43da8a81208a148c02440df825e01cc05f8e7d166902fe59886f71635025e0398b31025e1bf458d407382e2066448e812912f204bc58d80730eba411454c80be80e704bc58d80731502025c0d38b34812f04bc58d8199123a004c59483d102e243442fc85fb158901ce0cc891d025e2c6c094897902e2004c59481d516462a643a7878707a201cc59a90d1057e2b14315813280e7066448e812f163604a44bc817100262ca40ea8b2315320b8c3a987db0eaa1f4c39d80b50b1216c463286f303062ccc2c8855f08de143c59284b7163a103453f812508fe184c03785530dae06c431f80968027066448e812f16360f44094897902e2226c2d6819b166a0674414881903ca037c07181870b6607545918a99016a1d54822873b0f6a1bdc59881a715020b8c22e86f316661644237850f096e2c74092807300260dc20d3c6f313722cca0cec12f1636066448e812912f21d748228a99164607540b8419b8b5a066448e812f163604a44bc81710b6a066c3ae904515322c8c79e812912f21d748228a991646132c0b8419b83322474514823e833307fc0b840bf83aa2c8a003c007017d065600387328323001c261417f800e2f6a0bdc0070a8105de003854282eb001c2a34173800e15220b8c0071655059e0038ab682ab001c5324153800e13020a6c0071765052e00389b6828f) (ReplayFast.packedGroup 6 0x1606a8db500da3cbc79681e9009a3bcc0298051000a03546da8f2700da3cbc131804d1de600ac79485df02ca3c8473f85e314ce19f40ef400581aa36d4793806d1e5e3cb40f4804d1de6014c79b8ead068a05d43f387ed06ae1cac0c7800500f501b679380d51b6a013477980531e5a022479b8ead068a03c40ba844f08a61f9c3f68f29000640cc1ab872b005619e4401818f00ee3c84762814f022e04440368df71cd601041b940f19e5a03546da82090441022604486d301aa36d4796844f1e5208ac2eb8f34811303546da8f2d0c120892028c07b1d4e041a026cf2d01aa36d40288f29041201343938a9d044605ca026cf2d01aa36d40288f29041201347978453000603c46fb8089022239ac2688ec509da05cc09c87e881e3082423a811701121c943ea819080a308f4026c051009a2042028c0d51b6a3cb410a81e8809b1f5c028804d08d203546da8f2d03d211340a94051809a11a406a8db51e5a07a47948155005626548298218809b035479685f7009a3ca40708155132a204475380d51b6a03c402884a71cd505562fb80d501c217ac113410790220852026c5e301aa36d479681e90bee060c65e8cc11e6a098c0838f211cfe1e441ad819f032e3cdc35d89cd0bda18f40aa8a5514c2220c02685ad156607e42898a6f1016255c1ef87350b1207942308dfa820f03546da8f2d03d217bc1198ab281ab03542288106844713b411741079e52035422b8f2f1e5a06bc76280731e4d03561118003094232fc0ce837f1e5a132c06a8f2903fe3cbc72b814d09a617542eb8f311e6a13ac11f80391bee0a7423d861112622ebc1e48106847f3cb465f837f0446000c0ce84cb01aa3ca40ff8f2f0bae3cd427584a11cae05342538e6b09a61294799806101363a343038f2105a63c9c15986a915e5035606a841484473cb40f1816f044508f62ec8f2e82a7054c001415584c6055211dc4cf033908ce4088ea7093e08be0d48ec4845713ac347905f02e508a62518096844f1294799422583d20824111cf2f04431764794403587ce00d210ec591019d06fe0e081bf09ed086e7f481e320110646219819082eb10cc0ba421988662d0a0b9c43302e50856219860282a710cc0a9404588960112105c4490089082621e8044840710fc02241ff88760112038c071008907f625d804483f714f402241f7887201120fac437008907ce207804483e3110c02241ef8a6e01120f6c52f008907a6223804482ff1114022416f888201120b2c5ef02c904a616f812882673e7409940ed802e03b202cc05902dd001e0bf800683cf141c003411987ce04620f1c4350089078620990c704d1077e0ce8f25040214120ecc31b0025075e43b898a83ab172c0ce41bb8b1e06720dac575034316cc0ce40e181c2117c022406588ee1dca003c00700c904ee2528de481ab0184250814d086101a608d8e1308e63852025c40d008900d650e8034808b01145b3820103fa04ea022c19d03aa06740dd80c1009601145cf86fd1741012e0ce90a9008a2e7c05f80d5033a0fcc283801303422b7c54d836d0c8d01160e981cd132e03540ce8069008a2d1405f83f303422b7c49680c1153241143da804b163a1acc0da40d59cfa01a65d1806907e60352034c19d00d2074e0ea819c839b07e40ce406980d207320e8c663170d073637b8b9e839302d406040698dc207cc0ff89f100d202e20e2c55b06e9041e554899f01662a7a034c0c1174601a43598013020e265c54c874f208a40a43da83dd15be292c2c8814b168a012c4dc904c837707e44cb41b583e607e40ea8997079e07fc06089f101722a64073874f205228640f0897d04d1069e3b584268277019c09d41659d5e3c1201ec26b007905860b281610669069664188410b050666009819917c619345e3419d80ce066e05f80b8833319243258bc882631b2c098416f8be6422a0a4caa9029202cc4c241679316270c37989c0829b16343bc40cb878a032a024c4ed009102060f981ef0101051e0648a6682631b34067411b9f5e3ee423a8e1a817b02f4506410394d21bf453340eb941603a637e8a0c817f07fc05f40c1829a05bc0ff80c100262db408180e903362d32074c14d017203a45d8810316da03ac0a680c1002607e44d18a53079a1acc5dd858b074e20642d6818b0eba2e14822883d02be43640ef8aa5015a085c08d89930f7103a65b680e902072ee40a680c100262db437e8507177503a6060801301d20b345de40e9829a03040cc801281830c44060816702990306009814d03fe053405c81f9134603a45d8813103e627d41e881471772030452981a51756320c3a79029143220a457480dd02060b940ce41a5829a01145de81a715d20b840d241a782061eac0ce41a58d8a0f440da86f307ba2eec3ae87ab0f022a940598312828f03a45d8814d03e627d405c83a306da1bdc0498bbd1cfa2ba2098c0e9176205341f981f913462d341b380c1177204c40f18baa81d30534075814701d22ee41b6814d07e607e44d183a307a20ff43da904519062eac098830f0dee2ef20a3c0e91772053405c82e3154a42a40a340e981820d9c0748b4c833b2a941d3814d0386041c05982e301ae07cc4fa8a53029a16440228bbd0182052c3ae9045190607145d5831f06360b1c32c8e1104a637f20a5c23707ce052c6324103829a)) (q (ReplayFast.packedGroup 6 0x3b9203ac1cd00ce0264234841503fa007c2598095011e3fbc0c9819d1faa3aac00c885701ae07cc025809d010227e403a8f6d0496017c0b6826b000601e40c082050ece3b9c0d680091e3101d607380e31fde02647ea8273026e0734288820700ea000c045876720661c141168231030a17d478c85291ff901d61038fd5011e085c7db81811dce06b478c8805068205844bf401f813211a420a8137010a023c03381cd045e007c04c81fd026e0254042808f08d2019c0e68021101e215c27183970142064c0ff8aa9016a02dc7ec808101523a7c0d7810b0bd205b41288074815311a442b810512d20bac03a80fb01fd007e0fe8469003e119c25a80a90202028c1cb80a1032607fc55480b5016e3f6403a8251053e3e341dc81d680eb000c15083b91316019403a87c48267087c01b825e8257161409584f8820f175c11e4067845e09c405f80b9045e09242ee810700ce073431481330852177c0a180e1035e030473381f5137e02d4050829703f104ce21481dc820f08ac7784067810201a4117824902f606ac0bd822f049204cc5f38133045e09240348b8b045e09240998277038a0754033814507be041c1d383fd16c20d9c132406787be16bc11787b32052211463281830a5619b403386e484ef04cc1178249039a2702099c13304f201fc30986f300d209dc5ba4279839a04cc37980691315019e3158066826705ec13c4107820e04cc379817b020e09e60e689c30c2601fc5e58277834a099606f80128267041c0cd822f00d2184c0e6898b03aa06ec0e488430c7e1002083c22f0492041c0348b8a820f0b6c0cd822f04920b8c55f83fb00fe07545e481bb018210a40fe8133020d086e1b48367171d084626f826483eb084410d816f03ea3f8a138c1bb03a909ae06b80a5204d099e05f82fe833b40147f381e31fed045e08b819c84cb3bdc0ce406780ce0672131c567033907460e8819c84b33b2c0ce41c5838a06720d3c1a7033905360a6819c84a73adc0ce424988de067208ec11d0339091e242819c848b20cc0ce407f80fe0672121c7f7033908fe18c819c847b1f240ce40bb8176067211ccbb5033908ce854819c845f16c40ce422b8b1a0672113c5b50339089626a819c8447134c0ce42218996067210ec5c9033908662c9819c842b16440ce420184023e3c1018dc2840307a40ff8dc0839f0e444af41ab817a27b20a7c50f033905063ad819c822b0cc40d58836821f01bc600810f022901267d98fc91f8a012476f4137833a02fc100814f047205c40ee8219026e033c10085c90996073441880c5001f04c40a082fb085e12840078525015606f47068e0703fe382a09bc19f033a053c0b882010262172405f8215043a088417f8b47046e04dc0ad81ce8443053c0ce85c9042a0f9c4af8385217a423a10ec215033a053c2e480c4843306740a7817103ba08042e484cb017e08e410c821d018a033a10ec2db039a050410780fd0e1108660ce814f0b9202fc1008921018a08560ce814f02e2080411c80ce82e319fc0b889c48427050c05c40d581aa3e947d08ed70c6a3e22108cffb1fb607fc7f9414f833a08042db814f0b95083e02880b883bb00dc30641cf8c0214920d4c5db048a3e7a0c6c8fb009623f20b6c16d03c607fc7ca416d9f1a05bc7c8415789fa055a0a1c1fd018100de01b80698402067201bc0370c0e175c2ea86090262067479280cf0b66129415886e70d1210bc2d984a5094210c437380830b92149201bc16d0baa175c303819d1e4a00dc7dc8fbd0da22f8c350839e806f181c2eb816d006e067410083fb17121abc1cf403782da17642ea860900d200dc0ce40699fae3e5c12b8dd904123fc201bc5d902da182401b8f8304ae077201bc5d50bb22ed42eb8f250bb605b400186090c0e00dc05f8257049a01a40a18211212a2a0c1098e3104e60c6c06b81cf1dd5050e3b688270ece40cc2ea85d90bae3c942ed816d0006181c0a18fdb1ece1b4418e86a30ca22cdc2e78331120a06a478941438baa17645da85d71e4a05b43048607041e050c368818c841f05b42eb86090d4606320a1c411107500de7c68f9b006e1a8c368831d0eda20ec41384e70ca900de01b814304fa3e320fcc3310331077e2458f4483bb3eac7da82091b8d050e01b820f02863eaa01bc0370116109484a8f9b04fa3ffa0cbc3811f5106460ce84d3017106366ed82091fe505d66d782091d6505a60b48bc882e703644c5416d8c1217542ec819d096e2ed406081fd02d905a65e386fd16e9011e33a85f5008e20d20b2c1551bbe374c0ff8de282ab05547ef81e91fcd055610182092009054e2f3844f04bd046e0fb81f11fbd01a6001878d006e3732032c11b00ca01a20a7c717028a08740ce41458cfe067c0a2410780963eaa078c04b09e9019e2d89029058a1fca01ec05305b6019c01e805080cf03c40838066827313b452c41178d7e17643e441139c56368c0f48e2c8217044c08580a0822308240f48e2281e3022416d8053094e03c2083c5b30b96164428240f19cfe1462050ce1f1c5a07fc71540898402019a03bc26f04d60342036c8611711014e3a88a4480a311f4522404d83ba0672015c4ed006e081402b815102ee1fa43f390690e7e0aec1ab841d114605a404f80a1067e063423c831706420ecc1eb8756800b3cb400286af1e4d) (ReplayFast.packedGroup 6 0x1da480740238bee055200dc1a103a9005e1008f911f3e08246e240099eee401c1598eb08007000c05f8009001f00fc030909e800706b4001801b002e0154011800f00b60d046578cad0055016e0d680030036005c02a8023001e34ac693802a80ab000c00d80171ec606b477f83451ef633b4675800f005708744c14017802e06bc108802b026e074c060804b169d00ae22a800e804727ec1a083431e39003e033801b000600240d681cd017e08e42148137001e084c42b83970c3e28e200dc0090035005e0048017003739fc2148136802f06b400480031f5a006c0d78ee31e2a054404080bf0a223da402d818f0e961dec2e6801708ae0174152822c80373c5419b83411cfe3da200bc0031a8606bc77181ad1e2a3eb469f80090a22005c10e8455026e128473f85251ed226747f24017804606b40018f151d42015c7d68009035e073405f80671fa6005c00d8e20802f3f840308d431dc63c5469f85110072005c84b809b1fba17ac0158fe50a4217a402a882b1ed101563c88e7f06b20d540d1829304b900ae34d802b1005008e0018ea1001202fc011803900c210a404d402b8e9620445594023800602fc710801b094a3f4a001c009035a06bc05f8061085204dc577809b1cfe008c01c80030056384c76c8f0b1e723d7c0a8820500b6015474a809f05761dd402c8fb1094a006c7d54055817e01840048429013600e4001802b0282129c1098faa8057000c05f8061001210a404d8039004604dc73f8aef035e06b40e680810a2200ac02a8f231dea37e4103805b02a20d040c787470e960aec3bd809f1cda017425982a51e7e17cc11a4055817e01a404081cd035e06b40048211085204dc5778e7f00c2026c01c80030056008c18d8055138e01140fd8957146a240451f8163018e01941a08df1016602d451180cd14a901961028efb1bfe062405780b30e0a1d9c10640559cfe018404d8039005605ec18d850505de004a015cec11d9237bc1a0894f11ee02d40a08a38800702fc03080090852026c01c81371cfe2bbc0d681af039a07fc0158055000608742508065192a325c7618ecd0a4a0d04357839a80cb06bc1088009027101165218a3b06d6296a001c1ff03c604dc10880670932000c0228ee680ab10a40048032808b078c276831b008a380402a8f6e808b06345278a3b12a602d41a08df2805710a4004802b00672284306402b885207fc0f18009026e39fc0d78211035a3edc7b28d2d1a5e3b74788821d094213b429286bd1f961a541a48b508037043405c401781a2035c0538258801f005c00d809a801300041108001037608bc0ea4001810a023c04c800900f2008400780370d7e04dc0e68069017e00044dc80d70bca03f4182400180020214047800900f2008413780bf039a00cc00780370d7a073c0444001801e00dc35f8099026e1d0400082db0bca096a000c099026e01a43a080bf00020bec04c80bf0012003c01b86bd0d7e05ec34684b7011e06bc0d38085035a0204034806f0a22129403c84a10112129c01080b904da06ac2ee80ad036e049439c87cb00ca0114015820b1916329c67287bb1a460d0431a4045808a35dc6498caf19da2724695402b8d8207fc6398cb1192e00ac3d240659ae636040ff8d4a8003002400780370d7a096c000808880930dc43d18ab101160834768400f8132077404c80bf0012012410e808f035e069c04281cd00d201e401080c5001d012603281af0132023c0d38211026e073403485110cd601f43098075033201245af8bc71662086c1b381a51319022610e8085011e01e425090e90a4901f60d78099011e069c10880650cd6002404c808f035e069c04281cd00d202fc03c802104c2003a03cc21d035a06bc11784a10f1101d60d78099011e069c10880650cd6002410e8137010a01a411780d3038e01e401084a11099019600481af0132023c04281cd00d202fc185806500e901e60e084a508ce149444080ce80eb069c19e81dd0042003c10b83bf06560e2c2528a49019d0196042808f061600840d780090132069c0e68069017e077400782170bba0cc2007c21d01ae03f4490800e80bf017c3578c7080bf38cc3568e1680670bac2d1401f8286066a004c0bf017206bc04c808f034e0844060809908d2105404a808f00ce07340fe801f04ae09541278003040a00cc0f9804b00be09cc0cb829d0116006442b80a3014a09ac3b3876d013a0b3c0c08a9d00ca3a5c76d81ad00123c32032c0651d523dac772831b15860aa47c940658a221abc0bb405f81320734033808f012a11a420a81fd003e095c12a80330096000c09b851101ae0e5c13d806501162a14044876d151a2a741b58176806711a47d580331c3e0a7455440339fae000c7c6827d040a006442b80a304d6027474f81811dc200cc10681ad0ece0024789401f813207f4234841500ce007c259807500be0e5c0ff8e9f00fa042c125816c80bf026400f8469082a07f403a8081039a019c2598095011e006442b807900fa092c02f8fab04d6000c0c0801306363b8203ec09903fa14447b385ef1f5606bc0d68ee110563c4a03cc09508d2035c1398857013a006404c81fd011e07cc02581ff13f23aa407180e700f23dac10385ef04621dd455882bb0116000c10b81811dca054403e407990ae0064125805f1f6a09ac001818103b2))) (q (q (ReplayFast.packedGroup 6 0xf40cd4013817e004c05c403584562aaa013c2150035004e56082e31719003606c898c800f02fc00680070d5e1ab4009807f04561a340138d6d094242ea013c07f020e11640ee4013801a39f4003800d0d1a01a400982150176000c11d81dd002f20c406280168027074c35686a30d5e01a43468007001a00d438b80c10852077480485e30cd617947ee804b00060114432878e801b0034013806901862cf41b481e70025013e0348b8c804f001c03480c3042a053c09b400d800e08bc34683f307f60dac37b836d017e07340618a6b16c6004c05c89c3042a04dc0cf808106120cf40ea8225091e00e430984b701820ccc5844007801a001c013836b0dee2d8a013c069001a001c061868d167a2df41b48081002600e43f5860f16e9001e00680690186085434680bf039a020405c8039000e1bdc4c58027009e004c522814b0eba4114386805383a60302027c6cb067a0f0c2f0812c804f2b5c1ee80e70eba053c0e99045028603042868b5b016a1c34548815f0c8a004c0278052800f1a3405f81cd001a020403480390826030c357869713862e341fd83f907ea0db453580130612124c00383c31796137460680f903060ca410b848f03620bec002400d801a1abc35186970d5a009c34686892015009e01385d72025009e3468688801b089c35786a30d5a1a341588069001a39f405f81cd0826009c25281d5045606ec33580c120123fcc2ea900f08ee004c0b480f502e5009e05f821504660bec4908f9f029e0772006c08100d20cdc35786a30d5a1a340f38309004202fc0e68413001a009c73e8035148a09cc188836f0f462ac410b86ed0bae178c093403585f624847cf85d71f41009e18481e7044e0ac431586af0d2e1ab434683fb01b20fe41fa86fd0172040c0b484dd181a060c20c848f03522c1c07c8129077e2afa006c069017e104c040868d03ce008411382b10c561abc35184e702fa00d400686fd0172051c583804f02522afa006c0bf06220cdc35786ad0d1a0324027836f05f624843d187a7000a3e7c76a873f1d4e370c0ee802700f600340b54035817e1b3401a80590cd2099c1078fa080b308dc334821f022a04ca00bc0bf002d012603480ce807f062c59e4039941627b437b8a0e804303ac4f6400f8342094a002c0610132016c05f800f000a024401c81410425003e05f800e800b001405f89f2800b01740d7800500b23e12002c069017e000c20981af000a1794285805d035e296427885310d7e299a002c1d300ba000c010800500ae1a22002c03f03a600140d680bf039a01740d7833702b6018c42b80d7014a09cc14d85dd12e2035406d804880c706bc0d6803f02b640f419b81d30042001402e805b096e068400180690f8e018c06a8065144e0924282406580b612dc34180bb048619aa01fc1d30042016c25b81bf035a06bc73f879106b20d5401f80fd09ee07140ae406380ba036c84e403f817e073442b801901ae01dc0768159007d0086002805d010e06b405f81cd035e02ac0318e7f0f220cdc09a83e706c209d41c9802101fa035c139829b009217744b84063835a0d8c2808a3c80b701740d7806300b608ec030406388a20186001836480bb000c72b40599f0e1aac02c405b9f263e347ca8f8300e63b4a02ccf811f0e0654767405780d21afc05f8003082602045228a3d13961cf432f8012803b0e7400e84e480ab01a40b3403f80d2141201bc04b1f5900c61e888c6805b01a4014c0bf082500960fe804b0e25008e6d48e3903d238fa00bc2fb1242005a00ac015004635b41048d44804707a41018d3e802b305c60881ff1811002e00a840b02ca009411180b90052201c034802503ba00a40408223039a015400584a5007e129c6d78c1d03be36cc02b813b002a102c01181ab01ce00b42b4843103c236f430a81870316081c2f98da7046a00c4145877a805b01546ef800b004a128425281dd005200fc60e81df1b6606842ba813b002a10bc26f8525026e00b437180370bae09046f38dbd09d60d245a94055804a077425384a5044600542058023041200fc02a81cd02ea04240348e3501ae26e402c40558322009201fc0ef110100a610e8025802a00946ec81e31bbd009600a820903ee3fc2011c1bb04423cea00ac1d3004600546c085d91a95005601280230016015411184a1094e016c2f18015029a039429385d9200a00ac71e8eef1d72405c016810909de1a4435a8938802b002c2f185e7094e12942b480150bb200a401f405b80aa129c25284a104460684012802300163f9c75281dd03220424712821d00d2073406b85750c2a26e41ce888100b300dc2824055804a015408d8fd680ab009401185d91fee07c4802403f9ea63ae480a8f7d202e3bbc02c903500c500960118dd30bb2378a011c0231ba600942f18de6804b377c0b78dd9183a002c012802d09461e846d982210bce36e4250802b002a13ec0358db0804b377c0b78dd90c7a08846ef86a502de376460e800b0bce36e401284e7064636c4014c1a1094213ea012c5e71b72377c35285271b6213bc1914023804605fc0f480bf1fe200fc2b48f79094e08842528eb30bce40340468f4f03721dd43bd8ab100523a9c541802504e6035c71a403f83d205fc7f88d73001608bc01f822b09be025a01fc5e71e9e039471a84a7023a3acc2f18eed004a) (ReplayFast.packedGroup 6 0x28c05d818b05ca2cfa00cc00b047612dc00c800d07f600da00dc00b096e000403680ab160900560058221016d002e013800a801b003c0008bc68017000c00080a900d2073400680cf03a639f406080810042002c3a79029012a2c12005c08b001e00045e38a9701362e3a001c4290002077400181cd003608740e9801b094a002c00a8023010e08cc0008025094214944408048804b01a4098402383a6030400d800b001e0004011802500962f1a014c111040638ca012cda102223882011c08b003b00044df400b83a6003c000824501ca177c29384270bc603040058be30da218640118abd011601ac4df401b83a6007c007800100360864060800301c23e74089808b137d003e034800f00fe1294007807f000204c4250842f029a0704041908303a2033a007c1d300d2000400781cd137d003e000800f005239f45c480c1010200c401c809f0e9e40a440c881316be060c5338683168d0066045809f126a0212007c243003e000403681cd0102003c060800d00422e24062808d1609003e121801f010208ac00d8001039a003c11980ae801f0004007801184660192007c1cd00da00e45c489bf160a001604680c50181000600c8001019602040e6800f03a601a401480050182019c032801105b602b4028885500aa06ac2c480b10b5a1d3c814801d1012046200ec0290356206400e8c65168100460e9800f039a01a4002806700ca030404380810486007c00880dd094a15a46448e570bb23d1401f80d10066105c247801d0d16258200ec02503550046033807b0e6e41144a380a7080500160e980c1011e01a401481d3039a021c12180b3000a011470580611b3a07a4031400583a6003c0e680b300ca01a403c8267000a05e43144005810207341438055017a027c1e8874f2052204c40c8183019220245a340018032074c0348011039a021c000823b029e009c2ae8577010218a406084290166023c002801d005601e4133808900e500ae03480290166009c31480871c12383c6188c35025e247c23680f701e62cec26e85ad1e050076034906304ce2072002c09904ce0012000c01903a607340438011003e016402980b300860074000808500b6012c0018da08003073404383fb017200046cf401d803200440e9801f039a014c059803d00860164043801d094e00ac05f83fb008900ae00c806904ce1284252807100de14440158e271c42384c61c8c3b022208740ef824d0a4a03446ff8e29068a1b8c023402b80e214440e9801f040608247198e17005638dc1268e3b1c061b8c01d404383a6007c0e68053016601640438011007a00740348029011e010402182150d960bbc02d808500de015c7108c39009e044202dc737208a027c4d64057839a01bc10182091c663104027c1df019a1222022c06100b6381a01fc1cd010e01e402e8e06807b074c0e6808700d205ec73e8065011e01e4704401180d2074c01f814f0432019c11d80270aee020401e8055035602c43a79029108a013c3f980dd047e18ac3028c29002100f601e803f80d200fc01481d300b20734060808700ce2dd4020c1ed0096388201fc06902f610a45ba81d300b2073401f808700ce08543658027000612840b881d301820734034804b1872384c2458525036a06c46f886b91c52136c0af83450c7e04ac4bd403f839a019c04380c10c52010c02580c71c49007603480271c3e012c021401981020064302801c804b00fc014401d804a08ec01380690486038435e8099003900962278044803b007428240199122018402c81cd03a601a44dc80c100ae015403a80970a420064020822b00860874012404183a60304034801b0942032c021804b187230ec0da4019812e1e840e681d30032032c0d8804101be0602015ce2b18863104015409780d207344dc805700aa06ac0e9807501821e84336801f005210c42d680a50362057c04b874f0fbe034c7158c430a2e3104250821d09b606d2069c9b900d207b4404804281a337d46cd82091be103364de81b080af033400ec17b0d9a007401e805906ca22840708015043a08a201ec23b0c0a00f4022845e807b18145138069013200f402b401d8ab6053c00e40cd82f61b341158243001e034445086bd0d7e0d9425087a10362005406640d18bb23222066c1570369032e32e8116819314545b040c78182131c548408f811e04ba00bc215029e005a044c2c105860222012c02503350316385819a817f043c0cd407580ea066a05dc0bf02450146028819a817311f40cd406d80da066a05bc1c9033502d63bb819a80e301c40cd40b39552066a049c093033502be05f81bc815b072c0cd402f805e066a00cc0bf003102ae0f5819a815302fc13440a78c8a066a052c0bf0c290286514819a813f2a640cd409d817e2f7a04dcbed0335025e5ad819a812b28640cd40918366066a047c2e303350236073819a811702d40cd4089834212d2043c0bf01ad0216092819a80fb047c0cd407b8242066a03cc0bf05f501de170819a80eb072402a407388a2054a00ec521003900461ef801080d708640654067817e052405c4017842a05ec73e81dd0006005a032c0bf00d239f417d8921039a035c0028d9d1c1608ec02e81e91c0e018e2ec8e0c80bb02fc06b892105f6001402dce0b0412367202cc5d9008b178c35f4009801204fc101813c807b)) (q (ReplayFast.packedGroup 4 0x70c033808703ba017a005c00107a2002c0068007018213a4560400d8dee0002005c0010dee004a004c00504c6070c00481d3010d00262148003015201a41da800b009a0304048874f205202540678009001e2b5a005c1d30c510016034800b03a608cc002800d01822e2c56b809b0e9e40a404a84290151003611980088017000c00081d30466001400f80690262002c0f781fb015200240608b8b16ea2b5c03f808d016a0b6c01780348017000c0e98069003e08cc00281c303b603042c4808b1716026c3a7875520521cec3e9800915ae0234050807d0aa211fc0ee840b040600a404e8eb08013000c73e80ce800b08cc0048e7d0016007c00680770009002e004800b001f39f421480a9012a003600086fd160d002e3ae9045013e0302004c00107e608cc06140038d1a0006001802d000201a45c48001001a002404080ea80130054005800300d2003c11d8001048a02044fc803903da39f40ee800913c500360058221001a0302004c23b0ad212942538008801b0f442d68019002a002c11d8589013e1d3c3a990290fb607940c181b102be00340f684dd01e1005600080811416002c11d8019002a07b40064019839a007200ac00b04420304034806f0b5a006c00a800b044208ec00781cd035a1054000801916ee13840208f15010e) (q (ReplayFast.packedGroup 2 0x1a40018038800f01a40028003004e0082002c001039a001c00280690012262c37b89c3002e39f4016897301260e841234009800605ca002c0050012074c034801f0016003400083d1000e39f406080ad09d203140468a78801b007c0e1808700ce003473e807900ca3822006ce7d0159002e00580030002) (ReplayFast.packedGroup 1 0x40800500d227b40028001039a252a000c0010442001a000c0c101160014000800301d200440034003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32818 : (runProg 6 (evenMask 217) (s32818,get4 s32818 0) p32818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h56 h64 h76 h80 h92 h99 h103 h108 h114 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u50 := (R u114 Z2522 114)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,Z7810,(R u1 Z3 1)⟩,⟨(R u80 (R u76 Z822 76) 80),Z5300,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1646 80),Z5982,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2653 u20 20) u56 56),Z6963,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u76 Z172 76),(R Z4255 u20 20),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1114,(R (R Z5439 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1947,Z6182,Z1947,Z1947⟩,⟨Z3044,Z7103,Z3044,Z3044⟩⟩,⟨⟨(R u103 Z345 103),(R Z4796 u20 20),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1254,Z5579,Z1254,Z1254⟩,⟨Z2180,(R Z6451 u92 92),Z2180,Z2180⟩,⟨(R u64 Z3283 64),(R Z7332 u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z510,Z5133,Z510,Z510⟩,⟨(R u93 Z1484 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z6656,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3528,(R Z7633 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3825,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u114 Z925 114),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R u114 Z1750 114),Z6016,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2777 114),(R Z6994 u108 108),(R u114 Z2777 114),(R u114 Z2777 114)⟩⟩,⟨⟨(R u1 Z206 1),Z4471,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1146,Z5475,Z1146,Z1146⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6238,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u64 Z3064 64),(R Z7130 u108 108),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R Z377 u16 16),Z4844,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1324,Z5618,Z1324,Z1324⟩,⟨(R u99 Z2229 99),Z6488,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3351,Z7489,Z3351,Z3351⟩⟩,⟨⟨Z550,Z5159,Z550,Z550⟩,⟨Z1500,(R (R Z5784 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2381,Z6721,Z2381,Z2381⟩,⟨Z3581,(R Z7670 u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z986 u81 81) u115 115),(R Z5361 u20 20),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1835,(R Z6074 u108 108),Z1835,Z1835⟩,⟨Z2947,Z7029,Z2947,Z2947⟩⟩,⟨⟨Z277,Z4615,Z277,Z277⟩,⟨Z1180,(R (R Z5505 u56 56) u120 120),Z1180,Z1180⟩,⟨(R (R Z2051 u39 39) u56 56),Z6355,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z3105,Z7178,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4899 u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1368,Z5662,Z1368,Z1368⟩,⟨(R Z2264 u12 12),(R Z6543 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3417,(R Z7539 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5188 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5839 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2424 109),Z6819,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3633,(R (R Z7712 u92 92) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4035 u56 56) u120 120),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1040 u92 92),(R Z5405 u20 20),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u45 Z1879 45),(R Z6126 u92 92),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2988,(R Z7061 u108 108),Z2988,Z2988⟩⟩,⟨⟨Z303,(R Z4752 u20 20),Z303,Z303⟩,⟨Z1209,Z5548,Z1209,Z1209⟩,⟨(R u109 Z2116 109),(R Z6408 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3211,Z7249,Z3211,Z3211⟩⟩,⟨⟨Z465,Z5093,Z465,Z465⟩,⟨(R Z1409 u92 92),(R (R Z5703 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2317 109),Z6610,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3464,(R Z7580 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5231 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),Z5868,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u114 (R u113 Z2555 113) 114),(R Z6865 u108 108),(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,⟨Z3718,(R Z7750 u108 108),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R Z7820 u108 108),(R u1 Z7 1)⟩,⟨Z883,Z5306,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5990,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u114 Z2670 114),Z6974,(R u114 Z2670 114),(R u114 Z2670 114)⟩⟩,⟨⟨(R u76 Z178 76),Z4359,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1121,Z5451,Z1121,Z1121⟩,⟨Z1961,Z6194,Z1961,Z1961⟩,⟨(R (R Z3049 u115 115) u121 121),Z7110,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z354,Z4804,Z354,Z354⟩,⟨(R u93 Z1281 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2185 u108 108),Z6462,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,Z7341,Z3319,Z3319⟩⟩,⟨⟨Z529,Z5143,Z529,Z529⟩,⟨(R u93 Z1488 93),(R (R Z5747 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),Z6668,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3538,(R Z7640 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R Z5334 u20 20),Z936,Z936⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6034,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R (R Z2784 u117 117) u120 120),Z6999,(R (R Z2784 u117 117) u120 120),(R (R Z2784 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4507,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,Z5479,Z1154,Z1154⟩,⟨(R u103 Z2013 103),Z6262,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z3068,(R Z7145 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u80 Z381 80),Z4861,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1353,(R (R Z5639 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u99 Z2235 99),(R (R Z6507 u92 92) u108 108),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3357,Z7502,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5164,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1504 29),Z5797,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z6728,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3589,Z7680,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1019,(R Z5375 u20 20),Z1019,Z1019⟩,⟨(R Z1841 u35 35),Z6082,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨Z2959,Z7041,Z2959,Z2959⟩⟩,⟨⟨Z289,Z4667,Z289,Z289⟩,⟨Z1186,Z5523,Z1186,Z1186⟩,⟨(R u103 Z2057 103),Z6364,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7217,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z398,Z5068,Z398,Z398⟩,⟨Z1380,Z5671,Z1380,Z1380⟩,⟨(R Z2268 u12 12),Z6550,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3427,Z7543,Z3427,Z3427⟩⟩,⟨⟨(R Z694 u16 16),(R Z5197 u20 20),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5848 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2476 80),(R Z6834 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3641,(R Z7720 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨(R u114 Z2992 114),Z7082,(R u114 Z2992 114),(R u114 Z2992 114)⟩⟩,⟨⟨Z314,Z4765,Z314,Z314⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5555 u56 56) u120 120),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2138,Z6420,Z2138,Z2138⟩,⟨(R Z3260 u128 128),Z7268,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z481 u12 12),Z5099,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1417,Z5714,Z1417,Z1417⟩,⟨(R u109 Z2321 109),Z6620,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3489,(R Z7590 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z755 80),Z5253,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1591 93),Z5915,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u114 Z2574 114),Z6876,(R u114 Z2574 114),(R u114 Z2574 114)⟩,⟨Z3726,Z7756,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R Z7825 u108 108),(R u1 Z11 1)⟩,⟨(R (R Z906 u20 20) u50 50),Z5310,(R (R Z906 u20 20) u50 50),(R (R Z906 u20 20) u50 50)⟩,⟨Z1727,(R Z6002 u108 108),Z1727,Z1727⟩,⟨(R u49 Z2687 49),Z6979,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u76 Z182 76),Z4387,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1133,(R (R Z5460 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1968,(R Z6206 u108 108),Z1968,Z1968⟩,⟨Z3055,Z7114,Z3055,Z3055⟩⟩,⟨⟨Z360,Z4816,Z360,Z360⟩,⟨Z1307,Z5588,Z1307,Z1307⟩,⟨Z2189,(R Z6468 u108 108),Z2189,Z2189⟩,⟨Z3324,(R Z7347 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z539 76),Z5147,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1492 93),Z5754,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6680,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3546,Z7646,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z959 u20 20),(R Z5345 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u115 115),Z6053,(R (R u99 (R Z1815 u97 97) 99) u115 115),(R (R u99 (R Z1815 u97 97) 99) u115 115)⟩,⟨(R (R Z2808 u39 39) u56 56),Z7013,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z257,Z4547,Z257,Z257⟩,⟨Z1165,Z5492,Z1165,Z1165⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6272,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z3072,(R Z7152 u108 108),Z3072,Z3072⟩⟩,⟨⟨Z385,Z4869,Z385,Z385⟩,⟨(R Z1357 u92 92),(R (R Z5647 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2245,(R Z6514 u92 92),Z2245,Z2245⟩,⟨Z3382,Z7507,Z3382,Z3382⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5177,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1508 29),(R (R Z5803 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z6759,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3613,(R Z7693 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3987 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,(R Z5385 u20 20),Z1027,Z1027⟩,⟨(R u99 Z1848 99),Z6102,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2968 u50 50),Z7049,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z294,Z4691,Z294,Z294⟩,⟨Z1196,(R (R Z5528 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u103 Z2063 103),(R Z6374 u108 108),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u64 Z3169 64),Z7228,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5078 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1386,Z5690,Z1386,Z1386⟩,⟨(R u45 Z2303 45),Z6558,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3452,(R Z7549 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u80 Z711 80),Z5211,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1556 29),Z5856,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),Z6842,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3674,(R Z7730 u92 92),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z148,Z4171,Z148,Z148⟩,⟨(R (R Z1091 u81 81) u117 117),Z5422,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1934,Z6146,Z1934,Z1934⟩,⟨Z3012,(R Z7088 u108 108),Z3012,Z3012⟩⟩,⟨⟨(R Z326 u39 39),(R Z4784 u20 20),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1232,(R (R Z5568 u56 56) u120 120),Z1232,Z1232⟩,⟨Z2156,Z6428,Z2156,Z2156⟩,⟨(R u64 Z3267 64),Z7285,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u76 Z489 76),Z5110,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5724,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2325 109),(R Z6634 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3496,Z7608,Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5273 u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1595 93),Z5958,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2586 49),Z6922,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3735,(R Z7798 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,Z7835,(R u65 Z21 65)⟩,⟨Z921,(R Z5314 u20 20),Z921,Z921⟩,⟨(R Z1735 u50 50),Z6008,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2754,(R Z6986 u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z187 76),Z4419,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1142,Z5466,Z1142,Z1142⟩,⟨Z1973,Z6214,Z1973,Z1973⟩,⟨Z3060,(R (R Z7121 u92 92) u108 108),Z3060,Z3060⟩⟩,⟨⟨Z369,Z4824,Z369,Z369⟩,⟨Z1319,Z5603,Z1319,Z1319⟩,⟨(R Z2211 u35 35),Z6476,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3333,Z7371,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z545 76),Z5154,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1496 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6704,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3570,Z7663,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z968,(R Z5354 u20 20),Z968,Z968⟩,⟨Z1831,Z6062,Z1831,Z1831⟩,⟨(R u103 Z2833 103),(R Z7019 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z267,Z4593,Z267,Z267⟩,⟨Z1172,Z5501,Z1172,Z1172⟩,⟨Z2041,Z6288,Z2041,Z2041⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),Z7158,(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z390 80),Z4886,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1362,Z5653,Z1362,Z1362⟩,⟨Z2253,(R Z6528 u92 92),Z2253,Z2253⟩,⟨Z3394,(R Z7512 u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5184,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5811 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),Z6801,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3617,(R Z7707 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4011,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1036 u92 92),(R (R (R Z5399 u20 20) u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1856,Z6118,Z1856,Z1856⟩,⟨Z2984,Z7056,Z2984,Z2984⟩⟩,⟨⟨Z298,(R (R Z4719 u56 56) u120 120),Z298,Z298⟩,⟨Z1200,Z5540,Z1200,Z1200⟩,⟨(R Z2082 u120 120),Z6386,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3206 u128 128),(R Z7238 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5087 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,Z5699,Z1404,Z1404⟩,⟨(R u109 Z2313 109),(R Z6603 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3458,Z7570,Z3458,Z3458⟩⟩,⟨⟨Z722,Z5221,Z722,Z722⟩,⟨(R u29 Z1566 29),(R (R Z5863 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u114 (R u113 Z2551 113) 114),Z6858,(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,⟨Z3707,Z7744,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4187,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1102,(R (R Z5427 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1941,Z6154,Z1941,Z1941⟩,⟨Z3024,Z7097,Z3024,Z3024⟩⟩,⟨⟨(R u103 Z336 103),(R Z4789 u20 20),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1250 u120 120),Z5574,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2161,Z6440,Z2161,Z2161⟩,⟨(R u64 Z3274 64),Z7320,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z5123 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1470 29),Z5736,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),(R Z6641 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3503,(R Z7613 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z5294 u56 56) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u64 Z1619 64),Z5968,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R (R Z2649 u50 50) u56 56),Z6949,(R (R Z2649 u50 50) u56 56),(R (R Z2649 u50 50) u56 56)⟩,⟨Z3758,Z7804,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,Z7813,(R u1 Z4 1)⟩,⟨(R u80 Z827 80),Z5302,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5984,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R (R (R Z2654 u20 20) u50 50) u56 56),(R Z6964 u108 108),(R (R (R Z2654 u20 20) u50 50) u56 56),(R (R (R Z2654 u20 20) u50 50) u56 56)⟩⟩,⟨⟨Z173,(R Z4301 u20 20),Z173,Z173⟩,⟨Z1116,Z5444,Z1116,Z1116⟩,⟨Z1948,Z6186,Z1948,Z1948⟩,⟨(R (R Z3046 u115 115) u121 121),Z7105,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u103 Z346 103),Z4799,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1255 29),Z5580,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,(R Z6452 u92 92),Z2182,Z2182⟩,⟨(R u64 (R Z3286 u56 56) 64),Z7333,(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩,⟨⟨Z512,(R (R Z5134 u56 56) u120 120),Z512,Z512⟩,⟨(R u93 Z1485 93),Z5744,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6658,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3531,(R Z7635 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z926,(R Z5324 u20 20),Z926,Z926⟩,⟨(R u114 Z1755 114),Z6020,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2778 114),Z6995,(R u114 Z2778 114),(R u114 Z2778 114)⟩⟩,⟨⟨(R u65 Z221 65),Z4475,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1147,Z5476,Z1147,Z1147⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6244,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u64 Z3065 64),Z7131,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4845 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1327,(R (R Z5621 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u99 Z2230 99),(R Z6496 u92 92),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3352,Z7491,Z3352,Z3352⟩⟩,⟨⟨Z554,(R (R Z5161 u56 56) u120 120),Z554,Z554⟩,⟨(R u29 Z1501 29),(R (R Z5785 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6723,Z2382,Z2382⟩,⟨Z3582,(R Z7671 u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z988 u81 81) u115 115),(R Z5366 u20 20),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1836,(R Z6076 u108 108),Z1836,Z1836⟩,⟨Z2952,Z7037,Z2952,Z2952⟩⟩,⟨⟨Z283,Z4619,Z283,Z283⟩,⟨Z1181,Z5514,Z1181,Z1181⟩,⟨(R Z2052 u39 39),Z6356,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7182,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z395,(R (R Z4900 u56 56) u120 120),Z395,Z395⟩,⟨Z1369,Z5665,Z1369,Z1369⟩,⟨(R Z2265 u12 12),(R Z6544 u108 108),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3420,Z7540,Z3420,Z3420⟩⟩,⟨⟨Z671,(R (R Z5189 u56 56) u120 120),Z671,Z671⟩,⟨(R u93 Z1533 93),(R (R Z5843 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,(R Z6822 u108 108),Z2435,Z2435⟩,⟨Z3635,(R (R Z7713 u92 92) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4039,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1041 u92 92),(R (R (R Z5408 u20 20) u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6128 u92 92),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u114 Z2989 114),Z7062,(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨Z305,Z4754,Z305,Z305⟩,⟨Z1215,Z5552,Z1215,Z1215⟩,⟨(R u109 Z2122 109),Z6410,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z3216 64),(R Z7250 u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z466,Z5096,Z466,Z466⟩,⟨(R Z1410 u92 92),(R (R Z5704 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2318 109),Z6612,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3465,(R (R Z7581 u92 92) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R Z746 u16 16),Z5232,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5869 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u114 (R u113 Z2556 113) 114),Z6869,(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,⟨Z3719,(R Z7751 u108 108),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R Z7821 u108 108),(R u1 Z8 1)⟩,⟨Z900,(R (R Z5307 u56 56) u120 120),Z900,Z900⟩,⟨Z1712,Z5992,Z1712,Z1712⟩,⟨Z2674,(R Z6975 u108 108),Z2674,Z2674⟩⟩,⟨⟨Z179,Z4363,Z179,Z179⟩,⟨Z1124,Z5455,Z1124,Z1124⟩,⟨Z1962,Z6196,Z1962,Z1962⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7111 u108 108),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z356,(R (R Z4809 u56 56) u120 120),Z356,Z356⟩,⟨(R u93 Z1286 93),Z5584,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u108 108),Z6463,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3320,(R Z7343 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z531,(R (R Z5144 u56 56) u120 120),Z531,Z531⟩,⟨(R u93 Z1489 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6674,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3540,(R Z7641 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,(R (R (R Z5336 u20 20) u56 56) u120 120),Z954,Z954⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6046,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2787,(R Z7009 u108 108),Z2787,Z2787⟩⟩,⟨⟨Z244,Z4511,Z244,Z244⟩,⟨Z1155,Z5480,Z1155,Z1155⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6264,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u64 Z3069 64),Z7146,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z382,Z4863,Z382,Z382⟩,⟨(R Z1354 u92 92),(R (R Z5643 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2238 u108 108),(R (R Z6508 u92 92) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3359,Z7504,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z593 76),Z5173,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1505 29),(R (R Z5798 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),(R Z6737 u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3591,(R Z7689 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3887,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1021,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1021,Z1021⟩,⟨(R Z1843 u35 35),Z6084,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2962,Z7043,Z2962,Z2962⟩⟩,⟨⟨Z290,(R (R Z4677 u56 56) u120 120),Z290,Z290⟩,⟨Z1191,Z5525,Z1191,Z1191⟩,⟨(R u103 Z2058 103),Z6369,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7219,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z5069 u56 56) u120 120),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1381,Z5675,Z1381,Z1381⟩,⟨(R u45 Z2299 45),Z6552,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3428,Z7544,Z3428,Z3428⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5204 u20 20) u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1553,(R (R Z5849 u56 56) u120 120),Z1553,Z1553⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6836 u92 92),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3654,(R Z7721 u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4147,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u93 Z1070 93),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1925,Z6140,Z1925,Z1925⟩,⟨(R Z2995 u121 121),Z7083,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z317,Z4770,Z317,Z317⟩,⟨Z1228,Z5556,Z1228,Z1228⟩,⟨Z2150,(R Z6422 u108 108),Z2150,Z2150⟩,⟨(R Z3261 u128 128),Z7269,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z483 u12 12),Z5103,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1420,Z5718,Z1420,Z1420⟩,⟨(R u109 Z2322 109),Z6624,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3491,(R Z7605 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z776,(R (R Z5254 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1592 93),Z5935,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),(R Z6890 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3729,Z7760,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R Z7830 u108 108),(R u1 Z18 1)⟩,⟨(R (R Z907 u20 20) u50 50),Z5311,(R (R Z907 u20 20) u50 50),(R (R Z907 u20 20) u50 50)⟩,⟨Z1730,(R Z6003 u108 108),Z1730,Z1730⟩,⟨Z2734,(R Z6982 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z183,Z4399,Z183,Z183⟩,⟨Z1135,Z5462,Z1135,Z1135⟩,⟨Z1969,(R Z6208 u108 108),Z1969,Z1969⟩,⟨Z3056,Z7116,Z3056,Z3056⟩⟩,⟨⟨Z363,Z4817,Z363,Z363⟩,⟨Z1309,Z5593,Z1309,Z1309⟩,⟨Z2192,Z6470,Z2192,Z2192⟩,⟨Z3325,Z7354,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z541 76),Z5150,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1493 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z6682,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3547,(R Z7660 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3855,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z960 u20 20),(R (R (R Z5348 u20 20) u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,Z6054,Z1818,Z1818⟩,⟨(R Z2809 u56 56),(R Z7016 u108 108),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z261,Z4551,Z261,Z261⟩,⟨Z1167,Z5493,Z1167,Z1167⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6274,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z3080,(R Z7153 u108 108),Z3080,Z3080⟩⟩,⟨⟨Z386,(R (R Z4872 u56 56) u120 120),Z386,Z386⟩,⟨Z1358,(R (R Z5648 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2247,(R Z6516 u92 92),Z2247,Z2247⟩,⟨Z3385,Z7508,Z3385,Z3385⟩⟩,⟨⟨Z618,(R (R Z5179 u56 56) u120 120),Z618,Z618⟩,⟨(R u29 Z1509 29),(R (R Z5807 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6774,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3614,(R Z7694 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3991,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1028,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1028,Z1028⟩,⟨(R u99 Z1850 99),Z6106,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2970 u50 50),Z7051,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z295,(R (R Z4695 u56 56) u120 120),Z295,Z295⟩,⟨Z1197,Z5530,Z1197,Z1197⟩,⟨(R u103 Z2065 103),Z6378,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u64 Z3173 64),Z7230,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z429,(R Z5081 u20 20),Z429,Z429⟩,⟨Z1400,Z5692,Z1400,Z1400⟩,⟨(R u45 Z2306 45),Z6560,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3454,Z7552,Z3454,Z3454⟩⟩,⟨⟨(R u80 Z713 80),Z5213,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1557 29),(R (R Z5857 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R u49 Z2505 49) u50 50),Z6843,(R (R u49 Z2505 49) u50 50),(R (R u49 Z2505 49) u50 50)⟩,⟨Z3675,(R Z7741 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z154,(R (R Z4175 u56 56) u120 120),Z154,Z154⟩,⟨Z1095,Z5424,Z1095,Z1095⟩,⟨Z1936,Z6148,Z1936,Z1936⟩,⟨Z3018,Z7093,Z3018,Z3018⟩⟩,⟨⟨Z329,(R Z4785 u20 20),Z329,Z329⟩,⟨Z1233,Z5569,Z1233,Z1233⟩,⟨Z2157,Z6430,Z2157,Z2157⟩,⟨(R u64 Z3268 64),Z7308,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5111 u56 56) u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5733,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2326 109),(R Z6636 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,Z7609,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5274,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1606,Z5960,Z1606,Z1606⟩,⟨(R u49 Z2588 49),Z6924,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3739,(R Z7800 u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,Z7840,(R u65 Z24 65)⟩,⟨(R u114 Z922 114),(R Z5317 u20 20),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R Z1736 u50 50),Z6010,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R Z2755 u50 50) u56 56),(R Z6987 u92 92),(R (R Z2755 u50 50) u56 56),(R (R Z2755 u50 50) u56 56)⟩⟩,⟨⟨Z190,(R (R Z4453 u56 56) u120 120),Z190,Z190⟩,⟨Z1143,(R (R Z5469 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1974,Z6216,Z1974,Z1974⟩,⟨Z3061,(R Z7122 u92 92),Z3061,Z3061⟩⟩,⟨⟨Z372,Z4828,Z372,Z372⟩,⟨Z1321,(R (R Z5604 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2212,Z6478,Z2212,Z2212⟩,⟨Z3335,Z7373,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z546 76),Z5155,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1497 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z6715,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3572,Z7664,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R Z5356 u20 20),Z970,Z970⟩,⟨Z1832,Z6064,Z1832,Z1832⟩,⟨(R (R (R Z2835 u115 115) u117 117) u120 120),(R Z7020 u108 108),(R (R (R Z2835 u115 115) u117 117) u120 120),(R (R (R Z2835 u115 115) u117 117) u120 120)⟩⟩,⟨⟨Z270,Z4599,Z270,Z270⟩,⟨Z1175,Z5502,Z1175,Z1175⟩,⟨Z2043,Z6350,Z2043,Z2043⟩,⟨(R (R Z3102 u92 92) u108 108),Z7161,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z391,(R (R Z4890 u56 56) u120 120),Z391,Z391⟩,⟨Z1363,Z5658,Z1363,Z1363⟩,⟨Z2254,Z6538,Z2254,Z2254⟩,⟨Z3395,(R Z7514 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5185,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),(R Z6811 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3618,(R Z7708 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1037 u92 92),(R Z5400 u20 20),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1857,Z6120,Z1857,Z1857⟩,⟨Z2985,(R Z7057 u92 92),Z2985,Z2985⟩⟩,⟨⟨Z299,Z4723,Z299,Z299⟩,⟨Z1201,Z5544,Z1201,Z1201⟩,⟨Z2083,Z6390,Z2083,Z2083⟩,⟨(R Z3207 u128 128),(R Z7240 u92 92),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z5088,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5700,Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R Z6604 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3460,(R Z7571 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z724,Z5228,Z724,Z724⟩,⟨(R u29 Z1567 29),(R (R Z5864 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u114 (R u113 Z2552 113) 114),Z6860,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,⟨Z3710,Z7745,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4239 u56 56) u120 120),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1107,Z5429,Z1107,Z1107⟩,⟨Z1943,Z6156,Z1943,Z1943⟩,⟨Z3031,Z7099,Z3031,Z3031⟩⟩,⟨⟨(R u103 Z341 103),(R Z4790 u20 20),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1251 u120 120),Z5575,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2171,Z6444,Z2171,Z2171⟩,⟨(R u64 Z3276 64),Z7322,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u76 Z500 76),Z5127,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1472 29),Z5738,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),(R Z6642 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3505,(R Z7616 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z818 80),Z5295,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u64 Z1624 64),Z5974,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R (R Z2650 u20 20) u50 50) u56 56),Z6951,(R (R (R Z2650 u20 20) u50 50) u56 56),(R (R (R Z2650 u20 20) u50 50) u56 56)⟩,⟨Z3759,Z7805,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R Z7818 u108 108),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5303 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5986 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u114 Z2668 114),(R Z6971 u92 92),(R u114 Z2668 114),(R u114 Z2668 114)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4307 u20 20),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1118,Z5447,Z1118,Z1118⟩,⟨Z1950,Z6187,Z1950,Z1950⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7107 u92 92),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z347,Z4800,Z347,Z347⟩,⟨(R u29 Z1260 29),(R (R Z5581 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2183 u108 108),Z6454,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3317,Z7335,Z3317,Z3317⟩⟩,⟨⟨Z524,Z5139,Z524,Z524⟩,⟨(R u93 Z1486 93),Z5745,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z6660,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3533,(R (R Z7636 u92 92) u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u114 Z927 114),(R Z5326 u20 20),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1756,Z6024,Z1756,Z1756⟩,⟨(R u114 Z2779 114),Z6996,(R u114 Z2779 114),(R u114 Z2779 114)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4499 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,(R (R Z5477 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6248,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z3066,Z7132,Z3066,Z3066⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4855 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1328,(R (R Z5634 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u99 Z2232 99),(R Z6504 u92 92),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3353,Z7493,Z3353,Z3353⟩⟩,⟨⟨Z557,Z5162,Z557,Z557⟩,⟨(R u29 Z1502 29),Z5786,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R Z6724 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3585,Z7675,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1016,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1016,Z1016⟩,⟨Z1837,Z6078,Z1837,Z1837⟩,⟨Z2953,Z7039,Z2953,Z2953⟩⟩,⟨⟨Z285,(R (R Z4659 u56 56) u120 120),Z285,Z285⟩,⟨Z1182,(R (R Z5517 u56 56) u120 120),Z1182,Z1182⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6358 u92 92),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7203,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z396 80),Z5059,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1370,(R (R Z5668 u56 56) u120 120),Z1370,Z1370⟩,⟨(R Z2266 u12 12),Z6546,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3422,Z7541,Z3422,Z3422⟩⟩,⟨⟨(R Z692 u16 16),(R Z5194 u20 20),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1534 93),Z5846,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 Z2452 64),Z6823,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3637,(R (R Z7715 u92 92) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,(R Z5409 u20 20),Z1042,Z1042⟩,⟨(R u109 Z1906 109),Z6130,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u114 Z2990 114),Z7064,(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨Z306,Z4758,Z306,Z306⟩,⟨(R (R Z1224 u20 20) u56 56),Z5553,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R (R Z2133 u97 97) u121 121),Z6412,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3237,(R Z7265 u108 108),Z3237,Z3237⟩⟩,⟨⟨Z476,Z5097,Z476,Z476⟩,⟨(R Z1411 u92 92),Z5705,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2319 109),Z6614,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3467,(R Z7582 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R Z747 u16 16),Z5233,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5870 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u114 (R u113 Z2557 113) 114),Z6874,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3724,(R Z7752 u108 108),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R Z7823 u108 108),(R u1 Z9 1)⟩,⟨(R Z904 u20 20),(R (R Z5308 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1723,Z5998,Z1723,Z1723⟩,⟨(R (R Z2679 u115 115) u120 120),Z6976,(R (R Z2679 u115 115) u120 120),(R (R Z2679 u115 115) u120 120)⟩⟩,⟨⟨Z180,Z4367,Z180,Z180⟩,⟨Z1131,Z5457,Z1131,Z1131⟩,⟨Z1963,Z6202,Z1963,Z1963⟩,⟨Z3052,Z7112,Z3052,Z3052⟩⟩,⟨⟨Z357,Z4810,Z357,Z357⟩,⟨(R u93 Z1292 93),Z5585,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,Z6464,Z2187,Z2187⟩,⟨Z3322,(R Z7345 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R Z534 u12 12),Z5145,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6676,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3542,Z7644,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3850,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z957 u20 20),(R Z5337 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u99 Z1800 99),Z6050,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2802,Z7010,Z2802,Z2802⟩⟩,⟨⟨Z247,(R (R Z4537 u56 56) u120 120),Z247,Z247⟩,⟨Z1158,Z5489,Z1158,Z1158⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z6266 u108 108),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u64 Z3070 64),Z7148,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z383,(R (R Z4864 u56 56) u120 120),Z383,Z383⟩,⟨(R Z1355 u92 92),Z5644,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2243,(R Z6510 u92 92),Z2243,Z2243⟩,⟨Z3373,(R Z7505 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5174 u56 56) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1506 29),Z5799,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),(R Z6741 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3594,(R (R Z7690 u92 92) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z87,Z3979,Z87,Z87⟩,⟨Z1022,(R Z5379 u20 20),Z1022,Z1022⟩,⟨(R u99 Z1845 99),Z6086,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2965,Z7045,Z2965,Z2965⟩⟩,⟨⟨Z292,(R (R Z4679 u56 56) u120 120),Z292,Z292⟩,⟨Z1193,Z5526,Z1193,Z1193⟩,⟨(R u103 Z2060 103),Z6370,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7221,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z402,(R Z5073 u20 20),Z402,Z402⟩,⟨Z1382,(R (R Z5676 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u45 Z2300 45),Z6554,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3430,(R Z7546 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z696,(R Z5205 u20 20),Z696,Z696⟩,⟨(R u29 Z1554 29),Z5850,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),Z6840,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3671,(R Z7724 u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4155,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u93 Z1076 93),(R Z5415 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1927,(R Z6142 u108 108),Z1927,Z1927⟩,⟨Z2999,Z7085,Z2999,Z2999⟩⟩,⟨⟨Z321,(R (R Z4780 u56 56) u120 120),Z321,Z321⟩,⟨Z1229,Z5566,Z1229,Z1229⟩,⟨Z2151,(R Z6424 u108 108),Z2151,Z2151⟩,⟨Z3263,(R Z7273 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u76 Z486 76),Z5108,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1426,(R (R Z5721 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u109 Z2323 109),(R Z6630 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3493,Z7606,Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z5264 u56 56) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1593 93),Z5954,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2577 49),(R Z6894 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3732,Z7761,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,Z7833,(R u65 Z19 65)⟩,⟨(R Z908 u50 50),Z5312,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R Z1733 u50 50),(R Z6004 u108 108),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2742,(R Z6984 u92 92),Z2742,Z2742⟩⟩,⟨⟨(R u76 Z184 76),Z4411,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1137,Z5463,Z1137,Z1137⟩,⟨Z1971,Z6210,Z1971,Z1971⟩,⟨(R u64 Z3058 64),(R Z7118 u92 92),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z365,Z4819,Z365,Z365⟩,⟨Z1310,(R (R Z5594 u56 56) u120 120),Z1310,Z1310⟩,⟨Z2199,Z6472,Z2199,Z2199⟩,⟨Z3326,(R Z7355 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z542 76),Z5152,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1494 93),(R (R Z5770 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),Z6684,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3550,Z7661,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3857,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z962,(R Z5349 u20 20),Z962,Z962⟩,⟨Z1829,Z6055,Z1829,Z1829⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7017 u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z262,(R (R Z4575 u56 56) u120 120),Z262,Z262⟩,⟨Z1169,(R (R Z5495 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u103 Z2027 103),Z6276,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7154 u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z387 80),Z4873,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1359 u92 92),(R (R Z5649 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2248,(R Z6520 u92 92),Z2248,Z2248⟩,⟨Z3392,Z7509,Z3392,Z3392⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5182,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),Z5809,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2411 109),Z6794,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3615,(R (R Z7705 u92 92) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4003,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1031,(R Z5387 u20 20),Z1031,Z1031⟩,⟨(R u99 Z1851 99),Z6108,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2972 u50 50),Z7054,(R Z2972 u50 50),(R Z2972 u50 50)⟩⟩,⟨⟨Z296,(R (R Z4711 u56 56) u120 120),Z296,Z296⟩,⟨Z1198,Z5537,Z1198,Z1198⟩,⟨Z2067,Z6380,Z2067,Z2067⟩,⟨Z3183,(R Z7231 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R (R Z5694 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u45 Z2307 45),Z6564,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3455,Z7559,Z3455,Z3455⟩⟩,⟨⟨Z714,Z5217,Z714,Z714⟩,⟨(R u29 Z1564 29),(R (R Z5858 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u114 (R u113 Z2549 113) 114),(R Z6856 u108 108),(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,⟨Z3691,Z7742,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4179,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1096,Z5425,Z1096,Z1096⟩,⟨Z1937,Z6150,Z1937,Z1937⟩,⟨Z3022,Z7095,Z3022,Z3022⟩⟩,⟨⟨Z332,(R Z4786 u20 20),Z332,Z332⟩,⟨Z1238,Z5572,Z1238,Z1238⟩,⟨Z2158,Z6432,Z2158,Z2158⟩,⟨(R u64 Z3270 64),Z7310,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u76 Z497 76),Z5113,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5734 u56 56) u120 120),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2328 109),(R Z6638 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3500,Z7610,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z5281 u56 56) u120 120),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u64 Z1613 64),Z5962,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u49 Z2590 49),(R Z6925 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3741,(R Z7801 u108 108),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,Z7844,(R u65 Z25 65)⟩,⟨Z923,(R Z5318 u20 20),Z923,Z923⟩,⟨(R Z1737 u50 50),Z6012,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R (R Z2756 u50 50) u56 56),(R Z6989 u92 92),(R (R Z2756 u50 50) u56 56),(R (R Z2756 u50 50) u56 56)⟩⟩,⟨⟨Z194,(R (R Z4455 u56 56) u120 120),Z194,Z194⟩,⟨Z1144,Z5472,Z1144,Z1144⟩,⟨Z1975,Z6218,Z1975,Z1975⟩,⟨Z3062,(R Z7126 u92 92),Z3062,Z3062⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4834 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1322,(R (R Z5613 u56 56) u120 120),Z1322,Z1322⟩,⟨(R Z2214 u35 35),Z6482,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3337,(R Z7381 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z547 76),Z5156,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1498 93),Z5780,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6719,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3574,Z7665,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z979,(R (R (R Z5359 u20 20) u56 56) u120 120),Z979,Z979⟩,⟨Z1833,Z6070,Z1833,Z1833⟩,⟨(R u49 Z2895 49),Z7022,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z272,(R (R Z4607 u56 56) u120 120),Z272,Z272⟩,⟨Z1177,(R (R Z5503 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2045,Z6353,Z2045,Z2045⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),Z7165,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z392,(R (R Z4894 u56 56) u120 120),Z392,Z392⟩,⟨Z1366,(R (R Z5659 u56 56) u120 120),Z1366,Z1366⟩,⟨Z2256,Z6540,Z2256,Z2256⟩,⟨Z3401,Z7523,Z3401,Z3401⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5186,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),(R (R Z5813 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6813,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3620,(R Z7709 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4031,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,(R Z5401 u20 20),Z1038,Z1038⟩,⟨Z1860,Z6122,Z1860,Z1860⟩,⟨(R u114 Z2986 114),Z7058,(R u114 Z2986 114),(R u114 Z2986 114)⟩⟩,⟨⟨Z300,Z4731,Z300,Z300⟩,⟨Z1203,Z5545,Z1203,Z1203⟩,⟨(R u45 Z2084 45),Z6402,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3208 u128 128),(R Z7242 u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z455,Z5091,Z455,Z455⟩,⟨(R Z1407 u92 92),Z5701,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2315 109),Z6606,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3462,Z7576,Z3462,Z3462⟩⟩,⟨⟨Z741,Z5229,Z741,Z741⟩,⟨(R u29 Z1568 29),(R (R Z5865 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u114 (R u113 Z2553 113) 114),(R Z6863 u108 108),(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,⟨Z3715,(R Z7748 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4247,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1108,Z5430,Z1108,Z1108⟩,⟨Z1945,Z6160,Z1945,Z1945⟩,⟨Z3032,(R Z7100 u108 108),Z3032,Z3032⟩⟩,⟨⟨(R u103 Z342 103),(R Z4792 u20 20),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1252 u120 120),(R (R Z5577 u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2172,(R Z6449 u92 92),Z2172,Z2172⟩,⟨(R u64 Z3277 64),Z7324,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u76 Z501 76),Z5128,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1477 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),(R Z6644 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3506,Z7618,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5297,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1627 u16 16),Z5978,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R (R Z2651 u20 20) u50 50) u56 56),Z6956,(R (R (R Z2651 u20 20) u50 50) u56 56),(R (R (R Z2651 u20 20) u50 50) u56 56)⟩,⟨Z3761,Z7806,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3774,(R Z7819 u108 108),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5305,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5988 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u114 Z2669 114),Z6972,(R u114 Z2669 114),(R u114 Z2669 114)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4355 u56 56) u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1119,(R (R Z5450 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1957,Z6188,Z1957,Z1957⟩,⟨(R Z3048 u121 121),Z7108,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z353,Z4803,Z353,Z353⟩,⟨(R u29 Z1261 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2184 u108 108),Z6456,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3318,(R Z7336 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z525,Z5141,Z525,Z525⟩,⟨(R u93 Z1487 93),Z5746,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),Z6664,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3536,(R Z7637 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z930 u81 81),(R Z5330 u20 20),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1760 u97 97),Z6030,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2780,Z6997,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z227 65),Z4503,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1149,Z5478,Z1149,Z1149⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6256,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z3067,Z7133,Z3067,Z3067⟩⟩,⟨⟨Z380,Z4859,Z380,Z380⟩,⟨Z1330,Z5635,Z1330,Z1330⟩,⟨(R u99 Z2233 99),(R (R Z6506 u92 92) u108 108),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3355,(R Z7501 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z564,Z5163,Z564,Z564⟩,⟨(R u29 Z1503 29),Z5788,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6726,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3586,Z7676,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1018,(R Z5373 u20 20),Z1018,Z1018⟩,⟨Z1838,Z6080,Z1838,Z1838⟩,⟨Z2958,Z7040,Z2958,Z2958⟩⟩,⟨⟨Z286,Z4663,Z286,Z286⟩,⟨Z1184,Z5522,Z1184,Z1184⟩,⟨(R (R Z2055 u39 39) u56 56),Z6362,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7207,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 Z397 80),Z5062,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1374,Z5669,Z1374,Z1374⟩,⟨(R Z2267 u12 12),Z6548,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3424,Z7542,Z3424,Z3424⟩⟩,⟨⟨(R Z693 u16 16),(R Z5196 u20 20),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5847 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2457 u16 16),(R Z6831 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3639,(R (R Z7716 u92 92) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4047,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u29 Z1044 29),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6132,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2991,Z7065,Z2991,Z2991⟩⟩,⟨⟨Z308,(R (R Z4764 u56 56) u120 120),Z308,Z308⟩,⟨(R (R Z1226 u20 20) u56 56),Z5554,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2136,Z6418,Z2136,Z2136⟩,⟨(R Z3258 u128 128),Z7266,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z478,(R (R Z5098 u56 56) u120 120),Z478,Z478⟩,⟨Z1414,(R (R Z5713 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2320 109),Z6618,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3488,Z7589,Z3488,Z3488⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5243 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5871 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u114 (R u113 Z2558 113) 114),Z6875,(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,⟨Z3725,Z7754,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3797,(R Z7824 u108 108),(R u1 Z10 1)⟩,⟨(R (R Z905 u20 20) u50 50),(R (R Z5309 u56 56) u120 120),(R (R Z905 u20 20) u50 50),(R (R Z905 u20 20) u50 50)⟩,⟨Z1725,Z6000,Z1725,Z1725⟩,⟨(R u49 Z2682 49),Z6977,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z181 76),Z4375,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1132,Z5459,Z1132,Z1132⟩,⟨Z1966,Z6204,Z1966,Z1966⟩,⟨Z3054,Z7113,Z3054,Z3054⟩⟩,⟨⟨Z359,Z4814,Z359,Z359⟩,⟨(R (R Z1304 u81 81) u121 121),Z5586,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R Z2188 u108 108),(R Z6466 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3323,(R (R Z7346 u92 92) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z536 u12 12),Z5146,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1491 93),Z5750,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6678,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3545,(R Z7645 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3852,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z958 u20 20),(R Z5342 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6052,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2805,Z7011,Z2805,Z2805⟩⟩,⟨⟨Z249,(R (R Z4539 u56 56) u120 120),Z249,Z249⟩,⟨Z1160,(R (R Z5490 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z6268 u108 108),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u64 Z3071 64),Z7150,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u80 Z384 80),Z4865,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1356 u92 92),Z5645,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2244,(R Z6512 u92 92),Z2244,Z2244⟩,⟨Z3375,Z7506,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5176,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1507 29),Z5800,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z6743,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3595,(R Z7692 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,(R Z3985 u20 20),Z88,Z88⟩,⟨Z1025,(R Z5383 u20 20),Z1025,Z1025⟩,⟨(R u99 Z1847 99),Z6092,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2967 u50 50),Z7048,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z293,Z4687,Z293,Z293⟩,⟨Z1195,Z5527,Z1195,Z1195⟩,⟨(R u103 Z2061 103),Z6372,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3158,(R Z7227 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z406,(R Z5076 u20 20),Z406,Z406⟩,⟨Z1383,(R (R Z5689 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2302 45),Z6556,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3451,(R Z7547 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u80 Z708 80),Z5208,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1555 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),(R Z6841 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3672,(R Z7725 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,⟨(R u93 Z1082 93),(R Z5416 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1931,(R Z6144 u108 108),Z1931,Z1931⟩,⟨Z3009,Z7087,Z3009,Z3009⟩⟩,⟨⟨(R Z323 u39 39),Z4783,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1230,Z5567,Z1230,Z1230⟩,⟨Z2152,Z6426,Z2152,Z2152⟩,⟨(R u64 Z3265 64),Z7278,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u76 Z488 76),Z5109,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5723,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2324 109),(R Z6632 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3495,Z7607,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5267,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1594 93),Z5956,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2579 49),Z6907,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3733,(R Z7797 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,Z7834,(R u65 Z20 65)⟩,⟨Z920,(R Z5313 u20 20),Z920,Z920⟩,⟨Z1734,Z6006,Z1734,Z1734⟩,⟨Z2743,(R (R Z6985 u92 92) u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u76 Z185 76),Z4415,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1140,Z5464,Z1140,Z1140⟩,⟨Z1972,Z6212,Z1972,Z1972⟩,⟨(R u64 Z3059 64),(R Z7120 u92 92),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z366,(R (R Z4822 u56 56) u120 120),Z366,Z366⟩,⟨Z1315,Z5598,Z1315,Z1315⟩,⟨(R Z2210 u35 35),Z6474,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3328,(R Z7370 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z5153 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1495 93),Z5771,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),Z6692,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3566,Z7662,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,(R Z5353 u20 20),Z967,Z967⟩,⟨Z1830,(R Z6058 u92 92),Z1830,Z1830⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z7018 u108 108),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z263,Z4579,Z263,Z263⟩,⟨Z1170,(R (R Z5499 u56 56) u120 120),Z1170,Z1170⟩,⟨Z2030,Z6284,Z2030,Z2030⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7156 u108 108),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4885 u56 56) u120 120),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1360,Z5650,Z1360,Z1360⟩,⟨Z2250,(R Z6524 u92 92),Z2250,Z2250⟩,⟨Z3393,Z7510,Z3393,Z3393⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5183 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5810,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6798,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3616,(R Z7706 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4009,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1034,(R Z5388 u20 20),Z1034,Z1034⟩,⟨(R u99 Z1854 99),Z6114,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u114 Z2983 114),Z7055,(R u114 Z2983 114),(R u114 Z2983 114)⟩⟩,⟨⟨Z297,(R (R Z4715 u56 56) u120 120),Z297,Z297⟩,⟨Z1199,(R (R Z5538 u56 56) u120 120),Z1199,Z1199⟩,⟨Z2069,Z6382,Z2069,Z2069⟩,⟨(R Z3205 u128 128),Z7235,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5085 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,(R (R Z5698 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u45 Z2312 45),(R Z6602 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3456,(R Z7567 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z715,(R (R Z5218 u56 56) u120 120),Z715,Z715⟩,⟨(R u29 Z1565 29),(R (R Z5859 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u114 (R u113 Z2550 113) 114),Z6857,(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,⟨Z3694,Z7743,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4183,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1101,Z5426,Z1101,Z1101⟩,⟨Z1940,Z6152,Z1940,Z1940⟩,⟨Z3023,(R Z7096 u92 92),Z3023,Z3023⟩⟩,⟨⟨(R u103 Z335 103),(R Z4787 u20 20),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1239,(R (R Z5573 u56 56) u120 120),Z1239,Z1239⟩,⟨Z2159,Z6434,Z2159,Z2159⟩,⟨(R u64 Z3271 64),Z7312,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u76 Z498 76),Z5122,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1469 29),Z5735,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,(R Z6640 u108 108),Z2329,Z2329⟩,⟨Z3501,(R Z7612 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5292,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1617,Z5966,Z1617,Z1617⟩,⟨Z2628,Z6947,Z2628,Z2628⟩,⟨Z3756,Z7803,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3824,Z7846,(R u65 Z28 65)⟩,⟨(R u114 Z924 114),(R Z5320 u20 20),(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1749,Z6014,Z1749,Z1749⟩,⟨(R (R Z2757 u50 50) u56 56),Z6993,(R (R Z2757 u50 50) u56 56),(R (R Z2757 u50 50) u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4459,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1145,Z5474,Z1145,Z1145⟩,⟨Z1976,Z6222,Z1976,Z1976⟩,⟨(R u64 Z3063 64),Z7129,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z375 u16 16),Z4839,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1323,Z5614,Z1323,Z1323⟩,⟨(R Z2215 u35 35),Z6484,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3339,Z7390,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z548 76),Z5158,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1499 93),(R (R Z5783 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),(R Z6720 u92 92),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3575,(R Z7667 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z985 u81 81) u115 115),(R Z5360 u20 20),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1834,Z6072,Z1834,Z1834⟩,⟨Z2946,Z7024,Z2946,Z2946⟩⟩,⟨⟨Z276,Z4611,Z276,Z276⟩,⟨Z1179,(R (R Z5504 u56 56) u120 120),Z1179,Z1179⟩,⟨Z2048,Z6354,Z2048,Z2048⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z7168,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4898 u56 56) u120 120),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1367,Z5660,Z1367,Z1367⟩,⟨Z2259,(R Z6542 u108 108),Z2259,Z2259⟩,⟨Z3413,Z7527,Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5187 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5814,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6818 u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3632,(R Z7710 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4033 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1039 u92 92),(R (R (R Z5404 u20 20) u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1870 u108 108),Z6124,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u114 Z2987 114),Z7060,(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨Z302,Z4751,Z302,Z302⟩,⟨Z1204,(R (R Z5547 u56 56) u120 120),Z1204,Z1204⟩,⟨(R u109 Z2110 109),Z6404,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3209,(R Z7245 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z459,Z5092,Z459,Z459⟩,⟨(R Z1408 u92 92),(R (R Z5702 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),Z6608,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3463,(R Z7578 u92 92),Z3463,Z3463⟩⟩,⟨⟨Z742,Z5230,Z742,Z742⟩,⟨(R u29 Z1569 29),Z5867,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u114 (R u113 Z2554 113) 114),(R Z6864 u108 108),(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,⟨Z3716,(R Z7749 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4251,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1111,Z5434,Z1111,Z1111⟩,⟨Z1946,Z6178,Z1946,Z1946⟩,⟨Z3035,Z7101,Z3035,Z3035⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4795 u20 20) u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1253 u120 120),Z5578,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2179,(R Z6450 u92 92),Z2179,Z2179⟩,⟨(R u64 Z3280 64),(R Z7325 u108 108),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z504,Z5131,Z504,Z504⟩,⟨(R u29 Z1483 29),Z5741,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),Z6654,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3527,Z7625,Z3527,Z3527⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5299 u56 56) u120 120),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u80 Z1640 80),Z5980,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2652 u20 20) u50 50),Z6961,(R (R Z2652 u20 20) u50 50),(R (R Z2652 u20 20) u50 50)⟩,⟨Z3763,Z7809,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32818 ok32818)
