import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s32434 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 1062963869054238800) (lf 57349)) (node (lf 11745419399) (lf 117660831105102) (lf 11745419399) (lf 11745419399)) (node (lf 125908377247941) (lf 7896125293534955274286) (lf 125908377247941) (lf 125908377247941)) (node (lf 6912794663) (lf 1130517865209397262) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004103) (lf 963856087936163868) (lf 13490004103) (lf 13490004103)) (node (lf 61026184060967) (lf 1080958479038251036) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 131953475715124) (lf 130305886871693) (lf 130305886871693)) (node (lf 9372026984762366017710) (lf 138000521412656) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 82814444134824463330082835) (lf 819750793317302307) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 9297942726354516951070) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003847) (lf 963875879816708160) (lf 65426781003847) (lf 65426781003847)) (node (lf 2089213) (lf 936823494652919816) (lf 2089213) (lf 2089213))) (node (node (lf 1302683) (lf 1135014320695902262) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 7896071249239915102252) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 1135039061720793172) (lf 8523604055) (lf 8523604055)) (node (lf 3506479) (lf 936831191234314262) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11812520072) (lf 116554675683395) (lf 11812520072) (lf 11812520072)) (node (lf 127008023044231) (lf 1080981569990737966) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 1130534358286712852) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167620109) (lf 878307491057238046) (lf 5167620109) (lf 5167620109)) (node (lf 131403384938639) (lf 7527091322972686172188) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 1080973873946099766) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990771) (lf 1130517868833275972) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670547) (lf 131954482987054) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 1080973872335487006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1745097) (lf 954873078608461896) (lf 1745097) (lf 1745097)) (node (lf 3326211) (lf 6051207673089068548108) (lf 3326211) (lf 3326211))) (node (node (lf 10551960965571011592206) (lf 105564055797824) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 1135001672419491884) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 137999849668635) (lf 942181) (lf 942181)) (node (lf 3408193) (lf 7674728331454972461094) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 1144031961552699459) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874249) (lf 9371765743541136310324) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307900154029) (lf 1130500274499485732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080497675) (lf 783720896249823267) (lf 2080497675) (lf 2080497675)) (node (lf 12953460911) (lf 1080976071224557596) (lf 12953460911) (lf 12953460911)) (node (lf 131955422757064) (lf 9298122883533751631926) (lf 131955422757064) (lf 131955422757064)) (node (lf 13724936101521842143284) (lf 1130533262801600592) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3691241495) (lf 918841538447507508) (lf 3691241495) (lf 3691241495)) (node (lf 1405158271937331252) (lf 1144046257351671838) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827027) (lf 954875277631717452) (lf 1827027) (lf 1827027)) (node (lf 3391763) (lf 936825696226508812) (lf 3391763) (lf 3391763))) (node (node (lf 319523) (lf 109956397858883) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 7084360467899201519662) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 137997836943368) (lf 1892515) (lf 1892515)) (node (lf 3391821) (lf 936845486496284720) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4765048839) (lf 711654507528044572) (lf 4765048839) (lf 4765048839)) (node (lf 95119232770189) (lf 139654083887139) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 7896125296833490157620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 91266444738587) (lf 1957999) (lf 1957999))) (node (node (lf 1006739465) (lf 954870334929666092) (lf 1006739465) (lf 1006739465)) (node (lf 16308953267) (lf 1144000075715575836) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 7822338327135587500096) (lf 16309182611) (lf 16309182611)) (node (lf 2056435) (lf 6493884492663606050824) (lf 2056435) (lf 2056435))) (node (node (lf 963870386419851398) (lf 1144013269854871604) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564851) (lf 7527082324569524437036) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 1144030862041055310) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 6493929535256949604372) (lf 3522847) (lf 3522847))) (node (node (lf 12148056197) (lf 112156629106723) (lf 12148056197) (lf 12148056197)) (node (lf 581699) (lf 9371765740242601426990) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1130517865075179532) (lf 7852564517) (lf 7852564517)) (node (lf 3424599) (lf 129750291808312) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 129750291873900) (lf 1138821)) (node (lf 15503515783) (lf 13087014990) (lf 15503515783) (lf 15503515783)) (node (lf 8412634141899923931268) (lf 9371864819434403758126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130857387475110) (lf 1130534357884059662) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 80396297311661228071944203) (lf 131954482839580) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 91276186993368266130636814) (lf 6715398554930970476572) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323533) (lf 1144046258828066868) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 138002668585016) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013723795) (lf 878307492130979886) (lf 12013723795) (lf 12013723795)) (node (lf 99517749035156) (lf 810734800788160542) (lf 99517749035156) (lf 99517749035156)) (node (lf 12618104422856248672278) (lf 131954281021504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089153) (lf 882780300735184904) (lf 2089153) (lf 2089153))) (node (node (lf 10478020865789331144716) (lf 900827140743299136) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559221) (lf 9371810775139363586092) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 1135024762163822678) (lf 8523603999) (lf 8523603999)) (node (lf 3424565) (lf 792723698129174564) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 2483101701) (lf 2483101701)) (node (lf 3020251147) (lf 131955624009812) (lf 3020251147) (lf 3020251147)) (node (lf 8486466154191170060422) (lf 1135002771931267118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478797) (lf 1130500273559961622) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112710479093899) (lf 89620801503262) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715651726) (lf 1080963976596471836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 918834385984782390) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986896947) (lf 138001863573572) (lf 7986896947) (lf 7986896947))) (node (node (lf 117110136348821) (lf 1144009971319988270) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407757334) (lf 9371864810638310735902) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 1135017065582428232) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 7674584201973245181964) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 131954281570368) (lf 12819095703) (lf 12819095703)) (node (lf 4228309023) (lf 9371900847131911159852) (lf 4228309023) (lf 4228309023)) (node (lf 942187) (lf 1130481580922486792) (lf 942187) (lf 942187)) (node (lf 3522881) (lf 882802288551723056) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 16107724896) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 7822284277342989189172) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104396091565) (lf 1130512369127571492) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301723143) (lf 819749693805658147) (lf 5301723143) (lf 5301723143)) (node (lf 16174686381) (lf 85768350056476) (lf 16174686381) (lf 16174686381)) (node (lf 131955422757064) (lf 1144014369366736950) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826975162423) (lf 138004682096744) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 47832446984211) (lf 954862082686738484) (lf 47832446984211) (lf 47832446984211)) (node (lf 499739) (lf 7084333445201925619756) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 1080981572004003916) (lf 2056403) (lf 2056403)) (node (lf 3490073) (lf 7305586271203111387150) (lf 3490073) (lf 3490073))) (node (node (lf 1368227) (lf 109957605818435) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 7896017207143898185774) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 137997837058056) (lf 1990851) (lf 1990851)) (node (lf 3408207) (lf 936845487435808816) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355786375) (lf 810733699330375708) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 1144052852273938499) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053954476615417994) (lf 9371864822732938641460) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826438291535) (lf 137999850307622) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435940873) (lf 107213927219244) (lf 5435940873) (lf 5435940873)) (node (lf 31339638579237) (lf 6420241643651337650206) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 9298077853035035983936) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050675216444) (lf 7674512142180183867400) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825393673) (lf 864791188510081078) (lf 3825393673) (lf 3825393673)) (node (lf 1466523) (lf 9297969755648862617644) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 1144031961552699470) (lf 16980353237) (lf 16980353237)) (node (lf 3326245) (lf 792714902036152340) (lf 3326245) (lf 3326245))) (node (node (lf 125906229502117) (lf 131955086164003) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 7822284274044454305838) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 137998105477132) (lf 15369543845) (lf 15369543845)) (node (lf 3391835) (lf 8707800059272789360708) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1138823) (lf 1138823)) (node (lf 11879637157) (lf 138549404860494) (lf 11879637157) (lf 11879637157)) (node (lf 47834058006599) (lf 131953072914478) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621353597059760200) (lf 1130494775867523092) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11476787339) (lf 1144021518205829148) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 783712103512260636) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 864791189248278582) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194321) (lf 130849266139163) (lf 16175194321) (lf 16175194321))) (node (node (lf 5704425491) (lf 107214061289518) (lf 5704425491) (lf 5704425491)) (node (lf 65424767508531) (lf 7527091324072197799966) (lf 65424767508531) (lf 65424767508531)) (node (lf 14967038151) (lf 1144046259633373248) (lf 14967038151) (lf 14967038151)) (node (lf 16980517057) (lf 936823497069035528) (lf 16980517057) (lf 16980517057))) (node (node (lf 85837127663780156267462668) (lf 105558351306816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 918828887218683948) (lf 12685058221) (lf 12685058221)) (node (lf 139652943757470) (lf 9372081014206750490710) (lf 139652943757470) (lf 139652943757470)) (node (lf 3506487) (lf 936838889426518052) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3228023) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 1144030862041055299) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 9372080992216517935150) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930162339885) (lf 1130512368188047382) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 112711552835717) (lf 89620801650718) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 7822284264148849655836) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412361) (lf 100062001217590) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329415221) (lf 108858631045147) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 954862087519248530) (lf 819754092724666420) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 104465887019158) (lf 9298113863140357341214) (lf 104465887019158) (lf 104465887019158)) (node (lf 778315) (lf 9372081006510169096264) (lf 778315) (lf 778315)) (node (lf 3391755) (lf 7674638245168773726220) (lf 3391755) (lf 3391755))) (node (node (lf 8191210140077751713934) (lf 1135012667535679552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 9371909854331165917228) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 1130494775062216712) (lf 1892581) (lf 1892581)) (node (lf 3293509) (lf 1062946276330897456) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 138551552344160) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 9298023803242437673012) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307497500845) (lf 1130534359360454692) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43433863667727) (lf 864785690951942188) (lf 43433863667727) (lf 43433863667727)) (node (lf 3691421747) (lf 1080980469271134236) (lf 3691421747) (lf 3691421747)) (node (lf 7718232147) (lf 900825483825446976) (lf 7718232147) (lf 7718232147)) (node (lf 13798732086116386258998) (lf 138004547928172) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 100615985488007) (lf 98966986031156) (lf 100615985488007) (lf 100615985488007)) (node (lf 516123) (lf 7895990184446622285868) (lf 516123) (lf 516123)) (node (lf 1810525) (lf 1135019264605683788) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 7674638246268285353998) (lf 3473693) (lf 3473693))) (node (node (lf 29140078338053) (lf 1135017070347386952) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047669808) (lf 9371756733043346669614) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 1130493675819008012) (lf 7315726437) (lf 7315726437)) (node (lf 3277139) (lf 936856480001851448) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208417415) (lf 864776894858919964) (lf 11208417415) (lf 11208417415)) (node (lf 6936768500368374268044) (lf 7822131141761518780444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1144013269854961716) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538450182190) (lf 138000520904752) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5436219405) (lf 1135001675037114412) (lf 5436219405) (lf 5436219405)) (node (lf 31339638464533) (lf 7527046288075924013086) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879364) (lf 105559559356480) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2089087) (lf 747672308692598792) (lf 2089087) (lf 2089087))) (node (node (lf 153935386165268) (lf 100066497658934) (lf 153935386165268) (lf 153935386165268)) (node (lf 9224227824150015983770) (lf 7896026213243641315372) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 138554572243022) (lf 16980353181) (lf 16980353181)) (node (lf 3309863) (lf 81370840236052) (lf 3309863) (lf 3309863))) (node (node (lf 30239724199943) (lf 1135019264605519939) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 9298023799943902789678) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 1130494775464869902) (lf 7986815079) (lf 7986815079)) (node (lf 3408225) (lf 1062957272118689860) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3211631) (lf 1204363) (lf 1204363)) (node (lf 96768164659336) (lf 139646433083459) (lf 96768164659336) (lf 96768164659336)) (node (lf 98531217785703672605851654) (lf 1080980470479093806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742795) (lf 1130511268542185492) (lf 7315742795) (lf 7315742795))) (node (node (lf 3020005387) (lf 810734798842003486) (lf 3020005387) (lf 3020005387)) (node (lf 131403519221903) (lf 6715425576528734748700) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806791) (lf 1080969475899523126) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175177905) (lf 891820483057057819) (lf 16175177905) (lf 16175177905))) (node (node (lf 5704425477) (lf 95663954616366) (lf 5704425477) (lf 5704425477)) (node (lf 30239992635415) (lf 7822284265248361283614) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 109957605867592) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3187075) (lf 639588116658765836) (lf 3187075) (lf 3187075))) (node (node (lf 14832345229) (lf 954870336271843392) (lf 14832345229) (lf 14832345229)) (node (lf 16980091053) (lf 9371864818334892130348) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348688) (lf 1144052859924365436) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473723) (lf 1062939679932645412) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3342711) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 131955757334595) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 7896026217641687826484) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873101) (lf 1130533258909286422) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828891447050372) (lf 1134996726899245086) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369129474381430828) (lf 1080973872201269276) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6510223437) (lf 1080980471015964726) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781798484) (lf 138001997791302) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2080563219) (lf 864790088998453300) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558581) (lf 131951999320094) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 131955086180428) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 7674737324360576057356) (lf 3457297) (lf 3457297))) (node (node (lf 12886196380) (lf 1144019866924638272) (lf 12886196380) (lf 12886196380)) (node (lf 17114341567) (lf 1135039059036438572) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 891787497707888648) (lf 1876131) (lf 1876131)) (node (lf 3293511) (lf 7674728336952530599984) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 139651063988320) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399305) (lf 9298059832039456702516) (lf 14027399305) (lf 14027399305)) (node (lf 8855504637150434525356) (lf 1130511269750145062) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 86871016292486) (lf 918841537910636588) (lf 86871016292486) (lf 86871016292486)) (node (lf 12282405043) (lf 1080981568782778396) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1080973874617188416) (lf 16309199059) (lf 16309199059)) (node (lf 1024123) (lf 138004547944556) (lf 1024123) (lf 1024123))) (node (node (lf 819742003734659206) (lf 131953475477556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564861) (lf 9371729710346070769708) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 9372081008709192351820) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 8707800029585975410702) (lf 3408159) (lf 3408159))) (node (node (lf 10773348927598900822020) (lf 954875276826345539) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559217) (lf 819750794927980590) (lf 12953559217) (lf 12953559217)) (node (lf 7852630117) (lf 137998104985612) (lf 7852630117) (lf 7852630117)) (node (lf 3391829) (lf 1071971067906097208) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 85767142006812) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 6715389547731715719196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 963869282746941492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735727) (lf 138000521297968) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1225023082331226124) (lf 1144021519279570988) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 93089501971846011145191444) (lf 6715398556030482104350) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295802005) (lf 954868680561950784) (lf 14295802005) (lf 14295802005)) (node (lf 14093884496544365527102) (lf 7674638242969750470664) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 253979) (lf 131953610481718) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 9371765739143089799212) (lf 4362575901) (lf 4362575901)) (node (lf 6510338127) (lf 1080981572540874836) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 7674584207470803320854) (lf 3457325) (lf 3457325))) (node (node (lf 10847144907794593103878) (lf 116559171977294) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943859833552900) (lf 1080973873409228846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 882783596853813262) (lf 7449927751) (lf 7449927751)) (node (lf 3514795) (lf 1062963868517335120) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3260771) (lf 1062963869188456528) (lf 286725)) (node (lf 15503581351) (lf 6443089955) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 918829987938271278) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 137998239596558) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490004101) (lf 85768349966364) (lf 13490004101) (lf 13490004101)) (node (lf 61026184060943) (lf 9297933718055750565916) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323589) (lf 1135006070466150452) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317913796782) (lf 138001863180344) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10134659219) (lf 864786790262095907) (lf 10134659219) (lf 10134659219)) (node (lf 846776247694688404) (lf 9371729702649489375262) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 47834326425623) (lf 1080981571198697536) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114833137) (lf 74774709993480) (lf 17114833137) (lf 17114833137))) (node (node (lf 1269907) (lf 1144014369366499382) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 864785692898099244) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 1144046260975550548) (lf 6376054815) (lf 6376054815)) (node (lf 3522863) (lf 8781587010278994346006) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1089541) (lf 3195253) (lf 1089541) (lf 1089541)) (node (lf 11812503688) (lf 116561319559252) (lf 11812503688) (lf 11812503688)) (node (lf 1035945575462789314) (lf 9298122879135705120814) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040943787) (lf 137998642348052) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167751181) (lf 900806791725080606) (lf 5167751181) (lf 5167751181)) (node (lf 7010555477762724118670) (lf 819740899323330588) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100948774286038799349235726) (lf 9298059833138968330294) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986913395) (lf 138001863475268) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 1135002774548742190) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 7896125284738862252062) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14363033800) (lf 963880277863219272) (lf 14363033800) (lf 14363033800)) (node (lf 3350935) (lf 6493929530858903093260) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399830) (lf 105559559266368) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 1144008871808450604) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 138000520839195) (lf 827459) (lf 827459)) (node (lf 3440961) (lf 7674737338654227218470) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 16106913827) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101424440460528091144) (lf 7379562419573154644020) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507057823949) (lf 90163711868955) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5301723147) (lf 878297596391964716) (lf 5301723147) (lf 5301723147)) (node (lf 16174686383) (lf 9298077833243826683932) (lf 16174686383) (lf 16174686383)) (node (lf 14027423944) (lf 9371909859828724056118) (lf 14027423944) (lf 14027423944)) (node (lf 69826975260759) (lf 1130534362313244752) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5838725143) (lf 98961281417251) (lf 5838725143) (lf 5838725143)) (node (lf 516157) (lf 9372080983420424912926) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 1080980472492359756) (lf 1827019) (lf 1827019)) (node (lf 3375385) (lf 1062926485793112076) (lf 3375385) (lf 3375385))) (node (node (lf 352291) (lf 109964249645128) (lf 352291) (lf 352291)) (node (lf 17114325167) (lf 7527082325669036064814) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 1130533257969762312) (lf 1990891) (lf 1990891)) (node (lf 3457357) (lf 8707800048277673082928) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9597689991) (lf 878296495806578716) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 139654084190334) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 918833286473154612) (lf 15772262603) (lf 15772262603)) (node (lf 69826438324303) (lf 137999850209318) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288457229) (lf 963864884029186092) (lf 3288457229) (lf 3288457229)) (node (lf 16308920467) (lf 1135039057962696732) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 7896125303430559924288) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056427) (lf 7674476113383164837896) (lf 2056427) (lf 2056427))) (node (node (lf 7896026205551422750854) (lf 1144021519816441908) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 810742496161595436) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 117654187327566) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 7674521155976508391444) (lf 3178789) (lf 3178789))) (node (node (lf 15369412773) (lf 112161125564492) (lf 15369412773) (lf 15369412773)) (node (lf 614467) (lf 7379562416274619760686) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 137998105378828) (lf 6778560549) (lf 6778560549)) (node (lf 3490135) (lf 7674737355146901635140) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 16107462734) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 954858784151945262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059760200) (lf 137998239711246) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9597722763) (lf 1134992876326379548) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 7084333436405832597532) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 9372080995515052818484) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194349) (lf 6979780635) (lf 16175194349) (lf 16175194349))) (node (node (lf 7748434236364146507923) (lf 900827139535339566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 1080962877219045406) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038389123694614) (lf 1135012667535917120) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114734785) (lf 7674737322161552801800) (lf 17114734785) (lf 17114734785))) (node (node (lf 10478164980977407000588) (lf 918841539252813888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559213) (lf 900814488709169196) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 1144031961552781398) (lf 17114587351) (lf 17114587351)) (node (lf 3522869) (lf 936838887815708708) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 4630585349) (lf 4630585349)) (node (lf 7181033515) (lf 1135023662652096579) (lf 7181033515) (lf 7181033515)) (node (lf 1035945575395639430) (lf 1144009971320225838) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792478765) (lf 137998776074262) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552835723) (lf 107212987547678) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 9297978754052024352796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1080976072969388086) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 138001863589956) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283269) (lf 1144021519413788718) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 131951999172638) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007709) (lf 1144024264971386952) (lf 1007709) (lf 1007709)) (node (lf 3514795) (lf 747674507715854348) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 131954280783936) (lf 14966579351) (lf 14966579351)) (node (lf 8523341879) (lf 963864884700430380) (lf 8523341879) (lf 8523341879)) (node (lf 876611) (lf 1130484879457419272) (lf 876611) (lf 876611)) (node (lf 3547567) (lf 891809487940681776) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 138546787385379) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512069) (lf 7896071253637961613364) (lf 13490512069) (lf 13490512069)) (node (lf 132507057627309) (lf 936838890701586468) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3154370575) (lf 878301994438541356) (lf 3154370575) (lf 3154370575)) (node (lf 16174817457) (lf 131951864954908) (lf 16174817457) (lf 16174817457)) (node (lf 1728595) (lf 1135039059707527222) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 16845275240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488019) (lf 954870335466537012) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007677) (lf 7527055302971760164908) (lf 1007677) (lf 1007677)) (node (lf 2056395) (lf 9298122895628379537484) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 7674584203072756809742) (lf 3375389) (lf 3375389))) (node (node (lf 1400995) (lf 109964249792584) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 810743596881182766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 1130481581190922252) (lf 1990819) (lf 1990819)) (node (lf 3457359) (lf 1062946277002412080) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134610055) (lf 819740898585133084) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 1144052856904466556) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 98962489589812) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 137999850324006) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436219407) (lf 131952939393068) (lf 5436219407) (lf 5436219407)) (node (lf 31339638579221) (lf 6641602572536254922782) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158293) (lf 9371864829330008408128) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020088513050138345532) (lf 675614714654539784) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3825377289) (lf 878307492667850806) (lf 3825377289) (lf 3825377289)) (node (lf 2056371) (lf 9371756731943835041836) (lf 2056371) (lf 2056371)) (node (lf 14832803997) (lf 16106913870) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 7674638249566820237332) (lf 3162407) (lf 3162407))) (node (node (lf 125906229436549) (lf 131955086876748) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 7896071250339426730030) (lf 1663171) (lf 1663171)) (node (lf 129757741613220) (lf 1130484879860072462) (lf 129757741613220) (lf 129757741613220)) (node (lf 3440987) (lf 8781587035567761784900) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 11208532105) (lf 138546787237955) (lf 11208532105) (lf 11208532105)) (node (lf 56630687948871) (lf 1135002771931119662) (lf 56630687948871) (lf 56630687948871)) (node (lf 197919140266056) (lf 1130500273425743892) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 13624270987) (lf 774706001822973982) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221931) (lf 1080959578549895196) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898132620) (lf 7822284278442500816950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194289) (lf 138004682096696) (lf 16175194289) (lf 16175194289))) (node (node (lf 3557007381) (lf 963877534318641198) (lf 3557007381) (lf 3557007381)) (node (lf 31339772698647) (lf 1080963976730689566) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038103) (lf 9372081002112122585152) (lf 14967038103) (lf 14967038103)) (node (lf 1974465) (lf 936823497203253256) (lf 1974465) (lf 1974465))) (node (node (lf 10537312397) (lf 107215269249088) (lf 10537312397) (lf 10537312397)) (node (lf 12685058205) (lf 7896125292435443646508) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 138554572243040) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277113) (lf 8781587017975575740452) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 117654187327523) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 7084369478396991160372) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 1130517865746268182) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552966797) (lf 86867861594142) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719405) (lf 864776896805077020) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 131953609785398) (lf 5436465225) (lf 5436465225)) (node (lf 68727329300565) (lf 138001997692998) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 954862087049461892) (lf 878301994975412276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617260679318) (lf 9371900839435329765406) (lf 100617260679318) (lf 100617260679318)) (node (lf 778267) (lf 954875276826361932) (lf 778267) (lf 778267)) (node (lf 3457291) (lf 792710507210866700) (lf 3457291) (lf 3457291))) (node (node (lf 12953313437) (lf 1135014321366990912) (lf 12953313437) (lf 12953313437)) (node (lf 12953575607) (lf 131952938844204) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 137997836550152) (lf 1925349) (lf 1925349)) (node (lf 3342661) (lf 1071953475719856176) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1543577607) (lf 1543577607)) (node (lf 90671650296583557193433100) (lf 139646433230883) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490512009) (lf 9371810779537410097204) (lf 13490512009) (lf 13490512009)) (node (lf 139104127393965) (lf 137999716089892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 878307491996762156) (lf 96217938911371) (lf 96217938911371)) (node (lf 3557187603) (lf 9298113862040845713436) (lf 3557187603) (lf 3557187603)) (node (lf 5839151123) (lf 7822320312737077985344) (lf 5839151123) (lf 5839151123)) (node (lf 13798700558169410289718) (lf 129750291808283) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532423) (lf 98962489499700) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007679) (lf 783720899605282860) (lf 1007679) (lf 1007679)) (node (lf 6510321749) (lf 1144026463994642508) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 792711606722494478) (lf 3490077) (lf 3490077))) (node (node (lf 55528894341157) (lf 1144024269602144328) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187618913452080) (lf 7084369475098456277038) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852597349) (lf 1130494775330652172) (lf 7852597349) (lf 7852597349)) (node (lf 3293523) (lf 936857579513495608) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355901063) (lf 878307490923020316) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488486564) (lf 1080950782456741916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 954862083492184116) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503516619794991923246) (lf 1130511270421233712) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219401) (lf 1135001672419401772) (lf 5436219401) (lf 5436219401)) (node (lf 64325255864357) (lf 1080958479172468766) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544200348022960848916) (lf 131954280874048) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14093884496544902529118) (lf 792708304966385672) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 153935386165256) (lf 100062001127478) (lf 153935386165256) (lf 153935386165256)) (node (lf 1548349) (lf 819749696624312364) (lf 1548349) (lf 1548349)) (node (lf 1135028616360984732) (lf 139654083887182) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 3326247) (lf 936830093333495828) (lf 3326247) (lf 3326247))) (node (node (lf 56628540203047) (lf 1135019269370642508) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943860034904130) (lf 9371810776238875213870) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274567) (lf 1130500273023090702) (lf 7047274567) (lf 7047274567)) (node (lf 3440993) (lf 936857581124190278) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 11812520100) (lf 139651063988302) (lf 11812520100) (lf 11812520100)) (node (lf 98531217821732469624815622) (lf 9298113871936450363438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 1130512368053829652) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143932939) (lf 819741998096760862) (lf 42333143932939) (lf 42333143932939)) (node (lf 96218744414351) (lf 7527082315773431414812) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 9298023804341949300790) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057660081) (lf 1130512371275055172) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704687637) (lf 107214061436974) (lf 5704687637) (lf 5704687637)) (node (lf 65424633258023) (lf 1080969474288910366) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430150857) (lf 131954817744968) (lf 14430150857) (lf 14430150857)) (node (lf 3227907) (lf 7674485122781442850828) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 963875879145439267) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091037) (lf 963864884029276204) (lf 16980091037) (lf 16980091037)) (node (lf 193520556818512) (lf 137998104748044) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506491) (lf 792724797640802342) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 131955758227542) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 819754094670823476) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873069) (lf 1130534358420930582) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828892453707914) (lf 1134993975838007326) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879702701) (lf 9371846795140289593372) (lf 11879702701) (lf 11879702701)) (node (lf 6510223433) (lf 9298113876334496874550) (lf 6510223433) (lf 6510223433)) (node (lf 13724936101522781798452) (lf 138001997807686) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3691175955) (lf 878307492533633076) (lf 3691175955) (lf 3691175955)) (node (lf 3825655861) (lf 1134993975838244894) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 1135019264605536332) (lf 1810635) (lf 1810635)) (node (lf 3490065) (lf 936825695286984716) (lf 3490065) (lf 3490065))) (node (node (lf 1573022) (lf 1144021520621748288) (lf 1573022) (lf 1573022)) (node (lf 12819292335) (lf 1144046258291195948) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1130512367248523272) (lf 1925351) (lf 1925351)) (node (lf 3457353) (lf 882802290967740464) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238059478307602444) (lf 138554572562556) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 936859236700815496) (lf 9371846808334429126708) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298240007368015970476) (lf 1130512369261789222) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95667109314694) (lf 94568939372588) (lf 95667109314694) (lf 95667109314694)) (node (lf 12148170899) (lf 9371909845535072895004) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 9298059838636526469184) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 138004682162286) (lf 1040507) (lf 1040507))) (node (node (lf 963857191810515078) (lf 131954483036212) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548467) (lf 6715425585324827770924) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 116554675683406) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 936826795603918862) (lf 3440927) (lf 3440927))) (node (node (lf 12148121765) (lf 954875284275494988) (lf 12148121765) (lf 12148121765)) (node (lf 1581233) (lf 819750796135940142) (lf 1581233) (lf 1581233)) (node (lf 7315693637) (lf 882782497342185484) (lf 7315693637) (lf 7315693637)) (node (lf 3424597) (lf 114356994572344) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 107212853329948) (lf 73735) (lf 73735)) (node (lf 8707709976289488437388) (lf 7084324429206577840156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 1080981570393391156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 1130533260654116912) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023082331226120) (lf 810743593928343587) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 93091568025198314593337380) (lf 7084333437505344225310) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 1080980471687053376) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718431) (lf 792708308187611144) (lf 17114718431) (lf 17114718431))) (node (node (lf 221203) (lf 131953609695286) (lf 221203) (lf 221203)) (node (lf 8389140541) (lf 7527136367765052981292) (lf 8389140541) (lf 8389140541)) (node (lf 8523620447) (lf 131955623198804) (lf 8523620447) (lf 8523620447)) (node (lf 3506477) (lf 792716001547780118) (lf 3506477) (lf 3506477))) (node (node (lf 10847144912192639614982) (lf 116553870327875) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747322053) (lf 9298059828740921819182) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 1130511268139532302) (lf 7449927719) (lf 7449927719)) (node (lf 3539297) (lf 114356994768976) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 129750291808360) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 10939531342) (lf 12282290311) (lf 12282290311)) (node (lf 8412670172896167502018) (lf 1080976072432517166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 1130533258372415502) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960357789828) (lf 107212853477404) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049810471) (lf 9371720694350722990108) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 1144013269855109172) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374702) (lf 138001997414456) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 12013707411) (lf 12013707411)) (node (lf 103366241173668) (lf 6715425577628246376478) (lf 103366241173668) (lf 103366241173668)) (node (lf 65426780905495) (lf 9298122889031309770816) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114833089) (lf 7305793433487435923464) (lf 17114833089) (lf 17114833089))) (node (node (lf 1269899) (lf 1144021519950659638) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 1080969475228434476) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 9372081013107238862932) (lf 8523604047) (lf 8523604047)) (node (lf 3326257) (lf 1062931983351250966) (lf 3326257) (lf 3326257)))) (node (node (node (lf 872488965) (lf 3228021) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 131955623747668) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 9371909855430677545006) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023324234301610) (lf 137998642364436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 900827138461597726) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 7822239228152575868956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 918834384776822838) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 1130533261996294212) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339626117) (lf 1135014320159031342) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 1080976071358775326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 1080981571735568456) (lf 778333) (lf 778333)) (node (lf 3416479) (lf 6493992581253686394892) (lf 3416479) (lf 3416479))) (node (node (lf 10551960982613777399822) (lf 107215269396544) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 954857685445673004) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 16845275163) (lf 942183) (lf 942183)) (node (lf 3473729) (lf 8707800042780114944038) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 16107462752) (lf 59926403964965) (lf 59926403964965)) (node (lf 12101532530700077023240) (lf 7527136372163099492404) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 132507057823917) (lf 137999715598372) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080497671) (lf 810742495423397932) (lf 2080497671) (lf 2080497671)) (node (lf 132504104607919) (lf 9371864809538799108124) (lf 132504104607919) (lf 132504104607919)) (node (lf 16107839692) (lf 131953609932854) (lf 16107839692) (lf 16107839692)) (node (lf 69826975260727) (lf 138002668896336) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3691175943) (lf 98966985883700) (lf 3691175943) (lf 3691175943)) (node (lf 499763) (lf 6641611587432091074604) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 9298113888429124780108) (lf 2056415) (lf 2056415)) (node (lf 3408153) (lf 7674512145478718750734) (lf 3408153) (lf 3408153))) (node (node (lf 417827) (lf 954873085252239432) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 810743595673223214) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 1130534357481406472) (lf 1925315) (lf 1925315)) (node (lf 3490125) (lf 8781587024572645507120) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10134560903) (lf 783715955829489692) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 139654083887171) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 1080976072835170356) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324271) (lf 1130533259983028262) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5435940877) (lf 94568939520044) (lf 5435940877) (lf 5435940877)) (node (lf 8929043885775664726162) (lf 1144046257217454108) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 918839883542921280) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 6493893499862860808200) (lf 2072701) (lf 2072701))) (node (node (lf 1543675913) (lf 864791188308672547) (lf 1543675913) (lf 1543675913)) (node (lf 2056383) (lf 810742497369554988) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 131955757334606) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 675621314945531924) (lf 3195173) (lf 3195173))) (node (node (lf 15369281669) (lf 112156629106755) (lf 15369281669) (lf 15369281669)) (node (lf 680003) (lf 7527136368864564609070) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1130533258238197772) (lf 15906676933) (lf 15906676933)) (node (lf 3539287) (lf 891820485338775620) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 16106766403) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 963865983540903982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 197919140266084) (lf 1130485979774369812) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 11476770955) (lf 1135014318951071772) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 7527055294175667142684) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 7379562420672666271798) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107217) (lf 16845176888) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 918829992434565166) (lf 1220629) (lf 1220629)) (node (lf 103366241058964) (lf 9371756724247253647390) (lf 103366241058964) (lf 103366241058964)) (node (lf 14430134471) (lf 1144019866924875840) (lf 14430134471) (lf 14430134471)) (node (lf 2072817) (lf 891787499989942280) (lf 2072817) (lf 2072817))) (node (node (lf 10478164998020038606868) (lf 105558351282211) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559197) (lf 1080973873275011116) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 1135039061855010902) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 7674728330355460833316) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3162487) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 1135023667417153620) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 1135039059170656302) (lf 1646665) (lf 1646665)) (node (lf 68726792429645) (lf 882787994900324374) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 95118293049477) (lf 954849988058832926) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 7527136358968959959068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 9298077847537477845046) (lf 53331750412365) (lf 53331750412365)) (node (lf 137455262646450) (lf 936857579513495579) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 810733704834072708) (lf 819754091852234787) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 855784546461073558) (lf 1144001175227056158) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761883) (lf 1135039060915486792) (lf 761883) (lf 761883)) (node (lf 3547567) (lf 7674593209172499939340) (lf 3547567) (lf 3547567))) (node (node (lf 12819095695) (lf 131954483134528) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 1080981569856520236) (lf 4228243487) (lf 4228243487)) (node (lf 942147) (lf 1130485978969063432) (lf 942147) (lf 942147)) (node (lf 3195205) (lf 936845484885475376) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 138549404860512) (lf 59926672416781) (lf 59926672416781)) (node (lf 110514274869385) (lf 864790090944610356) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590605) (lf 137999715991588) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5301854223) (lf 864785690750451747) (lf 5301854223) (lf 5301854223)) (node (lf 1080969475564880044) (lf 1134992876326469660) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839167571) (lf 1144046258962284598) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086116386390102) (lf 16845291624) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118208171532435) (lf 963869282075697204) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 783720898397323308) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 9371909871923351961676) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 7674593210272011567118) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 131954818703432) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 1080962878292787246) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1130484879725854732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3539279) (lf 1071953476257169456) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208351879) (lf 878301993364799516) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 6641539521041959993372) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710733) (lf 131953475567668) (lf 59928551710733) (lf 59928551710733)) (node (lf 61029808201775) (lf 96760781733915) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 3288440841) (lf 131952938606636) (lf 3288440841) (lf 3288440841)) (node (lf 29140480991253) (lf 6715389548831227346974) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 954868679756595264) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852565098911132447113276) (lf 7674521149379438624776) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1261038683465875464) (lf 900819985864613942) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1400987) (lf 7084369473998944649260) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 138546787385422) (lf 16980353229) (lf 16980353229)) (node (lf 3211559) (lf 792714906062684180) (lf 3211559) (lf 3211559))) (node (node (lf 8412526040113556504708) (lf 131955086164035) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 864786792409727022) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1130485979371716622) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 936856482417868868) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 11879637129) (lf 138551552344142) (lf 11879637129) (lf 11879637129)) (node (lf 56630151012359) (lf 1144009971320078382) (lf 56630151012359) (lf 56630151012359)) (node (lf 197919140249672) (lf 137998641856532) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 7453250302387237781643) (lf 783715955963707422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 9297942725255005323292) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 7896071254737473241142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507191877809) (lf 16845275192) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5704491029) (lf 95663954444323) (lf 5704491029) (lf 5704491029)) (node (lf 65424767508519) (lf 9297978755151535980574) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430036119) (lf 918844280381472840) (lf 14430036119) (lf 14430036119)) (node (lf 139654890127552) (lf 1062924286769856520) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 14832345237) (lf 954868679756480547) (lf 14832345237) (lf 14832345237)) (node (lf 16980091061) (lf 1080976072298299436) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348688) (lf 139654083887200) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359035) (lf 936838890231824420) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3277175) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 117654187327555) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 7527091336166825705524) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429788191944845590604) (lf 82470351626262) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 774704907278172292) (lf 131951999082526) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477615) (lf 9298023790048298139676) (lf 4362477615) (lf 4362477615)) (node (lf 6510223439) (lf 1144014369366589494) (lf 6510223439) (lf 6510223439)) (node (lf 68727329300533) (lf 1130533262130511942) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 954862087519248516) (lf 864790088797028387) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 104465886920854) (lf 1080981568916996126) (lf 104465886920854) (lf 104465886920854)) (node (lf 104576584825608356753915930) (lf 963882476215320652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522827) (lf 936825693676175372) (lf 3522827) (lf 3522827))) (node (node (lf 12886196380) (lf 1144019866924613667) (lf 12886196380) (lf 12886196380)) (node (lf 12953575599) (lf 1135001672419639340) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 882780298318929928) (lf 1990885) (lf 1990885)) (node (lf 3162439) (lf 96764942549040) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307651620) (lf 139648916504672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399365) (lf 900818886755680308) (lf 14027399365) (lf 14027399365)) (node (lf 9298240007368016167116) (lf 1130500274633703462) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911367) (lf 900827139401121836) (lf 96217938911367) (lf 96217938911367)) (node (lf 7717953587) (lf 9371900838335818137628) (lf 7717953587) (lf 7717953587)) (node (lf 102158438002440724053245970) (lf 7896107289032050409536) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13798732086115580952630) (lf 129752774918252) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118209782210711) (lf 107214464090164) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 1080959579623637036) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 1135039061183922252) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 936826793187803150) (lf 3522845) (lf 3522845))) (node (node (lf 10773132750418740527108) (lf 112161125417036) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575601) (lf 7379517380278345973806) (lf 12953575601) (lf 12953575601)) (node (lf 7047258181) (lf 1130500272888872972) (lf 7047258181) (lf 7047258181)) (node (lf 3342675) (lf 114356189265976) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13356032135) (lf 900805692213452828) (lf 13356032135) (lf 13356032135)) (node (lf 8707655931444491223180) (lf 9297870667660967264284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 1080980470881746996) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090799) (lf 1130512369932877872) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1225005487863463944) (lf 1135014320024813612) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 64325255864341) (lf 9371720695450234617886) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879316) (lf 1135012667535769664) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14093884496544902529086) (lf 7231916385199915925512) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 153935386148872) (lf 107214598307894) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362575925) (lf 1080963977670213676) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1144052852273938510) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 1062930883839623188) (lf 3375405) (lf 3375405))) (node (node (lf 10846928735012479320070) (lf 1144026463994478659) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 900815588220796974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 78069083889678) (lf 7047274535) (lf 7047274535)) (node (lf 3473761) (lf 8707800060372300988486) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 96768164659336) (lf 963886874261880899) (lf 96768164659336) (lf 96768164659336)) (node (lf 98531217821735768159698950) (lf 9371900848231422787630) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 137998642249748) (lf 15906726091) (lf 15906726091))) (node (node (lf 3020005381) (lf 864780749256523806) (lf 3020005381) (lf 3020005381)) (node (lf 131403384971431) (lf 1080962877084827676) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 9371810780636921724982) (lf 61028331806735) (lf 61028331806735)) (node (lf 16174948529) (lf 936856480001851419) (lf 16174948529) (lf 16174948529))) (node (node (lf 46732801187861) (lf 131953072652323) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258007) (lf 9298023791147809767454) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761493) (lf 1135017065582280776) (lf 1761493) (lf 1761493)) (node (lf 3293443) (lf 639588119879991308) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 963875879145463872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 94564443078700) (lf 1564735) (lf 1564735)) (node (lf 193520556802128) (lf 137998641618964) (lf 193520556802128) (lf 193520556802128)) (node (lf 3350935) (lf 7674638259462424887334) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 1135024762163740739) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 1080963978207084596) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639757) (lf 137998776565782) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828892453707908) (lf 1144001175226966046) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751783085) (lf 7896125283639350624284) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502292552) (lf 9371900852629469298742) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 13724936101522781667380) (lf 114356189265947) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5838659603) (lf 900818886352986164) (lf 5838659603) (lf 5838659603)) (node (lf 4362543159) (lf 1144001175227203614) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 1144026463994495052) (lf 2056413) (lf 2056413)) (node (lf 3522833) (lf 8707800028486463782924) (lf 3522833) (lf 3522833))) (node (node (lf 1573020) (lf 918844288233209928) (lf 1573020) (lf 1573020)) (node (lf 12819292319) (lf 9372080991117006307372) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 936823494652682248) (lf 1990887) (lf 1990887)) (node (lf 3244363) (lf 7674737344151785357360) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617434119) (lf 116561319460899) (lf 2617434119) (lf 2617434119)) (node (lf 97318390292621) (lf 138554572243011) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 918833285265195060) (lf 5302231115) (lf 5302231115)) (node (lf 9298226494919463764140) (lf 936839987327189019) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95668115988618) (lf 107213927071788) (lf 95668115988618) (lf 95668115988618)) (node (lf 16308936883) (lf 131951865102364) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 9371846814931498893376) (lf 16309215443) (lf 16309215443)) (node (lf 2072827) (lf 16845291636) (lf 2072827) (lf 2072827))) (node (node (lf 963870386419851410) (lf 1135006070465912884) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548459) (lf 7084360466799689891884) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 131955623100494) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 936826795738136590) (lf 3473695) (lf 3473695))) (node (node (lf 11611185285) (lf 963882476215304227) (lf 11611185285) (lf 11611185285)) (node (lf 1597507) (lf 1080963977804431406) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 891789696731144204) (lf 7315693605) (lf 7315693605)) (node (lf 3359063) (lf 114357128790072) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73733) (lf 954848888547205148) (lf 73733) (lf 73733)) (node (lf 1433647) (lf 7527046286976412385308) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 9298122882434240004148) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773452463) (lf 1130534360165761072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1225023082331209736) (lf 810743594935025710) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 93091568025198314593337364) (lf 7527055295275178770462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 9298113881832055013440) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114718399) (lf 882780298319167496) (lf 17114718399) (lf 17114718399))) (node (node (lf 221195) (lf 131954483052598) (lf 221195) (lf 221195)) (node (lf 4094074925) (lf 864785691690139692) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 1135023662652194900) (lf 6510338079) (lf 6510338079)) (node (lf 3359023) (lf 7305703369191469744150) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120685952352403462) (lf 116561319460942) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 918829986730311726) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798663) (lf 1130512367651176462) (lf 7986798663) (lf 7986798663)) (node (lf 3162467) (lf 114357128986704) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 1106053) (lf 3342691) (lf 1071986461606002796) (lf 1106053)) (node (lf 15503646887) (lf 6443089987) (lf 15503646887) (lf 15503646887)) (node (lf 7822338331541218279556) (lf 9298077843139431333934) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 1071941932995690510) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 131951864864796) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 6641611578635998052380) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301325) (lf 1135039059573309492) (lf 121510062301325) (lf 121510062301325)) (node (lf 1144046262788341934) (lf 114354578456603) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14161191059) (lf 864786790463569966) (lf 14161191059) (lf 14161191059)) (node (lf 103366241173652) (lf 7527082316872943042590) (lf 103366241173652) (lf 103366241173652)) (node (lf 12617996332616565440534) (lf 9371909865326282195008) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2089201) (lf 7674728314962298044424) (lf 2089201) (lf 2089201))) (node (node (lf 1286173) (lf 900825483422752832) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 9298023798844391161900) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 131955757416534) (lf 6375989279) (lf 6375989279)) (node (lf 3391797) (lf 7674593222366639472676) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 131955623100483) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 131953073061934) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 1130494776001740822) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 918821190502998046) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781442908838841073806) (lf 7896026204447548293148) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 7896125297933001785398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986896979) (lf 1130534361507938372) (lf 7986896979) (lf 7986896979))) (node (node (lf 117108525670533) (lf 1144009973803499566) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 9298077834343338311710) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761939) (lf 131954817892424) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 738667308461096972) (lf 3449251) (lf 3449251))) (node (node (lf 10671546511) (lf 131954280759331) (lf 10671546511) (lf 10671546511)) (node (lf 4228309039) (lf 1080980470344876076) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 1130480481410842632) (lf 843843) (lf 843843)) (node (lf 3506497) (lf 1062940779444273190) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 16106913859) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101532530700077006856) (lf 864790089736650804) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 139104396091597) (lf 1130511269615927332) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3154239495) (lf 878300894926897196) (lf 3154239495) (lf 3154239495)) (node (lf 12953460909) (lf 963856087936253980) (lf 12953460909) (lf 12953460909)) (node (lf 16107839688) (lf 1135007169977778230) (lf 16107839688) (lf 16107839688)) (node (lf 69826975162455) (lf 138004547862632) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5838921751) (lf 98961281540148) (lf 5838921751) (lf 5838921751)) (node (lf 499755) (lf 6715398563727063498796) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 963882476886474828) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 675618013189423118) (lf 3424537) (lf 3424537))) (node (node (lf 1351843) (lf 963880277192015939) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 7822230230848925761582) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 137997837041672) (lf 1925283) (lf 1925283)) (node (lf 3359055) (lf 936845487301591088) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208302727) (lf 878297595318222876) (lf 11208302727) (lf 11208302727)) (node (lf 97318390243469) (lf 139654084452478) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246155) (lf 9298077846437966217268) (lf 15772246155) (lf 15772246155)) (node (lf 61030076637231) (lf 1130534359494672422) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3288457225) (lf 94564442988588) (lf 3288457225) (lf 3288457225)) (node (lf 1482805) (lf 9372080982320913285148) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 1080976073640476736) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020088513050675347516) (lf 7674485120582419595272) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825393685) (lf 864791194952532022) (lf 3825393685) (lf 3825393685)) (node (lf 1466539) (lf 1080962878158569516) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 1135024762163740750) (lf 14832804045) (lf 14832804045)) (node (lf 3260709) (lf 7674584206371291693076) (lf 3260709) (lf 3260709))) (node (node (lf 99517413499013) (lf 112163273048140) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 864786791201767470) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1130534357749841932) (lf 15906676901) (lf 15906676901)) (node (lf 3359067) (lf 936856481612562500) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 16107724878) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 95663954706478) (lf 1630279) (lf 1630279)) (node (lf 1621353597059760200) (lf 1130493676355878932) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13624254603) (lf 1144000075715338268) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 7895990175650529263644) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 7527136373262611120182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107185) (lf 138004547862584) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3556941843) (lf 95668451000366) (lf 3556941843) (lf 3556941843)) (node (lf 1499191) (lf 7084369466302363254814) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 1135039060378615872) (lf 14430134423) (lf 14430134423)) (node (lf 2072769) (lf 936823496263729160) (lf 2072769) (lf 2072769))) (node (node (lf 10478164998020038606860) (lf 105564055650368) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980123837) (lf 9298059827641410191404) (lf 16980123837) (lf 16980123837)) (node (lf 17114587295) (lf 1144046261109768278) (lf 17114587295) (lf 17114587295)) (node (lf 3424567) (lf 7674737337554715590692) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3211639) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 1144030862041055267) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 1144046258425413678) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792429613) (lf 1130511268676403222) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112710479093893) (lf 963857187447791646) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 864776895597117468) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 9371864823832450269238) (lf 5436465229) (lf 5436465229)) (node (lf 68727329415253) (lf 1130517868967493702) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954848892909928580) (lf 819754099167117364) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104465887019174) (lf 1080980469405351966) (lf 104465887019174) (lf 104465887019174)) (node (lf 778323) (lf 1144046260170244168) (lf 778323) (lf 778323)) (node (lf 3383707) (lf 792710503989641228) (lf 3383707) (lf 3383707))) (node (node (lf 14966579343) (lf 1135012670153392192) (lf 14966579343) (lf 14966579343)) (node (lf 8523341871) (lf 9298122878036193493036) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 1130493675550572552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 96764003024944) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 138546787385411) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 1080969475765305396) (lf 14027399367) (lf 14027399367)) (node (lf 139104127590573) (lf 1130533259848810532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301985295) (lf 864785697394393132) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 1144000075715428380) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 9372080996614564446262) (lf 5704933395) (lf 5704933395)) (node (lf 13798732086116386390070) (lf 1130534364192292972) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118209782145171) (lf 98962489376803) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 7822203208151649861676) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 131955086327884) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440925) (lf 792711603501269006) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 1135017065582231619) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 9297969756748374245422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876069) (lf 1130485979237498892) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 891820483057057848) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355835527) (lf 864780749122306076) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 7526983236581629083676) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 1135006070466002996) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438094895) (lf 96765278093360) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5435924489) (lf 131954482970668) (lf 5435924489) (lf 5435924489)) (node (lf 64324987412517) (lf 7084324430306089467934) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 963875879145553984) (lf 64327135043605) (lf 64327135043605)) (node (lf 1139548160517701820) (lf 7674584199774221926408) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 153933104447496) (lf 954863182198366262) (lf 153933104447496) (lf 153933104447496)) (node (lf 2056363) (lf 7527091331768779194412) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 139646433230926) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 936830091722686484) (lf 3260711) (lf 3260711))) (node (node (lf 1368103) (lf 131955087138892) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1080969475362652206) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1130493675953225742) (lf 7449944167) (lf 7449944167)) (node (lf 3375457) (lf 936856482552086596) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (node (lf 11879620745) (lf 139648916504654) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768226848834) (lf 954858784957300782) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449976939) (lf 882786895388696596) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 878297595452440606) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 9371729701549977747484) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 864791190456238134) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177937) (lf 16845291576) (lf 16175177937) (lf 16175177937))) (node (node (lf 3556941829) (lf 95668451147822) (lf 3556941829) (lf 3556941829)) (node (lf 65424767508503) (lf 7527136360068471586846) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 1080976074177347656) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 6493893502061884063756) (lf 3162371) (lf 3162371))) (node (node (lf 12684861581) (lf 954868679756505152) (lf 12684861581) (lf 12684861581)) (node (lf 12684992669) (lf 9298077842039919706156) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818524) (lf 1144052852273938528) (lf 193520556818524) (lf 193520556818524)) (node (lf 3391803) (lf 936838890366042148) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3309943) (lf 4630814725) (lf 4630814725)) (node (lf 15771984011) (lf 117660831187030) (lf 15771984011) (lf 15771984011)) (node (lf 44535120453641) (lf 819754093462863924) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429720636300764741676) (lf 137998776467478) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918820095354028164) (lf 131954482855966) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362477613) (lf 9371810766343270563868) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 954863183003811894) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329169461) (lf 1130534361642156102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 864790095440904244) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 9298122870339612098590) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827037) (lf 112156629123148) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 76972793724940) (lf 3408145) (lf 3408145))) (node (node (lf 1294492) (lf 1144019869408149568) (lf 1294492) (lf 1294492)) (node (lf 12953575583) (lf 1144008871808598060) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 1130511267736879112) (lf 1876163) (lf 1876163)) (node (lf 3211591) (lf 7305793455477668479024) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (node (lf 90673421184014633310388236) (lf 139646433230915) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13490495625) (lf 900818887963639860) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167084) (lf 137999849816102) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 783713206178758790) (lf 918828887084204067) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691405331) (lf 963856088607408156) (lf 3691405331) (lf 3691405331)) (node (lf 14430150867) (lf 900825485033406528) (lf 14430150867) (lf 14430150867)) (node (lf 2056315) (lf 129750627434604) (lf 2056315) (lf 2056315))) (node (node (lf 118209782145159) (lf 131953476263988) (lf 118209782145159) (lf 118209782145159)) (node (lf 94905178124558540946620442) (lf 9297942734051098345516) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 1144046260438679628) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 78072305352718) (lf 3359007) (lf 3359007))) (node (node (lf 10773348923200854310916) (lf 112163272900684) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581247) (lf 7527091332868290822190) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 76969572261900) (lf 7047258149) (lf 7047258149)) (node (lf 3375445) (lf 1062963868517138488) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7305658333200028598407) (lf 900827138327379996) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709976289488486540) (lf 6641602571436743295004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 9298113875234985246772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058031) (lf 1130517867491098672) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1225023080049508360) (lf 1144008871808360492) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 64324987297813) (lf 6641611579735509680158) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 1144019866924728384) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902398014) (lf 7305703361494888349704) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 237595) (lf 131953609588771) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 9297978762848117375020) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 963886874932985940) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 6493992586751244533782) (lf 3391789) (lf 3391789))) (node (node (lf 10847144912193109418018) (lf 1144026468625399884) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115941660810297348) (lf 900815589428756526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 137998239203342) (lf 7986864231) (lf 7986864231)) (node (lf 3490145) (lf 1062958371630317638) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 11141415048) (lf 116554675683363) (lf 11141415048) (lf 11141415048)) (node (lf 127008023060679) (lf 963865984212058158) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 1130533258775068692) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020136461) (lf 864777994370547742) (lf 3020136461) (lf 3020136461)) (node (lf 131403384971407) (lf 7379517370382741323804) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 900819987475267638) (lf 61028197523471) (lf 61028197523471)) (node (lf 1085498367919390896) (lf 936856485035114564) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 99516339626131) (lf 131953073610798) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 9371810767442782191646) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761481) (lf 1144024264971239496) (lf 1761481) (lf 1761481)) (node (lf 3318163) (lf 6493920523659648335884) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 963877535526600768) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 131952938696748) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 137998775836694) (lf 843877) (lf 843877)) (node (lf 3375425) (lf 891803990382542886) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 1135024766928781398) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 9297978767246163886132) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 137998776582166) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 918820092333621276) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 1080981570527608886) (lf 132505178579145) (lf 132505178579145)) (node (lf 13724904574675183108148) (lf 138002668781648) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2080563207) (lf 918833285130780707) (lf 2080563207) (lf 2080563207)) (node (lf 4362543157) (lf 1135039058096914462) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 7896161338824648720460) (lf 1810587) (lf 1810587)) (node (lf 3358995) (lf 8781587004781436207116) (lf 3358995) (lf 3358995))) (node (node (lf 303139) (lf 109962102161480) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 6715425586424339398702) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1130517864806744072) (lf 1892547) (lf 1892547)) (node (lf 3375437) (lf 891809490222497840) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764917767) (lf 16107724835) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577771) (lf 138554572824700) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214667) (lf 7822338320538517733428) (lf 5302214667) (lf 5302214667)) (node (lf 9298240007367613317292) (lf 1130517866820010022) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95668115988614) (lf 954857684640227372) (lf 95668115988614) (lf 95668115988614)) (node (lf 12282388627) (lf 1134992876326617116) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 918839882334961728) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 5239505895649074839560) (lf 2089211) (lf 2089211))) (node (node (lf 963870385950048390) (lf 1135014320561684532) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056381) (lf 7379508371979579588652) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 1135023662652096590) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 1062927585304739854) (lf 3490079) (lf 3490079))) (node (node (lf 15369347237) (lf 963882476215304259) (lf 15369347237) (lf 15369347237)) (node (lf 565315) (lf 9297978763947629002798) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1130512367516958732) (lf 7852564549) (lf 7852564549)) (node (lf 3408215) (lf 129749620686904) (lf 3408215) (lf 3408215)))) (node (node (node (lf 598025) (lf 954870333855924252) (lf 598025) (lf 598025)) (node (lf 26941189316623) (lf 774704904257503260) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 9371909858729212428340) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788374758) (lf 138000521396272) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5570207763) (lf 878300895061114926) (lf 5570207763) (lf 5570207763)) (node (lf 99517816152213) (lf 1080959578684112926) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 9371900858127027437632) (lf 1761367) (lf 1761367)) (node (lf 1148555359906676926) (lf 891787497708126216) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1286299) (lf 1135007169977540662) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 7822284272944942678060) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 1144030862041153620) (lf 6376054863) (lf 6376054863)) (node (lf 3457327) (lf 7674638250666331865110) (lf 3457327) (lf 3457327))) (node (node (lf 12282355879) (lf 117653516173379) (lf 12282355879) (lf 12282355879)) (node (lf 125908377215173) (lf 7822338317239982850094) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 936826793187565582) (lf 7986798631) (lf 7986798631)) (node (lf 3195235) (lf 8781713142954398154832) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p32434 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122c204516984fa036a8b3c193008202da8b2c5df1f29458e7a5816b1ece069c88a51618f3a20e28afc83f0ffe16ba8aec7ed106d1c7e38f87b0a2b720f441651598116036a12ec0410326023412e80b4a2af070402a90fd8bfe43f28aac3df00560fda8a9c61b0d05454627f86d5861e057a368c23506e1169636a85a50da1453e0e0860103f51cc63988088a29b139427c83f71f19452e0d38f4aa29309fc0fc51478f7244fc0fc5129832601048634fa39f463e1c7bc8f8f1f160c4c89487730f3a20e47cb85050d461b4a899d1330ee545160a3841aa287064c0de5141887e00ac1ef911f101605a40b5883f1ef23d9c3d6819307ee1394863513f8fda1dc289ec5d10c21144e289850f0a9d44ee14081f8a27301d483a51378082064c8835135863e44a2899c79d101e1832898c42d089618442ea8f8c866b17f4282841a86670ccc1b08334a25f00e488750c9837e4322894c1c1225144b60e0831503f643ac309512b8d061c1c34451298bea01740fd442387d2108a186c1e102560c26186835b06111b362d786cd0ffe20fc417512782c231441c28b5c82c30dec1ba837716d105760b0801302b944962f885d30d46182c404883d105a1b3a891c3a30afa42ea32fc1030259196e32f85b30cb5448636c856101464304319825910921de640f8778a23f17cc308511d844e0a3288dc5e903d913de27b854ea233022c05a4f3d81463cf288bc3bb06594456081815aa0430a3436d90209f4717cc2fa8fa283af06fc017825103ad444e0818132a22304a4183510f811602e285bc3b5216d443606d822f011609e2885c32510aa1e3e41d878ea2131b7c1b85107811602da882c4d90d59440e41f8822a203022c06c50ff839608bc01050fd862a07ea87dc0150b9943e630090f787c2106287ac3e100c2106a879c767104f207441350f185b20dc2877c1c90c0a1732876c60f03f243ae3428808a13b004c84e50e9888210d46dd50e7845a0a8a872c4b51a35438e74a82f11c45438627888470fb720ec3ed50df87ce115c01f840aa1bb12d46b250db86ae1e7c428879490870e841e5472590861c9486cc7f10b2d435e1bd86e6a1ab0f7c1fa441787c2105a869c83d0f6943460df81d68dcf1b6437350cf80ca0212866c21b0446080404250cb87be175421d83f4a1930bc42eb803303b1431e081812e817b11742aa8478817702ec00480bca17742ec2cb50c58ace0fec24750c382f20ea40a081a281a305e41d680d10349424e1d09092a1830e1431986eaa17f0dec2ab8577217b166485dc3cf21731fdc3fc87a6a16f08b415e82a8a16b1b742b486eea167142409ac7270eb504c6098800b026942c60248406a15f188423450ad8b321be4855d0170fdd42a63f990a790761d1a852c3c30dfd428e2eb81d6a1030fa484050a18d2a037a84fc1a702b6427600c80d8a1370b841b850998ace124a84bc2d9065d42460d3909101ad42560248132a1270dec1e750918032056a847c83d1011415e0bf9056a11b040c0af508387b606ea37fc6df0dfd1e4e40e879290530fa4841471f8e3e20a2703ce091c0e153a845c765101542262f4804b0811421e3f687b082b3069c0ac90858032035a3b2c83f0ec9420e28a844f0849420628a844f0851215e08283708ed3069c42b47238e461da204ac185012941fe04980d8a0af153c1af819c8eaf415c3ab4fcd8bde17c47e6507d87d21092213c3e9084d41d61f49074a0d341a43ab507b8cc20aa2394c4a30e521d72397c72f0ead41e62f3865890af036400c81588f97215c3e550778c3619fa107c6df041e181437f50758c0e109a839c1c9041d41c60848158a0df040c0ac506d845a0aec154506b830e06f23e3c7c720d321443f75067824e04840105065845a0aa2215c3e90855418e0e48607041d4176325905ca0c321443e34815906620523c5c78b1b26192c5da478b8c8e194c5d9472d8e5a1e2a82fc83f0f591ebe40a88330f5d1f7642887dca0bb12fc248505b8e9a1fc2394c7290f951dde42287768e5f1cbc3f78598a0b3407c3f8505790a221023f1c7f90fc51c9e39387e08f231f8c3fc8790a0ab0e2c81d50538c2241463d6883f1015413e30d8656a09b1e2441d8846a09708b41525049845a19440ef8272a08f16f42e1867ea08b16c42d9867ea0871d4c4255041812e189c81d4337866e40fe1b382aca07b072c0e68370a07708b413b4b8d856e2e3281cc6dd0732194c37746878db21a1a3fec39f0ff940de81183cca06b1ca439c80f8a0671e843a6c8450e9940c681183ca8e771e9c07c872b8e561cea817c1db072209c25c7c37b06ee2e3a3c3c8450f0d40b61f583ed0a9d11fe23f854ea0571334284502985b2409e116839106e140960bb85650319408e80f87a08ffb0b4419246878aca1ba2342c83d0ed5037e34285bb0d0d037606e801101bd1ea639687a88f071cb43c147198e321ff42d75021a0421be242bc81f10ad408642b877f903e1dfa3bec8510ef9407e4228842a03b1e7c80dc8510ead406642c875f8ff21d7a80bc851109d405604b8276a0270e441395011879e403e42788510f3d40361d0837902ee0ac41e7809f0f4e063c3a9c72b0ea51cde0bb809f031e03e43a688450e6d0f4e2bc859887a30f4c1a183d08b3b05dc2ac83790319166e2ce85250b35402e19e839f07a1) (ReplayFast.packedGroup 6 0x2f625680bc831b05dc0c641a582f20692376c6d90dd907560df81d483b306fc0ec418f82ee063a0c8c177032106260bb8188831705dc0c543f387be0fca1fcc3df07f11f9e19c87fc834705e40d141a182f206820fec1c103f907d60e081f488370f8420d41f9838207e20fbc1c103ed1bd636d86f48def1b6c37b46f38db61bca3d5c2bb20911ba636c86e8883b0f8420e46eb8db21baa37cc6db0df102263d580888ec31eac3b047558f561d5239ec7ab0e791f163fc87f68f3b1fe43e247498ff21d22390c79d0e411e163ce87848f2f1fb43cb471d8fda1c723dcc7ed0f711c6e40f871a8f87207c3e147bb903e1eea39cc81f0e711e2641d87888f3321143cc4735908a1cd2399c8450e651cc642287308f8321143e0479b90a21e6a080c85102011e36428878c8e8320743a047d5903a20d2230c83308c11c5e41e87168b5f201c2d747d3900a16ba3e8c8030b5d1ef640085ae8a6b1fac29a479b8fce14d23ccc7e90a6913563ea84d48f2f1f4c26a47418fa21352230c7bd08c10d5e3cd83568e7f1e641ab47358f2e0d5a080c73f02011cce3a0810081131cd4044471b8e660222002c71b00091c5e38b80048e3b1c7400247218e4200127cac60100c2126c87b4f938c06108a7c8c05b23093e3e030914e9f1b071c88d45dd8dc244120ebc5dd03ad3e2e03090f89f0f0fac85740d18b0e03427bcc3e7216120a603988289ecf01cc840410b8306042a356c6e10d5908e60e5823888d30fac234419d82fe06720f6c1c703d9101e1f38406881b0f9c20646258dc61892214c3e908510b960e682e489c70fb427141b1830206c2377c6dd0ddd1a1e1c3868688130f9c204440587ce10127a5c07520c510961f39088883315b481c440b890a102213dc36706c60cba028c4251f1e10640308f8700b63d2c028827b00ca102c3b48f2982aa07fc06e440b80a210947c7841900b63d2c205827a907f1a8c35f442580a2114c1f4805104f6019428a842483f717d40e0883703f509ee0288f791e52019c7c581671ece46047bc8051085a114c41f805f1f1d09d613a835d04f53ca67bc8f8700ba20fc2168f8b00a23e1c02e841900d245fa725c193025a006405a484f8c06109a41fcf9100a210647cb85f108a620fc0348f8b1dde41d47c3482d833e06ea411c5f321d6423c88f47b58bca45aa3b5c1c10be60f8488f8809107a1dac3da914503f51d1e1dd9028883310640f78f8f00a23e447c58747085a10c47c6803f10463d9c0b390cf1ef1208e0288f951f22437c7d147479f2210647c5883f214a3e3a20ccf911f1e01447c38067083210b4218918f1f1910667c388231f2e3e3c1f08f67213e3e4488f8809107a1ed419a8f790be6106c27f805100ce040c0af830f105a3e5435186cf1f223e3c2f983e11ece427c88f8809107a1ed420d84ff00a2019c7bc810302be07fc3788f791f223e3c2f983e10832106c2bf84ff00a201e4725840b02de3d2c3a18747230a214441d8f93109e1fcc06f86f90b361c4c1d283af17d920fe7948f9090473e5c7c58f911f1e17cc1f080511f2a174c17a91310d46202c404883f107a208c3da91950d7e106c7c684e509fe115c29147738f3a1dca876c3c1037543ae0e083e10ed61ed40fd91510835437e01d90cea14b17cc3088809107a1dac8bd509f80a23e442e785d521bd1f8601f87ad80c60212276c00901b513a60e0828121d90fde2c590a487eb00d41f0880b101220fc41e87ad0f6a0fd41fb841b083213b4274857f08ba14d43f085089ddf43f441bd0eb0c21102e032909e80a33bbc7c88051087e3e341f384391f1e10b441b84f90092102c2d891891ef214548a648379f164634777480f8fe21f6642287d88f63064c27dc3db037913de27d84f680a33bbc41b80510a2a3de40b48f8a80a70f7c1fb40519dde3e2c3d8804f00a601448b18f788f633e447c58f970be220dc8c587b10c0e3e1c87e87730f3a203c3088f298ba63e523d8c83700e63e5c1f48eef085205ac2258f671f1a445401581a70f623ca47a5514b838207ea8a3c1c10bea45da41bc8371f1d45060e09185050e451a794d1291e5120de7c58eef00ae3e442f983e1043e450427f841b0f721fb44068837230e3de40388f9702d6447c7b385a122ca1b4c894830f1e52452a8a0cf91043e3e2c777918b00e205ac7b39115034e3d2c7948041225213e48b291411f193ca60708f28a277070489d514d80e610a23f0c7e110761faa8a4c5f5229144c62e9911e8f633e442f8844b1f1a0f7c216914d0f621fb44069130a0a3414488f48198ee616bc3ce88068fff19cc2d78819107e1ffa8b0c0550bfe4582856c57b2159204e41f8812a32b177c27786be903720cc40d5193849a176c23a9174a32310b4042482b8ee61afc3ce882a82b7069c0ad517b80c245ea8c7c03f010946360b58f668f2b21443ca8356a3173de48c4cf8b230f05a477750dfa2ca437c7c65149838245228a6d165229946162fc849f21ed460e189914ea30300ec042514ba29641ba8bfc0850076059c7b35161a1fa1a8c36991610ee545f61f3840aa2f743f47cb5179807202128bbc31303f545ae1f3804522d545763dc915d0da5459627c91651f1943f60e090fca2eb185c31b5173832602da8b8c1a701b145be1f0831f066a453c89fd13f0f7145b60d39100a2d7)) (q (ReplayFast.packedGroup 6 0x1d943f581d904760b9c40381b488ff01040c991290cbe1394173914700a5041e0438f15020e06d67ba816b1fc1041e36a8ff7036a3d7c02183e9038e01bc0458021020e3b6476a90eb200644040459173035e121c23f41b5a33206d47e55199810e039c78a41b59db23b54133819304ba201c18082ff22f60dc47c283d5035206d2143c28710a1009e36a8ff7010e3c5401180290056009c7cc8ff11eea17a4844900321d7021c78a80e901e63d7c7e5819304ce4462844c44908151b560438f1500ae401c80285ef1da63b5c36a804500823fc47ba85d521d51b560438f1500ae401c80285ef21123d7c4018f911f4e1ee440680e71f96084436a50898116021c78a9089005200ac0138f991fe23dd40c9917322321214133900301e63f2a844d1991fe242248cd9002a113021c78a80f31f9642247f0519b88aa12142615199a00e40142f785d520a6022c80285d521aa11ac8b98f75200a17540438f1500ae401c2f78ed31dae43ae0b290eaa27701ac8b8440b808a102a2fdc5fb2275465e0c99118a32313fc215518b85e6462a8c6c5e321a9462e2f081d8a313118c312518785b20cc28c2c1930169422604580871e2a05a40b58f851eea069c0208193211145be8b78f84a2f7021c78a81691fc145be0b28f74810f021c7f0516b893e1072897d05321a9208e017824921a1021e04390048fc300d417881d887eb0174189914a810f021c7e587e11f4e17d41fa8ff700d2114c897860d10121a14411805d1f0a3e8e28a8fa2a25f174c80448238bea07e4140916e87eb1f847d385f500c20fd47f884572012174c899917a87eb1f847d380610bea3b4c76b85d50862447c0fd83131f0a0fd4032882302063dd23f0d0050fc210b4229845908ae3fdc8018ff10be645ac7a19185215e016c89751858be6126c897cf5f225e084c7cc51838fb614d23f0c2131f321f841788f7520eb019c8c047e1a00a1f8403380848fc300fc01e8ff11f321754033908b0fc241d47fb508b806e10c40ec908b223d1f86216845308ae3fdc7f8911f006e1f84405517f85b245a61dd8330a28f1ecc39181d8a1932024869814909fe106a831c03d01091c5e1b18276810f45fc04391691eea085c8028fe11f3217d4864908b0e2d021e0438f5f00b245a47ba906320063f848c18ff1006a085c7cc85e305e207643b18685200a17d48a3843103f23e147fb82871ece180c8035183a306085c7cc5183a2d23dd42168fe120120bd40438f5f00b200cc2f081d90ec61a14802917ba31e451c0328f84a2df213c8035063885a401421a843b1fee418c7f85169a2d23fdc0348453230145a60438f5f00b600ec10a8fa722d2460403282171fc23e148028f990fda175c3b6876522de10d421890031fe213e4804840705e612140ec802f1e8545be18981faa2d3115c7f8900508b2400c0438f5f00b610b424d90ae8fc31d940ec408780c640147f087e11fe2021c8b4843b0862400c7fb91811eea20a40b38f84a2d31f847f882171f3240148b78f43042a460a043c7e11fe210b404180868fc3085c7cc90050bae45ec7f082151f4e018c3f0842d089a3fdc38b806103f6202418991691f0a0064411517b8bea45fa043c063010a08548028fa722de021c2fa8f4300321c5c405880920be45a441a8ff708a2400a043d16f1e8608547d385f5010e400c41a905f10161c5a043d16f1e86085410b8f99005e175c7d385f500c602142288ff700c245ec04388231f09460e01785d71f4e17d47f0881f108a400c405880920be1d9402990c903b213947ba82e70076460c00c8132a30700ec03191691fee1144042516f8072022c8b79003042a085c7d38f990bea460c7f8843b225d460e03191910bae17d4031860f101245a47fb844d010945be031803922de0212897c0370bae183c405905f0eca4354868846b047644ba8b7c08b00c645bc80385ef085a11447fb917b22d245fe10a8fa6a2f7202438b5177890a13228b7c29901b51c5e10b86d59f32175c308449785324562248c4910a76125a0a4c68522d23e3c00c86d4810f180403081c107c21a1486991691f1e106c04381490e2d45a630080610d0a45a40fc516b8baa414441a51658542458e3029072a2c30ef419851518be6202c404905f21a6432c25790f6a29f099430f808ca29b1de439f51498b2e1e643f8514583260c228a0c7130379177617085dca27f08d42e6408d811a08e2896c46f219544861df8370a2371d342ce5105a01e1be287cc05d228d04c60c98130a1d70fd430850c18baa447a858c42d0c2542be2f990f721a6202442250a58246042a851c5d30c2120d60188834a13f177c0295091a29644fc20d508f89f245f2844c1b5058e02d2840c5d30c19418e01f904980d2021281cc2db021518562a3848e8c2718542cf8612a05320243054fa380d241f27cbc58f03613e2e2328094866f0eec19b4eef8be643da725c059229121462fa81f8908b1754307483d9f1620ee89f8f8e906b11c486548338bca102240fc4710062175482990ca8853181c214481d8bea44b239bc3830e6d201e0208e4a89d317d427448058bea3bba401c5f9228120061c2912082b301ac0ac47fd80d642423b4c06b0ed1083e0e4820e88170f9c20547f9862a45823fbc06122dd0cd61f083348fdb01848c147eb837e428a3f4c6d92181) (ReplayFast.packedGroup 6 0xa1a080c17b02011e5e1f287968e830f943a044d587ca1352399c17b0e6502260be80888e3705f438d473182fa1cc2230c3e308c147be1c191eea48b16249224ed387563b4a917c387245d463601b918ca1d71574875440b806a102a844c04921110cd602f83348653179c194442980ea10a27c6c04b1f1947be2b191eea493049c0ce524785b24442922c3b10ded467e1c385650e9a467c0c652438aba04541c3818c9da71604769524186ee0adc1e4522d8ac648b291fc57b0b2d48f691b85cd0dc20b74813523b845a1b7c1e18679204e48e616d8fa6a46f080c33b904aa46b15dc2ac8596a16742cc0d14533a02e1be437a853306361e52919c5830286068a855c59721561bda24bc3bb092d48c61b3835b03b609ca7d3c2a50552022c7d34ed78722076c76b8fe0a45f15940c7504d86c60d64164864b04ed13de02484f7209948b6050818ea45714043cc52298606047c87f4f97878a3e5a194c04304de07b2193c329069a0c9a338c6170ce1489e032908ca44b186c301867e906f20dc0fc480380c2200a911c06d220143ee00b90fa8fc3178c3f0522180f2088a90fc5f50c1d120e2ea90d4889311242415195a0b21baa241c4830849454e34791528e3f1c7c8ca51538c0a0a5c8a9521d886643da90dc589034948662b283870dd5485e80e83cca42b1de43d252138eaa213437550c188624302908c44d1da9483e0bf8181037148363b2880b0c1913a603084e8a417015c20d5209830605fc023812ea40f186c87752058be21842901c5e508aa120c2045201838e072410d481f8876207a8ffc5bb0cb901360ee804ca3fb113c42751fb82fe47e60c081b6a3ef11d421f90d4902f205c84390d4a3eb15f48e051f387460f328f8c143034147be052818e8c7318e432185cca3db155c81b86eaa3d70e7c19083cd23d31e3c3d146218dc618842a751e78396072415151e58ab23ca28f1c14d02a600828f0c57b0db605dc2ac8798a3bf08cc15451dd87ce0fac24651db8aaa45da810c227019e40828ecc5770af6341a810c2b3075e19bc81051d78ab246fa8eac559237e474e82d8596a3a312d42bc91cf8ab246fc8e6d05b0b31472e06684b5034a4726834859aa38f166c07c91c58e7a1fea8e1c0af033947060d2825ba0d2165a12bc25b068e095a8dcc2c3237146fe1c1809f031d46f62638490a3773f9c78784331fe546e60ff82a6a36f081419951b5899a13d2155c377056246d2153c2ab06c60a9a3f4c5551f321fa28dac22704b1191e323848ca36707fc19951b183fe46be13d82a4a35b19bc1464851844a21428d5c77d051146a60e78254a34f089c1598800a34b137c0855173a2e6211a8d1c3b10b121be28d0c28d0f0612928cfc10d060d41ee05f907a8f031d7c3c0519d8efa0a328cdc5e70ddd46662b087e8a2f70d3417e517788ba11ea8b9c7db09e9445e1059116a2e31c743e951658c8a18ec2e65147874a1bda875c3810d6e1ba23f1c7e30a11427e0ed8302a1230b641835085a0461ba2826c5e522f940c681886e8a01304dc1995005840a0cb2801d0230dd51e463c883249e2b0e0478a86e89fef405c37c4ff1870e159431386ea9fc3076c1824fcb88ba12927d3c06d00413e664258f858f8a164a7bac3b10dee40640d24f5f8c4e09da7a1c66f0df13ca6089818c9e2b413417e4ed98df21f2c2524ed786ce09ca769c6cb0ded21460f782a48f071e0c3e6473f8e7e05b23f1c7e310b11e763ce884a8ffb11a42a7476b90921f0c23d473f8e9a1d1232fc1370661125e0ff82a287b301cc83e419b8336153a0dac4ff02c5009e013865f1fed021e08282e4804f021c78a90050872009c0da8f98849f01b48b24163834e01ac842816282b701ac0ad41b5836a021c78a824f1f9603b47a1849700d60f6224bc1b5011645c41ecd17b1f09093e0da80871e2a08447f08fa702d205ac7c28f7500d60f62013d0050bae197c7fb8027036a01ac7c2806d1f4e021c78a843900ae1daa013c0871e2a401432f8ff7087217cc02b81b5092e3d0c07680271f4e093c3b1868521a63e3c20d84ff028e05247c24027810e3c540da802722ca0a847f081691f0a3ca43fe4497810e073c0da80270116125c10e82a101b5197e0da806f004e180c32f424fa00a021c78a80290fd6090c12785d703b2009c0da80bf0cc23b4c76b85f5106e17d402a885122960b441d3828d0efe1cfa76ac06f109d102e277909e87b3040c30080871e2a01540da81a702b641bc27f830f212109762f48455081506d67af80871e2a03847a181b501ce3f2c12e8193008243ac8018ff100563b6476a81b7037a0edc1ec8371020a04bc096900909ca0b9c17f85df00a6451c7cc50eb810e3c548018ff1087e4012801cf5f22e63d0c01380871e2a039c0748fcb20061a5487551739ebe021c0708f14836b021c0da8f14a2df0bc40ea50eb88aa45da288c5e90a2110ae28a842aa11f011420350898896423a411c5d71045401e2f4804b08193e1e0478f86900f08e41b846d58c4608e232fc42b0a3e109a013d17b1f0a021c78a80271e8603840768f5f1f96069c8414511809645f2242c5110a1a153a013d005010e3c54013842d088210e421f90031fee3fc402284852112101c2d884f91ece45ba083c44f084d009e80281071f32175c01390070bde021c78a860f1016))) (q (q (ReplayFast.packedGroup 6 0x4bee0e6819aa0f7468c83d921aa5f3025c953c6eb208648ba118c6e304620dc20f4c39103d20c12299c589254d0a2e299828aa5ef198434f52b5a56a03ea97acbb324da2b7295cc0b325714bce3d083cea06b40d43ae52f18966104425152ef85924bb60ed821aa5d70b3c3ca52e9875a0692973d01f0dd54b960c182db204d4b0606a92c0a5c7076c10f479da3321e7474851c3824a470a970c21b00ce088a96fc1cf06054b7603680daa5b7410c34352d98ef21d4296bc6a30e3d4b5613c869904e146ae1d09093044e46ac3cf47af8f5e18da967c11f024a008229bc53703394aee80e83cea4a30fec2485111872644428bbc0450e0e14fa748c5610c6645da37ec39106ce0bfc13840458a7e011495d428d856a309a022c53f1d22011437e8661259e4944146420f849e083c03881b0851b4a441bd92ab079e1e7c3be8bb3184e089c14680cf1ad54946948866105b20cbc0f79250a4130c1c182920906e149465d98c270742089c849925105154b3e37e86df0722198461382b50742424c3cf87a10efa4b5428f92cf021a16d296ac2d9065e467c0f78add051605fc969c22506e14b4619e8ca8a59f309c6c38cc5258a0ad484981470e91011602292bb0a7d0db61b3835d06da44fa966c2010102087a964c36706ba0c12960c0d30041495e06a820105590ff616e86ac808b14fc748804507fa189c290929125920b6493443fd8a7e3a44960925707fa078c2f5471f8e3e102a92bc53f24ae3a42965c8e511d2173292bc67b0cfa01149488bb325860b7435684dd1b0e49a466292c52016051c3d087a30e9a429c936817115ba043492b5269878649a2964c37b198a35ec2ae900320151d260b887490f4d4b1e19e8b72a58b0cf466252c3948a29242e652c1808a4afe9488d4f24fa2eca55fc49508aa124a022c04525751bee2b08565157d16d60ed830883370b6c0104045808a0f0c36f85b50ca2066a2dac67b0cfa0f0c36f8a492581066e0de822d072205fc2b780b3204e09e417f819c808b19ec33e822d07220f0c36f86fb008a19542da81e9060a0c2428f852106d20b6c271819b07ff0aec138419b9f0e01040cd4045949208b41c8920f204e4afc16e82db03d209e41ff85eb06123e1c022851f09c6066e0cd812ea583483c95fc391204e40f416e85cca57b15842ae8d40a4270e142b2921324d94aee94681baa57315bc0ce52b78402035415352b58e561e9a959c46308ca08e2958c3c5037544fe81e913f06e14abe15a82b716a54aae1d092aaa55b0adc93e52ab873e2f6a954c2dd06e14a9e06581a487ff0ffc2f5525ba4b60c2a952c56b0339485e90b90c2a54720248698f90a54340741e4529f808a103294ec01902bd4a6e24484c4a533018c7cb5297816606f294ac09104714a4e066858703494a4615b8bb2a353159c8d4528f83ce09d2946c58f078a1bfa945c12903394a2633e85cca50f0ad48495177814612bc8bb52538c66494a942c0a301f14a0e1189188a503064c24a4e919d2214fa93fc39f206d49de3d483cca4cf0b0c34f4e918e0e3202424c397016609da403c397016640ea29fcc851b2e201c2a8853f0a7a34341bd92670c4e1bac424884d0ef21ea438a8e9121260f3c615834f073e49dc1618cc9176e07fc12a81cf0435499e6cb88070aa234341bd92670e2a49c45db927d1aa615bc570926d201a1d3461587a1079e0e7c664927385b249ca93ec37b23322004426834f24f71ea41e75279877a0dc293bc3a1073e30ac3a38cc8a4df0e440ed82c924620c2a8d4c1bd14a70e4409480b30339201e6cb8d0d06f61c54403862714a61bac424884d0ef21ea47489093079e30ac1a7839f0586332416c81ff1fc2086c8d48bb69d23296452a82b5056e47ec6158bb70c76191492a4a538aba14846bf48079a1a49c45db92670db20dec52b8a53085a201c664839f20160cf43cf87a10f4a1e8c3be874d0eee407c39c90a724da46645708d5302fe0e4c25f85211afe157437586e90c5618bc3578e9124de0c1c18281cf24ee30ac113879504a6025c24981bb0a9611942318d6f0472033c1b88289035206b418c8f46a4ef05fc1618e710d3e3eb40dd819307823cbc1b880e5053e3d3a937d271176e0b3c9378795044e30aa748ce6d1d161a4c3098e91101617bc8af526f85ba296452a82c324de1a7c03c924b24eb078c1114807837a0b64686927124ce0e4c18281cf100e1e8484992731855201e0bf8bb71a1a0dec3bb901f2332354c25f92731856089c1298097092606ec2a5846508c60ef44035273877649a2938c2c91dad49be0b982db06c20e4c52c8a55026e05040a38b3d1b1616340d880bf01a6035407a8021012e04940ce526d8aca46fa935c2d924d307fc1975267855e0ad415b8c2b176e076c1169012a4cb1984145526387fa17aa930c5cd041a0cba92fc1e30b99497616c8fe0a4b70d9c13c52598d5e457a92bc393060d495615f8fe106c248f2929c0a304b149463be879ea2c30b648b0524f83b6088a926c391057e07a41168272a49719d433b85cca2a310bc8a850ad8db642b291bc5f5227947b61bd91eca39715e48e5508b8bc6422a857c431215d487615f9236a40b174c90251f180ae48728edc4ad23b540862c29020a2df160c8f84f758b123dd2794c37f1e513f861c88fe0806700cc8b7428780aa) (ReplayFast.packedGroup 6 0x45c23bac383060a0c1c0e7810d25b10e9e9ad8389068a1c4c9ae83a705b20c1418381cf021a1dd45da929907064dba3bad35d070e40943a887791766027c1138252874f0d149ad871326ba0e249b8822725d6331c1d387750db64d0a3bac09f070605dc3ba810d03121d2c3a887950ef24c1e167930704a54bae113809f07060d149ae81770db249b43a587510ef2094c0e78cc5060a0e9c9755371868a1c4c5d9536f844e4b6696c8188a6db16340d8536ba0460f3a8d6c3af019e46b29b4c58d02aa06c29b3d0211ad94d9680b8f4317394d8e3a98858a6bb0acc5d94781a12e14cc0f78780a5b74b6c93652d9a5b2094a59ec3ad075e2cf23c0c78105114a665da809f15bd0d161c88345045a076c15d8271228a4d721a2c34507224d7494c8fe105b215c437786490e023424955828d258a0f443cf9017184e36547a18d6aa5c3029c13592e100414d862c7902ca6bf033c07c535da53206f2819d033079942ce2c190b2a6b308b415d8272a693157c9a44ed98b0a3b629a7c55f06f24d2608a818ca683018c03382a2a67b0384779533b8722079c99c53258b7e171433f52b18c0a1a0294cc70f0689450e050818a9df30e1c916463b8cc2468a1a2c3450c760ee49584ef1870e409231dcef10c760b2438a4ef18c760d141b183610722076c817914306050ff626e83fc8c770f5c1a2cef1068a3be494c89a1134a18ec68452ff857e1c5297cc3b10b124bfc8d15299868a3bc477c82bf1a113bc677881c91df20af411683912532076c817820104e606dc99e80b30b6e171438986548c7708b41c881db04e647ec31d52999df23bc40d9933b057a4be444281c90e261c249924f0b88623c2a778cef91de20af43898709212e4a646ca52a787624d0294cccc516720ea49a04ef19df208b415e82a3034e3bc4781c2d906593bc677c929926753bae7818eeb063e3bc294cc2bd0366412c33087130e1233146ca83ab15ba35ac9ae85851fed48a603292989e93064c9374f17870e15949534ef9a6920d141c88ef9134a268491481db1e920b641028303037a049478b4f499df206ec1a28ef917da325c9a481db1e92088a914c3451df248a464b81bb05b20cb44d089a5269d48a61a28ef917da4d240ed821903763d269ac8345134226940de8f1700c6020403480650362335c2c68cf11a02033c20881471e913c5e0ed83911e2d3be69a4935f1df249740ed822303b607241c8806726b241cc2df81b71e2f4cf4817836724513be699d934925f206cc3898adc9dcb3b9478b80ef1ea13b867728ee101ca3be29afd34925d94be67f08565070e0d9c918902f0c4e4be29aec565070e0e443a58841204a48bc375810d012e0c1c313836704ed4d6e3898c26a6b3076c999c391007600e49994a538ad6294a9abc3710a96025206bc00901ad138e271854e8e7f0e1c39f9024a6ab0bfc1b8535390961d4c9215351821615241b8534f82a2052c0de818107224d2c87f802106e2029c2a5934d834e02529a5c39103ce0494181534985920b1c1a28d08a67b02b499e534780fe335a990d321268b01940af53438e12365a9a0c22d0546412c05f86612476486a99fc20d05494cf61c88193014e066c181533b868a342c91ec7131b2518ee926863b24794c960ed8223045a40bc01c822d205e076c1c882730302086c10190771f4e48e497281e904621b842e6516380ce458a23fc03708fd4bbe01d8308a47740648d1500582a240121a2c3c724760d146c9523ba5de0b9c8bb923b045a06f40ed82bb205e02b4866531787de13ca91dd23b25df0d143788714a47749741739177068a0a341bd92ab24760f3c3d28739067a2f6c64f807f265232c295ec1371f2d48ee9558345051a0dec1e487a3214e0b9c8bb923b24ab01fc693523b83b60c240868174868b06f40bf8391262e08b415f9255149a294491d924d03b64c941398cc70c760cf491e83c116760504997875b20361e3c3cf83a5079a0d1419081ef25dd4936322924ca47749545288a4d262e0afc11681bd02fe365c81780ad2475495698b82bf045a06f40bf839105ce0dec0ed9325205e09cc05686450c764bbc86681c922ee0e9495e884d0f520f3419e897524a94af60ed8391257a16d609485b4a57b09c413980b30c4e4af43755339815a09c299bc13b02221cca147c66f051d4cd60aa8330a62f06f40ed82c925de088c03381c9059249742da9073024a047c2df802121fe4c5a999d02f06ce0c0a998c0b326294a2e2b5928aa65f1624861532d8ac211cc37550298e3240a2995cd6f2653033c993c4b301f50a3e067828ea6330b640f487470dc24c62992c1db03fe086a991c39f067a0f32193c1470d960c9a879d0f30d7d083e2c783c5041d4c8616d810306054c7e29f807f1a554c761bd86e895934084564531b9e5e1a7479a531985b21d1c1dd86e324c14c5e053902e8eeb027c3ba8253039e0c223bac1770eea1e541678306a5bf4b7c129531583b60b2413a5313812e028c0ce856f1aa14c460f18308a61f0b240ed930d8c9609d290ac4af1ad540d6066903485574854155530b83c20c0a984c1e106114c1e0e78304a60b19f4946420f841e4a32981c37924593d0e2c28f42a6030e8c9495277a4ee216a91cc36106ce48e297fd0190345197e32f81a2a5fb144429c854709294bce3a682b725e5)) (q (ReplayFast.packedGroup 6 0x2b741838305008e027c53f836f1baa44641544311a47a1c4c0db937101761c241888add0cc23314936874b1b2a405c1d586f90b0a35aa188cadd008a0ed41c48709068a33141c286d903020b9c0bb809f24da4b6c909874b0bb218ac5218a471b2a405c1d58d6b0b0a1bdc36286c90fa2209c35f81150c763cbc6ea8f1f062229fc17f8795048a3c9231dcee50e7d061680b863b0db60ea40bc901b202e486c0c280bf0dea1e5239fc3b50712446477082a88deb0894154431d82a2052c01040bb837a011405d83b524d502ee38980bb063a1edc04f8adc863b0e2402283b50e120d148fd8bb31b2636545248cc515ba1b6497a8385075605dc909874b0482405c3ca8ed3059e361c18283fd03c635ac2c286f706220c6c6ec8f2b040644fa0c2c3ab0b12491418e81a281771c241a280bb071201141da8ee5223202d48f3801d030a08cc8ef86611dd63c645d98d931b2a331456e86d925ea0e141d5817724261d2c3a98241202e0d5c37a82cf06220c7418383711bee0434073873e9e331a2c92581e324c64332775c6e125513b96020804306113b861b38233016a37d6020930a8dab024436a4dd79dc23b9407080e91e612cf69428d50940748a404243a78ade0e4c8e14045808a1c041d3480189ae13f428d87b48eff0e4c092930a8ebb4b1c5c143a7874e0114386875d1b2a40846b5476d862e05ba3aec045068a1c345d943a7808a1c3461341f186ee0f3a022c34503e20e9c3b6935d0efe0b340228bb51a16089c1d08377079e1e7c3d0877d0eba163c1e28801212e1bfc0f7926490030ddc1078cc7067a39b47cd8e6f0e6a0c6c7da46238c4644aa022c1f1074e1db43bf834526ba1bc41738d09008a424c69387a500fe1ce49948d6a8f6f0d145d94781860a078c32b477f8e1207c23b6c3a7184d1d760f8853f8e1206ea1d3c70703e30e9c3ae81f103661c520f8c76d03e2365c1a29367176907c63b6875d05ce1dfc159878103e2343429f90931a564c7c8a241f18eba1db43bf87810566089c40083a7204207c416c89150726491c1de83af070a089c6788a07140634dc6b18d5b212615bc2c084cd0aba1e7c3d087a3202e1f743bb87d9203e429c37c86f725be1ba4332866b0d8606743598331021a457c09b84f302de1edc8f88506922b0ef499a41f18eba1db43bf8781122a07c2399c9e313ce00820f8d021056607c459e428b99f234042c086cb1da613340a387e283e30e9c1d790210566089c40083850db20e4c1a28cf1140a281c5048a031a6e32c4849856f067a1e7c3d087a30516407c85386651bae025c04c809d251606746ad810d024a157437486eb0d661abc3138df5017e46ac39981f09beb025c2c681b1026e478c0b6846501c202541b38df48e67133c09d82d70e6524563ae876d0efe1e0448a83a69c8705fc816856f13cd245681082b3122a2cf66788d631962424c8078ed2922b14740d681a906c20ebc81082b3044e0e1436c839319e2281c5018d5b1962424c2ae833d0f3e1e84145901f0cca19ac37486b30d5e0c146eb915f101618347d78f570422085c0708eea8f0306cc1d3477f8eda0d145db83af0eba0e9c0d98ac926b62e0a3b6c75d074e0e4c1a28c29122e246c5a98c2b070a1db416c81b315922fb4923927d074a0f3c1838305182e300c3d08125023e15742b7901f0dd6189c8028021015211942498495097e14423b6c34516a630a41c28c2b0eba0e9c5ed83ab03662b245f683cf0f3e405c7698c1f26860e9c614834516a61d741c281b315922fb493e8c0318562f6c1d583cf0f3e405c7698c1f0efe303c2c286f70d8a1be42fb86630f46429c3d287390f42407c2b7833d0db2246448a839309ca157484286eb0d66189c8af87d30eda375c04b8099013a09440ce810d024a1e0459e82cf05fe390c3ca4b3d860a37d40d38b3d0d3a078c248851f22f92cf67368b3d1ef537d66fb8f4f24121a7495984928edb0e9c2b7834516a60e4c1128247048a1db40ce8dd91e4e0bfc904476d8f6e1db41d380a9260e02fc06d806d01ea013c037807f241607e47cf477f98562f6c1a283a70eba30a45a9838503662b241d58bed079e1e7c80b8c0f0b0a1bdc36286f90bee198c3d190a70f42407c19e86d9123224541c9836122220c1c60b90850aba1acc37587d3021a064c0d481ad0efe026404e82470f0237d47a38b3d863a1cd23c0c0c901c21c7409d816c8eff4c6c24e8f188ebb0d14957871517664cac6c9875d076636543ae8227167a0acc3c08b388ebb331459e8d95070a1b6411382b3167205e406585331eea1d643ae87350efe0c6c144532b984e4abe38981ba8f03032c3c0465f8b120ec480d865ea28b1e9439c932a9baf1ddc1c992af04a6375c0e79144a6cb01cc0af52df8726025c0c992dea6b7424c9b2879ea00b0ef4802527985b249e2983c91b122e0e4c0c980af01520c1c1b082d917b63b4c60f858d23c606c2957c777260e1cd2564d2af15922fb2842cbed18522d4c6158c17255e0ddc96c855d21094a162579284a4bf04a4888830905ba497a9a1c51d182d4b4e10d822300ce41ca570d2b306e12b2615a82b317050e9e0de870f074d29fe9698774874f06f41d38a7f15b90a2e1d7877d051529fe38583a7068a29fc5488ac915c14bae1e381bca5b30e941e743a7874e06f20f8c1f303e2) (ReplayFast.packedGroup 6 0x489422d86f504ae3dbc7e88fdb1e023f747ea843f25ad095e193875d04ae1dec39580fd258a4d1a31dc0bb072a3c842b883451e323c9c0bf86dd008a06ec1e0903d1e060674092811f1de60e542b886ef0dba0f04380863b06ce0aa4151861b040619fa31dc19d023e04940bf83c1207a0dc4737823314920f040bf928b0c76061410087b69e5f3cbc99e8f4e9e0702ec79085711e323c9c0bf80450376064c1ca86ef0dba0f0481e870126220c1c772836705ba0b6c77982a90c363c0a795c67b25110a2e4d2818505153c9e38680ba9e4b0ddc12c4f2384220ab2790cf1903793c7e183804706093c6638780ba9e070a8c154932521dd3bce0d7902d2581353e90a8d4e9dc3004400380b89cdf1b4418281e30cb1390e00e800f01692cf62c483b103452b7e1ca90b494ff0ec490d49758ace12542a384fc8deb3b846b54541879a407499742918a8206c205dc0bb24e6011205dc2910176364c161804485230a4402280bb0dea0b0c17389750e2a1bc48bb925492eb01141618d088523011405d82c3198a011405d91fb0dea06ec0de82c3055e1c5436f858f14fe0a447cb81371a120dec1cf83cf0f46429c19e817285230f041c9829112e929fe1a292bf1a1103d607e849d01e925d64ba8370948708cc0548f8a8dcf091437346f587b602ea193d2911a1106168f183c10b1a06c406a80d3074e25d4010811f234905b6086819c817702ec0c2816d008a06ec19382d906320eec1c9817f060e049408f8195032618ec8b481a70356125c1b7902c8c770084960823326ad0c9e1dd81c923ce069c781431982a2445a0b6c185017601141a2863b064e1bd45da8cc71a160e7c94881bb067a49043cf87a50f1a1ce40b682cf06ce1c546b68a7f05463e5c0f78137064105b60c286f51a16331c1cf8345176a0cf492087a3214e1e843bb8327252239b47388e6f03760ddc5288a4d0c7602ec1c9817f008a0dc411282330e6a4b7c7979313021a049408f92c100423d3c0708ef302da019c18c8f9a8deb0c9c31d8185017601141a282e70dea07341b582dd05b606ec684929114862b7c378858f260a45dc59e867b098e49f472185cd03d6280c9608dd703264c42770c4b31a4d2cf62c7834506ce01141548975257d2b7e0c283270e29290e1a280451a120dec1b382cf0eba2dcc77082a303de1c5495e91ea8ea7290c67846f5864e18ec0c280bb072605fc022834505ce1b440dd8d09252244441838305024a047c0ca8193038e0c4437a87150de2163c8bb902d0a22280c96091bd0992375a37ad2c51ce10c9e31d8185017601141a286f5059e0d9c3a98bb5198e342c1cf82b703760cf46b692410f3e1e943c6873914fe0aa4151867903de365c19383211b1204dc9b64a7f868a2ed402280bf035e25d459e47538e0e1d4a4bac2db06d6073423583a71c864b023a9c6f5030a02ec53f83450cc21d4c16e81cd15be0adc78c8a5912ea282480583a50b0a441278cc2b7008a0b740e6924b03d61a2c93e931103260bfc11f8f1925a12b7e1a280450cc21d4c4d28cf1249607ac3ce8f1919c907ae09281eb061129fe0c281bb0dea0b6c1b58367039a18ec05d8045068a0aa40d78ee1008a0aa41a28a7f056e2b7c960927d1c853b8616d81cd11d24b0456fc125261129fe1548b83134a33c496083a714871e7467246f58c76061405d839302fe01141a286f5149a29445da8cc71a160e7c1bb82b703760cf4738924106e21e843d182250eee429c96f8f2f26260434092811f25823d3c07081748deb1c1c31d818501760e4c1a281bb060e06540c986f50cc21d4c52183e707d6269415b927d13ce2916348848e9487061405d81bb0c760e4c183819503261bd40228677060a047c092911102fe078c18281c7008a1b442e683fd1dd608cc14e80210f6f08843bac0810a450a2e64b828b1a191d4e5c1875d16e62edc5ce839f06f6161439fd2770df11bd61a286f507ce0fac1f489a511d225d415b833d24fa3ea47d58faf13ce10c424784bf13951bd61c98305038e0c1c08f8125008a4b048ef82a70402008231dc18521da01121abc1cb03920a920c2c045076a06149358044830b061491e423f9f623e241288f2e847b0aa491182a4830b02ec0d987130e1206143308cc51b2a2ce491d932e830b02ec11e9371008a0ed43848713036608fc1b382a9054a01b483882cf039a0e1436c8393149233146ca8b39030a0ec40bc932f028221043ac91990e6a353c2b783a72472067479182ff04863dda11fc0bb008a0ed41c987090e2606cc0bf8307024a08fa188c5e70cad08fe0228cc51b2a2ce4997875f10b23b4c6c383fd062218ea11ed371070a01141da83930e121c4c36c81b302fe29246628a451b2a2ce40c283b102f24cbc0a088410ebe466442c8d4f1da6468c2b783a71b0e19841fe83110c760b3c1b3923906ae0aa40ce823f047a1da417f8f208c771b4418281e325850c4610182a70c12088428f806f010906166628d95030a2ce20c4c203054d02ee0de80bb068a4dc418881b70dea4a6456f863b0cc20e2416c83830e1224546cb8d89060e1dd42c0810d069e06249b186f88da31b8c36846f58c76198438981b706220b649b8838901761c2448a8add013e467c3ba8d951b0e214c1a785810df118ee3899371036e060418882d9008a0ed41c480bb068a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a0a87ac60121e9205e23a8031102e464a9bec3f109e549de93b9146a6f715ec7c291469a2f12ec25c8d16a6f347340c5537782820ea412d525b8722076c92d46f58fe21d3480f922f2432025c37a472b85a21caa9bad2550f4d4c2e32686eea2e743ac35b91729f770ebc8554fb79f7610fc21c8fb6a287158c8a152578782495a923c37926153dd62bd8f748df7155c37d4f43875e3d0a8f2c393248d13861bf91e485c70b8c270414980d605227d3c3571f4d4dce25b859aa6e30eac5e9503386f240ca7c4c1831f113fde2bd8ff70b2d4dbe1d283a1073e2f829b5c3850dd14da62ab855911194d9e1c1818ea6c70d64198530b87064c2a819d033031d4d763a69242a3eb032c8fa5043a08646629adc3a324654ba60389114a53f1d349178097072209dc1b3919ea02b467c917836720293b8e06592e89dbf375c07380e301d63b8a078c0f301e23b7a7dfc6070b993bfe1d890ac8c4b122c94f4237846e189277ecefd08623bfa7ddcfbb08663efa9abcefb1dea10c477b5347872a1bba7c2cf8510b13fde7fb87eea6870acc5c4533d8af6451a99cc2b5056e2d6299ac36106b20c12995c57b074a42f2994d0b907a14c7e00c800b01714c6e2b886eea6270e94856530b870e2e1a945c3932515429626d90a4a60f01fc0b95279830249e2982c5590e6d4bd62aa855319c14b7e2ab855314594b661bd92d8a5b73b94887526387264b3c97d9262a5af1a7c6fa9072a5a310947bc8308a58f175427452c58aae154c67e52bf956e028467552bd8aaa154c4ed50ab8af642aa271c2db06d60b7427152b987264bec1838305038e4b3a95ac56f09194ace15a82b7118547fe2be872f0341429616d90a49beb16c48ff40b79bea02da954c5570ab215545614ad38aae15642a98ad2a3570ac48d5529f8bca4a7a12dc57d04b6068a890c6df05b24482942c1a702152bee9428afaa54f0ddc1bd88f0a53b155c2aa8ce8a5330e4c0bf819ba07a066c1b84afb95de0acc57d529186f64dac98e5289a03e4662942c2b7056a2ba293ec57d074649962cc9069034947d61d691f49a8b155c2aa85531a89498e0ce80210a72042a8e0c57d0746470292ac7c50b35110e03f84bb0885494695a83d0a4932d241c28bf0a47b004494e523b832613f206bc06301ae021213dc1ff04f6125a8a2c5e703d93d367ae8f55062a3d327abcf571905408e0ee9338868b0e7c1a24d4f8012353a175c585019e4512174c37b067243ac8118842832305dc17482eb032148e61cb92b8a44b15ac1cb80ad249114ce1d7853285170eec14542598452026412c5223878e06ea90dc04704e1485608681cf05f1484e8758d5aa4130b7c8b44819838220640fb51eb86f61baa8f4cee122f1479e01e90cea387046c8da51af844e0df439a51778c9621228a6c459230145163378f348ddb0e0437651198a32148a177c521098509563bb873505de0952191c2d1073e0c9c8f48322a22f19847e9510b87320dc21a2c339068943362b38495219a124a882c0190026036a866c3fb098d0c9619d8324a10b043427e412d808204b2355c6ab09be0b9283dc3a51e8d41c608682f88a830ec42a0504185c20cba812c2bb03fe0eec9534fdb85a20bea7e9c2bb03fe0eec825473f874a1cfa270c4e10d593ea6168833923d53e7e2088fd29f131b8417183709eef006400580b69e2b1adc2ae811b1e293dd62c085851ac53d5e19c8cc69e9f047482190ea9e8f0cfc8198f289e6b117425784a49e4f077405882749e43036c0d8472b828e1caa78cc4a9140d3c0e1cf83a519911cee39d83d08f6f406c3db4ef3819a45ba737c3bf0dfd353e00380da8fcf0ef49b442eb85e20bac8a6825285d30df417442ed85da094a3dbc79f24811d7e1dd81ff05821edc3af8859234619848d747b785820ec42c48a7f034602fc09b877b8ef6125a3c5d0eb1afd1dee1b391688ef30adc1e84185870e061226cc4db09b20b923a8c39f24811b5614f86d485d31d2c3a887950ef20ba23bac2c10eb90ba61aa82e904a51d760ff827b2366069c24b472b87561b2c8858ed286570cac151428ba036405c32f836705151bd631384908d8312fc92846bd880217aa1a2c3450fcd18ee0e782748b4315947944345a3d20f2208ec37f0abe04740c64327873e0f3212bc3870aca1d3480f825685170ec483d4257a45e410437541858e9a407c81282f50d0d02ee36085a10d79011605d83950dba011478c8f2102fe15c40dd83c1207a061416c900522d20dc43bf81ab029608cc19341859e4202ec1ca857104ae067414582ff008a1b740bf8f1903760f0481e811f024a3bcc945863b0dde3c9c1a287010dea186c14b9045264a1964521821f004206143ba46f59e4202ec1ca857104ae067414582dd06ce011436e817f1e3206ec1e0903d023e0494779863b0dde3c9c1568203042a1bd431e864d25851bd62628d4f0dea3cd478080e11ea91bd69628d08864f40b4010428b808a3c640dd83c11e4205fc05d83950dba0dc41198225207a15c412b819d024a4a2c3778627068a3c9c19386e50e020c1473781cf05164b141e887a10eee1e2c244c37704a9095e05d83951e4215c43778f2703264c441a280451e3206ec1e0830706ce1b740bf903d05b63b94779863b06120844156861b0cb2122c2448217039e1c0404b862705ce) (ReplayFast.packedGroup 6 0x9fe4028dc884d30004110828106ca0dac1348db11b760cbc6e4831500020d7c1b5827f1b56371c18382f51f1a0b2461e42698002088418b8269089a3ad2134c31705020004110835f06d609fc1838f8d04d20a1a18bc05f062e01cc22443178ba20a0440c85ed1cb63aec8999156862305ac710428782d6387a140c05f00020d941b58db31cae0a0474183111d0a0cbc11088190c063a4c74685ed00aa0a1c18b44498a2a112c83e431790323a342f6845108823a24224831686233a341408e83103217b40008db31cae015402f843904420c44744845110121a1486981f91f2a09f46fb806b22b203bc6ec4451a46e3a3c226c69908990c4621c86e30dba114491b8e8f04d21a6c18844518872015436f88090d0a434c0fc841b04fa13fc8508e93100605246fb42819cae00046d9805f05023a14300843304423a342288e93100637dc422806b0866180402a90c888a317540008db30866180401580550dbe183c41b880b101209f482f90d309063bbc25790a11d110a067468e5700be00046d98e970bfe0dac1b2832f07d210fc11082810c063a4c4228055050f202434281f9050e09f46e942818baa17fc0008db300560f7c02a81c10dc61b8436f81c70b9a179c7478e9508a21a8c405880922be417c3428617225a07e47498e8904fa1a54340405f85023a5c00082811b66395c7158e8d06be0dac89a86851012017c3d6843f08723a0c742827f060e3e323d6d2051d2911462ea843f0c21017e02f82811d1a395c71591350d0a20242fa8269062f07d47474025804a17448fb42a588ea4352140c2a508a2102402f82a508a20c5c140844d0be211448ab8685101207d42fd428188a21eb4309842d088210fc140869d1d410a06288816905011eb6404868522ae0c5a2fdc1691c71113637186dd089911460008dc11b6236b489a8685101217d4000860d0ba6371a226c269062110260b48e3687eb10e421f8e9a862f05a471342a5800237240b48e3e850305ac27c8e0c83eb1744306405f844200060fa805f000210b4109828127060a9418b83f51d0a396c7188e9b21f2175489943f5886238bc72c8e8321f20c4c282876f0faa1b4c3518ea8862f3aec2188eaa854b15142a48519007a0d7c1b585e90a22102427284f9060e07b491c82a51d2e38fc0b38e24854b0d7c1b5830706ca0cb41528e571c563a1470a831f0a0a30e40898aa6854b4e0c1528e271cb6384473483170a0a0bd461c42a5862a0a9471e8e0d1c62174c17a86a310563e3a152d0f90ede1f54152850502ce386a152c3150dba059c6608c390da61ac4711427f8bd24222075c0eb086a10ec74d40eb9d5e10c4750405f800203ac1098e6305023acc30082171cf23a34000842d007a0dbc2a283650dba1b7c1b5832d1c6e1fb418987710f721eb41518e03036209fc57c8bdf17c20ec45ed85571fee42ac24f805e85030004034842d20c507d600080eb885a479a000c001089a1a1474682131cc603ac701805921fa3b32075c213042e000473c844d0d0a3a3473180eb054a38da075c6e30dbe01741fa83130bf617b40fa93871d9100062268685042e084c41e800101d6392c2fa84511c5637b471f83151f1e07dc718828108a63b5471d44518bea0fd489a8e9681d7084c000844d21a6389c0758e5b066a39aa075c03d00d2114c04240018426184c405905f000217b42fa80eb270500061098217089a20f4342800108a2392c0fc914b04fa0c3c5ea8dd382b237da5eac44d0d0a43f40ac8e0a88a30004109844d21a60d941b587f71cb6106c27f832f0426489c70886131016417c01e923d23ce115c22c8e591cbe00d441a912d0906374c732846b04de02e2075c36b06ca084c19788191cb239a42058e110a2a489a000c213042e113441e8685000203ac2288e5b00b637c2228ce4b00c237f2075c36b06ca03aa000c001054b0dac1b2821301d70cbc3b440018002084c10b844d107a1a1401e80eb1c96382c18a8df681d737c40758e5f08a2433a000c36b06ca084c1978001042e113441e86850dc60dbc36f82a505462f5472a8e4b05023e8c7044e558dc61b7c6f882831f46399a5eac1f717aa37c422880eb1cbd0a961f4836b06ca084c1978217089a184c405905f0d0a1b8c1b786e1038e39540fb8159054a180c76a92110b9a114472c85e71cbe44b47324fa38c061a2272ac27d06d60d94109832f02b120f63428e551ce243e47148e81062a3e3c73a87f788a63e8a226c217101211343098e78889b2024109803d06ca0dac3098e8d1cc61134759806123221fdc18a90fd065e38dc41e87710f7243d427f815d034e380c24d8ebf08b2433a8c8c8090c263b3240cc6e30dc2071c1f385e90b9911367668213042e113475183df07d2398c74686e30dc20d9436f836b038e17fc18a832f270a17342e785e71d8e3b2c35188191d9246449c3c27d0d11464673183150bfe01a40fb876f0faa464436948198502185c40c53859cc60c541b783650c060a94764828108a62f52226c3e91cc63a34371836f0dc20d941b581c70bd211342e68ecd065e180c18a82a51d920a045ea513da27a428c76853838be617d472d441d9d663a8c2198dc080bf017c282841ca7030bd438f46158ace185427e48378bea20da195c36706554dfe91f90b9064d49f606684b524f91a0e1c890270462)) (q (ReplayFast.packedGroup 6 0x40c8379129212a4d3495c405780ae009c001806b0bce07940f18e8f1d4a3b4489e880b20be0524205816909ca387c8898e3880d7015c013800300a6015437186dd038e017c75c8e9b214600ac40f880b1bbe417c865846b00d63ad202fc6e30dc20fa47df405780a6015437186e1038e3acc76383e90c0e017a013c00300a6015437186e1038e17b440c8057004e3acc76383e900bf179c2e6402780aa014c00185ed103200040e3805709561b8c37085f10bde009c2f385cd07d2116c75b868b1399015e02b8ea30be23aaa02bc5ed0b3e00ac23790d520be202c3098e8d1d6601d40b4842b1c6d000e029805504220004371854b0dc214f40e38dc11b6636ec1f4860700ea20642e68db70b9e179c0ef81e307be370c6e386131016417c88180571b8a47f46df848d225a11bc00183f3020e017c2f88dc8820f1b742d481070d763554389833f19d1041e35b862b16c1017e40992590c69015e6e18db70a9614f436e8661020e36fc34f848d08de31946aa86b707e5014e02f800100ae37042f980530f7220348518dc680a7071c37086e300a6000402a80571b82017c0da8dad03ee058c2e6801f003a01c489d815f1b5207fc7c8815d1b89058e10182070c0a37147c881631b5107de2f986e30dc213fc20d805b1b5207dc2e682070ed107de00e913a836b017c000805703ed014e00080571b8206d46db85d500be17cc1f085e703ca078c6e18dc7227a202c0298dad03ef0cd46e44053a0be102c6d591030206372409986a309ca1ae41f980530c52000c8af41b580be015400080571b8217cc37186e107ce17a440c90ef0406081c6e28dc90c2620248698f91066a36a46d680591b7e12640da841680b30154108835f06d6115402c405f80aa000402b8dc1081e08441af836b085a10c48748db71b7e016628884f9060e016202bc05700aa084473c8e8d01da039c0b581691bc6380c70e8e37034e017a02bc4390c2607ec02a81f71032082410382030dc61b842f483e721de10e42f982111012434c90584ff00ae3a0473e83351f2238a40b18df280af10e42f9880921a6482c27f825d087217cc02b880921a643dc90584ff0932126c0b48e0902c638ea12ec16b02d203b4073826904fe0974719427fa47a057c06d81031bd509a66e6908d1b9d07ee02a81f70dc61b842f483e721de10e42f98057042239c474986131012434c87b84991d1209740768dd883ef07dc0fd8e9484cf00ac405905f090611ac07680e71bb2443c6fb41fb83ee10e42f980570dae07ec0158da502d64304857880b1012417c86981490906482c2ad84cd09ea11742bf918283f73aa40fbc4390be6015c02a821103ee428c40490d3241643dc27f8e830dc61b7c0b581691c3238bc0388103222a057c0ad875d040e37ec344849f1d4d07de02a81f7087217cc02b83e1042200ac0a484830816139c23591311012434c90590f722a207ec7388e1501da039c6ec91371bed07ee22e857f0ab6139402a82110dae05a40fd8da31c2638a43cd804702061fbc0998595008907ee0b484e501da039c0fd8d9d1b3e44a46cd41fb88ba15fc2ad85d30dae1b7429a879b0f321c9c3df87ef0f9240ac23d85951e6a1a8c30b8719008a253c35b8a4a83ef174c21c905082bb1b8c36f86888293175421f915480d709bc32e40599f1a012c1b7835f00b1017e0c981b680b30974901827680ab0d941b5805f0502015402c832f00d63acc039810304d101ae14080551cc6016402f800104423b3418a836b06ca0cbc20781f7083a01ac0b584ff247a057470e81a7008e380c07081491bc507de02a8059050200041108e63081e1b7c40c86090d2607dc15d80de83ef3b348ab876f0f260c5436e86df1f1a0b9c1a083c70e2901ce0b58e1c80d720ec87a405980aa00046e040558502017c000836506d601ac02a8db11b6e17d42ea80731b7607ec02c8da9065e372418a860d0bea202434281f704fa14540b141fb800207ec404868521fa37220fdc5d50bea1832039c5d500020184218827e80ab01ac140805f026e1b5c02a83e10be6015c21c80730056175486090af10162024406816b20be1a14869915521aa106c272855b099a12bc22e857f03f614d43cc87270fe214242ca91571c22011c0818045026507ee0bd817d1b42070438e40738872015c72c881d1d550156035828100be01cc72c8e9b00aa3aac40e844110523a82039c28100be175421f807303f6417c405921f1cd507ee02f828100e6099c2ea802b087e4354235915509ca017c14080730dc61b7402381031cd601540fd830f026604bc0f181db0cba09a475a8193004a377a134c51526c901ce21f85d506ca0dac2f8832f0c22202c404905f0d0a455c72d8e6900e6102c70885152119099e0b58e248293099c8c2406b84d20a1c21c805700020884140805f02920c5c73488191cd617b42f4804b0a9614f436f85d321461a8c40588092206434c87b8449081a144422a8e5f093637c414c806b22b2037c34784928893139427c86bf05ea384218bc40f0c1220620a4c269050e10e402b840f103217b400082210502017c36f8609062e3b7485188090d0a434c0fc841b04fa13fc8508ec51f2a052470543178872015c40e428784d200041408db100c200046e385d3050e144427284f91b560bd46e490fd0d4620aa143c061085a) (ReplayFast.packedGroup 6 0x292419f81bd11d210f42e285b707d60f9c7b48193032a08fc32e8697091d1ae63898a488c0304cc91c443d821a10f435c856b0c011ae608683e707da0fd408d86a589fa288a300ca2302360fd221ec885087a18022b4c39b033910f62b4843c8d2b0e24848468f805a2212340c395060d191e16c83bf066110fe77e8439087e3f3a2b4c3e707da15a427e463586f640c2308c6dd02fe15c4816460f86f64c8a303c2d907660cb2300c115144517ee0168115145917d605f81a08bd312d450a45cf875e3fda2e4ca2d005a21fa2d4c3a52155167e25a8a0e89eb15bc275c0b3092913563f8849da03e43aa24dc3bf212d120e25c859888e304549bc446f826e05940d880bf01ed11b61f583e70c8d11561bf907a88a30af482a444d93a200b443b444993de18cc4774441876a439a21ec02d14a110d61288434886f262c1f88998886b11d446c442f901e13ca1f9c029231617841798767104e1aea133c70d111107ee08a83eb07ce4d240c58383012e417447a409b8c2e1eba016c09b07d210d4016843d085e10ec2268f0c805b10d41f9802d07e6026c21683e9002e0f9c0fd91792376084621f8f0a83f70fcc04d801f002e003c1f3801d03f60fc439984910c4e099a0fdc3f301360fa410881fb0eaa213490c84751e7210c479d41fb87e63be4108402d87ce166c3f8874d203e1124778922f0d0e486401680970bbe189c24881fb0f661c8c0eb80510b4225040ed926d11b110d61f9809b085a0fa41f384351fc610ac78384391fcd10d604d842d07d20f9c21a8fe5088210ac7824435813610d421b842d07ce10ac784444d885a10aa1f9c3f307ea0e1c2b285c50b7e16dc2e492c30e0e1c4c52c907b1349105682191ee87e712ac1f9844d0b361fc43a6922f012e407c90c86271de204341f389750e9a49b4470901f2432189c20a444d813610b4261442b802e003c042441b8386071439a43f389560fcc205c4090b350c5e94389ba8137026c18b8a2307e73d3c1fa427f819a29fa133d3532431097616c919e813709fc12e85650856102c1f9809b04ba0f9c3f8874d203e099c778922f2432043404b862712ea106c248440b8136102c3f884498e9a407c91784752431102e13f825d0aca10aa1f9c27f0b36026c12e87f104ce14844ed4269817e45ba04dc25d0a42026c205827f04ba0e1c2b28a2313b60fcc134859888570fcc2cc441b897e28a220ac74d0aca061c79481bd12960f6c94f409b8136097425f840b0a4228a2205c27f04ba15947a783f507e61664204d35d0fe1026e12e83870aca102413f83e704ba159418b809b07e61bd42cc43f38aee15e428f8a00862f148412e409b87d209fc1f38fe31d3e3a842b2818702ee1b9436c83dd0ae640b42ba85990fde1fc43a6901f1de248bc3439219005a17641f9809b0c5211b43cd80ff0d4a0c5c275879709aa27f442e87d3082a1c8218bc5011fdd09fe12e83870aca09fc18b84098a3e148451b8a23099a4d2408a83418e9e1f6c27943178aca102418b83408813159420483418fe2147c1a044098956106a13fc25d04fe12ac20482110aca102c3f8841ba03e48641f3874d245e025c3138491082f12d44eb440b8b2e0d042bc851b13f9084651189e70ace0842204c25d0aca3d3c13387f10a3e0fd41a0c3410b2d0fe61d283cc87eb01144aa43f3a486276a1a0c5790aee280218bc3870e9a407c996922e854b283c25689ee850f12d44554281896a270a13fc47108de3c5a133c74d203e3bc4277868684bb09744de8267070e15944e5859704d31fc43a6922c84bb0974133c9cb0af2270a12ec25d0aca0f9c4e586f50b2d09764e584ab070e0f9c2cd87f10e9a407c778922f2432043404b862712ea4d244e2421187d60f9c8ee848f0c4e025c78b41fb89de0fe20fbc8350876414a0f2c61b0c3e0aa20dcc5b10b7619620dacfb726ad00c62ed803082c70e1c81b921882bb061c0dc4149893612647044131893a37f2079c6e306de0d9436f867f01be181415140758c0a1a2202fc47113ad00c601882a480b313348c191b480af0184402405380a6147c4e6405587b61c52029c61710be299c51d86c32051012e68d866f1a5d009e1fa8dbb086236da012d0e91b7e10e475740039d663a8c2178ebe80030154001842d2272000c02980011b763acc220843f1d5e016474d4003804a014c02a82111cea000c0768ddf1d663a1402586131016417c0a4816909ca38c48948eb909de386a012c1c700aa017c0f185e70c0e012c01380030422015c73c8e711cfe39ec73b8f670049015e0e3805500be078c0f281df0bce01d4303804b000610ac02b80550006181c03a842b00d71024746405780d6015c2fd406b84ce184a02bc02502d238f2012c6131016417c0a4840b004a05a42728e0d0262373a025c04b004e000c02980551d363a84741860702d23d9c717404b804e014c02a81c70bd2017c02c8eae804f000c02a8211038e009c02580570c0e017c40c85cf02ba03cc307880b20be01ac74181691c5d03ce0798e7882bb01d4303842a820f1a8c9c040578096189c013800300a63a14759913d1016417c0b48e3102d6386c02b8e9b00d700ac89640578a9614f427c90070a2244a455f404b8006014c02a836f0a96071c02b83e7009617a440c805f040e082474281691c6205ac70d84f9218e))) (q (q (ReplayFast.packedGroup 6 0x37bc7018311886200da0a4c3eb07d2017c29e801707ce04c424a8149141e12fc4e19179004d0526000818d093e0fac1f3853d0262125402f835f06d6007c0078e430292131c22c8dc51d260c142908133062105261f3818d093e3a9c00b84bf029210cc8bc8dc4829303340d988a482630fa40c6805f06de0d9436e85c50b6e0f9c32b869b097e0aa421580271386033c485405f8a7a1b7436f8191031a0fa41f583e700be123431381311d863abc0a48e01093e286c50a88dd0af6155c1c291950b25052602f83e70a7a0fac2478017003a0522098c53d07ce0fac02f848f002e0074347813102931eb47214131831a0524098468f8dba14f41f383eb00be123431386df0322286c50a88dd0af6155c1c284358e4a1baa02fc18d07d21b740c885c50b6e003c1f3801d0cba02e421a8eb51d9e3a947608de50932017a21ac00f003a02e400086dd07ce1a2425a80511d4210d46f04689942a275c31988dc8bab0dbc41a4131831a0fa475b81311d5d0fd606780cd112d0dce2ae84cd023645ca143d1fb205a0d7c1b7800104e106360c88837031a0a1c2aa868f13150a1e0c688370cc20dcc2ea857b262642b42cc868913160fd43f782870fce418405f8f35132520de38988368d1f17541b986610af60e9437c925510b11a269898eff114110de21b89888bab063420b45bf897212ec4de44b7826606721b9c8370e0e0dcc4dd871114d600b4448838d031a27dc25c868f07ce17541f484b708b61a2c2aa86610b8a16fc3448a1b0af211743ce859311f21fbc116906104e6129410980bf08811eb60d980d88d1f1a4c41b44b78baa20dc38389d3031a12dc4fb4373906e1c1c0c689f70baa0dcc4e984b7896e17ee21587ac86e720dc2ea8707031a27dc349868b0d1e155433083e907ce116c2fd859b0fde1fec83087a9056a0adc49588f9045a286c2bc845d094a49f405f88bf092e0f044c282a3067a0c9c109837304e517ee41b8707031a17ec4fb468f8e0e0fa41f3868f13a6116c2fd807907ce3f0c7dc859b08ea1ae63fa873901f91a3e1f483e7096e3f047dc84311f7917ee2568a1a8bd315e450d43f5874a0eac4b542878db619843f787f1202e418437c86f306a20e944c5899f1326117491584a0831f0eac856418d906e0fac1f3818d0baa1a2c95a418d906e063434883f4831b0a1c41b87070cc20fac1f388290af617542f48559215a16641a187f10e9a063c0c68097091e159c2fd45e9906e1c1c41482870cc222342ab90ad074a1c4c43945d58d2220da01bc5d5006e44ba143c83707d60f9c25583f5050e4ad42f4802d0d710a1e42e88370c96189c25583f50e0e21ec2f4828710a6407c2ab86eb070a1a3a143c66123460a1a42ec4ab106e0fd4313864b10ba1ae40d988670bd2217e2ab885f0dd5219e41b885d0d7206cc3838841202e219c43dc4b51435219e330857b0df20e9427a485f86f60e14469485d906e192c25583f5005a20dc3838a6b11ea20f62bd91d4901b17142db880d0cb111262248a5e90770e841e74837a64a10f40c84835800209ca0c5c10d012e062a20ec42d0856009e013841c905747348f74383870609340c7482994d600b4448481f80020dbc1af82bd04e520761f583e70ade02cc2474819857a1102407c5c50b6e0fac1f38e43091e1244406c56d0cad10f6384853f0b1e1c1c36f83e907da26b421e851f0a321c044e6815514be25f430787c30f4e1b5c3e2937313dd10f638389ad0a7e10f42a8858f0dbe28ec2bb880d0e02297c2cb837b0f861fc436b856b203e28a437590eb089249744ad480d8e0e28ec4d6897d0e0e15dc29f843d0aa2165c3fd87a90c1e1c0452f480586f642ea401c375067e0c9a3f6d35b203a47ca3e4d1cd02391f0e01688888f7f219c01689248f6715642a9887e8f5f12ec4e647ad87d20f9c3d691bb086210e621c8f068f5b0fa41f38fe304223fca3c9c5950f861fd23c4c72f26b51dbe0a1825a8ebb42e41e64755895a166221ec18108791d3e33084a48e67155c2aa89f28e4715e42be88aa8deb033c79a46eda0b6138236bc17f0ade40b235cc4b510f51a962b384fc8d1f12d446e44f5896a264a20bc4b9082d11b60d292930197032c488443d8dbe4d820c8ca490e1a06421fac56d08d906460c883f4847f05d485387a30799064652886b9134a0dec5248191059208fc376833f07921e8c85384f5087a0fa41f3852102ea3edc4e544f585ce294421e801f001e288c09986b71ed908fe528868f14921ae44d286ed14a20dec1f383ed047e06640c9833f079a1e8480f90eb0d4908fe0c886b9134a294427a86270dae1adc5118521067e272c35c89a514a2292411f837b087a01fc0ba92e70e891bb61d2870714b11b5e524819114a208fc35c89a506f610f43768847109a1e243d486d7067e45ea36bca510d7226941bd86bb867e0f3227aca4903220e5c16486b9134a40ec15a891a89d70fac1f3864b09e908fe1f583e70aa215842b289e7110a192c275419191d208fc35c89a514a2292415782c312360e841138191110a4a1c11382af14a21ae44d2837b14920fac1f387a10f4a1ddc39c925313ce15bc35d8097092a1a6c24746bb844e0fac1f38f250c4e123425580f9019e28220c8c37b0db21594936809f0e9a06443d09240847f1ae44d288e9056e0b9c00785b703da) (ReplayFast.packedGroup 6 0x26cc2ab80b90fe2407c3e087ef1376105c439854501b2105c015887307d2005c00783eb07ce099a065c43d0056007c4d9855701721fc480f87c10fde406c4dd841710e605fc1f48017001e0fac1f380cb205a0364133c8d310be4664313898b256a12fc0428027131103660bf902d202e00ac1cb84eb13160b1401582bf050e175404b862723b6264a065c02b0b1a228413f8992803f00ac38689ac803b007400f843d0e1a299a00fc01d005610f44148a6b0aae0dec00f80b90ff61ea418b860f07a20f3c4958985067e0e749358962817302e42cb401f831a0ad415b8a67125623e47e984eb130a27dc30784b926e900761d2857b003a007c15b837703e2107485d87a70aa61f142cd84bb01961c3451485210f5d032e96f852113a1007e06588f5083a007c95940cb8e1a23ba00fc3a50aae0dec91f87fb0f52183c1e688cb067e07fc1dd9097118d00761d2801d055e0ad400f80d901961fc43fd901f0f52099c49289210aae0dec37583cd0c4e0cfc93888fe84cf06347e987ef202e1fec3d487f1203e0e94133898112fa155c1bd86eb079a189c19f92711265099e1d28017001e0cf4769860f079a28fc1ba895f249e147c04240d9882e06343df9369111a48fc7e987fb10da1ea4307401f8af6105c06c82a50fde406c80b8267031a1c343088fd312fa3b4c8618a3b0b1a22da00ec3a5082e007c21580d9054a1fec3d483cf06ea402c116818d003a0aec7e9893303b640bc20c916706110a9691f859b0aa612ec152887f0a4221da152c4ab0e1a2074152442b883a105c492888d08561e9c3e280cba47e166c0658732885706348058fd3130110761d2857b0aae201206cc70d1241007e1d2857b01b2107400f90bb06ea1c344ad401f803e003c2aa842b0f66180495e442b873242d4324865313dd107620e85570e664da42758a5e81b3036420e873325be294c9b4441d874a15ec7fb90bb0cde0dec50a40d98e1a1064152859b0fde405c06c4417805641aa1fad11b0fe10fb61ba86ba862300ac4dd88a10262267a165d1c122460a0c7fb42c593263d0c484414986f20fe206ccf43141d00b61d891c9246500ae0c8802d0e261c3c015855714bd00b60d98713111200b43878a5e819712ac40e402b8e2600ac0c8818d002e00742cf80d90e46166485b87ef2036405c0a480cb116e16643f7901b07d20fb423691ff075a04dc8b789130b161462065c3f5019622aa140c3b3230d07ee1da82bd20950526015818d002e007406c90b70292286c49580d1117d05260a488ab0a6624420a4c27f1e86225a029c57b090500ae387802b03221c4c3e1888d11ea474450a402b8e2605240298191087a00ac36b84c70366147c2c84149898a014a098c3b12465026e2b583eb07ce0fb42ab83850dd6189c94084fc80bf0f6c111405380be014c0c883eb07ce05242478491218a04c42a8856f0ada189c38380b90b92165c3f8874d203e026c0fd888c82931c4c029800f003a02d41f583e7256a17142db814880bf014c2e285b707d60f9c02f880f256a0526387865682630fac1f3848f101a124205cc57b0bd1026e3759219070a218a02fc05f032212ec2fd405f83221c1c029871107d60f9c46a89d313a215ec2ab8385005a21dc95a86270dd6212c3e2855705021662029c19100a616fc2e285b700be1974388865880bf017c02983e907ce3fd47f48ff9086226f446a800f003a02e479e405f8e261c3c22440538b8a16dc1f4800f07ce0074216805f00a6196422d813100a2084c10b80b9058a05241658fe71e76026c7e04149831a3cfc7e2824d02910b2e2e8800f003a02e41f489ef11de028c79c8f3109d23cb2162c18d07d20f9c7fa8fff1fd23fe47d292c71f8505260c683e71fd6003c00e88d908ea02e479f41318e1e0f9c1f485c50b6e014c32c805f08923fd47f48ff91fae04c4800409b8bb6205a029c2cb00a5017e20b819080a706342e285b70d3e1c4432e403788ba00d61d7866f019e3b62015c14900a6017c36e85c50b6e0fa400b83e7003a00ac32b84bf01b210ac0d98027089900ae162814908d6017c1f483e706221074235800107ce00ac7398e47049623bc25f88d4805700040c683e9006a00ac75b8e490bde00da01ac5db00023b247268e79231a092c04d402b802e17cc2ed8037225e000401580351b5e45347074311800206341f483e71d6a3b3c7278ea51d8e17e418842c58292014c05f805f095614f436e819107d60f9c15782c5092a025c8e342c58b8a16dc34d86568293014c00b801d02920b1402f83dd08b210aa1eec00104450b1616280da8293171436e85b70cba00041f483e708923ad47278ea51d8e3a3c768813185e6422a029c05f00a613140c886dd00a61ccc2e285b70cba063402f84ab00020dbc1b286df07ce04c434e82a902921a242bc85930fde418424685f9093e37bc6fd8df30866092c1ee448d80021b7c0c683e71d4e39447648e7d086217cc125803707bb23e417588c2829306341b7836505523b3c7028e7b093e0a0c488413187d20f7475a405387d2017c0a48dfd02623ad402983dd8d3a0fa40008e491bfa063475b836f06ca0aa473a824b0506230a029c3e9000239241f38e9b0bc6063475b86df07ba131c2168eb30bde014c75d414982920fb40c683eb0a8a14f470385f907ce37ec23584338002)) (q (ReplayFast.packedGroup 6 0x43aa0d7c627198a15546598579095a1174235817f0b321fbc3f887c1203e476c23b809723d6332c36e847506960d241bb83750f362dd461e84cb0c7e10f49458bdd197206bc273854f08d2131404980cf1eb511d631385550af212b42cc87f10f82476c0518b75087a2f74236c3a1056a42f221ec0970c4e15e42cc87f1203e47ac665839b033a1b743f7901b087a11341e183c1199a09fc589444d845a15e42cc87fb0f5205fc1b8927d1626113415d86fc889b30f49468ccd08930e941f6443d8cc24c4c21bc7011999026e11682a32076026c1384435874a09b61ba85651e8d06be2ad846b0aea1394659845d04da2c4c2c7858d035e33146668cbf095a1b6c26685950fde1fc43cd91e106a20d2455481b3098a32646ff93132176148c24f80e71d5a114c6de426d998a32cc256817908ba156c2ba826d199a162c65f84cd0b2a1fbc80d879b06a648ca136ccb3095a156c2ba872f04fd098e131826d06e1040e2dd82d90b7a16c4081443380de41f2215c61b0c0600ca214c5530b2d105e26685770a0d0cd619a850522b90fae31286ee87d318740478468801f003c95c43e7801e4bea1eec00f24c5066e007819a87a7003c94c436d801e4b3a18ec00f06390d960078f2a86bb003c92f432d801e4b8218bc00f25810c4e007913e85e3003c1b64287801e4c62133c00f1f4d0856007920683ef003c8b24103801e4982079c00f249503ae00791e281af003c31c4075801e419a030c00f21fd015600790ee8067003c2e64021801e0082013c4270b7611a2012c5f12101000e001800106be15141b2853d004e087c10d83db037606c403290df0049009e0018001004e087a017c5570af610d2014c041232d009e00180010436018c1af853d2302009627d91790339000e01280010446019c01280030066009c2a5854506ca14f42a4802922f2460482b8085036e0024790402980ea019c89c8029034e035a014c001005200bc75b8e510bae45e488f8de710161d94411402f8002184c405802f0eca392441191791bbd00be000880b10121d948698f911bde208c8bc8dca805300047208e7d1cea37cc2eb92a3223d0096000836b06be009418182af00061b7436f806118b2316c1ed8c57083a310a012c00106be0dac10a8305004e00cc00180250dba0a1c15791390dbe0a941ed80550f621a6434982670c16202c3b280f300523a140758e8880530a1c0178029231643446f482511da103ce0008e4703ee0142012c36506d6012427c917d0b6242540098103066241ca001c02722721b7436f8003042a0a94012400387ba019c89c80f30e26131c00140f381e60f7203ac6e30dbe01d2079c0670a96151429e854922f2460482b81bc8007463c001403380661b7436f82c4807f15748b94033a27200041b7854b0a8a0d9429e85490402088c01982a9230245e40429057007e06dc27e81a7223100ce00786e10dc6072410185cd03fe080412780330d1603ca019c6610002088c1af86df0bd64d648228691007e00041b5835f060a152c2a2853d0dba1b7c2a49179092600cc20384f900c2415c5af8b6916d62d8c5ad8b650df612c40c742c585820b0c38a42678be217bc76d41f783ee3742124c7a9264501ce6438b670c663192035c33d0a81018600080611c8a394c17a8e0e80c3438c17982f71c2900ce00082671c8237541288e7a804f00041af836b1d1a009c1ee821b00ce0184035830322f238740008e4d1cf20dbc2a5835f0a8a14f436e86df0a92378c1389057049200cc5b48b6b14ee1d9c08a8565104e2d94766857b0b2e1fc480f86870bc220fa035c3dd000241d410d406187ba000410d80671c9a3a3417891811c39009e0008061043e370403580270a2a10a2013ce8d1b82009c000835f06d60b1403983050623012427c813280e701cc74642c59d1a040c03940279b8200047268ea3004e178c0b58e1d058a11fc6f142c58dba1b7c07782a51d7d01861628215000239347468e63219e00ec01f8e1d1d461f843b186851d9a43f403087f71d650b16000835f06d60c140008e4d1d1a0b141798eca858b085471b82af1d1a0d9436e86df06d60cb47318313188230fc1ed8c33083a30ea152c69d00a9075e042803b033902e686d83ca805f00046d786e30a9614f436e8da7005e075c3f58dc304761a6405c8656850f00042eb85d31ca503ae07584991b8a03bc6f340eb80020dbc2a5835f0a7a1b7436f8d1f1a3a346c668869925aa2e3c1d2849317160f2c68a92890f41000e075800284cf000414382671c9d0a1e12582491bc9099e1268dd083233594610866f1b1d012e0258bf8831b12d41e940d9867e1fb2068d1fb0e8d032e1b3835d060502e632d85e5091d026e00785e7240d00ae7a1901901a1007e1d2801d856e07c200bc2d90cbd003e0c884170056005c00783e7003a21cc0bf843d137615ec00f89b30aae02e43f787f1202e407c065809b0a7a15ac2b78999131643ac3f4893b11a6036428f8085131210dc03f84c31e0d036601589bb133e3b4c4b587470589032e01584f4813700ac00e843d003e26cc2ab80b90fe2407c3f79017203626ec20b887302fe0fac1f389ad0196267c1888ed312d6036481689931e8624240c688d310be4664313898b256a12fc04d8522831b0ef40c6822d057e06bc15440d9805600744d6843d003e) (q (ReplayFast.packedGroup 6 0x184625a935e894f25c41dc8a55008a25444d08375122e0ce415a83c90f3e405c30843b9871e0e642f486890772129a344c38f073217a40dd4611940a3d0c48b457594aa285c49384b50ae90f5615980cf26090e3e1c78611071e1c341ea83c1059a4802342c86f119e47444c743d583760e3e1c7920107aa129e25381b68cbb1fd40c6437f86fe48b2295c3a50742249a1c7c1810dba0e3a185c4a7076e0c2c4d482b514c615ec32e84a7077a1a144bc430b894e0edc4d484a7076e0e6c2a98a25077a0c2c2a285550a5a14ac1ce82b507a225e44f589570f42106416891af11d51a1e1e0891e8d0b16643fd87a92015197625a8a0a8933155c24c465b8d6a1ac42d746598e9a1fc491a444580fe111214cd28d05323e5a31cc37b24fe1ba2312c5c5069a3c520e4c1c9039a0efc197461d8afa430a30cc557263917a60c085e88c23129c0de460b8aae165a185c1cd038e04a41854601a02e15ec37c45fb8aae1e9c3e2818d142d17ce2ab92908bd31b7c1e2903c8ad315c42b445458a8a24bc19f89668bc7072c0e6838b00a90e3e1db838f2079178619c83d0864b1b2c19245d3867e17361688f148b930e942e2c59121d516fe03f81748b6f1edc949459f86fe3d1a2c8c84d0f520fb22a2c33b067a24da253c17f0dba0e6c81e448d8aae42f2192c2d10649026e1dd822d055205fc1cb837105be0b8404d80a7015a00821b5c6790dfd03c66eb8edf01e23b9c0768f1a84df12d45cf40a181460284542404184de0e241b48041213d09be1b583b5204e09bc91844838aae2b8a23fc47f1dda3e040b58f6288ff11fc77481691edd11fe0b381651e0109be23f804104de0c2210ac2a9042a0a8a23fc22d205d110607d91c50b310106116836b07120ed402086fd00ab47ec1b8404186d60ed411683890326010480982ff23f20dc2020c055076a08b4020836b25ca099c3458709208901561da836b23f608b41c48eeb207a010497282670c36064c02a8441062e06da1b5c36b071211d6000830486af0aa41ab8316889b194c42444378db215743cc42c587460ad495d8ee283fb15fc2598411094d06be0d782c5162506be6598cc5096a151464c8579035e10dc5ee83c108fe1fbc3fd81fd202e1ea466683a50df219841f68c3d07264a2c65c855308ea332c36e8571033a113400e8b7488eb33140d7847f0ff61ea42a28c9903fa33341d283ed187a4a2c65c85530fe2407c21b8bdd23d64b64313847488ff32cc6628413896a166a0fec7fb0f521fc480f87c10b1e10dc5ee83c10a8a32646628cb312f21c04665855723d6189c23a83d1067e30f423f82bb16ea3a4465583a709ea0c5c0d8841303f911fe0d783930c4e163c21b8bdd078232cc4bc8ed716ea3a44655856f074e067427a83170362104c913815f00e2088223ac1af0a8a326415782b716ea0e5c81d44379966331425a854519320e8415a84751996166c3f790171e8610da23accc50a8a32641bd9375079d0b162a2882c835f33142a28c99012e06bc58983a3058a32cc94984b520690d0e25d859a858b0b1466285451932155c2aa8ccb08fe32aa162c545193206bc5898cc524fa32ca0d7c193032e33142a28c9902fe25e40d781a9034e0b141a182af056a0adc5ee8b75045a41b491c80a7015a0a8c3308cab01d608042aa815f262604248848ccc86870b140d781370332025c66285451932166c8e387f10fea1fcc3fd87770e72429c3d480fd091a01e419f8c3d068607c41e78b7506f6493c665826b268d0d0e0c98097069e0d0c18481cf03b6094c5ba42c588ea33120d7ccb30326065c0cc8097198a151464c817f0af212d42cd87f10fea1fec3c387c10e721ea42ba8bdd07820b1415782b716ea48e41168cab0aaa11740d780bd0baa09cc1f78371039e076c1678c3d06ea0cfc1f682fb05f20d441a984ef0f3232e426584fc858b151464c8097198a12d42cd87f50e7215d45ee87fb0f52064c07c80fd07a202fc03f816b02d23e5c6508f611ec60b142628521090515d615a935e8aa30ac442145458a8a1c246664545998a06cc589870f1996155c659854184fe14f6834818c89f7471407d44eb8aee10a2274c4b90b3512360b980e707a1104e1d38a4301d507f63808cc509d232fc2bb8597198a13a43f8901f09d632e4665874d24862aa48758c3d036632642468cb3074e32fc2668577263a1abc8f585d90db21fbc3ee86f104fa25ec4bc89770a4610b427a83171f2e04dc0af902b082e013c038912508261b3c417883922be1dcc30c81fd1cc2452227ac0190026003a246ccb9197e1334662857723d6189c1bd90eb187a1b64655919916ea32cc22e914906a2123485d44eb89d61c2464c44eb8e02332c3f8901f09d233141e391eb0c4e06f41bd89790a3a13ac19f8c3d0252444416d82dd061a4c441b3831706ca3e5c92b815e89d715ac3fd87a90fe21f043c3818107861b7c1e883cd055e0adc1a68b75072e3b5c116827726b230f442483711966025c0e78cab09b202f417c83ef210913a666285570e02332a273d3450016433a24fc57d1dc512661bd9003079d12361578ed6813f0de404f92f326cd120e65c8cb30aa611fc2b8818d0ff61ea41e8848316ea194c19f93471879120e23f81f1074a10da23fc2af056a0adc5ee8b750ca6201a23ac4b5196510f62bd85530e4a) (ReplayFast.packedGroup 6 0x114c4028db48f8f139427f852308fa1efc2a9858107c21f1c402c59707be0f941f087ef0fe21f743ec85070fef059427947c78896115c6dc47bf8aa6160436d83e507c645223c9c3df07c237743e38dda8a6b22ec0d989b089531e4c23c447d886e0f941f083e308fa220c44788610aee13ac3f7928d20c21f743308507026e3e5c05f84a910f111f623e85350f7e22f452b85770aba0f941f0872909d625843f787dd0a0e04dc0a3916113051efe2ae83e507c21efc45985770e5213ac44c87ef0fba141c09b81470c8e226a3e3c44b0a451f0e1f083e3096a033c2ca87c709451efe0d9855d0e520f7c1f287bf09e61f643f884eb008a254a3dfc55d0e521b641f283e107c61efc49c895306f615dc21491490fde1fec1a887dd0f521f0a3dfc0450aee10a41f283e107c61fbc3fd87dd0f361ea42838351069204dc0a38167079a191c4b4453587ca0f841f18a4f14d222ec2bb84290fde41843ee8507026e3e5c94680bf0cc212a4509447d87be0f941f083e30ae20e6c29a85770aa61c0445e87bf09e604340ce86fb0366025c31389b908521fbc3f887fb0fba1f043d4850708fa059c4fa83d108320adc47b47bf8fb2436229ac70114ad10de1f283e302f204d42c181430dc610dc3f287270ec21efc0d183530a6a154c52b89a30e0a293a3f6c3e507c61b6c2c0879a8fbf118c019434187ca0f841a047c38a0e059c1e641a591760694509472987be0f9487586b721c1069606681a48b0f01fc11f41358b061b8c09a935a8ac70b6448a43418ac61f7c28341158aca0f7c1f281150682490a0d2c3e107c6161c39481a48f7f162439b475d87c20f8c25784a2886f160c0bc83e507c610dc3ae450b87ca0f84365850a8f672cf40d183a313711d763ef86e28e6f1b8c3f2876102611b8e1f283e10286141a342c38921e112960c9921b02650d1e06783a1096a15e425290bd031a0d1c8ce87ee8c2307dc0d845fb85b21dfc802802081730e9436d822706ee02e22f4c22d06b60b7c13986ff008600822e5c56b00ea13f22e3c6e314d914a616c8680806b0f7429480348b830dbc82d837e8b733d2498a45758ac2014a2b1c3e307ca1e62297c3bb236100fe875803f109614bc3e284288a8b0aec24b452b8542022c96e448d87760b048d8442b8af615f459943dd875e12d433790ac86df1554029436d86ee4caa1b2c5630e6d0d760228c5685ef0d8481f41d985ee43cc0ec400d801a1d72196c00d0855026e006809a82070034081431d801a0f7218bc00d06d90c2e006831c858b00341b24287801a0d72128c00d065907de00683168397003414341c9801a07da079c00d01e503ae00680ea81af003406b4075801a01d2019c00d006500860068020838f11741b741978c4e4bda006c00d2401006e19e85d4802b12d485e400d832e0b0c006830b14b5003612883c703760f1c185871525d6065c1e081c7055e00340e5801500361b7c1e981c9078e15141e887a70f8a1edc50541c78b8216e42e585c72585065e1ed830b038e065c38a425187b626a20cbc19707b6420c2f481cd872e06f20e3c2c9032f0f6c0cb830b038e073444e89af120a127c80d87ef0f6e263a0e6c30b032e071c95381cd12461efc45c41cd86164a9c0cb81c70aae1f0c2be927d058a243a0e3c1c70b8e17042dc85cb2595071e0cb830b149a26841c287b2832f07340cb83db1341065e0e6848d032e21940d98904832f12340e683db119e21bc0e381970bd226dc810898e838f0f6c166869d0d32233c00a81c70036036c128898e891b07340c383db0d0907360e6891711ca0f1c1668a0520421c1c52a41cd87b60b3434e869906160abc00a81c70036036c29581cd124623c45088251819e12d478d8f5904a201420e6c2af061614ac95383db059a1a642ab8575121e236c1d091a7091a4bac2fd84bb137e1b044fc85c5039a25122fdd32b0e0e285a2bac55706164a9c15784b5265617ea295d2a7001a006c04b80b5032e17a429583cf0f4a1ce4308852b079e1e9439c841d0ae91846491861114211f8625c932a8f870c2c44e88b9112a0abc84987a70f8a0c2c95388a90f6e1eca3dfc57d05891ece48b88b1140a161c16245fb855e1c1c2fd448da54e275448687b30af212d41d0848c8bf7249c52a85fb21251ede2ab818c8f67171c2e085b90b96293448b92cb234e278a3d7c5571f3243aa0e6c1cd038e0e4c18247ad872244823b1d01b20122cf20efc1df26b11d7606a80d300420c74904474f85861d1e1108733807a086a395c2df23491c9640581f48e4702fc3a746ff857e40ea37dc39b26351b8e53a90eb14e1196632c84e08daf0de485d443b833e488a191c37506450f5625a83d484c7000413140d986ea0362108c43b04210cae1b0832a87870cec39541f58bde07d21b5c3c306d513d600584f48d770ecc84b46938ada4c2a178c36305e117560d78aa887d312041f4435f86be1752271c641250509561be8254865b02b4196432386720c8a1b4c36909c50d161ba83448d1f0dd47d4436f8afe4bc2147c3af051d0bc61b782f08d171c3c0dd4689845a45da252c3a10a4a14a425291a10f9a0d1c93d46878eba165a2f1c6dd2215129e1e1837087730e7c1c7c57921790c2e36e838f07320c2c81e85e3241d0c2e1eb81bd03760f041de839d0e1a0ee4253830b0d0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16429a834b1176257419e856312fd114e1d2857b0db6114c51583df07c2146c4e78a130962166c3fa87bb0885114e1f283e30aa610a421791490ff604341a487a924720f3c15b88f287d7103409a857b0346114c086850b07d610bc39b84b50976141a1f5c3df07c20fac3c8859b0fea1fec3dd87a90892110c28d893c87d7166c08687f10fb20fac1ef83e50aa613ca254c6270df5114e38689ab034604d420684530e4e15a42b886dd0af61b6c0bf83e507c612a48a486fb07be0f842458481090a3a62229c40d026a068c2bd86db07be0f941f083e30a3a114c074914906963a6470b851502ce38b2254c553095248e446f8377074a0adc1e787a70f8a166c39bc4b513f510be1ef83e50aa610bc2144135805203bc51a8a4f008a254c09a87368f23135c2b5851b15be04a494587b509f91d863878a4e8e6f147451047298b0a281a393c5690ae2200437d47058a32146c76a46e393f6141e28d89c0881b103428387090e0e26aa329c7091361141e28385e4868f0ad41a34507a4461c1c946866108fa166c3f790610a0d17963838a468a0f28341f083e30af21282206c1a30a0e0f7c1f18a6914ae155c20689f5097217944dc859b255a29943f887fb11ee1f043d4839708ee11e49438627012e1bfc494440d805229040d1850714d2147420644f187ca0f8c0bc857d2291103651884f10d6e258432983a714ae103445e86e30e07137c0a6811f20711b8e52b840d117a1b8c3d387c50f6e2862371d2870c1e24a44c181f70fcd13c65188a570aae0f7c1f284f10fb6211c52b86190ca726e42f2c71314c9141e386870114c9068e44185070aae068a283c50710e21c4c4434507910617942bd850710c200a4440834b0a6a0cf4434856310d510362be840c8bcb223c2adc7090379141e36d80588953114c510855b13c9114e2a9855513b1069650984b5034910de2ab86d907ca0f8c15b914906a242ea206c17907c60f9436c85570f321fc430541358aba1ca202cc3e507c605e48a44029805201642bb813510fa1034438870f1116155c2cb83df07c21fd43dd8521088621d2206c13525d50d2e1f283e30b2e12a43f7834b06921e6a09ac02900b204d422985770a0e10344cb850b1362155c1ef83e10b2e1fd43dd84430a42261a206c137028e17943718557081a051c329897f23ca257452e870714d20e941f687a70f8a10dc2cd4653873642d4386870113da194c53288ed074a0adc0f887a70f8a11f42cd46e38aee1b8c1ef83e10b2e1fd43dd84430e064794290896c8e0714d4290893c8dc715dc37145e58aee15542f289970dc725bc29a83bd230e25222f2c5550b2e1fbc830823f012e4a2c371853512620ef42aa8535012e4a2c2cb87ef20c20f841f184b9014623144a3875d0f86128405f85e511f91b8e2aa83e107c625a41de84b9014623444c8875d0f86128405f89070bcb1984836453586ea0cfc25445078052016409a8453037512a61f283e30d0e0d441a9914888a7051c0a181370aee0f7c1f1838d036622b444d856b08a6067425488a70aaa12e411f859701461fc48db88930f8201d411784770c4e0b1c13b44a98ad60e34229819d076646dc03a8465066246cc06e83670129114e2bb8097047e229c05480af07660d06198833305be0814010423f87be0f8c2aa84b9095104d602c823f026a0f841f285770a0e1c9c3f985970aae0d0429a84530366142e38689aa88fb12d45064453913e1c4445a434180b20f841f285770a0e1c9c3f9859b0b2e155c1a08701086f12d4509434180b215dc1f083e50a0e1c9c3f985970aae00a41a0840d94560fae3868a26868301642bb83e107ca141c39387f30b2e155c11f88550fca1ea41a08a69074a3b4c1f6897f23ca25721a0c0590aee0f841f285070e4e08fc42a87e50f521c3453283a51da60fb42ea91e512b108fe1f083e50aee141c39387f30c16068e445870d110d04d61f083e50aee141c3f2876102f204d40d183530682155c59e81a1047e1ecc3878a68847f08fc0668705142508fe38089b080b3220c02c8a57047e22cc0d989a3008a254c19f83eb0f3e41843ee840d0afe281a206c3e507c20f8c28381371f2e4a3405f86611e310fae1e882b7148e239c1f58703149d0fae307897307d64a1c48c43eb8cf23f4a11fc5830dc61f943b0916f019a281a02cc58100b21cdc45940598b020f941f081b3008a268c4a983a500b20fb44b9879f0fba141c09b8a07074a0fb43cf90171e8646cc48c40ef8e1a291a02cc58107561b2c0a3850b06760b443c84029886e11f42298883116600a402c8a4f036601144d185c912a5016627280e900b201e42c083e507c206cc02289a312a60e941ba833f079a1e7c3ee8507026e051c4b9870d083246cc7c682cd044503a61cd857107d615a4024840d0bca1bea014c43708a622cc441847d005201660d980451346254c1d2837502360cfc11f402988a6220c23e80590ab600a202cc4e509fe0f7c1f080591d32148c02289530236385c22781931d3a03bc3c940598b021b6c1ef83e50fda0d043eb87f6805301fc2298a4708fa160436d84ff00520f8c022895302361c34527855d0d6e0162014c9e5148e272425f888309ca0f7c74e80ef0f2603a405980451bf200a44a9811b1c2d114e23e858109ca13fc1ef83e10aa61efc3e38e990a46) (ReplayFast.packedGroup 6 0xf042ab8181072e152411687070b461fc43fd901f0f5247ac30785b70c4e0e9437f835f198602b41b8849705be07da2d1c18d0b4516de2ab860f07da31fc61c91172625135e1bd85572656135c2a487071ad2179463f44d7a6561c1c5d8446d86f6155c2368707071e0abc15a8c0d184a1edc1d287f10ff6407c3d491eb07da189c26b438fa65630946b483a1071d11b65a8846d1735034686e850b02fa0dec2ab8453089a034415b92ad1a9235942db85790f6e42f43fd839f0f5206bc1e8833f049631ea068c50b02fa0dec2ab8453089a194c6b28bad0f6e1fc43fd901f0f5247ac3078627035e1c146c783a526560fb41578c7b06be0342382c60f035e08b40c087ad18f60cfc87583d11af20abc91286e3801a09ea329c37b0aae16da2f2c7b7067e4ca22dbcd65184211b62bc846c82fb142c229825702fa1132267c0290d461acc3e887d30faa1c7436984cf266d05f667785e51a0605f45c087b70fea1ce43f8901f0f821fbc8309017072e09f425a85791336155c15f868919c611742a48c4b070243ac37586e90c4e18a4316903b012e02f42db87070aca341a2dbc0290d62196c3e98785210e0ae407e807f22a9159633486f30bfa12822a4c2bf045a0e5c1e08181249a3bac99d80f305520d5c08f92e505b61524942417d9a0616dc2ab83850f6e1fc480f86eb0c5e18ac37487ef202e1e7467184b502fa159462586b10052340c2bc899b0586194c64a83ab031e0cec37b866922be202c35dc0251f5d1596681879d19c612d4161856484970e9c1c982d921220c6427a8317048307dc521417d8052155c68183850f6e1fc480f86e90dd618bc31586270fe6429c3c387ef0f3a338c25a899b0db20abc12582410aca312c3588653192a0eac0c7833b05a21984334879505f21a7c3e9817b02fa045c25f871d19aa0514983465383fe1d3c0068a4306161dea2b2c557074e13d40fb8a430bf6003c64a8565256d17965f58d0319de00d42dbc7071a0d16b6059930c8b4f025c1f784788a17113422982571b1a341428587071b2114d615b836c8a1714d4611850b07820e942d38baf072e0afc11686891a9615541b793130ff619843d4904b05520fb403680d318fa0c5c99d83d307ce00042a481f704e245b408545a7874a0adc2afd37503e114d601a8d6688a706f412bc25708a512c617587cb1e85095e384855f0a6a113438981b3096201042d684b1057a0e2c56c82570fe2169a2b2c661031d157e3848535089a157c38981b30aca16b625d8c7b15b234947a785211af115962ab856515b631fc37685a68acb15ec2cc87f10e9a31ec2708ad88abf157c25a87131ac9157e0d9855f0aca169c3f8874d203e48bc77892190b57025c086862724b5169e2ab87b70b4716642c8c57b1ad1159638984b1975a12c42bd8d8e8abf155c5478adb07ba2b1a29ac7131b19142e25a8d66806b12d401a428381fa0a0c07b444d889a06ea283c33d242d13c601483850762155c2cc90ad0fde1fc480d9017203e09fc922936b0dd61a8c2fb85d90c561ffa26bced7179112c68ea8ad888fb095c3f8444d8e2611343848d8e889b1134229c7131b0d11363898d8d166a11342ab875f26ee32fa226cb35184200ac6b2443794860082217c28125d21aea1f5c1c90bd10f8608483e087cb0e941bb8f43056240421f1c557005e065c7fb43e180e2057a1efc4ad0cde4c4a08ac22d05761132020c2bd008103be1bc9322805300a4835870901de00a4387842f07d6045451840ef81de00a42ac83e507c61c3c21786d902ee45242bc83eb14321c3c21780ef005215641f283e30db205dc8a484e507be0f84385847d0b361fd43dd844301de15e42bb86e313fd10be1f58a69078e194a1f5c0ef005215641f283e30db605dc2bd914882bb0b8435640ef8bca295c077842f144103be2f28a5701de293c014856502ee05743cf87ed0a3a28d20aec5e514ae00a41f589a301de293c21a895302ba4b643078437055e25cc47382d905620c3448c9169001a125c119830a886f179452b802907d6268c21a89530c1e49744b9415d87d6057401443eb80520fac2b2876087d70f8c1f285e514ae1b6c0148177086e1e6c3a58029008a0faa21bc5e50e52295a217c6db005205dc1f283e30abe01144a9811d0e961ca43cd440da51a135c2c787051f2d0fae794895286970cfc312423f8b021cfa0d2c33f074616da0d1c58d01d606c209ac59123d5016605480af004100a601481a3081a04d402c81a50aae15ec36d84f1047e155c2cb87f50f760f7c1f081b30886147c451423f8aae06942bd83df07c2165c3fa87bb047e110c28f8986847f155c1f2857b0b2e1fec3d483e30db645241a4802f06a242ac7fb85ad0b4e107430786d3105e20c4409881b0aae165c3fd87a90fe21f043f7906107be169c2d185ab250e10dc33986370eba038c05e41a58aae15ec36d823f129a069445781b30a6a267211fc6db0af60d2c4ef855707ca0f8c8a48349005e189c3198a3911c60fac50e928b012e08fa1f5c42f021a49ba1a5c55707be0f941f083e3034a22bc8a4859706921fd43dd8443138e148450e842f036604344ce9239086e238a0d2c55709e101660148059147a1c3451c405980b21c3c0d18059081a04d40d988bb0762069202cc40d026a15ec36d81a307d626c422989f10aaa)) (q (ReplayFast.packedGroup 6 0x1f4226dc2f30ff61ea43f8901f0fde405c2bd87cb0f5a0e9499e875d0ec21be42fb830f06f61bac30c92870bb2185c35188fb09b510fe26f858d04bf146428f825e83ab06ec0d68397045a07dc7c481d50e290fa6042847e85e715ec0c687be84bf44e476a904a83ab0aec90e81c903be03cc06dc69f0177147c2614087837602ec38685710dba16340bf84c501b61f9c043870d0ae21b742c6817f03620d841ce83c10e4e037c37d86ad0c9e18fc019820904be1bec31f87910e1a03a42b886dd02fe00240ee86e108d201442a7850d03aa46ec21f807f05e63c4212fc7d507d102ee06d87e70e1a15c436e858d02fe131405d8087829a054c0d483e9001202b4370856901e21bec31f825f08d2178c2a784dd010d02ee38684c50b1a06c41b08363078202ea370c0ad09db00ec2b441d588b6012c7fb40bb8ae21b740bf86fb0c7e1f5437d863f0c9e1c3406f80e90ae21b74372817f04761ab4019820907d2002401180ad03ba1f442348569055e153c086803b099614341d2857b08b6345c91f8ff7217601443f8804b06ea07543ec91bb0ece08444138fed09e602ea104c421041218221f4c1330042029c2b440db87d2441437d80db04d71c8410cc4ed0265036e2b480a704d60ca406d806d00c608621f4c1ad0ae21b742c6839702fe08b415d86e10fa215a40fb84df0a9e0fa437d47cb8eae1c9c01a87cb19d91d763d6875c8d5b137435647d58032137c3fe47d3815a077413a47d1872e408a0e9c0a703a51f2e8758cf48f8f15546ac47c3881e14622e2cd6118e217146ba47bf86de10a469947bd87e2110a3abcd4517e22f045f4875717c91ebe6748ce121d63112274cd4509d235d46678c31031a0cf415a932889d34dbc1bd84e9182a2f842bc833d0d0d13a61bd82b5250e42ec3d385790f8a13a469e475d9a8a1ebc5e38c770eba317a3d7c3a50af610a42d48ff70fe21fec2fb901f0f521ed45e787af17851ed615a9287201630fa3d9c37b26551ebe1bd86e90dd6183c35986af0c52240426d47ad9a8a1e661ba83a50af60cfc343479399be0f745f24791896a12e466f476198de2f3c1ef8c668ebb0dec15a87e08eaf43ac82c80528e6f0634638472f8cf20fda394c579095a1eba2e6c33b0b991c9e6228bc10962311a390c013000e04ca370c17f045a129408285e28d53034438781ca8cb705fc18b86fd045e178a19bc20b066d044608882468abf095440443e187c20a8a0e5c1cb0e1a0342176c77706ea0e8411382ed235d074e056802083a307440e9865a8397361c86e81cb1a061b843548bad1b1e0e942af470b9f2e1a26521830a8a17046c0b8426784660c6400741cb9b0e072c344822d055e03441cc86dd0dc2340c6c783a504ce2b641bc85590b3e142c63d9279205e32fc04b833d2065099e6c783a5045a034408a90dd1a9215541b793130ff619843d483ed18f64cec0ed902f09ea4cd413341cb837a361c068870b022a1b840e5471d82d20f420e5cd0321ba05fc6c78d490af60e941b78555217a1fec1ba87a918f6402c0e58cbe8e33193c31f80328e171c2c6c3470583b60b6438292788e171b846108d8f006a3592382c0cb200a4d2c117811f00411b8638080d08d531aa45d646d3a08e0b92366c5d909ad15d677c905b0ae91aa615b8d028d13308415a8d0289af135c8ba465b848e1132329c49f0eae43aa312c74d202917962be872f093d172e2c2873e8b6f17642d7c6bf104e095a2d1c6e12135164611682bb1091142e6c78b3500d6409465f44db8da61f5412b44d7902a114a23cc07f264d00a6014865a800b00a4002446d80521c82229c0290f79113601487d2871f00a48af4355805216ba12bc0290fa109560148718848f00a438e424380521b3207ac22f06150346226825701a23624680804518f2095407a8ad7086a362c3838d8681eb34046c48d87008a31e419f837b0c4a35dc6b1838f17560adc1e8879f202e1c1c6c58f75074a1cfc37b86630cd203d4259846c81eb19849568d47008a31e419f837b0db228cc229852d0486189c31780f500fe348c25f926681eb00a415b83d10f4a1ce43cf925101ea030c064809d048e1e5435482d322e1090e014804518f20cfc15b83d10f42407c3bb86251aee0dec51990d704b205f435886b50fa611e40148355067e0adc1e887a50e721e843c3925101ea032404e82430e3a043c17c44538052011463c833f056e0f443d0901f0c4a35dc1bd86d9146604d49b5862f0d621f443e987d50da60b44229847980fe11b62908d2288a700a415b83d10f4a1ce43cf925101ea030c064809d048e1c740bd8794871f358c0228c79067e18946bb83c106f60e5c15f822d092e48943838d471b161584257845d1eea0e9409a873f07da189c33087a120760d5c3e08097014e004c26d847907de172a12ac0d11b12095c6808d87183e358c1bd83a1008a31e419f82b507921e7c80b8f430e0e362a0bed01f0db247ac86b852d04a903462858453089a05f4068838f096a12e42368d35092e2e6c15b8707083a35a224bc2bf0d1111b625a8c0d250e1e9c3e2860b0e0e16421c7c55708da0adc956836d071e1c1c2d18d4d0ff61ea430783d119860cfc1258c7e871f0adc1bd85570e0e0e3a236c55708da0f0426b82af092e2e6c3db87fb0f52183c5b8870717624c4c33091b0892f) (ReplayFast.packedGroup 6 0x9c413b85e70caa186c8d841d99a8a032c0248709047a19840ec857d0b321fbc80d90c3035d07666a284f703b108f61da82bd045a0e2c85b823d0ed2427412f84a50a6d14ae116854489ef063c0d740538a3a014a04ac02103a6025226dc57d0b321fbc80d91ff167a033460a44c18aae1554603449f8afa16643f7901b21862f842a08bd8893b032c21585e50aae15546aa442b965600d45a0405380921c24253805318323514215849d0a82304c01f8bc4893b302460a8c310e522f42215cb01007e2bda029c4a700a612e46aa8b251a86194c63240539a8a129c02487090bca35142158b2503b2014c3f88b0b093a2cfa215c42b0b321fbc80d849f165d129e0d9804888ef15ec2ac87c888c711742aa80bd08c611da242c3a30909128e08d859505f21cb43fd4485856a4a8424f4463812e189c37f441f956e344c95f922e87bb2fa41ee8cfe881312d425d8cd087bb0f746764407881210a2202cbe319ba0f7466843ff896a33ca19ac6811e3e431a172c39f07422f62152d00f250d0a662bc845d095a128a13cc5fd0669094615a883a849f10e47a68c9c823b322c6c2811d15cd079e021910683b32ccc586803f1685012602481bc81d303a40558020832b1b7c11684a68093147402441258afa4992037cfed1f423c1c3fc8fd080a33d0478980e11eb901260dd851f00de1c1c024804d89764392024c51f00de1c1c2638125251a01240268407080a16c42d9850d2255013628f806f0e0e131c946812502a605340aa83c50a1e0e5c0bf823b034e01345019181004600f4286830900a206541728231225617b41528ffd1ff63dcc7f384ef0bbe1a8c0ec41958b7a170c895404da51a01240a6815504a20f142c586df01e201340ca8297041d0136128814d072e067429d804d09b5041e7888f071e26041c7744195872e05fc0ca854f0c4211a4004822f04f204ca024c14d04a248e43ed81a721be012402380f10922454c10f41258a3e01bc09281bb251a3b547cb412580de049405980ad0a3e1d740dd80970a3e4a347cb8a030a5602fc8e382af044104962c5851909be14e428f8397033a06ec1e2928d1f2e079c8c0812504320a6412f4125872e05fc2b18125049e018413cc169043d079e91484850e4103a63e88020812708b41ff408788c61252037c0932472021c059806f0376163438183a70fb606c41b18f8b062e0e5c30880e907fa076c13c864b0c82037c10490fa80df021c049841907fa06ec381858d035a079c1d39239016615bc1cb817f00de0c5c030846502d209e432586510c8200cc20f8003098e13020f3c1bb010e1c0c04983a7035a163405987db2472175c27b81e68baf294c91c80b302fe0bfc13185190a3e4bf227bc06d00c6087a260c48f09ee124a21cccf7019e2fca049c087012606ec38180a7015a008421c8063090b01b497141d589f6166a0d4c5791ae9032e25a84b91a71024e0d4851d0376021c04981d5072e076c06541d58a3a06ec04381a9012610e40d681d506ce3f8221cc1bb0b1a06a40d883611fc2021a0eac39702fe07520f3c39702fe01840eac76702d300049aa40e986c207a2049c3fd0e0616342b880e90ad24d1c38681250e32184428f84c11a2e07540d680df0126108403686088127037c05f859b0fea1ce42b485710dba05fc18b91810cb6024c157848501f608440258f8302d23f620eac1b106c23f820d4c1bb04a2069c0438703072e10e40f384390376075412881a902a6021c381839702fe0494030837105fe1d9a21cc51f0a2a06ec12881a902a6055428e8087030e15c40748569268e1c3432d91810bae345c157859b0ff61ea41088cd900360f42108d1bb042210e47f146ad874a17120f3c19d0a76136c0f380ca8b8b0ebc9b840cb8e2a032c96a44db82a603ac030809484a3029c26d40878376021c28e82512472106426e87e504321f9c274936f0f4e17143e285790f6e10a46c2469b897612d468f45d78d361322274d36f07da1ed45e844b78a72137c25b443f896a12e469e42518a3e1d74261808704a214740dd84dd0b1a1c542eb843f032602b423f91790026018c30887e709d110fe28e85d70a3e1d742618397087e13a43f38333122a08641b3847f04264b5221fc58d07820afc0d8843f04bd18461e086108c7f0cf419f8c408baf05540d384e90a1a1ab226ecc5319fe344c01fc11b007d0fce25a8d7286531ae42cd4251837615c436e858d02fe1bec31f87d50df60e5c2b8851d07e604cc0ce832904a10fce37d863f0a3e1c3468b84c5072e15c40dd86dd0dca16340bf823b0012008c05686e108d206742a7804709ba014438c85ed054a3fec7878ffd1faa1a8c1f942a58fd6175c9064087854a021c91c851d083206ec3f082190fcb125c38a42198e42441410c47e18b1a06c4059904d0e290a9628e8087083248e40dd814d0266425402380b30e2a192c2d682a509211f6e0a981a701d61f460308f8a8f7f00d460247ad86ea0cfc1d2937507991d9e96a87148ebb12ec25a84b91a29021e28e80870aa615546a2870d1a851ab60a9814d00c21ab226dc0ad01d5075628f8002810f021c0dd84ff09b608b40ea81550ed21434356c14d072e03ac09980a7033a14ec04a41d589fe021c26d81bb078216340d881d5001602b497f825f845a0e5c252819d0a72097a286c22d0576))) (q (q (ReplayFast.packedGroup 6 0x12e38681bd0092086406f84c519e62fbc166823700963f1210cc39b0b1a060400480071cde0b843f38d4f0daa443c89082190ad102960528470846f19bc688415986ee154206ec62d089901be7c28f4280d302fc13840678aae1eca003c00700b7147c3ae405197de012e1598b84800f002402d8069004e1c34003819900ce0acc5f7402780a2017401a8026800f01a402d8007017e002416684c500961554673404b81be3f146798579088201fc28f804a80d3016c00380dd017e00243808707251a4a74330805d031a1fbc830827119cd017667a806917cd016e003800900ba016c23b82b7056a1c342608b5916ae2d1c1bd833d26fd016e004800700ba0564386806f0f4e1f1402d803b0f6e1f1c0c64159817e0b3426281591efe08dc12785550f7e355a127c579031a11043fd87a90e3908de6b982370aaa34e211bc36d173d017606e84ff0de21c1c10782cd098a11dc7ce8fc90bfe05647bf831f00ba169441c87732295009e0138bf083334d0c5f940aba0162de2013cbe71692009c5f2406999be469c5be40078176001a033cb7d006a2d22003c1bd000e06ea02dd36f07d61e9c28e87c51a8a0bca013c5790fd1001e03387070e1a00240138007096a1e4421f84b905ca15ec5fe8b91194a34ec15a8377067a1264008c1970e7d001e28f80270012019c383870d09fe02ac28e91e900b6166c3f887f30fb2429c00383e922c64b5a003cd4500f21634008800700ca01a40d1851906c20d6426584b7060e04340cc8405093a01420ccc2b5056e05d419e8b4680b73d447e08d450b363f247e387f50ff617c401287bb0f52202403790d3080a0f7402887930b8a42b43de805b22d502ae00480670e1a03c4770822120e637d4302869e804f147c013408f88ce08da028cd1317e62e248d38cea807735d45d192ad1a79009e00480670e0e1c343ae803b1dc245e4157858d004e1ec423f40278332000c0bf80270a3a35148478211080a2e3c9b790bd265615e468f40278a2e153c04780268077019c00482af0b1a1c1c3868051049e14740d885191a8a0d641ce853909be06747bc80ab042e00ec99a8132815708449ba80aa849f01440338009055e1c1c3868303042e437c28e859b0612093a181c1370a3a35142cd87f30ff6429c3d4806f080a0f74108807f02de046c968872707ad014600482af0b1a019c383870d00a2085c0348085007614540d8836106b20c0c0ce856b0b36093e3f887fb203e1ea41eb87cb00df4dbc1f540518a3a3d2c157858d0e0e1c3427f8d450a2a06c41ce859b043e01443fd842500de1ea405583eb07ba093c1f8879287d707c41e7837b17422ef401a8b56815710145c783ce80cf147c0de81bb0b1a345c2628009059a0fac2068701073615c42108039010a3b8403280670ad2147428c810d0156132c213859b0fe21f642348477049e127697a83dd26fa1e4a23bc2b5056e2d52234cb8d25ea1012213c0df1f7a3f147dc8fc10862012a210c40d0012131416680f11dc21bec11081b920e510360c08009059a1c541078f97251a10343998a02881b002416684c5000603c40cc8f870a250fae00482cd07d61c54206803920911036262800901e23b8421381b90df50fae7cb928d02a6213a0f6c3170ad1010e0f68047008615a201cc03909d90fa610d906304410f5e27484dc86ff05849954055845a015212fc58b04be39ba170c155081909ce80f82728543076c92793330436019c00780a7023d09ce7f8862484e315e47e5420da1524c1a070cf531df6038479940558416083402a40e9845a1eac10080f31f1203a204dc2bd1032082c04d4019857a08b41c5801884bf0a84199420d85c208341f5410b86ce042c03041e79eaa3eb40738f0083b3166c8e280f6823b35641bf8c8a815720cc3774053829e1caa00cc45103ce09ca005c019001644140d1400980a6012400483b5057a08b428f838b01564d04042917903ba024a055c38b0a3e000c1da822d23f60dc402081b70eea1aac2c682bd0e261c2411091390a3207640a686d3216d002602981b700921c4c28e851f00a600241ed804d098e0474055910503b2018c09783e881570edc2c681b1219e02aa08ec0490e121c4c28e851f00a61c3c00483db009a166c3f8901f0e9a02c4793811f0c4e2b4c0368d81023a321c23b8ae280db4864375838115390026024851f00a6147438984c91a2e00248828d4f025e0f6c0d38d4f07d2018e03680630441002602487130e1e147402985730a3e13241db858d0302000c1ed87e70362144c004858d0362054c04281a3011e03c2004c00903ba11a42dd92d2847b10ac57f41d9834e06da05bc367045e02da0c1c18310ad02ae07880b1015606dc1eb81a2823f076c964902e80a7012438780490e26014a082cf6b01ce3d12029c0490e12014c02083fd020a037c0ec81b3016648e41d384e301ba047c37e80e903d200cc28f84c701e21084033860883b3032c029851d1a8a012402087090366127457f84db093e04dc140410587b60122029c17f00920e2c02980b324720f5c1ed81d9045a11441388263020a147425241d980a601240d983db247202cc28e80dd0e42147c8c084c701e1014e02984a70a3a07620abc20b02ae0cca0ecc4c5019601240ec83b5057a08b41c5852b213a129411e934102ae11fa11ec22d2202) (ReplayFast.packedGroup 6 0xdbc3f887c1000a06cc24fccf30952476a23dc1b300122e12238c04b073b1c3c0de41a1873a0a6c303404b8092012c38a81b30009012e024804b014601a457191cf0af63662025c009009206840258a7b0aea2e220d0c47100122ee42ba8a808093012438987908093001400380ff00921c340d9847b034206cc2aa857b0b321fa43f88c9b01461f040c786610586127a252c703049202fc0fb80f703c2488224fccf523b6036e31380da88f706cc0048b8716da2e2400481b30aaa063c330851d16fe00fc5ae84158e060b0c95b824901a607dc18b930884930f0415491df06ce1dfc0d141a19a26028c03440498e1a002407f87130091062677c84a481ff001400380dd82aa46ca033c5790602137412487fa8093155427f80490096139403384150af6117418087e90fde1fc44668b6d14f6405c830874d203e47840c783ab248e1bdc2b28ef10dd61a9c33180ff01b9007e16186770311001629f92af000a136c00292af168200242aa857b0b321fec3d481a11636007c57941a1801215542bd85990fe2407c387843e800b4abc06592af0342001c00485550afa00142cc432b85820caa0d0d2af000e06ec2aa857d0b3200243af849e827f07fc10f400584fa12e42be87f50e721fc43e087ef20c2406c2aa8d7314c22eec22e9293019a3cd414c80a3069e068407b85f908f61cc409f813900fa19c440d800489c72eec3f48d98865707fc8d9832f026e17d419544df877643c226ecccf0fd22de226dc4ad1655132657a92730991133e3868af28993112457544c18fd22e1225bccf5007e33b220acb7d155e1c3420a8cf481570cf40558b14894f2c743f48aee894b3ca48f78b68893f1fbc3f8901b0e9a430c20544778af63e14379444583662d0a1f8d22f23de2ef2003c007088a0fc438784c087e30fc4222800708ee1c24604447787e2111424f8477000d127e1f88009088a2d2c54691d117f911de0d98afd0a822ff2222c4450aae0fc400384770aae00d43878d3a893b1c346ac446783662c9a16bc4cf05ae11b2222c3f1000e111406584670e12355a233c3af08ce42b223bc7090e1e3562233c66f1a710fc61f8844501950fc61f8844508ce11dc0518c2d00d31554034447788ce11140048b5488cf11141f8800708ce1c2423891a71b3111c6384846980122eea233c0090aaa15ec2cc87f1203e179421f8467234e473c0d98ae288cf2ee42ba81b3150111163898006888319bc595443f967e4664579442b8fde41841384427986246645ac44258aaa10869bb85d4881b35c48cc8b9e881717548f78b74880b0f6c11043f18e1e001a1f5c53308550fa61bb837b172d059e0b383f487c712ec222409580c202521efc3970e090f762aa83de86cb0adc1b243018aaa1d52028c47700a109c6256827082d30c040b443d78dca03421cec3b30d090c961d583248733002435441038776040a192c14706490d5e1e0835686db160c3c4405b87321924377400780b6001a139c55706d904d62a9827280230cfc008813486db0dec343431f86f60de4561430387420e9460442e186f6107415783e284e70cfc1ba8686849f008c23642378aaa154c6a140df87221d340a4859d067a04341399091162902ae3f887fb203e1ea48f583ed0c1e189c9388b04814b326c8cc8b6c800f001c0dd40698fd2466431985310ed5019e5c48ab7082a33aa025d29d19d2344c55a8b870af620aa024d29d0092012c2bd85990fe21d340338a7b0fd22ab2033c40b01be3382024cce91a262ad467e8b870af60122025cab7081633fa024c5550149001e025800700d202ac0248c09180e13041d2857b0b321fec3d483ed0c1e2f0c2b18bd680930e840248d3d1a76019c2bd8557055e0ac42cc8b910fe21fec80f87a923d60fb43138ed718b901262bc8049046e16642ab8b9707ca356211bc7ef0ff6405c3d48f4300ba2e62055c0690096001c0558c0709822ff42bc85990ff61ea43078bd705c22ffc01f8563178502ae034804b000e012405587071a7102ae2bc82370aae0dec05542378af20e845cb8377056242f428e8d4481570e8485e82b10e0e2e52034c04b000e012403480ab046e2d3460a8c130af61fa211bc5550af21d543fd87a9046e1fa43078b59168e0e941f683bd02aa461c5a2423798620b941d283ed0ac62f3a055c555015607c418185990af600ea0f8cd7503e22e82034c049000e012c11b8069169a4ab460940698aaa15e43aa87ef0ff641843d4806905ca1fa412742e596ae2f7c1bb9322846f0124003804b046e0b942cd83038ff61ea494342e58e0e35c211bc5550af208dc3aa837b06ee1fbc3fd90610f5201a415a900b16ed03763cb80dc849f183c5a34237874215542bc8755217a1fbc3fd82b120c21ea403483cd067a1c1c5ba42198c1e1752025c04b043208dc3868c04846f08dc01a870d1a7108de3868d56843308642aa80490096001c11b85350e1a2d5211bc70d185d08662aa80490096001c05582190af616643fd87a900ba1c345cf42198e1a35ca055c3a10aaa15e41ef87550ff61ea41f6805d16d60ad42b180aa80bb0e8402e41f186ee0ac4995405d856207c2025c2190379001e003804b00120172003c0070092012c01340078af2012c94e87070b321fbc830800700d2339a06fd24723de4d245bf40698b1a39bc3f3866100d1)) (q (ReplayFast.packedGroup 6 0x8b41dd811d00aa2c7c13482a2829f47641b98cff0aaa12e42ca87ef20c233dc21c81c7023f148466e4061a4f2187c83c92c8804f009c03080050032476408f81bd170a0dbc05187f10f82127a08fc4b90982343a052c2d90efe0c2c8b44027800a00640e5806123b21c341b787ef202e3b4c3f8901f0972155402584a7014a009c071c2c303fe1d3c37140278972009a030c0050032072c8ec806d00c20dbc3f790171da6326400c800523b201b403081bb029e02565f7806f8a1a003429540618aaa00140e5804b06de1fbc80b8ed301c60184587854900dd01860718005072e0b649a581bb22c205440a5806124f2152c0ad809481c700140e5836f0fde405c76987f10f8212e4386839702fe06ec0718c9b18660dcc1c08c93005e15ac313806f045a0afc1e086ff19220d7c231837107de136491d406f97a601bc64840e383760e5c0bf83bd01c608b415f80f3823a168c32281c901e64cfa071c55506de1fbc80b87f1203e418425c870d0476038c5e0875712062fc41c08be7005e1ba422e85650c5218b4358802904aa1e1440482b90c1a0b241778fc081c71c9c2aa806f06de1fc480f870d0f960ebc3868cf507020b2429084c301c5047615f822d077a0e5c0bf86ff06be029c02a8371054603542f4406d837a006600280190d5201b4389870f0aee12e427140a1828605ca036c00500da1aa438981b30142061c2128b40814306cc2aa85770b2e1fbc80d8b4122de02fc295816680db001425c806d0142047c56d8a850aee1fa408e411f8d5248d43f8874d0e1e0fc2036c4b90aaa0e642bb85950fe21d34389806d15ca0b1c08f406d8fe21d34387806d15c904763878ae680db3be408e401980321c3c03640b78d961f8a036c1b300da001435485550af6165c3f8901f00961c4c21f409b95d21fa4580406d8366001435485550af6165c3f790171da61c4c03681af0082155400286a900962cfc25c85550af6001435485970fea1ce43f8901f009608b41da838d02fe001458583810dd6189c228881f012e064c04d8371017e0b7c07b815b00f208c2036c0050d521c4c2aa804b15fe15ec2cb87ef20360faa00cc70f097207b42bd801900da1c4c57187e9150101b62aa857b0b2e1fbc80b8ed30fe21d340c491430aea473c086869516ed006638784b903da15ec2aa85930fde405c7698713003217542ba8cca803315ec2aa85930fe21c4c05b804103d200643138ae3203e15540364019803214aa118c4c508fd07a62ba85c1190d02de0f68713036e092405b825b15c502de1c583b703020b640f482310caa45840a8814b058e0d7c93c80b7251e018212dc555152615ec2c987f50e721fc480f87ef202e0e2c1db83af0df22a7403683730c4e2b4429082c703ba2ae404b807f050509262bd85550b261fc43a691430aea17040868695190d077613b827506ce08bc0ee830b066107b600286a883172d548cc8c2c823f076c08f818b0611065e78f830b230d059e5a08007185d053e679806f8aaa12b403740ff9da62a247a18aa281c71fbc3f89017203e1be40cb86ea80970ec43b74007875a1dba002c0e3000a001c0258009029e1c0439783e9019603fc0d7833d26ea0c9a0a7c04b000a03fc0b3851d029e09241bb81ed1aad09260048b9483db15ec00482370291053e38680050012012c1f480ff0a3a35140a74149829242ea0a7c167029e2e6469e82b70af242ea0a7c14f067a2dbc65281eb896a14d20b3c3a5073e32ba0a4c687067a052207fc00701ba03fa0a7c3cd0f4e1f141794103877605fc1c9810305b20ff48bf81570da200cc0a7830703d60084182823302d1052615b8b6e8097012c0028ce70e1a012c0028ce700961e440258005000e03fc06e8c8f0e5e33ac2bd929d01c616640c787f10cc2407c28e84150f5d03fe02581ba81f30adc5ca40e3809606f206dc3790ab215f41d185970d0e059c12d40699e523112033c3a50fe21fec3a687a902920f3c19e8cad16de0e0c017404b80961c4c00281b300122e5456091d11a71012e02587090e2600146ab404b8e26001c002827d00122c945ca89e90af6032c278870f1aa901268df8b94807712d469d401b8676142a002c4b90076001c00287010e120124033804b00d202fc06e836501460adc00d873a80d3019c1bb85550fce06f40c382b7255a17541dc8d7080970fdc33087010e12002402580bf173e15e42158300809700243f381bd173e15e418087fb0f52012a033c009170a028c0348d0e80931c1c01dc4b9009200142aa803b00ce036c2348377056e33341cf90bd0af235ca06dc5550fce02fc23482b7014603e46b987390cb9019e02485550a6a03fc02485550af616643fd87a908921fc43a693130cc200ec0048005000e4c0c540804b0baa402c15792b716ce092496d80d303d9012e0d7860f177100ee38680490012001400380dd0096019c1bb803a80cf012c00380050012012406e8bbd06f600ee033803a809701242aa85350092001c002804b01ba0dbc3fd87a90fe6429c3fa87390fe2407c3f790610aaa4c4c330857b0db600242c680db06920dec0b08b7717420cf4805845d055e1e6c26584a501da038c0b98299026e1f0a06dd3130cc2002499583f9055e0cf45bb80db23d5012e97580498092032c024800508e206cc68880050092012c238847b0146) (q (ReplayFast.packedGroup 6 0x1fbc830807d045a0654076806f023a04841578109017e35c407a827082430e5c0bf8195045a0f1436f900b187e4b9428682bb03ee042208ec803035d03b60c3806f0431039e05680a70616184203ec70101ce30b42aa85770b2e1fcc85387f10f821fec3f781870432026c5e6833f00fa0f42073c70107420fb49438c8701360ad480581ae81371b7c1ef40898aee165a03ec6df0f520ad483085770aaa304448e845d07be2f341f6834f06a20d4c3cd84d109a6026c0b9807d01ce03b403d8271053202248ed80bd0c2e17e412385db089904261e283e11f2d02961e381ca812b0e841f640278032155400284b9012a009c0e585770b2a1fc480f87010e0e2e148cc8d0e812b006403083990aee155425c85950fde41840138707037a0254052928d0cc20e5c0c08195045a0e642bb83c5000a33cc79a80bf1f2e04240af807105760a8a052c57717de155425c85950fde418405280f58cc24a3204ac555073212e42bb85950fde418438381bd251a1984052809480af15dc28091491d0e397402b8ebc814b1bd4679409b826e140c7cb80bf053102360868127024205c409b861080c3009c0dd405b837a009e3848019800a00641e380270972072c2cd85770fe21fec3a687a900b60184046833d09ba1c34205408d87a20adc5bc8bbb0c1e1c345de406d8c7e023c1e88327056e2de2030c019078e01b40bf8061011a0b641c981bb014a08cc23a84de811b018402d8019000a0f1c0e584b90b361fec3d4855506da009c046809b067e038c644409b8032009c00283c70396155425c836d0b361fec3d4805b011a01841e882b701c62eea046caf501362c32030c05b003200141e381cb0972166c3fd87a90fe2407c2aa836d00da009c030808d01ea15c436e839302b503d6213928700ba2ef2046c08d17a22d6404dc33f0ef1016e00c8005078e072c25c859b0ff61ea40368187004e026c07a805b2446152410c811d067a06ba08ec397045a05fc1e08eeb0a920f446cc82af0a1a076c36e901325ca193c0fb821480b712e42cd87fb0f521fc480f87c10f0e1fbc2bb811d02ce15c4401805b035d047631f811d1882183c645411d872e15541ba880307da06bc667834d06a20d4c1a586eb196a32f4313845d08c615ac9ac879b07de073c265907109f903d61e381cb0972166c3fd87a90aaa047419e8be1250e03d4667411da6de15dc1e88687056a0dec08e8c2e8137006400283c7039612e42cd87ef20c215541b6806d004e026c037852b1fa602fc33082711659026e92e80190972166c3fd87a9004e026c19f8bd1250e322c0b3c70d1911026e00c8027000a0f1c0e584b90b361fec3d4806d07a20ad45e88c2f013604763868c308137166c3fd87a907da0d4c1a8834d06ea0f4415783970fe2407c3e087870fde15dc2aa834b0dd630743138c1508ba1e6c265809b021a064c31d82f8813715ac0ce85a709f9023e1bb837516d502361d0805d07da2daa030caf500ba2c0a018c2d9077a06042f1822f0722065a013c019078e1554002802709720dbc0e5836d26f614d43fd86cb0f5201b408e803111922bb40468b4700c20dbc3fd87a90fe21d34981901f0aaa12e49898661000a0f1c0e5937b0d961b1c36182e7074a15ec36d837b217e086430c86eb055e18a431692b705c213d412b825508a6057c413880910361afc01286730986133422e842d089e452475882791c6902369438061835e1c345bb4031800a0064013806d023a0e4c1b787fb0f521fc480f87d90fde1f741e381cb0aaa12e429a836d02ce00c436e85710e1a4d1c030927315d100c62aa836d0af6026c939855526f645840a58137077a479416c839302fe4c4c33086c70d8623045ab8b4f0bf60dec30c86eb099a105c35986270c52148c8488305089a0954047842d021a05a484387b910124a5404684f300623e440128f1c8137132404d416787260dbc3fd87a90aaa12e429a836d07ba4a1c0f886dd0ae2133c0adc70d029d04762aa84b9078e072c9bd86cb24ba04740d7414f80c24d1a07ac70d035d02ae07a916080ab407c1bd86eb0c4e3b5a013c0190aaa12e41b785350ff61ea4224802716ce009c00c836f0ff61ea42248555097200141e381cb26f61b2c61e855509724c4c3308fd306de1fec3d48449179a0dbc3fd87a908920f7463640278e1a00641b787fb0f5211242aa84b92626198400283c703964dec3658535004e05845ad837f04a20abc2978b44804f00641b787fb0f5211242aa84b92626198400283c703964dec365802706f630fc02a8fd3179d01561b787fb0f5211242aa827d0ec1009e00c836f0ff61ea422487f10e9a4c0c80f87c10fde41842aa84b92626198400283c703964dec36586c70d860db41d2857b0d0e42ec12882af23f6009c1cb8055125a30fc0558bbf005e1ba411683c120da143431386290c5a30dc1ab921d017e0d7c0ef825508c6060c7c48313038e0a64404871f108a042413c8f6480ab0e5c7e98bcf15ee00bc1de862703ba1f4c053830b0681009e54c8fd3150d006600c80271a221c342aa80050032072c8ec8027097216543f8874d1a26107c3f48b8900aa047616482a080ab476425c8d130fd22e242aa85950fe6429c3f8901f0fde406c6298373070233fc3758627029e015464e814706764c1c08f4055872e1bfc05382bf06be) (ReplayFast.packedGroup 6 0x10e1cd85712336010a06fc36705ba0852065c723054502e60e181c50f2902961758783051d01ce1dd81ff208100ee01d842280d30ac419c82d10171019e7c48356807710cc3019139054d001601887010062006400287071aa9001600c803100d20014068803b00ce01cc2ab80890ff61ea430780de80e71c1c0d7406980621c04002803b0062019c0658073039615dc1c986df24f2479400c8d45014a01a424d8055251a0a7402883e901e642ea052c03b0062006406f407380621c0401d80cb00ce00c400c800501a21c1c05287f10ff6407c3d480df00e63554073c55723d501ce38380f501ce0cfc037807281cf189c1e882af01f2163c0bf8397032a40ec16f80e681eb31941f680f38742301206fc70719cd036e15b9328819700ec0dd40a581b60222034c7070061019e01d81bc80ab4a3424d860505b206041df86df0d0500ee3848031803200ec6ab803b00ce00c400c8005039632ac024c57b07561b2c05b8527215500c601d806700921b7402a8571073601a405280cb0062053a065c03b00ce006406f8c6508921e9c3e280cb0b35037e00c8ce6814b006467380a523ca2c9411b804a814b006459280d918c901a603380050395015602a806700921b7401d8019014a06041de8069072a0b6493c80df066a461a034c01900d21564560406981121fc43fd874d0f5201a42248c64814b03cc294810d014a1564537843b15590296052804b01120fd458b40f381e615645378aad01b22a6a079c0a500962c5c22a8b0680ab00ec02a40df95be187c182826320f1019e3878049803200ec06d803b0e2a01240d980668093001400c803b00ce034404487ef202e3b4c0248d551956339c560831f086a03cc63280271729012600280190076034404487ef202e3b4c6558019007600140688d55003202243f8874d15820124794838b04ba3192033c0190076019c06dc5571aa9019e01d801900aa012c5924055803200146a4403b803200ec0338557093900ee38680050032019c2ab8d4b1a8a149c292805501b633a401d8c6723ca32b405bced3028e02da01dc01908921e9c3e2803b0b35036e0338557003201542938d4508ce001400c8d4b028604c41d8901b21661e7c3658cad23ca319c224871319d1019e386805502fe0064002806701b635346ac808906f61fbc3fd901b0f524d6c9918b29195e0ef406f839305b2009c8488f1f060a2e640b4805d04ce302206fc0191ab20dec9918caf00aa31a419f83ed07a20c0c02b82b71731036e03380550032001406d80df0d5202242d487f10ff61b2c80f87a901ea32b4071925d172e017460340f5874a15ec00c837b083a47ac157862701ea3b5c0a440f5872605fc1de82d922c2009c8488f1f060a0c2c0b48233250e0adc5a540df81b60e941e38019000a037c02585a91fee2c9c365866106f61074588802f055e189c2978ed715f5037e1d2857b1a962c8c1bd8507194e479469f842922460b2c3f782af0516300206dc3a50032001406d81ed011216a47fb87f10ff61b0c36386cb203e1ea42248c67127e30d430c91eb0bb2185c12a80e310222f0c02e863681b71aa40258089160e1fec3d4844880cf0064033871319d5019e03380548157133404487f10fb213cc3f990a70fde1f7480b8fbb1e861b1c8c3844d026e1ee420b91f102dd019e00c80050d5202243f790171da6012c0338c8f03662c42033c04b0156038c04481b30fde405c03340ab8e262c5a033cbe51e86337a02ac0550e1a4aa202ac005003202ac386831f00aa2af456280a5158615dc04483a50b5200bc20e87fb0d0e1b2c31382af0f520cfc5508a9b01c63b5c546805d14f9015618f80db01ea02243f887fb0e9a1ea4794932300aa2ca46348caf004e2e6402e80e31811015618f80890ff61ea499187f10e9a3ca49a7901f0aee0e942d490bb1fee1b0c36382af023a037c0908cad00aa019a090d01f074a3fdc08e802702422e5c02e80e3180d04861d28ff7005e03cc374861711ae16da06fc0db164e037c0798af0823b24fc633802f0dd2185c2db40f593ba35346a5857b074a10d420380f5194e0cf430786390e7e058c3cf85d90c2e405c99e86c50d9216ba07ac43518c2036c5918027172603ce1d2857b217648fc01787f10e9a0e0a055c019015615649548711155902ae38680ab01121fc43a687ef202e06dc00c80f50e2633ac5568ce91da6323c01380f281eb02ac04487f10e9a0064389806881e749b45bd40ed82d208cc010406980d22ab2055c019000a1c4c67140a5958a012c537407d867e0dd41e4406199221044646405b8d6e470a02bc2bf077a0e5c0c0822d01e5009e1c88181077a0b648488f1f060a02ac0b440198aaa001401383c700321e9c3e28089039500660028019004e016c03e870700c2015c05240bd80ba2dda02bc701030e03b402b80cb098a4a34330855501121fc480f87c10fde41842bb840d1772117425082b70146103c2088329017a34b403c83ef08b5015e06584c50aaa02243f8901f0fde41842bb86d9043247ac30c840d0bb24a3422e8661094207fc939841100ae01cc19f8fdc81db155404487f1203e1c04076855501121fc480f818b00ba2ee2076c701250e062a03ec0270aaa001403e87a70f8a0224052407d800a0064013805b00c21c1c380839702fe155405285770b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x337207fcd1301fe155c04487f50e721fc480f87d90ade0e4c5c48199070a1bac3138cf70872062c23c809719ba4a2c0ce84bf19fe043424884cd262d06460d98191006a1c4c5654191836606220c5c4b5019e471a0c4c71315c9060e241859682cf152c570409f80aa027c018816707aa00d420c870f1711059e01883d5006a059c0c1864b24e1060e3898b8882cf15640c687f1203e1d3401a83d5030503f603f84bb01f9027e018805502ce1c340c4846b075e15647fb8fbb0cca19ac0c58399013d05de12b84530e8211848a4409f8af615642cb87f1203e1d340c391d5013e0e1c37486a302ed062e2ac83af1fee19ac3328fbb0d8615ec8ea81770e2633d20bbc57b0ab2165c3f8901f1fee1b6c0bb8387005e1ba420d86cc83131c4c67b41679ae6059c41e8419173d059e6b9883d1ae60ebc2ac8ff719e635c45cf83890012059a0c1cbbb1b320e1c9178ef10b561baa0bfcc2f1da62f72091c123060d059e2ac866f0322022402487f104ba32ca0b1c4b51821057e54a8b5723a2304a0aec10d032613340b1414f896a31b2077c4b51595039625a8d5c81c30abc7af409f9742475c566409195ce1edc5674071950a3b4c53c405d896a35c202ac05500e20174002809f0e0202445e680b781ca3222048c56d0e021b741de830f078e0b642b1839508324d1c0e592791e3e0c1416680510c4e193431e8577044a453c11c8091039e0cc484b81372562084c10380e101e200cc7b38fcd240612ac350815d036a166c26586130fde1fc440487dd0eee456c28484890d9e2d5401a8b9e813f0154038805d190e30b42b183a1056a03442bb809f15c647946c0855321760ddc92e8bb8813f156436b405d8e1a1c1c02e80b7179d01760028707077a0b642b180d100ba30c41d280bd0fe21d348c390050296304c25a809f1836154c9a78535152a2d5c02c930e813f479454a80270ab2027c5ab40bd868613ac5fd85211835017638380bd0ff61ea4128805d06f203bc5de8ae701ff192c99840ef806a49745d040bd89d6166c91a84b51abe4794566407180aa01c405e40e5806a31b205ec0bd078e001420c870100a203945ee8c2f201615ec02487a703961f14214851d1831039607787a70f8a0f1c07281cb246a166c2ea84b5009235ca072c51d01c903be805805d16e903960728d830aa606346b940e58af600d42148d5c817b30b405e8d99251a19841a38d70817b00d46b8407180e202f43868bce817b00143868bdf017a1fec3d482e5201603bc1578a9503b616b205ec70d078e0d0c5fd80bd0e0e30c205ec57b009210a40e5851b183501c600280710e0e1c3405bcc8b006a31ba038c2b50e1a01c405b87fb0f52402c128805d06f22ddc0ed82c90b5a2aaa05bc5770e1a022427583430a4e02f405b87071a6214846c240bd9946148465d40718e1a0ad41e381cb07321c1c03887fb0f52402c05e40718e1a0d0c03880350af234c4214851b1b0901c63868d750af610a46af851b1a39015607f85570dca00140a780e5179a158c0af80d100aa191c24d857701122d540a580710fe247543ec901f1526039c8f283930ade17ec02c86271832059c84840e58742001423585570dca0ad494385f309321e7c3d087a7202e1df43bb87c50112039406883990ac61f9c2c68b67191202fc73786612239053e0a780ff0e0e0014235837b0aae057c47d8bd1074a05f404487f1083a00bc8558ff7203e0adc36386c30c2e1b3430c417d8aae0e645a28535096a2f120afc00508d6155c37282d90ac6034404487f10e9a1f6480f80e70c32189c2ec802702be0e945ac926d200a2a5c8f28393074e15bc27a800f183a424402c816788ca13340868163a62e12520afc57706f6155c85d9339056e42ac7fb88c10d8e1b0c30b84d6829f03fc1d08707000a11ac2ab86e5056a4a1c2f984990f3e1e843d390170eee1f1404480e501a2158c39b40ff81fe155c0a785d517ba4a1c80687a716ea1f140448398829f03fc2ab83c70c1e056c3d383990f8a0b34028814f0de2083c0af818d1821057e307839f067a47b42ab86390bb2056c3d0837b0db239b47cd8fb5083607cc18d86a30e6a08ac121414f878e1b9438a40ff8e0e4dbc0af814f06f6155c0b18be10af6059c04487ef0fe242ec0179017055e0adc3138b47253e16e407f416787322d1c15b841c82c700142358557056a4a1c2f984990f3e1e843d390170eee1f14072818d1969057e383815f06f6155c19e860f0f4e1f149bf818d1829057e1cf8557000a0cf4307846b23da18e43cf87a10f4e405c3bb87c501ca1b942ab860f0f4e1f1404480d10b36147c34d40e58bb20dec2ab857b0df24cf42cc84290cd6199435186bf1042209412a8815038607040df917523560ac40728252829f155c0a78bbf250e1e9c3e2818d186d053e0a7833d073e0dec2ab91ed064e18e43cf87a7202e1f142ab80890732057c0c68bc482bf0e7c0af8b6b1e862d8a0afc5d90aae18ac39b857b07ca1be499e84290cd61a8c35f8821128609520a7c707029d056e19e8577073e09ca0a7c39f06f6155c5e682b5067a0f2c3d387c5031a31b20a4c2d106fa1e840a487871fb5052636c879f0f421e5480f86e68243198c334838e823b124484c84010fbd03e60be87a081eb04dc0f7868e80e701cc01940f38922124c20184650041) (ReplayFast.packedGroup 6 0xf04161800100be0e4c2b783a7010602140098201256e4d04032821b06ce184428883070a86064c5224083874e088410080d280030b9c003800300020204041805f01a713d4120800e80030b0c1108223040200040f091410726066c521800e80bf4504001c2e7000e000c02f83db049606f202fc24b05b206040de83890d2a0c1478f90c7000206843bd400385ce001c00183db037a03ac1c983c100be163c06981b103e24a3403bc3c103020a4c14b8eeb043e078c162405f80060f6c1738007037a0e9c38a84f503ee290c00782010ade4d1c32680eb0d520e4c1e08523259a020402f836705ba0bfc156832d033a01dc24081aa80bf06f41d382e7000e13d40fb8a43001e03ac291856f055e1a04086819300be0f040d881e90a86113c225848e80bf04dc0d7804903823442001c2e7000e000c38481bd00be034e36f83c101a603540f9829f2519017e173800700061c240de80eb07260f040c086df02120dc47cb928d060e0a7491382208007017c00184ff0a45041e06980d5001d017e1738007025e034c06a805f03660e9c18b871507ce1a0202fc00305ce001c0de80410e1e041c04b812f01a6017a097c2e7000e04bc1d38a43001e08040b5c081044104be1738007000606f4020870f020e025c0bf805f8782060438783890082017c22c80830102115c1f384910da21e0202fc3890442076c02f9275040200040f083e700420b8c189410795a60224082c1df0baa0124572400384120b9c00386a901d60414173800701aa000c0de8389020e066a082c6a905ce001c1e0936d02a6143c0cb8203020a041e042803d25dd041635482e7000e0f049b6814d01d606f41fe858d0302017c93a81e10a2200cc17881a3025e07948c4862102fe121c026819503ce041c0b581048413147c354401f803e0e4c10482a90cea0a1a104c36701360bc20f9c3a707a507c610b9320835706ac1b4830683db12ac862804c83d30804040807683bf1fc43a687ef202e15648df922f16ee3b4c5de410986ce0b6408441db840608820e2c36707c1066e06a80d3078206041118221053607840cd417f84663e2a075c3c10e060e9c0fb8a430345001e0bf80eb002e013c0e281db000e155c38787090e26332c0248d98838b03ac027817f038a076e27f81c7885e1a520e2c0eb009e05fc384871303872c4c0248b4083830cf43a4900a803311ac00c417f8d5205fc07580170e1e1c2428e81c123e905fe0758017009e1c4c387870902fe2d0422085ce82ff14740bf41c18aae154c0be802b1b09022e0458020837f155c2a98d8082ff155c2a98b3082fb155c2a98d5e802f005c0be870917a22f343888bcf0aae013c57b8541178905f6027801715ee2f041d1817f0e1a2f3c2ab876f0e0e2f4400b817c82ff005c5e640bd8a7a3bca00bc04f01d61c4c3848aff002e155c9bb857d0aae165c3f7901b185e2cf409b828117b9005e2be870f1862005c3f78429017a306c28e8c22802f406c30e8bdf0766005a0aec5570aa6306a075c04f0375015625a8be6809f013c02a80eb1799015602a80eb009e06fc0d9870f07120704004839902ba1fbc3f890170386071412e817e838b30c4024802717bd070e54b8049004e2a220e0ca930ab207042cb857b185d07063f8874d23ae2d520dfc70900a90576549923518410156075804f00aa2fba075c7070e26013c02a8bc117e600c43868bf10aae03ac068804901122f4c3f887d9004e0b641de8bf10aae15ec0c08b49249247540178a8b0c4e0e4c2b791e52122059c0ae8be881d71c340048b4924922f9c2b186ad0e1a2fc42ab84b523a206348568a8b0fe21fd4330901f0e721bac31381bf017e03aa0dfc4b50a3e2f8c03f81ad88f209340ec40eb874e0e4c1fe80eb26da0d841b19189266a0c1c0f1819300663e2c104831c81d71c0c28e856f074e054c075805908ca3e2c2498495097e144496440b780323192027c04f00aa02dc0d681b58e12313a0d6c707016d05b62088442816f013c0b680b6832f08843a390ce832b084489c84048323086c3a39144831712ec25a8c5482db01540278713188e00d4629409b83c60c12027c04f0e12013c02a87070e0206f4679816d013616d410792ed055e4b140ed80ab00f2087a0b6c70719e606f42c78181059a01440c58051059a0e4c0b681af040e44843118e6e83170c3c107816d896a033c0ea8079044103fe3378cf2813f3d0c565404f813e015402740ab896a033c27d818c8153069c852404f81521c3c02740a9809e02a43868d108153013c3868194809f064400280ff0316065c055851d258a158c00483af0af61b6c01a8cf5131a32446768b7d0852089c15983851f763fdc3f787f1005e1b2436286650efa407c313862f26d60d541c7880b009e02a405f8289062a0c6c3068e8b0f29013e38183a7035a0d8c3bb83850566089c27f804f04a6073c99a404f812e027404c8f8b0042013c16b40a9874e14742b78393034602a42328493092a3e2c25f83670a220c12055c0d1006a33d40248035000a15bc1d383930aae02243f887d9036a26346488ced077a458418580ab015205b48da40ab875e155c7fb86651f761b0c3599091021a02aa0dad1e51921065e0c880ff032b00d4679418b806a2aba07fc00503222adc38a80ff01a20e640cc8cf7087212d40ea807f0a3e)) (q (ReplayFast.packedGroup 6 0x2a143fa80cf05661ce423c851b15750366002807715a902ae389810480e7000c0d980158006013c04183810aae001406c80730d520e6408180ab012a00543d387c50a420d0c68f40ab8aae001467b80ab0a363372039c0d90006013c04183810aae00142bb8089020e1fbc3f887f5136a33dc21c9061203e1ce43dd84b50a421ba43758cdd0d621ad403f80ab082207f422180f72326199c03940d98006013c0418381007e155c0028cff002a358205bc0051b05020e0028003009e020c0d980b70e222b9c32c839901b102de05b8082820b001432c8ae481d700141f940d9977a47446ba408381b2020c0028003009e1c346898095002f1e9c3e28521002d0366001804f000a033404a87a71ae6034e3e28412819b001468840838006013c00280cd0e1a06a404140cd8006013c0028d830aa634446b98375002902de002870f1b31020e0028d131b0a0e8409a4073902219b412a40158af20e8415a801480df29d432c8b3680bb146c5fa4017800a1a6c2cd4003a55e001411e80010006017448e807307322d5400b8c2d02c603aa00bc01718220694037407380e630b42ab8541182101ce00b80d900df1c3c5f7405f802e2fc401f8be880bb000c0028c2e8007000c8fa8557006a1a2c6b84003800a322400185571b3204943878d1080070eb400280031ae50016383800480a3125c0de4047872e074c81d4005800201740028701190e0dec2ab805100de2d9c05b82b700be2c2c0a78c6d0af2063485e87f1073e407c073862702ce061c2b785d5020a19f433d91b324d201cc0a8814b06b601640ce8311034e17ac023870a80bf0014643855700bd01be38481bd073215dc0028701190e155c02e8051029e16643f8901f01ce02dc313859080bf49f4636405d800a06d2028c005009e14fa002c55b0e0e01bc29f805f06ea1c2402e833f007e034c06680050aae1c24044815b0fe21fec0d7901f0f52041437583d10c4e01442ee80830251034e0c183d10f4e1f143db8d5c80bb01bc380805f067e2ee415b83d10f4e1f1402e859a819b14740e5406f8e0e0e6402f806f011b155c2bb8375000a0cfc0449239016609cc3f887fb021a0d343c3901f0f520be437583d1039e189c157827480df01bc29f87010b1e017c1ba8005067e48e46b884b50b361fcc3fd90a70f5202341288c2c80df1c1c1cc80d3019a15dc29f805f02b6041c0d7806f1831034e383853f0e020e642bb805f06ea0cfc0df868707420e7c616806f035d017e069851d0e021c1c384805e81a71c0438481cb01a600143838cf31a1e155c1c087b70fe21fd480f87bb0dd6189c09483ef07f605b466c41298252064c35285210a8e131c95a40d38e12072c380870701a5017e67d803f1a1d0136137804d07f612ac0b183a1235e0b3c1b8805f03da453c95a4183856e2e9a0bfc42919f505a657186591b19059e0008c6d153a47445b340c78fce055412f407b80f6031c0ea412fa39635c2095c20d025502ae03f80aa825715dc25d8592825314848de412586ea0cfc2424123857e412a084c35b26c5016e64d805b1925041e19f83a104e504162c78e6e81e7159c0794103a672066202dc55d00b503b600b8bca81d7162427840e98aa6128a06fc0e920d9035615882ec81a7034c67d40b58af602d2069cd0f019b135427540b5874a1a1a054c35b0339026e55590eb1549001e0038a2e810710041624077975247446b040659da6403c401405f8a9a059a020c74d23ae175200fc0590339001e36d841a800712d40668124800300040dd800305ce01040034003803e1c4c00140218eda05d2007c4b502f9000e00280010376003c00180210002017c35480650aae4ddc0e381ae80cb061c03281bf23ca14842ea8d2d0c3a41a41a1406580961c246cc405f8006003c0c3802105ce001c28e8103037e1082007c0010376000c0108001167e2bcc0078b35038e1c240e1400f870a155c00082e7000e1c240818b41162600bc1d586271fee1984160800f0402018c153400f89ea0e9c2b78059001e1194249851f098d0086387801f800206ea009c295041610da001c1b7000300141738007000601048d480008007000c173800705860b9c0038001061a017c173800700061c4c00083c1030206f41c99111003e0d9c7754003800a000c00082e7000e004c1c981b302520e9c010830701a60c241b3821724ae01dc38a405f815207da010c2e7000e00040018013074e14740d984f5222207dc0848714802706f41ed81bd00020b9c00383890106004c000838905ce001c041805f0a3a1aa43848003004201941b3854306ae411482790cd012e15dc08292350305020e16d812280cb017c1e081f700420714308402180be0f040c0809b0da20c1c182865702d208cc05a8021219a4adc2a1867f0c224d140ed405f880604ac7728521098e1852009c3890782060416c83190d2a0c1478f80ec800700043808adf0e1e0b9c00383c100060c3400981b9037a41dc94581292222443c18483671e45004e000870f00060c3456f83950e020b9c00386930a3a49cc0e5839d251604a4888852101a64a6c245830906ce0b740269257042e0cb41088ca1009234ba001c0010e022b7c1738007073a4a2c00181b9263e41dc1868287046a0d5a001c12915be0e541e08693074e041c06f83068003001400182e7000e) (ReplayFast.packedGroup 6 0x4c2bd800708921e9c3e2842901ca166a009c019000e004c00d80030012037407593750029006e0028b408033001c19f80050d5215dc05b803f023610a43f987fb214e1ea40b881371b3200140188003022a46cc00ac001000a01b2009c43b000f006c3898025070200fc2ab801b002a15ec2cb802f0fe2407c37486b50d62001c35481b30026147459740138af6165c3f7901720361b6c00c81790762472c53f8b3d2346491405c80c1027217dc30b8176800f00e4012801b006a1aa4003851d0059001e00d8005006200d43548015004a00fc0018381005e155c2bd85970fe2407c37487ef202e406c1c683b502f20ec453f8b3d234649143b1865f0516007c00380c5018204e42fb861705be004c1278028806b006c00a802500060e042ab857b0b2e1fc480f86e90fe6429c3f7901b026200b40d985211642013409b91b2805b00fc0d98b2e804b006c00a81b30e1e2cfc1d8812e803f405c80d856f14fe2cf48d180bf026e1984521833700ea014c00f401b80060014018801b092e00b400a86e5006a0094027c51d01a1009600d8015005a000c0028031092e00d41c0802f0aae15ec2cb87f1203e1ba429081bb08121ac435a87f50f760f0c027862b01c632340308965004a3242027c0e316d9010e03f84b5035900d61c085570af6165c3f8901f0dd21fcc85387f50e7200bc01f86e5000626545bf862b006a2c641e08ced096a010c068858d009e324c19d818f0cd200a428f8cd300fe4c1c0ba813b028a045c237809908d9013e0718002808700fc00180351632155c2bd85970fe21f6437283c301c6016a01ac57b0aae165c3f7901b04fe33b2016c04f006a00b428e8d04805b00d400d804f0a42336c00180150786326c25d802d0085013e00d80150af6013c3868c9b19fa012419d811b085234143f990a70b7e147c66d404f8006006c00a857b006a33f421487ef05860a2c021c0e3163900d6386801b806a006c01c8082803700d402183990d5206ec00a8b8506fa15ec0bf87f3214e1fd41ff80030782269c64c8cfb19e60eac19d82d10036154c7fb90ab01d204dc0a2813b0cd2198c362936d03a202fc22f822901321c6a021c035007300541e181ae801b0eec2b781ff001a0cbc0578127015100d60dd80050e2a000c000800500620454021800d007204fa00ac04f0e26005401f800519fe01540028035193a0cec00a803f19fe155c0a3812b023d00d60028015007e33fc01a80558a3a0f5a01ac00500060054027803f19fe0e042ab80890fe21fcc290901f214e3374374807f006a038c58f4035828600d4050404f819a005401f804f07ae147405b404f8aae00140d98b41017a35ca026c07f025600d617a816e802b00543898005002a1c346894015819a03ac00280150e1e333c22291c90c390056002803100061c3c00a83990d5206cc0ab8b43006a361400282c1091a09ec822904f20fe440486640358afa000c1da84290fde406c1954015800a166c3f7901b03662d0c7798d74801b003434491b28007000c0278015009a017c01a865909c20e64068874d02be1fc401f83430f6e017402a4035806a1c4c00a804d1525017e3878034809b000c0d98035802a000c027803500be15ec026833f074a11243d0874d09c201a41398a94809b00d400a8003009e2f9c0268a8a80bf00d400a8003009e001454b8c15009b1564270857923a500d60268069006a15ec001804f08921e9c3e28429002a0d0c02a852117f61edc5fa4055802a05740c68c0a806b01a401a801517d6147402f4035802a000c0278577009a01a401a833f074a112413987a701a6304a01ac04d00d201cc01a8003009e0054481805517ce2d249248bf10b36155c01787f10fea18bc315901f0f7614843748be30d621044012c3e3012211dc363855f004902460908724806b013401a800500620054001804f0c9648e4059810d00d201cc360809106ea0cfc1d2808d0b0e2fea048c035000a00c432580b3009a0e5c001804f078600545e9807b877a0b240ee4073802a000c027805f02ba1e62034c70d0069013601a800500620054001804f17e630541ba833f096a166c3f887fb0f0e1ea41f683d1069a0abc08185ad242a48e201ac04d002a000c0278163006a166a026c005002a30ba01ac7fb0f5211245f74015806a1c4c00a857b0006013c02680690b2e166c2ac80ee80d31fbc3f890170e9a138404f404d800606cc01ac069002a000c027804d010600d42bd80730892041c3d387c50a420d0c68e4073806a00641d7857b131a33d42ab8381005e165c7fb8fbb0fde1fd4039866b0cca1b0c2908739056618bc668840906aa03f403d809d013211b416984d3021e04f40804069802a00d42bd8003009e01340be80ab0b2d01363868015006a000c02780911596000c02780150af600d407f84291aba001401886db0302165c2cd852d0aae0ffc6b884490dba0e6c20c87a1173e013403483bd196503fe3fd87a9089233ca06cc7f10ff61d343d484e108922ac401f8ab481571fbc3fd90170f523d0c22484b681230ebc2ac84e10b3e1d2c07f860081071474354407387020ebc3f787f1202e407c37c86f70dd21bac33586650d861ad426b40158006013c00280830dca00fc039801501560e6406880d90122138428d874d0fe20d0c3db8d1e81231b940028091159e))) (q (q (ReplayFast.packedGroup 6 0x6ec0ab837307ad055e1de87e7001609aa028c7130c9601c4360805100be033c38680d920d602341cb81bb0e0e0124337851d077a03341eb81fd0f9a1cf423c82af03b901463898050829f1c4c835414985d601c20a1d02100e104fe8d68070800300041ae413d80023c0a09cc001255504d60008a4a826300045a9412f800230a2095c0011b2504a60008d50824f000469b412580022782090c001143d047e0008bda8233000461d41158002327a088c001192d043e0008cc6821b0004664410780023482082c0011a81040e0008cb68203000467c40ff8002305a07ec0011af903be0008d7e81d700045d540e98002348a073c0011a0103960008d8681c300046c440df80022c2206dc001167103660008d0a81a7000467240cd8002335a062c0011a110306000894e817b00045b240b78002318a05ac00118e502c60008c4c815f000464040ab8002320a054c001190902860008b72813f00045da409d80022e7204dc001170502660008bb2811f00045d2408d80022aca044c0010979020e0008d6c80f300046b540778002356a039c001196101c60008cf080df0004601406d80022a42034c001184d01860008c0e80bf00045f6405d80022b7202dc0011af501560008cc480a70004635404d80022cea025c0011a5101260008d0c808b00046ca40438002354a020c0011b2d00fe0008c2a807300045db40358002349a018c0011a5500be0008d18805b00045fb40298ac20032012c3590e2d001e000800717b50076000801c803f0004642878b1b2d00765b28bb521d62e9200dc0011ada484c635401980022e0c3a98d0a802f0004564401585560562009c001051900460008f56801f0e7c1c083cb0c6a14b40a4400980020112003c001199232c42588ca8800b00046b7400381020872000c00100121c4c001800f0af6001c00291d516cd0016003800500360022003c003000e2a72002c003000a00c464384190006001c0b3400f8006005a006c381074a0042001c0150af6003c009800d009e004c0068019002a00742ab83810af6165c3f887ef202e00bc0048007000a3b4c00180710e260102001c0071546000c2908a9e800712d400280310c4e000c22880b1012e0e2c1da807f03b202fc40c80df0ba900760038aab0092013a00ac013001a002400e80148033004c0068019003b1964027401b80060e6415e838b08fa48d200cc00d0026013c0048019002a155c025801b0eea000a00dc0070e2629ca00cc007000606dc06e800d000e000c0db80e302d1005600380050311004e009857b001e001c0068ad3002615ec2cb87f1203e005404d801b0032001c569857b0b2e1fbc80b8ed300360e641d590ab05a21fcc85387f10f0e000c21e8a8302360cec1be802105f201e40e782c10445006e00380d8802b001c0068ad3002615ec2cb87f10e9a13840098007001a2b4c3cc801b001a0054068800715a6004c3cc857b0b2e1fc480f8003087a2ad43af80dd0b8d0056003800d15a6004c3cc801500372ac400cc71315a1005627f800715a615ec2cb87ef2036000c21e8ab502621dd40374013801a004c00286590732003c2bc8d75007e01da009c007000a2b5401f8ae6801f15643768596801b1c3c004c1bd000f00540008003000a00c400484970036058400c800f074a004c00385210316166c3fd87a9003a4c8c0068b5a8033003c00a83a50af6004c00280310006002424b80070002006c00c841d04e60adc19e80e316b5006663b8b6918de154c0f54015802a0064041401b8e1a002200ac00f0af6004c00280310006002424b80070002005400c86a9036624d46248b5d188e314489392c5085212d401787f10fea1fcc317862b203e1ce4853936b0d5e006c61983ab031e42ac334851f089a310c03f80430042032406181190221006e009800301c6002200cc0130366003c024801300060024003800101c630ca00ac009000e000437287110029003e00980050062000c0048497000e00045b58c710af212d40078c53011e0adc3868c8b0aae42f41cf80e31881003e0d98012801300240418019000e00040248c3d0012004c0028031001a000a004c01b000e000400c857b074a003c3fd87a9003a007c0048b66803f00642bd801b074a003c3f790170df219843fd87a9003a1fc480f800700021aa40248b67000e0004002803100060e5c11681150166007c20e80e101cd007e7e98c3e8037004c0d98001000e313a00ac70d18a1004e9578013000e000400c8b0b0aae001c00080148033001c0008017800a322200ac54118d9004e00380010d16321a007c007000210a463a4007800e0cfc009857b074a09cc00a8007002611243d387c5001e007c1a184b50a42347200ac0070f5a004e00180050062006c009800f092e001c00b80830aae000c04487fb0f52038c00a4017802600140188003001e007c24b8007067e2ef415b801707a1003e00980050062000c0038497003e0064224833f06ea1e9c3e280b5001e166a00cc33f000a009401f8ba900323582012c0051aea15e40028d85177a036c214401f8e1a004a00cc2b726521eda009c0190a3a004a00cc6a900320f0c00980050062000c00d800d035d006e9118006803315dc003833f000a006c6cc808d0032182a00dc007067e0014018841901d6166c00cc7fb0f520f4415b8bba8027) (ReplayFast.packedGroup 6 0x8840f78521008e0dec1e787a1203e007c00d806900aa03b2052c70d002204a4020808301c612c4097408f87820512023c0d300e2011c02f404582fa044419d80b08007000c8a0403789620122001c713000500b602980b7006e02a2001c045055e00240dd80e3002e0e5c001869700f1000e00b8397037601141de84bf055e47ec056802d014e0c2c001808f03a60b7c9a8408f808a0abc102816a80070ef41328261011e0814001408fa21a0a44085404580221b9400480c3056a0114290808c808b030c062839f078e00441bd800902fa45043728691055e47ec047804500a60e5c1168697064e0d7c3cf901b0f1a4c0406f83c102460dc40f782cf0642051c28f80d0811f031416880c300220dec004817d056e450434b83270f421e1c06382f9039e029400885cd011e1c1c28e80ea818f0024061817d018a00441bd83270f4a1ce42e68697056e450434884ab018e023c28d870701d5031e1e383970dfe025c8768123028a07bc05f868f02ca03da062c0c3002202841a585210205030e38980090e0e02ee28f8030815f012415b8038814b0e5c9ac40a180120462016c1930059024e032809301f502667a18076812b04bc0c0804080e7047c0868f4300e5022621680888003111c00040938966000203fc431000101e61de81dc80cb01fc000405d88220002018c0b101ce060c0244001800200ac066402d9eee04b2000c001078e016c018802d022a0194074851d00b900b6000805b00620e941f6879f202e00b4911802f81c6004a016c02f1e8600b2034c2a51e8501760668107006200042e4801080b71c1c0094055869603fa026d1410025012e1bd83850135011e0528048808b02c415b80bc80470014067803e8023008c008403582220adc05040238e1a004a008c02b006a004c087813501b201341cf833d001202ac1ba82d1008a0384041870700820564008827d0782012c05f80c901864db409b8153029a06f4023809f056e1d441a2879f0f421b24161878d064207bc0fc82a30ee208941198735034605ec0118246808f0afc116814503a60e5c02382a301261a3410980f08097036419e800901560dd41e080bb00aa027c15f904b00d6012a02ac00901560dd499187a50e72020c15b81888023020c02080d9025e0ad4008404580260f0c0bf4035833e06ec015c713002700d41e3815b0db200ac02e80990026015402d80db075205e401a82d1008a46bc3ac932f00f1011636c802b00ba02641be801300aa016c06d8141075205e401a833b05a201a41ed83b50e12011497c8b3d0cc21d643ad878f0642214439a405d806a017403cc70900890176009805500b6036c0a083a902f200d41e3802b06760b4436d92f9167a19843ac875b02b61e3c1c083210e6a07bc14281fb00d1016e02d87090069016e02280350056004c02a83c301ca06cc02e83c702ba025201ac01300aa00ac062833b015e0e7c1f687a3214e0dd438080450786039403c858502be147402d811b02da147c01a40af8026015401580c506760e7c1f687a3214e04ac2e6805b0a3a03940a38521260e00d204ac51d00b500ae00480ae8027004c0dd8709008a004c06d802b0e12011400980db0ebe01a2009c0dd0e12037438080c5001202bc095834b00b6031c0098069001202bc04a87a50e7201e406784790a4200d2063c0dd018e002405780dd0226031419f858f01ca1c04737812b069601e402d8521006a131c7c984b31f3d044e0d9811281bb044c0228009015e06cc06283a507da1e7c80b8175036604e406e81ca8273002402281b3018a02bc1ba833f0b021cfc33081ff077a0ccc19781a705ed00ae01580788227044c02e81bd00fe00d400480af078e0574290805a8227017400480af02720cfc062815b030a214c3a28709008a017400480af0226061c09b816e830f46cc0bac0691e8601e209cc05d001202bc08981bd02ea1d143a685a10271060e1e18110828b0afc8324143837a15bc2b58101018a03640dd8009016205dc8758841202e01c400c805700be3d0c383804880233d0c42d87a921260f4400480108277050c02440fd817a466405b40f580ae06f205dc6610cf201042e580828097163400480ab03de0c8c1b5804101060dd418780110b0a1cfc33186c90d8a1a3c07a829b10061e9439c87a10f0e1ddc16883c7028a04ec0de808306ea04d4101869f0c4e019c04f82b704b211e40e8804b05f2146c08d80fc80cf0f041cb850d00ce0722035c00901560dd41e3869d0d22060c0978187021e4c8c3d287390e0e01041e1806b0396013407a80bf03160adc04f81bd092e02ea07ac3c126da03d4153418b8106062623c851f0095061e255800901560cfc7e991b9013e02fc15b92510e7601fc051804b097e04a20c1c00901560dd4128879f202e05fc0c0cf43010505fe383804081ab03540c98f7082fb0cf419f811882ef02c406c81010b9a04420b8c17100be0ebc0244171874a0e8401f408d811a03fa0b6c07f004105a607682b50161059e06982b500dd056636d86d9008103e61d0822701f205620b1cfdf1faa11cc79b415f874a49da0aecf4f02b7031409cc70f025501b609c806d04da03b2075c0bd007203ac1e180a0829f010c01c80050f3a0102046c12f023e173407640518e264a5c389800901621c3406c80510202053c0469239092e)) (q (ReplayFast.packedGroup 5 0x3e00980e300be001c09d809a801b0ef4802832f0662081c0a5803301ae016404340078026001c0de864b072e02cc03d4007801e000c28e86a9004e004c3868019037a015c164800d000e00747d640078032006c0038581004200940948069024d009625780290105008603084af00dd003600980030a3a1aa415a816902ce018c01f85610b02003200ec33f0049003e00980f500be014401b400b8b020e9480891468007004c38980018e0e002400580a9016a030405883a5001e0044022811906f615741e686390f421e943d186b30d5e407c3dd90a700a647ac03485850b96189c04880ed02be1984161869f0956000c032802109de0002007c0090016003c38680aa801f002400580b10e0e02a40dd80e3008d002e00481bb001e0ef400e870d028606f40718055039605543f383330016055c6a78109040a022c0ce4055803a003c0dd870d01b2038c02f870702021adc2ae811b009246d43eb877d20c201540a480d280ab038c02f80510136005c113813e803b06ec00e800f00aa0ad4031c70d01c604ba02ac1bb067e0074007870707a21e7c80b870d01c6025200ec00f03761c1c1a580ef00ee01a407180fe801f1c1c008805500da1c1c004801100aa018c09e83810dca01142e9812101de0fb402687a1203e01dc16185850b96057c2fb86630d8a01d424b801d056e003c35a825510121aea03ac70701de01dc2c28105003200a2031c06300db04342e4810280c71b94401808d0f3e0ad41749017013203ba02ac0110dca00240bb404781da01a402940319f563dec2828fb4805b3bd477b807f1df5008e0a3801f80ca05ca00dc043095e001200cc0030985001e02984af016d000e0048007097e1c4c38680190e0e053c1d281590d3a1a5c348800302c201ac1e7879f0f421e1c80f80fd067e3ebc7368fb31f6242c405c85ef0c2e17444058765071e1ac416a82fd05f61cd408b82450fd5001e3898009037a007c0dd800700ae1c1c0018045012e12ac348808f017e1cec05d40078e0e06ec164800708b2006a003c4ab097e009400f809700060114003851f039600c41e180230e75009601680ec803f06f41cb801f097e06ec164800309561a4434b804704ee08bc0128075010201e402280631e5d009616487d3004a0e5c0999113220a002c7cb81cb0e1a0b2403c80a502ee0234003802d05d20f0c077401f88b206ec164801f00aa1a340e6903a80ab06f4023c3c1243a08b4164839700ce1bfa00fc2c9037612fc383801b014a1c342558007003e00b42e680370a4201dc03480ee806f034c01b8070803f017c036808d072e4a9200dc4bf014a1c3400180e302e2) (q (ReplayFast.packedGroup 4 0xc3c0d98049027a0114009870d07820b0c00a80d10afe051c19081ef002e006c021845d003208b406581228033004c386814e802f004c38680d10002148424b806500ba00ec0578f7d09ce3bda00ac01303661474000400f8f1a013400981b300021c34192804e801b011419f800301bd002e0508ed30151001e00c84c48007016c0158007005e005c0178171001a003c00380130e1a0564001851d003a010409a809f025e038409483770b020f3c005879f0f42013436386c3202e479437c80ab0cca028c19f80150c4e18c41c7806b101607d474580d502c50076006800f000e002400e80bd255a02da00ec00f001a00bc0b88013000e000c28e86a900961c340ac83bd003a00e409880690139007603e87a3214e1e7c80b87a1067e4ab40378043024a03e4034858100161be4317862b0d8e1b0c1c787cf101607d47d78e8b0d3a46bc7ea82cf01120cc409b801e801b004c07180030a42019400980070006002400b804d0a42177428e83bd001a00840a8814b00b2009434c801c804b03cc1ec869d04463e3401640218a42159c2ee83330662042489c8207040a0b7c06b8059033a047434e84f9005900362908567001a0ccc084820522f2075a006c5210ace17740a890df22f202140ce8403007a0d6c00686430d79007606b82070321) (ReplayFast.packedGroup 3 0x130e2601340dd80130002147400b8009002610ec006800300220dec383813d079a1e7c80b870d01a2002c002823f1da6198403983c10586003c24b822d243a001c033869e801f004c00180110e0e005c004843b001a0dec09e83cd0f3e405c38680d100160014769807305861e8c8538001002a148401d801f026e00c2002c003000a003c0864017801206ec00181110162004c383800f00e100560018035001e01c415b809c801f003c3a1804d002606cc000830f008a1c342908023009d003e1688013009a06cc00090610f1a003c0248015007e0ad406785e10f4a1ce42908092802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32434 : (runProg 6 (evenMask 217) (s32434,get4 s32434 0) p32434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [12] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [12] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [12] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h56 h64 h72 h76 h80 h84 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have good : Claims4 f s32434 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R Z7809 u122 122),(R u1 Z3 1)⟩,⟨(R u84 Z968 84),(R Z4628 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1755,Z5553,Z1755,Z1755⟩,⟨(R u49 Z2591 49),Z6140,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4167,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1155,(R Z5098 u56 56),Z1155,Z1155⟩,⟨Z1960,(R (R Z5643 u56 56) u112 112),Z1960,Z1960⟩,⟨Z2835,(R Z6488 u123 123),Z2835,Z2835⟩⟩,⟨⟨Z429,Z4373,Z429,Z429⟩,⟨Z1350,Z5233,Z1350,Z1350⟩,⟨Z2203,(R Z5738 u112 112),Z2203,Z2203⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z6831 u92 92),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4508,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),Z5458,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),(R Z5848 u56 56),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3542,(R Z7345 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R Z4655 u112 112),(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨Z1811,(R Z5573 u56 56),Z1811,Z1811⟩,⟨(R u113 Z2719 113),Z6220,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4212,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1193,Z5129,Z1193,Z1193⟩,⟨Z1998,(R Z5668 u56 56),Z1998,Z1998⟩,⟨Z2893,Z6540,Z2893,Z2893⟩⟩,⟨⟨Z492,(R Z4408 u56 56),Z492,Z492⟩,⟨Z1381,(R Z5273 u56 56),Z1381,Z1381⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z5769 u112 112),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3327,Z6918,Z3327,Z3327⟩⟩,⟨⟨(R Z746 u16 16),(R Z4534 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5486 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),Z5902,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3615,Z7589,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1099,Z4691,Z1099,Z1099⟩,⟨Z1837,Z5597,Z1837,Z1837⟩,⟨Z2770,Z6356,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z302 8),Z4313,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u84 Z1232 84),(R Z5161 u56 56),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2077 u103 103) u112 112),Z5696,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R Z2972 u60 60),Z6612,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u12 Z518 12),Z4436,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5309 u56 56),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),(R Z5797 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3403,(R Z7014 u123 123),Z3403,Z3403⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4559 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),Z5510,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),(R Z6008 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3672,(R Z7661 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1127,(R Z4717 u56 56),Z1127,Z1127⟩,⟨Z1894,Z5619,Z1894,Z1894⟩,⟨Z2787,(R Z6425 u116 116),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z354 8),Z4344,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1293 93),(R Z5186 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z5718,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6719,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z563 u76 76),Z4467,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),Z5434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),(R Z5822 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3467,Z7176,Z3467,Z3467⟩⟩,⟨⟨(R u84 Z923 84),(R Z4601 u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5531,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6072,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3719,(R (R Z7725 u92 92) u123 123),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R (R Z7846 u122 122) u123 123),(R u65 Z20 65)⟩,⟨(R u84 Z972 84),(R (R Z4632 u103 103) u112 112),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1761,Z5558,Z1761,Z1761⟩,⟨(R (R Z2626 u116 116) u123 123),Z6156,(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z218,(R Z4176 u56 56),Z218,Z218⟩,⟨Z1169,Z5103,Z1169,Z1169⟩,⟨Z1966,(R Z5649 u56 56),Z1966,Z1966⟩,⟨(R Z2839 u103 103),(R Z6504 u92 92),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4380,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1357 u92 92) u122 122),(R Z5242 u112 112),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R Z2212 u44 44),(R (R Z5743 u56 56) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z6842 u116 116),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4516,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1527 93),Z5463,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),(R Z5855 u112 112),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3566,(R Z7501 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1050 29),(R Z4660 u56 56),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1815,(R Z5579 u112 112),Z1815,Z1815⟩,⟨Z2742,Z6248,Z2742,Z2742⟩⟩,⟨⟨Z282,(R Z4222 u103 103),Z282,Z282⟩,⟨Z1198,(R Z5134 u56 56),Z1198,Z1198⟩,⟨Z2003,(R Z5675 u112 112),Z2003,Z2003⟩,⟨(R u49 Z2908 49),(R Z6560 u122 122),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z504,Z4419,Z504,Z504⟩,⟨Z1385,Z5284,Z1385,Z1385⟩,⟨(R u45 Z2299 45),(R Z5781 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,Z6951,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z756 80),(R Z4538 u56 56),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1565 29),Z5493,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2499 49),Z5960,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3619,(R Z7633 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R (R Z4696 u56 56) u112 112),Z1107,Z1107⟩,⟨Z1845,Z5601,Z1845,Z1845⟩,⟨Z2775,Z6368,Z2775,Z2775⟩⟩,⟨⟨(R u8 Z307 8),Z4321,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u84 Z1240 84),(R (R Z5167 u103 103) u112 112),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5701 u112 112),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z3017,(R Z6660 u116 116),Z3017,Z3017⟩⟩,⟨⟨Z528,Z4443,Z528,Z528⟩,⟨(R u29 Z1471 29),Z5420,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),(R Z5803 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3437,Z7059,Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4571 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u16 16),Z5515,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),(R Z6024 u123 123),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3682,(R Z7665 u123 123),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4139,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,Z4731,Z1134,Z1134⟩,⟨(R Z1920 u103 103),Z5624,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2804,(R Z6440 u122 122),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z360 8),(R Z4352 u112 112),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1309,Z5208,Z1309,Z1309⟩,⟨Z2145,Z5723,Z2145,Z2145⟩,⟨(R Z3181 u64 64),Z6756,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4471,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1494 93),Z5441,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),(R Z5827 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3496,(R Z7227 u92 92),Z3496,Z3496⟩⟩,⟨⟨Z927,(R Z4605 u56 56),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5535,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6092 u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3735,Z7743,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1016 84),(R Z4642 u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1770,(R (R Z5562 u56 56) u103 103),Z1770,Z1770⟩,⟨(R (R Z2652 u20 20) u60 60),Z6184,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4188,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1177,(R Z5110 u112 112),Z1177,Z1177⟩,⟨Z1973,(R Z5655 u103 103),Z1973,Z1973⟩,⟨(R u128 Z2874 128),(R Z6517 u92 92),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4392 u103 103),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1364,Z5249,Z1364,Z1364⟩,⟨(R u108 Z2220 108),(R Z5749 u56 56),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u128 Z3305 128),(R Z6860 u122 122),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z696,(R Z4523 u103 103),Z696,Z696⟩,⟨(R u93 Z1531 93),(R Z5473 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2433 u103 103) u112 112),Z5862,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3578,(R Z7540 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3853,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z4671,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z5586,Z1821,Z1821⟩,⟨Z2753,Z6260,Z2753,Z2753⟩⟩,⟨⟨Z292,(R Z4234 u112 112),Z292,Z292⟩,⟨Z1203,Z5141,Z1203,Z1203⟩,⟨Z2035,(R (R Z5682 u103 103) u112 112),Z2035,Z2035⟩,⟨Z2953,(R Z6577 u116 116),Z2953,Z2953⟩⟩,⟨⟨(R Z508 u76 76),Z4423,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R Z1409 u92 92) u123 123),Z5296,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u45 Z2303 45),Z5788,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3363,Z6974,Z3363,Z3363⟩⟩,⟨⟨Z776,Z4547,Z776,Z776⟩,⟨(R u29 Z1569 29),Z5498,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z5980,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3639,(R Z7638 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,(R Z4704 u112 112),Z1114,Z1114⟩,⟨Z1851,Z5606,Z1851,Z1851⟩,⟨Z2779,Z6388,Z2779,Z2779⟩⟩,⟨⟨Z320,Z4327,Z320,Z320⟩,⟨(R u29 Z1255 29),(R Z5174 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2095 45),(R Z5709 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z3022 u60 60),(R Z6680 u122 122),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z555,(R Z4450 u112 112),Z555,Z555⟩,⟨(R u29 Z1475 29),Z5425,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2329,(R Z5809 u112 112),Z2329,Z2329⟩,⟨Z3455,Z7110,Z3455,Z3455⟩⟩,⟨⟨Z900,Z4584,Z900,Z900⟩,⟨(R (R Z1631 u16 16) u64 64),Z5520,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z6048,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3703,(R Z7689 u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4147,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1142,Z5066,Z1142,Z1142⟩,⟨Z1937,(R Z5631 u103 103),Z1937,Z1937⟩,⟨(R Z2809 u56 56),(R Z6452 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u8 Z369 8),Z4362,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1321,Z5213,Z1321,Z1321⟩,⟨(R Z2157 u44 44),(R (R Z5727 u103 103) u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3211,(R Z6807 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4494 u112 112),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1499 93),Z5448,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),(R (R Z5833 u56 56) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3505,(R (R Z7242 u92 92) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z953,Z4615,Z953,Z953⟩,⟨Z1723,Z5540,Z1723,Z1723⟩,⟨(R u49 Z2577 49),Z6120,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3759,(R Z7761 u123 123),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3820,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z4647 u103 103),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1788,(R Z5568 u56 56),Z1788,Z1788⟩,⟨(R u49 Z2687 49),Z6196,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z250 8),Z4203,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1184,Z5115,Z1184,Z1184⟩,⟨Z1983,(R Z5659 u56 56),Z1983,Z1983⟩,⟨(R u128 Z2881 128),Z6533,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u12 Z474 12),(R Z4403 u112 112),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1374,Z5261,Z1374,Z1374⟩,⟨(R Z2241 u123 123),(R (R Z5763 u103 103) u112 112),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3318,(R Z6890 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z712 80),Z4528,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1535 93),Z5480,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5871 u56 56),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3594,(R Z7559 u123 123),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3857,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1091,(R Z4679 u56 56),Z1091,Z1091⟩,⟨Z1828,Z5592,Z1828,Z1828⟩,⟨Z2763,Z6276,Z2763,Z2763⟩⟩,⟨⟨(R Z296 u72 72),Z4246,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5153 u56 56),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u8 Z2045 8),(R Z5689 u56 56),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2967 u60 60),(R Z6592 u122 122),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u12 Z513 12),Z4427,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1414,(R (R Z5303 u56 56) u112 112),Z1414,Z1414⟩,⟨(R u109 Z2314 109),(R (R Z5792 u56 56) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,Z7001,Z3395,Z3395⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z4551,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u93 Z1583 93),(R Z5504 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),Z5993,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3649,Z7644,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1119,(R Z4708 u112 112),Z1119,Z1119⟩,⟨(R u108 Z1862 108),Z5615,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2783,Z6412,Z2783,Z2783⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4336,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),(R Z5179 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R Z5713 u56 56),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6684 u123 123),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4455 u56 56),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1484 93),Z5430,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z5816,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,Z7147,Z3462,Z3462⟩⟩,⟨⟨(R Z907 u20 20),Z4595,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u80 Z1646 80),(R Z5524 u103 103),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2527 49),(R Z6060 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3708,(R Z7708 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R Z4159 u103 103),Z141,Z141⟩,⟨Z1146,Z5090,Z1146,Z1146⟩,⟨Z1946,(R Z5638 u112 112),Z1946,Z1946⟩,⟨Z2822,(R Z6472 u116 116),Z2822,Z2822⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4368,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1328,Z5223,Z1328,Z1328⟩,⟨(R u108 Z2177 108),(R Z5733 u112 112),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3235 u64 64),Z6821,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4498 u56 56),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),Z5453,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2384 45),(R Z5839 u56 56),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3531,Z7312,Z3531,Z3531⟩⟩,⟨⟨(R Z959 u20 20),(R Z4622 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1737,(R Z5547 u56 56),Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z6129,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3763,(R Z7803 u116 116),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3771,(R Z7810 u123 123),(R u1 Z6 1)⟩,⟨(R u84 Z969 84),(R (R Z4629 u103 103) u112 112),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1756,(R Z5554 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2613 113),(R Z6148 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4171 u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1158,Z5100,Z1158,Z1158⟩,⟨Z1962,(R Z5645 u112 112),Z1962,Z1962⟩,⟨(R Z2836 u103 103),(R Z6496 u92 92),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4377,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1354 u92 92),Z5234,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2204,(R Z5739 u56 56),Z2204,Z2204⟩,⟨(R u128 Z3292 128),(R (R Z6837 u92 92) u123 123),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4511,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5459 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R Z5849 u56 56),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3543,Z7373,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z35,Z3843,Z35,Z35⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R Z4656 u112 112),(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R Z1812 u103 103),Z5575,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2720 113),(R Z6224 u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4215,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1195,(R Z5130 u103 103),Z1195,Z1195⟩,⟨Z1999,Z5670,Z1999,Z1999⟩,⟨(R u49 Z2895 49),(R Z6548 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,Z4414,Z495,Z495⟩,⟨Z1382,Z5279,Z1382,Z1382⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),(R Z5774 u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,⟨Z3328,Z6920,Z3328,Z3328⟩⟩,⟨⟨(R Z747 u16 16),(R Z4535 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5487 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),Z5906,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3616,Z7597,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,(R (R Z4693 u56 56) u112 112),Z1101,Z1101⟩,⟨(R Z1840 u44 44),Z5598,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2772,(R Z6357 u92 92),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z304 8),Z4316,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u84 Z1234 84),Z5163,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z5697,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z3011,Z6616,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z519 12),(R Z4437 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1468 29),Z5312,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R Z5798 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3432,(R Z7029 u123 123),Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4560 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1594 93),Z5512,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z6012,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3675,Z7662,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4132,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,(R Z4718 u56 56),Z1128,Z1128⟩,⟨(R u109 Z1905 109),(R Z5620 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2801,(R Z6428 u116 116),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z356 8),Z4347,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1299 93),(R Z5188 u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,Z5719,Z2133,Z2133⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6723,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z564,Z4468,Z564,Z564⟩,⟨(R u93 Z1490 93),(R Z5435 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R (R Z5823 u103 103) u112 112),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3488,Z7180,Z3488,Z3488⟩⟩,⟨⟨(R u84 Z924 84),(R Z4602 u112 112),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5532,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6080 u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3722,Z7733,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R (R Z4634 u56 56) u103 103),Z979,Z979⟩,⟨Z1762,(R Z5559 u103 103),Z1762,Z1762⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6164 u123 123),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4183,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1170,Z5104,Z1170,Z1170⟩,⟨Z1969,Z5652,Z1969,Z1969⟩,⟨(R u128 Z2868 128),(R (R Z6509 u92 92) u116 116),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z455,Z4384,Z455,Z455⟩,⟨(R Z1358 u122 122),(R Z5243 u56 56),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨Z2215,(R Z5745 u112 112),Z2215,Z2215⟩,⟨(R u128 Z3299 128),Z6848,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4520,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5465 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),(R Z5856 u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3570,(R Z7514 u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1057 29),Z4667,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1817 u103 103),(R Z5580 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2743,(R Z6252 u92 92),Z2743,Z2743⟩⟩,⟨⟨Z283,(R Z4224 u103 103),Z283,Z283⟩,⟨Z1199,Z5136,Z1199,Z1199⟩,⟨Z2030,(R Z5676 u56 56),Z2030,Z2030⟩,⟨(R u113 Z2939 113),(R Z6564 u123 123),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z505,Z4420,Z505,Z505⟩,⟨Z1400,(R (R Z5288 u56 56) u103 103),Z1400,Z1400⟩,⟨(R u45 Z2300 45),(R Z5782 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3337,(R Z6960 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z757 80),(R Z4539 u56 56),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1566 29),(R Z5494 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2500 49),Z5964,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3620,(R Z7634 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z4701 u112 112),Z1108,Z1108⟩,⟨(R u108 Z1846 108),Z5602,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2776,Z6371,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z308 8),Z4324,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u84 Z1245 84),(R (R Z5168 u56 56) u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2083,(R Z5703 u56 56),Z2083,Z2083⟩,⟨Z3018,(R (R Z6664 u116 116) u122 122),Z3018,Z3018⟩⟩,⟨⟨Z550,Z4444,Z550,Z550⟩,⟨(R u29 Z1472 29),Z5422,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2325 109),Z5805,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,Z7087,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4572 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1628 u64 64),(R Z5516 u112 112),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2519 113),Z6032,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3684,(R Z7680 u123 123),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4143,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,Z4732,Z1137,Z1137⟩,⟨Z1924,(R (R Z5627 u103 103) u112 112),Z1924,Z1924⟩,⟨Z2805,(R Z6444 u123 123),Z2805,Z2805⟩⟩,⟨⟨(R u8 Z363 8),(R Z4354 u56 56),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1310,Z5209,Z1310,Z1310⟩,⟨Z2146,Z5724,Z2146,Z2146⟩,⟨(R Z3182 u64 64),(R Z6768 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u12 Z579 12),Z4472,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1495 93),Z5442,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z5828 u56 56) u103 103) u112 112),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3498,Z7230,Z3498,Z3498⟩⟩,⟨⟨Z929,(R Z4606 u56 56),Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5536,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2574 u116 116) u122 122),Z6104,(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,⟨Z3737,Z7744,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1018 84),(R Z4643 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1782,(R Z5564 u103 103),Z1782,Z1782⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6188,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4195,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1178,(R Z5111 u56 56),Z1178,Z1178⟩,⟨Z1974,Z5656,Z1974,Z1974⟩,⟨(R u128 Z2875 128),(R Z6520 u92 92),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u12 Z471 12),Z4400,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1368,(R Z5254 u56 56),Z1368,Z1368⟩,⟨(R u108 Z2222 108),Z5752,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R Z6861 u123 123),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4524 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),Z5475,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5864 u56 56) u112 112),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3585,Z7542,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R Z4673 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,Z5587,Z1822,Z1822⟩,⟨Z2754,Z6264,Z2754,Z2754⟩⟩,⟨⟨Z293,(R Z4235 u112 112),Z293,Z293⟩,⟨(R u8 Z1204 8),(R Z5143 u112 112),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2037 8),(R (R Z5683 u56 56) u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2963,(R Z6580 u116 116),Z2963,Z2963⟩⟩,⟨⟨(R Z509 u76 76),Z4424,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1410 u92 92) u123 123),Z5297,(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u45 Z2305 45),(R Z5789 u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3366,(R Z6976 u116 116),Z3366,Z3366⟩⟩,⟨⟨(R u80 Z806 80),Z4548,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1580 93),(R (R Z5499 u56 56) u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R Z5988 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3641,(R Z7639 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1116,(R Z4705 u112 112),Z1116,Z1116⟩,⟨(R u108 Z1853 108),Z5607,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2780,(R Z6392 u122 122),Z2780,Z2780⟩⟩,⟨⟨Z340,Z4328,Z340,Z340⟩,⟨(R u29 Z1260 29),Z5176,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2096 45),Z5710,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z3023 u60 60),(R Z6681 u123 123),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z556,(R Z4451 u112 112),Z556,Z556⟩,⟨(R u29 Z1476 29),(R Z5426 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2330 45),(R Z5810 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,(R Z7112 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z901,Z4588,Z901,Z901⟩,⟨(R (R Z1632 u16 16) u64 64),Z5521,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6052,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3704,(R Z7697 u92 92),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1143,(R Z5069 u56 56),Z1143,Z1143⟩,⟨Z1940,(R Z5633 u112 112),Z1940,Z1940⟩,⟨(R Z2810 u56 56),Z6456,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u8 Z372 8),Z4363,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1322,(R Z5218 u56 56),Z1322,Z1322⟩,⟨(R Z2158 u44 44),(R (R Z5728 u56 56) u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3232 u64 64),(R Z6818 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4495 u112 112),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1500,(R Z5449 u112 112),Z1500,Z1500⟩,⟨(R Z2381 u112 112),(R (R Z5834 u56 56) u103 103),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3506,(R Z7266 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z954,Z4616,Z954,Z954⟩,⟨Z1733,Z5541,Z1733,Z1733⟩,⟨(R u49 Z2578 49),Z6124,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3760,(R Z7770 u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R Z4648 u103 103),(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨Z1789,Z5570,Z1789,Z1789⟩,⟨(R u113 Z2708 113),Z6200,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z256,Z4207,Z256,Z256⟩,⟨Z1186,Z5118,Z1186,Z1186⟩,⟨Z1984,Z5661,Z1984,Z1984⟩,⟨Z2882,Z6536,Z2882,Z2882⟩⟩,⟨⟨(R u12 Z475 12),(R Z4404 u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1375,(R Z5264 u56 56),Z1375,Z1375⟩,⟨(R u108 Z2270 108),(R (R Z5764 u56 56) u103 103),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3321,Z6893,Z3321,Z3321⟩⟩,⟨⟨Z715,Z4529,Z715,Z715⟩,⟨(R u93 Z1536 93),(R Z5482 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5878,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3595,(R Z7567 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R Z4680 u56 56),Z1095,Z1095⟩,⟨Z1830,(R Z5593 u112 112),Z1830,Z1830⟩,⟨Z2764,Z6280,Z2764,Z2764⟩⟩,⟨⟨(R Z297 u72 72),Z4247,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u84 Z1228 84),Z5156,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u8 Z2048 8),Z5691,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2968 u60 60),(R Z6596 u123 123),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z515 12),Z4428,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u12 Z1416 12),(R Z5305 u112 112),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2315 109),(R Z5794 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3397,(R Z7010 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),Z4552,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1590 93),(R Z5505 u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z5996,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3656,(R Z7646 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1121,(R Z4714 u56 56),Z1121,Z1121⟩,⟨(R Z1867 u116 116),Z5616,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2784,Z6416,Z2784,Z2784⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4338 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z5182,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z5715,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6696 u123 123),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4456 u56 56),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1485 93),Z5431,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R (R Z5818 u103 103) u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,(R Z7149 u122 122),Z3463,Z3463⟩⟩,⟨⟨(R u84 Z920 84),Z4596,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5527 u112 112),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2528 49),Z6061,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3710,(R (R Z7709 u92 92) u122 122),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4160 u103 103),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1147,Z5091,Z1147,Z1147⟩,⟨Z1948,(R Z5639 u56 56),Z1948,Z1948⟩,⟨Z2828,Z6476,Z2828,Z2828⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4369,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1329,Z5224,Z1329,Z1329⟩,⟨Z2180,(R Z5734 u56 56),Z2180,Z2180⟩,⟨(R u128 Z3245 128),(R Z6823 u116 116),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4499 u56 56),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1504 29),Z5455,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2385 45),(R (R Z5843 u56 56) u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3533,(R Z7332 u92 92),Z3533,Z3533⟩⟩,⟨⟨(R Z960 u20 20),(R Z4623 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1749,Z5549,Z1749,Z1749⟩,⟨(R u49 Z2588 49),Z6132,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3764,(R (R Z7805 u116 116) u122 122),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R (R Z7835 u116 116) u123 123),(R u1 Z18 1)⟩,⟨(R u84 Z970 84),(R (R Z4630 u103 103) u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1759,(R Z5555 u56 56),Z1759,Z1759⟩,⟨(R u113 Z2614 113),Z6152,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4172 u112 112),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1161,Z5101,Z1161,Z1161⟩,⟨Z1963,(R Z5646 u112 112),Z1963,Z1963⟩,⟨(R Z2837 u103 103),(R Z6500 u92 92),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4378,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1355 u92 92) u122 122),Z5235,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨Z2209,Z5741,Z2209,Z2209⟩,⟨(R u128 Z3294 128),Z6839,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4512,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5460 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2396 45),Z5852,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3551,(R Z7390 u123 123),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3845,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R Z4658 u56 56),Z1042,Z1042⟩,⟨(R Z1813 u103 103),Z5576,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2731,(R Z6228 u123 123),Z2731,Z2731⟩⟩,⟨⟨Z267,Z4216,Z267,Z267⟩,⟨Z1196,Z5131,Z1196,Z1196⟩,⟨Z2001,(R Z5672 u103 103),Z2001,Z2001⟩,⟨(R u49 Z2901 49),Z6552,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z502,Z4416,Z502,Z502⟩,⟨Z1383,(R Z5281 u56 56),Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R Z5775 u56 56),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3331,Z6947,Z3331,Z3331⟩⟩,⟨⟨(R Z748 u16 16),(R Z4536 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5489 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),(R Z5942 u122 122),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3617,Z7607,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1102,(R (R Z4694 u56 56) u112 112),Z1102,Z1102⟩,⟨(R Z1843 u44 44),Z5599,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2773,(R Z6360 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z305 8),Z4319,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1236,Z5164,Z1236,Z1236⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z5698 u56 56) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z3012,(R Z6624 u123 123),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z520 12),(R Z4438 u103 103),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1469 29),Z5418,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z5800,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3433,Z7045,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4564,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1595 93),(R Z5513 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2516 113),Z6016,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3677,Z7663,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,(R Z4719 u56 56),Z1131,Z1131⟩,⟨(R u109 Z1906 109),(R Z5621 u56 56),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2802,Z6432,Z2802,Z2802⟩⟩,⟨⟨(R u8 Z357 8),(R Z4350 u112 112),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1304,(R Z5189 u56 56),Z1304,Z1304⟩,⟨Z2136,(R Z5720 u112 112),Z2136,Z2136⟩,⟨Z3158,Z6736,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z567 12),Z4469,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),(R Z5438 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),(R (R Z5824 u56 56) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3489,(R Z7182 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u84 Z925 84),(R Z4603 u112 112),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5533,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6084,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3724,(R Z7735 u116 116),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R (R Z4635 u56 56) u103 103),Z980,Z980⟩,⟨Z1763,(R Z5560 u103 103),Z1763,Z1763⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6172,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4184,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1172,Z5106,Z1172,Z1172⟩,⟨Z1971,Z5653,Z1971,Z1971⟩,⟨Z2869,(R (R Z6512 u92 92) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z459,Z4386,Z459,Z459⟩,⟨(R (R Z1359 u92 92) u122 122),Z5246,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u108 Z2217 108),(R Z5746 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z6850 u116 116),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4521 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5469 u56 56),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),(R Z5858 u56 56),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3572,Z7523,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3850,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z4668,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,(R Z5582 u56 56),Z1818,Z1818⟩,⟨Z2751,Z6253,Z2751,Z2751⟩⟩,⟨⟨Z290,Z4227,Z290,Z290⟩,⟨Z1200,Z5139,Z1200,Z1200⟩,⟨Z2032,Z5678,Z2032,Z2032⟩,⟨(R (R Z2942 u122 122) u123 123),Z6569,(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨(R Z506 u76 76),Z4421,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1407 u92 92),(R Z5291 u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2301 45),(R Z5784 u56 56),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3339,Z6963,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z758 80),(R Z4540 u56 56),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1567 29),(R Z5495 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2502 49),Z5968,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3633,(R Z7635 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,⟨Z1111,(R Z4702 u112 112),Z1111,Z1111⟩,⟨Z1848,(R Z5603 u112 112),Z1848,Z1848⟩,⟨Z2777,(R Z6380 u116 116),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z309 8),Z4325,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1251 u72 72),(R Z5170 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u45 Z2084 45),(R Z5704 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3020 u60 60),(R (R Z6668 u116 116) u123 123),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z551,Z4447,Z551,Z551⟩,⟨(R u29 Z1473 29),(R Z5423 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z5806,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,Z7099,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4576 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5517 u56 56),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6036,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3688,(R Z7683 u123 123),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4144,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z5060,Z1139,Z1139⟩,⟨Z1934,(R (R Z5628 u56 56) u103 103),Z1934,Z1934⟩,⟨Z2806,(R Z6449 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u8 Z365 8),(R Z4355 u56 56),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1315,Z5210,Z1315,Z1315⟩,⟨Z2154,(R Z5725 u103 103),Z2154,Z2154⟩,⟨Z3183,Z6771,Z3183,Z3183⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4475,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1496 93),Z5443,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),(R (R Z5830 u103 103) u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3500,(R Z7235 u122 122),Z3500,Z3500⟩⟩,⟨⟨Z934,(R Z4607 u56 56),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5537 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z6108,Z2575,Z2575⟩,⟨Z3756,(R Z7745 u122 122),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1021 84),(R Z4644 u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1784,(R Z5565 u103 103),Z1784,Z1784⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6192 u92 92),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z244,Z4198,Z244,Z244⟩,⟨Z1180,Z5113,Z1180,Z1180⟩,⟨Z1975,Z5657,Z1975,Z1975⟩,⟨Z2876,(R (R Z6524 u92 92) u122 122),Z2876,Z2876⟩⟩,⟨⟨(R u12 Z472 12),(R Z4401 u112 112),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1369,Z5256,Z1369,Z1369⟩,⟨(R u108 Z2224 108),(R Z5753 u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u128 (R Z3314 u112 112) 128),(R Z6876 u123 123),(R u128 (R Z3314 u112 112) 128),(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨(R u80 Z710 80),Z4525,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1533 93),(R Z5477 u56 56),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5865 u56 56) u112 112),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3589,(R Z7543 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3855,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R Z4675 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,Z5589,Z1824,Z1824⟩,⟨(R Z2755 u56 56),(R Z6269 u116 116),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4239 u56 56),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u8 Z1209 8),Z5146,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2039 8),(R Z5686 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2964,Z6584,Z2964,Z2964⟩⟩,⟨⟨(R Z511 u76 76),Z4425,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1411 u92 92) u123 123),(R Z5299 u56 56),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u45 Z2312 45),(R Z5790 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3370,(R Z6984 u92 92),Z3370,Z3370⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4549,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1581 93),(R Z5501 u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z5989,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3642,(R (R Z7641 u92 92) u123 123),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1117,(R Z4706 u112 112),Z1117,Z1117⟩,⟨(R u108 Z1855 108),(R Z5609 u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2781,Z6404,Z2781,Z2781⟩⟩,⟨⟨Z343,Z4332,Z343,Z343⟩,⟨(R u29 Z1261 29),Z5177,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2107,Z5711,Z2107,Z2107⟩,⟨(R Z3024 u60 60),(R Z6682 u123 123),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z557,(R Z4452 u112 112),Z557,Z557⟩,⟨(R u29 Z1477 29),(R Z5427 u56 56),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R Z5812 u56 56),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,(R Z7120 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R Z904 u20 20),(R Z4590 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u80 Z1640 80),Z5522,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2525 49),Z6056,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3706,(R (R Z7706 u92 92) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1144,Z5071,Z1144,Z1144⟩,⟨Z1943,(R Z5634 u56 56),Z1943,Z1943⟩,⟨Z2817,Z6460,Z2817,Z2817⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4364,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1323,Z5221,Z1323,Z1323⟩,⟨(R Z2159 u44 44),(R Z5730 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3233 u64 64),Z6819,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4496 u112 112),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1501 29),(R Z5450 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R Z5837 u103 103),Z2382,Z2382⟩,⟨Z3527,(R Z7285 u123 123),Z3527,Z3527⟩⟩,⟨⟨(R Z957 u20 20),Z4619,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1735,(R Z5543 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2579 49),(R Z6125 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3761,Z7771,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1038 84) u116 116),Z4651,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1791,Z5571,Z1791,Z1791⟩,⟨(R u113 Z2713 113),(R Z6212 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z259 8),Z4210,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1187,(R Z5123 u56 56),Z1187,Z1187⟩,⟨Z1987,Z5662,Z1987,Z1987⟩,⟨(R u128 Z2886 128),Z6537,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z478,(R Z4405 u56 56),Z478,Z478⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z5766 u103 103),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3325,(R Z6895 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z722,Z4531,Z722,Z722⟩,⟨Z1553,(R (R Z5483 u103 103) u112 112),Z1553,Z1553⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5886,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3613,Z7570,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1096,Z4687,Z1096,Z1096⟩,⟨Z1831,(R Z5594 u56 56),Z1831,Z1831⟩,⟨Z2768,(R Z6284 u122 122),Z2768,Z2768⟩⟩,⟨⟨(R Z299 u72 72),Z4251,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1229,Z5159,Z1229,Z1229⟩,⟨(R Z2051 u56 56),Z5692,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R Z2969 u60 60),(R Z6605 u116 116),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u12 Z516 12),Z4431,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u12 Z1419 12),(R Z5306 u112 112),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2316 109),(R Z5795 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3399,Z7011,Z3399,Z3399⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),Z4556,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1591 93),Z5508,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z5997,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3665,Z7652,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3946,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1124,(R Z4715 u56 56),Z1124,Z1124⟩,⟨(R u45 Z1873 45),(R Z5617 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2785,Z6417,Z2785,Z2785⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4340 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5183 u56 56) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5716,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6704 u122 122) u123 123),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z561 u76 76),Z4463,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1486 93),Z5432,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R (R Z5819 u56 56) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3464,(R Z7150 u123 123),Z3464,Z3464⟩⟩,⟨⟨(R u84 Z921 84),Z4597,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1659,(R Z5528 u56 56),Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z6065,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3716,(R (R Z7710 u92 92) u123 123),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4163,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1148,Z5093,Z1148,Z1148⟩,⟨Z1949,Z5641,Z1949,Z1949⟩,⟨Z2831,Z6480,Z2831,Z2831⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4371,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1330,Z5226,Z1330,Z1330⟩,⟨(R Z2187 u122 122),Z5736,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u128 Z3246 128),(R Z6829 u92 92),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4500 u56 56),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5456 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),(R Z5845 u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3536,Z7334,Z3536,Z3536⟩⟩,⟨⟨Z962,(R Z4624 u103 103),Z962,Z962⟩,⟨Z1750,(R Z5551 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2589 49),Z6136,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3765,(R (R Z7806 u116 116) u123 123),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R Z7844 u123 123),(R u65 Z19 65)⟩,⟨(R u84 Z971 84),(R (R Z4631 u103 103) u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1760,Z5557,Z1760,Z1760⟩,⟨(R u113 Z2617 113),Z6154,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,(R Z4175 u56 56),Z194,Z194⟩,⟨Z1167,Z5102,Z1167,Z1167⟩,⟨Z1965,(R Z5648 u56 56),Z1965,Z1965⟩,⟨(R Z2838 u103 103),(R Z6501 u92 92),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4379,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1356 u92 92) u122 122),Z5238,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R Z2211 u44 44),Z5742,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z6840,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z671,Z4515,Z671,Z671⟩,⟨(R u29 Z1510 29),Z5462,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2397 45),(R (R Z5853 u56 56) u112 112),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3564,Z7493,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R Z4659 u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1814 u103 103),(R (R Z5577 u56 56) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2734,Z6244,Z2734,Z2734⟩⟩,⟨⟨Z281,Z4219,Z281,Z281⟩,⟨Z1197,Z5132,Z1197,Z1197⟩,⟨Z2002,Z5674,Z2002,Z2002⟩,⟨(R u49 Z2907 49),Z6556,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z503,Z4418,Z503,Z503⟩,⟨Z1384,Z5283,Z1384,Z1384⟩,⟨(R u45 Z2298 45),(R (R Z5779 u56 56) u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R Z6948 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z755 80),(R Z4537 u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1564 29),(R Z5490 u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),Z5956,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3618,(R Z7625 u123 123),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R (R Z4695 u56 56) u112 112),Z1105,Z1105⟩,⟨(R Z1844 u44 44),(R Z5600 u103 103),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2774,Z6364,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z306 8),Z4320,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u84 Z1238 84),(R Z5166 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5700 u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z3016,(R Z6656 u116 116),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z522 12),(R Z4439 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1470 29),Z5419,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R Z5802 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,(R Z7057 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4567,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5514,Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R Z6020 u122 122),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3680,(R Z7664 u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4136,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1133,(R Z4720 u56 56),Z1133,Z1133⟩,⟨(R u109 Z1917 109),Z5623,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2803,Z6436,Z2803,Z2803⟩⟩,⟨⟨(R u8 Z359 8),(R Z4351 u112 112),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1307,Z5192,Z1307,Z1307⟩,⟨Z2144,(R Z5721 u56 56),Z2144,Z2144⟩,⟨(R Z3180 u64 64),Z6740,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z568 12),Z4470,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1493 93),(R Z5439 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),(R Z5826 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3493,Z7207,Z3493,Z3493⟩⟩,⟨⟨Z926,(R Z4604 u112 112),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6088,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3733,(R Z7742 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,(R (R Z4636 u56 56) u103 103),Z988,Z988⟩,⟨Z1765,(R (R Z5561 u103 103) u112 112),Z1765,Z1765⟩,⟨(R (R Z2651 u20 20) u56 56),Z6180,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4187,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1173,Z5109,Z1173,Z1173⟩,⟨Z1972,Z5654,Z1972,Z1972⟩,⟨Z2870,(R Z6516 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R u12 Z462 12),(R Z4390 u103 103),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1360,Z5247,Z1360,Z1360⟩,⟨(R u108 Z2219 108),(R Z5748 u56 56),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z6857 u116 116),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4522 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1530 93),Z5471,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2424 109),(R Z5859 u56 56),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3575,Z7531,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3852,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z4669,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,(R Z5583 u56 56),Z1819,Z1819⟩,⟨Z2752,Z6256,Z2752,Z2752⟩⟩,⟨⟨Z291,Z4231,Z291,Z291⟩,⟨Z1201,(R Z5140 u103 103),Z1201,Z1201⟩,⟨(R u8 Z2034 8),Z5679,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2952,Z6572,Z2952,Z2952⟩⟩,⟨⟨(R Z507 u76 76),Z4422,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1408 u92 92) u123 123),(R Z5294 u56 56),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u45 Z2302 45),(R Z5785 u56 56),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3341,(R Z6971 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z759 80),Z4546,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1568 29),Z5497,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z5976,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3635,(R (R Z7637 u92 92) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨Z1112,(R Z4703 u112 112),Z1112,Z1112⟩,⟨(R u108 Z1849 108),(R Z5604 u56 56),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2778,Z6384,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z310 8),Z4326,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1254,(R Z5171 u103 103),Z1254,Z1254⟩,⟨(R u45 Z2090 45),Z5707,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z3021 u60 60),Z6676,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z554,(R Z4449 u112 112),Z554,Z554⟩,⟨(R u29 Z1474 29),Z5424,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R (R Z5807 u56 56) u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,(R Z7107 u92 92),Z3454,Z3454⟩⟩,⟨⟨Z883,Z4583,Z883,Z883⟩,⟨(R (R Z1630 u16 16) u64 64),Z5519,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2522,Z6040,Z2522,Z2522⟩,⟨Z3690,(R Z7688 u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4146,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z5064,Z1140,Z1140⟩,⟨Z1936,(R Z5630 u103 103),Z1936,Z1936⟩,⟨Z2807,(R Z6451 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u8 Z366 8),(R Z4356 u56 56),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1316,Z5211,Z1316,Z1316⟩,⟨Z2156,(R Z5726 u103 103),Z2156,Z2156⟩,⟨(R Z3209 u122 122),Z6798,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4487,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1497 93),Z5445,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),(R (R Z5831 u103 103) u112 112),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3503,(R Z7240 u92 92),Z3503,Z3503⟩⟩,⟨⟨Z936,(R Z4608 u56 56),Z936,Z936⟩,⟨Z1712,(R Z5538 u56 56),Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z6116,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3758,(R Z7746 u123 123),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1027 84),(R Z4646 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1786,(R Z5567 u112 112),Z1786,Z1786⟩,⟨(R u49 Z2682 49),Z6193,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,Z4200,Z247,Z247⟩,⟨Z1181,Z5114,Z1181,Z1181⟩,⟨Z1976,(R Z5658 u112 112),Z1976,Z1976⟩,⟨(R u128 Z2880 128),(R (R Z6528 u92 92) u123 123),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u12 Z473 12),(R Z4402 u112 112),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1370,Z5259,Z1370,Z1370⟩,⟨Z2230,(R Z5757 u56 56),Z2230,Z2230⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z711 80),Z4527,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1534 93),Z5479,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5868 u112 112),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3591,(R Z7544 u123 123),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3856,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),(R Z4676 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1825,(R Z5590 u103 103),Z1825,Z1825⟩,⟨(R Z2757 u56 56),(R Z6272 u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4240 u56 56),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u8 Z1215 8),Z5147,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2041,(R Z5688 u112 112),Z2041,Z2041⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨Z512,Z4426,Z512,Z512⟩,⟨(R Z1412 u123 123),Z5301,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u109 Z2313 109),(R (R Z5791 u103 103) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,(R (R Z6986 u92 92) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z4550,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1582 93),(R Z5502 u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z5992,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3644,Z7643,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1118,(R Z4707 u112 112),Z1118,Z1118⟩,⟨(R u108 Z1859 108),(R Z5612 u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2782,(R Z6408 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R Z347 u72 72),Z4333,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1266 29),(R Z5178 u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2110 109),(R Z5712 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3105,(R Z6683 u123 123),Z3105,Z3105⟩⟩,⟨⟨Z558,(R Z4454 u56 56),Z558,Z558⟩,⟨(R u29 Z1483 29),Z5429,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),(R Z5813 u56 56),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,(R (R Z7122 u92 92) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R Z906 u20 20),(R Z4592 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5523,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2526 49),(R Z6057 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3707,(R Z7707 u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z139,Z4152,Z139,Z139⟩,⟨Z1145,Z5089,Z1145,Z1145⟩,⟨Z1945,Z5636,Z1945,Z1945⟩,⟨Z2820,Z6464,Z2820,Z2820⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4367,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1327,Z5222,Z1327,Z1327⟩,⟨Z2171,(R Z5731 u103 103),Z2171,Z2171⟩,⟨(R Z3234 u64 64),Z6820,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4497 u56 56),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z5452,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R Z5838 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3528,Z7308,Z3528,Z3528⟩⟩,⟨⟨(R Z958 u20 20),Z4620,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1736,(R Z5546 u112 112),Z1736,Z1736⟩,⟨(R u49 Z2586 49),(R Z6128 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3762,(R Z7789 u123 123),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R Z4653 u112 112),(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨Z1799,(R Z5572 u112 112),Z1799,Z1799⟩,⟨(R u113 Z2714 113),Z6216,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4211,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1190,Z5128,Z1190,Z1190⟩,⟨Z1996,(R Z5667 u112 112),Z1996,Z1996⟩,⟨(R Z2889 u116 116),Z6538,(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z491,(R Z4406 u56 56),Z491,Z491⟩,⟨Z1380,Z5267,Z1380,Z1380⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z5767 u103 103),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3326,Z6905,Z3326,Z3326⟩⟩,⟨⟨Z724,Z4532,Z724,Z724⟩,⟨(R u29 Z1554 29),(R (R Z5484 u56 56) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z5890,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3614,(R Z7579 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,Z4688,Z1098,Z1098⟩,⟨Z1834,Z5596,Z1834,Z1834⟩,⟨Z2769,(R Z6288 u123 123),Z2769,Z2769⟩⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨Z1231,(R Z5160 u112 112),Z1231,Z1231⟩,⟨Z2068,(R Z5694 u56 56),Z2068,Z2068⟩,⟨(R Z2970 u60 60),(R Z6608 u116 116),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z517 12),Z4433,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u12 Z1425 12),(R Z5308 u56 56),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2317 109),Z5796,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3401,Z7012,Z3401,Z3401⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4558 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),Z5509,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z6000,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3671,(R Z7654 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3958 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1125,(R Z4716 u56 56),Z1125,Z1125⟩,⟨(R u45 Z1886 45),Z5618,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2786,Z6420,Z2786,Z2786⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4343,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R Z5185 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R Z5717 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6713,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z562 u76 76),Z4464,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1488 93),Z5433,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),(R Z5821 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3465,(R Z7165 u123 123),Z3465,Z3465⟩⟩,⟨⟨(R u84 Z922 84),Z4599,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5530,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6068,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3718,(R (R Z7718 u92 92) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4164,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1154,(R Z5097 u112 112),Z1154,Z1154⟩,⟨Z1954,Z5642,Z1954,Z1954⟩,⟨(R Z2834 u103 103),(R Z6484 u122 122),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u1 Z415 1),Z4372,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R Z5231 u56 56),Z1341,Z1341⟩,⟨Z2189,Z5737,Z2189,Z2189⟩,⟨(R Z3263 u123 123),(R Z6830 u92 92),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4507,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z5457,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2393 45),(R Z5846 u112 112),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3540,Z7335,Z3540,Z3540⟩⟩,⟨⟨(R u84 Z967 84),(R Z4627 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1752,Z5552,Z1752,Z1752⟩,⟨(R u49 Z2590 49),Z6137,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3767,Z7808,Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32434 ok32434)
