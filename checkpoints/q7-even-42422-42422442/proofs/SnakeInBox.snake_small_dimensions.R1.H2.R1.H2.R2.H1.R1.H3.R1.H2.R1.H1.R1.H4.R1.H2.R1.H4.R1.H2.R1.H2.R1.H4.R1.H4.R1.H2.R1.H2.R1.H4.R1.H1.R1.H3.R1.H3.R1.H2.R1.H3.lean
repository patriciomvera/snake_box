import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s34555 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391803) (lf 101165002522644) (lf 286725)) (node (lf 8929043885775664726162) (lf 9150341752166807830558) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 7527091336166825705524) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718383) (lf 90170356006948) (lf 17114718383) (lf 17114718383))) (node (node (lf 25840603750407) (lf 3408241) (lf 882795692287361060) (lf 25840603750407)) (node (lf 499763) (lf 136350046027806) (lf 499763) (lf 499763)) (node (lf 794717) (lf 123157516910646) (lf 794717) (lf 794717)) (node (lf 69826975260727) (lf 129752774836304) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 999903581552459926) (lf 1008898686447255592) (lf 140753327554668) (lf 999903581552459926)) (node (lf 175926223028284) (lf 9371909852132142661672) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852630117) (lf 9371954905720602493000) (lf 7852630117) (lf 7852630117)) (node (lf 1024123) (lf 1062939679260966920) (lf 1024123) (lf 1024123))) (node (node (lf 128105521160357) (lf 1116998268757762112) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166948361) (lf 8855446056262632734764) (lf 48933166948361) (lf 48933166948361)) (node (lf 9150666052578913616040) (lf 137999849668616) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3219847) (lf 127555697704972) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3342661) (lf 8560262109091584475156) (lf 1335435)) (node (lf 134702591025301) (lf 7379481342685233922078) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 9298059832039456702516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248952559) (lf 137999850012710) (lf 17248952559) (lf 17248952559))) (node (node (lf 172037) (lf 3187075) (lf 9076861023945032040484) (lf 172037)) (node (lf 2056383) (lf 7084324435803647606824) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 9372080996614564446262) (lf 1843423) (lf 1843423)) (node (lf 140204310421719) (lf 1130533264412213352) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 55528357437477) (lf 1008900885470511148) (lf 1153049061109858372) (lf 55528357437477)) (node (lf 614467) (lf 9150368781461153497132) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 8855446073854818779212) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 139104664527037) (lf 17181376520) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11068316684945203691532) (lf 1008918477656555596) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127557845983428) (lf 7379517380278345973806) (lf 127557845983428) (lf 127557845983428)) (node (lf 68727060930605) (lf 138004682096648) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178765) (lf 140753326931980) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 1153012774138593302) (lf 13221798021)) (node (lf 11437512784544503480342) (lf 9297969747952281223198) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136904298930391) (lf 9150548929844295155764) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727597867123) (lf 118759605100632) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 100615985488019) (lf 774708756708950046) (lf 140748629082150) (lf 100615985488019)) (node (lf 499757) (lf 7896026211044618059816) (lf 499757) (lf 499757)) (node (lf 17248821471) (lf 123158187999296) (lf 17248821471) (lf 17248821471)) (node (lf 66528440295513) (lf 140754334679156) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8412526037914533249156) (lf 1144009973803499566) (lf 140753058463824) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 9371765739143089799212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 136354475212896) (lf 16577847527) (lf 16577847527)) (node (lf 9445881521099734106334) (lf 135247849717768) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11142328850567594852366) (lf 16107462768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344237589254090412032012) (lf 9371810776238875213870) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 137999849668622) (lf 139104396091597) (lf 139104396091597)) (node (lf 3522845) (lf 17180524558) (lf 3522845) (lf 3522845)))) (node (node (node (lf 108862792450183) (lf 3162467) (lf 1153040261929697302) (lf 108862792450183)) (node (lf 9076653869361651826838) (lf 7527172388865490616350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 7527172402059630149686) (lf 1810635) (lf 1810635)) (node (lf 139104664461493) (lf 1130531062973005892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 153937533648916) (lf 1080953531370700830) (lf 140750777417798) (lf 153937533648916)) (node (lf 8523341879) (lf 9371846801737359360040) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 9372062987713613070400) (lf 1925349) (lf 1925349)) (node (lf 141303956283609) (lf 747678904554258440) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 8486322021408760414342) (lf 1008906383028650038) (lf 1153052362060709992) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 112161729380396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 9372081014206750490710) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304224751841) (lf 747678904554258444) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 16174653609) (lf 1144031961552699459) (lf 16174653609) (lf 16174653609)) (node (lf 130856783528134) (lf 136351119769646) (lf 130856783528134) (lf 130856783528134)) (node (lf 69826438291503) (lf 138001058545686) (lf 69826438291503) (lf 69826438291503)) (node (lf 3326247) (lf 8707538824106122330132) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 1071957876316946452) (lf 155659)) (node (lf 11363464594523139899412) (lf 7084324430306089467934) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103366625961301253300994070) (lf 7527136372163099492404) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129856946257) (lf 1062939682415673380) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1215997190170861578) (lf 3195253) (lf 972867685371740196) (lf 1215997190170861578)) (node (lf 516139) (lf 8855401012569777553438) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 139650191573046) (lf 15101305037) (lf 15101305037)) (node (lf 65427854778423) (lf 138005219033168) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 15033958558) (lf 783720904101576748) (lf 891820483728162884) (lf 15033958558)) (node (lf 21475369020) (lf 9298239969427482083368) (lf 21475369020) (lf 21475369020)) (node (lf 7852564517) (lf 9372062992111659581512) (lf 7852564517) (lf 7852564517)) (node (lf 2056435) (lf 972868784883023880) (lf 2056435) (lf 2056435))) (node (node (lf 3154485291) (lf 13422362659) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 9298239971626505338924) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 138001863180296) (lf 15906726091) (lf 15906726091)) (node (lf 3416479) (lf 140750642249740) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3293511) (lf 8707908119275567382548) (lf 872488965)) (node (lf 9002857885867424759956) (lf 8264925058224903012382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 8265060178308352278580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248952553) (lf 1130531060959739942) (lf 17248952553) (lf 17248952553))) (node (node (lf 12080816274) (lf 3416479) (lf 1153056755543883812) (lf 12080816274)) (node (lf 1400987) (lf 8855211866882985787432) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 8855337980866691924032) (lf 14967038111) (lf 14967038111)) (node (lf 140204310323383) (lf 140754334580840) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274414894044227608610) (lf 1135001675037114412) (lf 1044943972181082182) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 7379508371979579588652) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 9150666036628746534988) (lf 7047274567) (lf 7047274567)) (node (lf 9445872513899808129212) (lf 1044942872669356040) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11068532865973856010252) (lf 1117004868713644108) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13758980235) (lf 8264961095818015064110) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 138005219033096) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211535) (lf 1062930883167813646) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 140749837615126) (lf 1543577607)) (node (lf 135802102669491) (lf 8264961087021922041886) (lf 135802102669491) (lf 135802102669491)) (node (lf 136354476007638) (lf 9371954894725486215220) (lf 136354476007638) (lf 136354476007638)) (node (lf 13724936103172250681444) (lf 129754721378412) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 118209782210711) (lf 810734798842003486) (lf 8707908129171172032550) (lf 118209782210711)) (node (lf 16980123837) (lf 105564391079976) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942040) (lf 139650862661696) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1693419988130267224) (lf 82464848576520) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 56628003282983) (lf 12080930868) (lf 8707908156658962727000) (lf 56628003282983)) (node (lf 56630687899719) (lf 7896071249239915102252) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781927) (lf 138554572243056) (lf 16577781927) (lf 16577781927)) (node (lf 9408965512754617893054) (lf 1071975465952673800) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 16040452263) (lf 16912769148) (lf 16040452263) (lf 16040452263)) (node (lf 1062970472097464516) (lf 9298059828740921819182) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307497500845) (lf 17180876814) (lf 130307497500845) (lf 130307497500845)) (node (lf 3490079) (lf 140753058463758) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899282953) (lf 3342691) (lf 9076861016248450646038) (lf 4899282953)) (node (lf 136901614297269) (lf 9150485867354883948574) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827019) (lf 8855337975369133785142) (lf 1827019) (lf 1827019)) (node (lf 1117027414004498612) (lf 1130537660042870852) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1269907) (lf 1134996726899245086) (lf 130854232637520) (lf 1269907)) (node (lf 12953575607) (lf 9150503887250951602216) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 8855355999663247949896) (lf 1990887) (lf 1990887)) (node (lf 136905641107641) (lf 1062930883167813640) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 57727112241189) (lf 1144014371850010678) (lf 1153052362329145452) (lf 57727112241189)) (node (lf 57729259987013) (lf 9371864818334892130348) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 9298276037806919712880) (lf 132506789388489) (lf 132506789388489)) (node (lf 141304224555201) (lf 140747420631052) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1581225) (lf 1135039058432458864) (lf 1581225) (lf 1581225)) (node (lf 62128917192777) (lf 9298122879135705120814) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 1044920335768289302) (lf 16175194347) (lf 16175194347)) (node (lf 3457325) (lf 738671708118220820) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 8560172037099036901396) (lf 1204357)) (node (lf 101716973740181) (lf 7895981169550786134046) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 9150449850652492824628) (lf 122610110881991) (lf 122610110881991)) (node (lf 1657386792662171728) (lf 1130537657895387172) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3422724115) (lf 3252619) (lf 1098968476817162276) (lf 3422724115)) (node (lf 1564861) (lf 9371954882630858309662) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 9298122883533751631926) (lf 1826911) (lf 1826911)) (node (lf 136905775538391) (lf 1130531064315183192) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 352291) (lf 819749694678155308) (lf 972885277557784644) (lf 352291)) (node (lf 1581245) (lf 6715398563727063498796) (lf 1581245) (lf 1581245)) (node (lf 15638241477) (lf 131955086458956) (lf 15638241477) (lf 15638241477)) (node (lf 14020088513050675216444) (lf 140748628738056) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11611234443) (lf 963880284506996808) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 9372080991117006307372) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 16844980232) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 17180524556) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 9076861015148939018260) (lf 1409392645)) (node (lf 1499191) (lf 9371729702649489375262) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 9371864822732938641460) (lf 6510288983) (lf 6510288983)) (node (lf 7986896947) (lf 1130534359494672422) (lf 7986896947) (lf 7986896947))) (node (node (lf 1237015) (lf 3359103) (lf 1044936279760633894) (lf 1237015)) (node (lf 1548349) (lf 8264925063722461151272) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 112163071557696) (lf 1843297) (lf 1843297)) (node (lf 9372063017957968363702) (lf 1108015261108060268) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 99517413531813) (lf 819750800632234030) (lf 8781623065464292442182) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 9297969755648862617644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 9372062994310682837068) (lf 7449927719) (lf 7449927719)) (node (lf 14093884496544902529086) (lf 972886377069330440) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15906218149) (lf 14362001443) (lf 15906218149) (lf 15906218149)) (node (lf 44535388921869) (lf 9371765740242601426990) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057873101) (lf 16845832204) (lf 132507057873101) (lf 132507057873101)) (node (lf 3408153) (lf 90165322481678) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 7969885235038023893014) (lf 2617368583)) (node (lf 101717107859607) (lf 7379562407478526738462) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 7527136373262611120182) (lf 778333) (lf 778333)) (node (lf 13724936101522781798452) (lf 138005085356148) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 963870385950048390) (lf 918821190502735902) (lf 1153052357631524902) (lf 963870385950048390)) (node (lf 1135012671898681516) (lf 9150449844055423057960) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 827427) (lf 9298122889031309770816) (lf 827427) (lf 827427)) (node (lf 136905775554745) (lf 118753161478152) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88859811084653856798556166) (lf 1144013269854871604) (lf 9076861052532334362712) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 9298023798844391161900) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 139654889193596) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304359002305) (lf 140753058463752) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12953444525) (lf 17046683715) (lf 12953444525) (lf 12953444525)) (node (lf 1062970472097464516) (lf 8265060175009817395246) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855504637150434525356) (lf 101165472841748) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3227941) (lf 140753998102542) (lf 3227941) (lf 3227941)))) (node (node (node (lf 111062084173963) (lf 3260777) (lf 7969741127546529169444) (lf 111062084173963)) (node (lf 136901614280873) (lf 7896125284738862252062) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056403) (lf 112162400469046) (lf 2056403) (lf 2056403)) (node (lf 69827109511283) (lf 138001997496390) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 156136825651220) (lf 774711505823563816) (lf 1071975470918910040) (lf 156136825651220)) (node (lf 12819292319) (lf 123156577386536) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 117661166649416) (lf 1925283) (lf 1925283)) (node (lf 136904835801273) (lf 101165136265224) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1333122667058085896) (lf 918839888039215168) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 44535120453641) (lf 136350985551916) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803273) (lf 16844423176) (lf 136905372803273) (lf 136905372803273)) (node (lf 9482770506747171700928) (lf 90165322481676) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1466419) (lf 6420223629252828135454) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9298167915131978907694) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 1098963531296833558) (lf 140203907735727) (lf 140203907735727)) (node (lf 3195187) (lf 747678907372978196) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1044916484390387732) (lf 1204359)) (node (lf 103916265447573) (lf 9297933719155262193694) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 7896107282434980642868) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419363565) (lf 101166211096614) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161207443) (lf 3424633) (lf 8781623046772594769956) (lf 14161207443)) (node (lf 2056381) (lf 9298275992726942973982) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 9371954895824997842998) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672183) (lf 140751985139800) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1400995) (lf 11543085091) (lf 8560262135479863541828) (lf 1400995)) (node (lf 17248559289) (lf 95669054717996) (lf 17248559289) (lf 17248559289)) (node (lf 15906676901) (lf 8855401037858544992332) (lf 15906676901) (lf 15906676901)) (node (lf 141304224653533) (lf 127555697704968) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8633859947400709554314) (lf 13691543628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118760746303684) (lf 98967723868206) (lf 118760746303684) (lf 118760746303684)) (node (lf 68726792478797) (lf 138004279394312) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227913) (lf 140751984590860) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3539277) (lf 8707601875600417259542) (lf 4630683653)) (node (lf 11437260579116744491030) (lf 7527082316872943042590) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510288969) (lf 136351522422836) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 140754334040102) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838725143) (lf 3473791) (lf 1153030367398641702) (lf 5838725143)) (node (lf 8389140541) (lf 98967321215016) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 9150503900445091135552) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372058511608756486326) (lf 1099009161364930670) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229436549) (lf 1008901984982138926) (lf 1044953867785797712) (lf 125906229436549)) (node (lf 125907571875973) (lf 7896026213243641315372) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 136353804124246) (lf 16040927463) (lf 16040927463)) (node (lf 141304358953199) (lf 118753162035208) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 25841409253391) (lf 15033172003) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 8265006131814288850990) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 16844980236) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391773) (lf 140748628738062) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 1062931982679932950) (lf 4765048839)) (node (lf 7010591510958326464662) (lf 8855301933377975222302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007711) (lf 8855301946572114755638) (lf 1007711) (lf 1007711)) (node (lf 139104664576181) (lf 1130512371275055172) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5972877333) (lf 10603749406) (lf 972885284000301124) (lf 5972877333)) (node (lf 4362592287) (lf 109962437656616) (lf 4362592287) (lf 4362592287)) (node (lf 942147) (lf 9371954901322555981888) (lf 942147) (lf 942147)) (node (lf 136905775456473) (lf 91262015356936) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 127005875364007) (lf 12215148598) (lf 1153052360986968152) (lf 127005875364007)) (node (lf 127008023060679) (lf 7896107278036934131756) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 9298239994716249522262) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304358904033) (lf 140753998102536) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1581231) (lf 1117010366271782998) (lf 1581231) (lf 1581231)) (node (lf 14899822790) (lf 9371864819434403758126) (lf 14899822790) (lf 14899822790)) (node (lf 1957999) (lf 972862741596012564) (lf 1957999) (lf 1957999)) (node (lf 3211559) (lf 7231799298206673846292) (lf 3211559) (lf 3211559)))) (node (node (node (lf 5167489029) (lf 3244397) (lf 972878685588357156) (lf 5167489029)) (node (lf 1116994424628740264) (lf 9371864810638310735902) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 9224371956932425629850) (lf 9150503894947532996662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511255) (lf 140750776918086) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1288081174635470870) (lf 900812295390167080) (lf 1071984267011932264) (lf 1288081174635470870)) (node (lf 17114325151) (lf 139649252048936) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 138551887888456) (lf 7315726437) (lf 7315726437)) (node (lf 9187586568371679461560) (lf 140747554865160) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15637749927) (lf 963875879145463872) (lf 15637749927) (lf 15637749927)) (node (lf 48933703852101) (lf 8855401020266358947884) (lf 48933703852101) (lf 48933703852101)) (node (lf 9150666052579048063144) (lf 85222217662472) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 9482761497348356702400) (lf 140748628738060) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 12148170899) (lf 7527028273677414498334) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 9298276001523035996206) (lf 16309182611) (lf 16309182611)) (node (lf 16040943791) (lf 1130494776941264932) (lf 16040943791) (lf 16040943791)) (node (lf 3359031) (lf 8781397857995132813332) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 972878684514615316) (lf 548869)) (node (lf 1482805) (lf 9297915704756752678942) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 7896026217641687826484) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372026984762366017710) (lf 137999715794980) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9961448981879698046982) (lf 3457393) (lf 1153029267752779812) (lf 9961448981879698046982)) (node (lf 499755) (lf 138549069316126) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 131953610063926) (lf 8389369933) (lf 8389369933)) (node (lf 65428660084791) (lf 138004547862608) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1581215) (lf 1080956280485314600) (lf 140753461772398) (lf 1581215)) (node (lf 175926223028284) (lf 8855446054063609479208) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693637) (lf 9298239987019668127816) (lf 7315693637) (lf 7315693637)) (node (lf 1040507) (lf 140748494503944) (lf 1040507) (lf 1040507))) (node (node (lf 15637881001) (lf 1135012670153392192) (lf 15637881001) (lf 15637881001)) (node (lf 57729259970569) (lf 9298167914032467279916) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 12349300744) (lf 1925227) (lf 1925227)) (node (lf 3227907) (lf 129754720993292) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3162439) (lf 8707836061681529323540) (lf 1335443)) (node (lf 134702322458773) (lf 7527055295275178770462) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 9371846808334429126708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419347177) (lf 972868789379727398) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 434197) (lf 3219847) (lf 1153051257985663012) (lf 434197)) (node (lf 1466539) (lf 7527046293573482151976) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 7527172407557188288576) (lf 17114603743) (lf 17114603743)) (node (lf 140204310421687) (lf 1130534363923857512) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29139809902597) (lf 1008913530458210348) (lf 9076861041537218084932) (lf 29139809902597)) (node (lf 680003) (lf 9297942734051098345516) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 9150593979034708475980) (lf 1892455) (lf 1892455)) (node (lf 9445872513900345131228) (lf 891820483057057800) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11068532865973856059428) (lf 1008918479804039244) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12175328511995280900106) (lf 7527091332868290822190) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129722466349) (lf 134150821412872) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244301) (lf 738671705165299726) (lf 3244301) (lf 3244301)))) (node (node (node (lf 107763146588293) (lf 3408215) (lf 101165136740374) (lf 107763146588293)) (node (lf 93696104730988573316399126) (lf 7379517371482252951582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043081) (lf 9298122882434240004148) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329415221) (lf 138003206307928) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118208171532435) (lf 774706001822973982) (lf 8560262118987189125158) (lf 118208171532435)) (node (lf 8389107757) (lf 9150404808059149271080) (lf 8389107757) (lf 8389107757)) (node (lf 15101305049) (lf 131954281152576) (lf 15101305049) (lf 15101305049)) (node (lf 66528306077785) (lf 140753998405750) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8412526040113556504708) (lf 918833285130780707) (lf 1108015258624950352) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 7379562415175108132908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 138553498501216) (lf 16040911047) (lf 16040911047)) (node (lf 9445881521099734106302) (lf 17180524552) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745452199) (lf 16107044931) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114947084) (lf 7527172397661583638574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 16845832206) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359007) (lf 1044953867785797646) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2751537159) (lf 3195235) (lf 8707908120375079010326) (lf 2751537159)) (node (lf 9076653868811560468630) (lf 109961766567966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 109963377180726) (lf 2056413) (lf 2056413)) (node (lf 1135043461982863588) (lf 1062957274601717828) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 153937533648904) (lf 1080950779504255006) (lf 118759604551760) (lf 153937533648904)) (node (lf 4228243487) (lf 112161460944936) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 9372081002112122585152) (lf 1990885) (lf 1990885)) (node (lf 141303956283577) (lf 101165002031112) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8486322024707295297670) (lf 1080963977066709046) (lf 1153055660595642472) (lf 8486322024707295297670)) (node (lf 1646665) (lf 7896125292435443646508) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 9298240000213807661152) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224751809) (lf 972858889278226444) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1581229) (lf 1080987066810892384) (lf 1581229) (lf 1581229)) (node (lf 53331750395977) (lf 138550143057966) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995246) (lf 882790749182656534) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3457321) (lf 1153003977911222292) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548875) (lf 3408193) (lf 1107986673335975956) (lf 548875)) (node (lf 11363716799950764785684) (lf 7379472335485979164702) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 103367511432038939215151126) (lf 105565196386356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856913489) (lf 1130533259848810532) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1215997190170861574) (lf 3228021) (lf 1044925280483409956) (lf 1215997190170861574)) (node (lf 1007679) (lf 9150548917749667250206) (lf 1007679) (lf 1007679)) (node (lf 16980386013) (lf 8265105215404137693238) (lf 16980386013) (lf 16980386013)) (node (lf 113039213253971786519593014) (lf 17181139024) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1335331) (lf 810742501865848876) (lf 7969885260326791331908) (lf 1335331)) (node (lf 12953575609) (lf 9298275998224501112872) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 9372081006510169096264) (lf 6778560549) (lf 6778560549)) (node (lf 2056427) (lf 1044926379994693640) (lf 2056427) (lf 2056427))) (node (node (lf 7181017131) (lf 13422362691) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745161) (lf 9372026947921477763116) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 108862053597192) (lf 16040943819) (lf 16040943819)) (node (lf 3449251) (lf 108857020432396) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 8781695095570539806740) (lf 1409359877)) (node (lf 9002839869819446395028) (lf 8855220868584682405918) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 8855355988668131672116) (lf 1777753) (lf 1777753)) (node (lf 1153054011731837160) (lf 1062940781927301158) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 98966046916740) (lf 3473789) (lf 882806693175001126) (lf 98966046916740)) (node (lf 2056363) (lf 9150359772062875484200) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 9150485886046581620800) (lf 2089183) (lf 2089183)) (node (lf 140204310192311) (lf 1071986464089030764) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274378863047984037892) (lf 1144008874291871788) (lf 140750776565830) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 7527082324569524437036) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 9298239989218691383372) (lf 7047274535) (lf 7047274535)) (node (lf 9335178535360133824700) (lf 1062957271447273480) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11611234469) (lf 1117004865827602499) (lf 11611234469) (lf 11611234469)) (node (lf 1925323) (lf 8855256906177794457646) (lf 1925323) (lf 1925323)) (node (lf 110016382146554406048989228) (lf 17181138952) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3244303) (lf 140747420631054) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 7969876227838769135638) (lf 2617319431)) (node (lf 105015777091751) (lf 8855256897381701435422) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354006221000) (lf 9150666023434607001652) (lf 136354006221000) (lf 136354006221000)) (node (lf 112434676557187077582389300) (lf 138004548485228) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 819742003734659206) (lf 819744752982736926) (lf 1153049059096592422) (lf 819742003734659206)) (node (lf 12685058221) (lf 7896071247040891846696) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 8265105220901695832128) (lf 843877) (lf 843877)) (node (lf 141303956300021) (lf 12348129288) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 30239724199943) (lf 12080144436) (lf 8781695132953935151192) (lf 30239724199943)) (node (lf 12027736550504451858498) (lf 8265006130714777223212) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 139654083887216) (lf 15503777959) (lf 15503777959)) (node (lf 141304359002361) (lf 140751984590856) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 16040583343) (lf 16912449603) (lf 16040583343) (lf 16040583343)) (node (lf 120960038027460) (lf 9371846805035894243374) (lf 120960038027460) (lf 120960038027460)) (node (lf 139104127393965) (lf 17181925390) (lf 139104127393965) (lf 139104127393965)) (node (lf 3522847) (lf 1108015258624950286) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205152082650513412) (lf 3178857) (lf 1153051257046138902) (lf 9740205152082650513412)) (node (lf 136902151184567) (lf 9298059819944828796958) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056415) (lf 9150485880549023481910) (lf 2056415) (lf 2056415)) (node (lf 1135041812513980596) (lf 1130538759554515012) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269899) (lf 1134993975838007326) (lf 17181376592) (lf 1269899)) (node (lf 12953575583) (lf 9298077839840896450600) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 9150503904843137646664) (lf 1892547) (lf 1892547)) (node (lf 141303956185305) (lf 1071938082556772360) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 57727112241161) (lf 1144014369366499382) (lf 9076897092324469669996) (lf 57727112241161)) (node (lf 40136939708425) (lf 117659287601196) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 9372081028500401651824) (lf 136904835899593) (lf 136904835899593)) (node (lf 141303956250849) (lf 82468740972556) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1974441) (lf 1144046257687216240) (lf 1974441) (lf 1974441)) (node (lf 1513262256791060552) (lf 9371909855430677545006) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203907735783) (lf 1062934734277804054) (lf 140203907735783) (lf 140203907735783)) (node (lf 3522861) (lf 8781388850795878055956) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 8781532965983954173972) (lf 1335429)) (node (lf 99517816152213) (lf 8264916051025648255006) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 9298023803242437673012) (lf 135804250415303) (lf 135804250415303)) (node (lf 1657386792662138960) (lf 1130538757407031332) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10134659219) (lf 3277175) (lf 1107975676206120996) (lf 10134659219)) (node (lf 1548467) (lf 9150666011339979096094) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 9371909859828724056118) (lf 6510338135) (lf 6510338135)) (node (lf 136905775538359) (lf 1062968269717995608) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 417827) (lf 864785690750451747) (lf 1044942872669454404) (lf 417827)) (node (lf 17248559293) (lf 7084333445201925619756) (lf 17248559293) (lf 17248559293)) (node (lf 15638241445) (lf 136353133035596) (lf 15638241445) (lf 15638241445)) (node (lf 14020088513050138345532) (lf 107764488110088) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15772000427) (lf 1080973872671359048) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 6715425586424339398702) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930667) (lf 118757658394632) (lf 68727060930667) (lf 68727060930667)) (node (lf 3383707) (lf 1044953867785797644) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 1153051256911921172) (lf 2483134469)) (node (lf 65424633258023) (lf 6715425577628246376478) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 117659824472116) (lf 5973401673) (lf 5973401673)) (node (lf 16577896691) (lf 1130537658029604902) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563219) (lf 3383707) (lf 1062950678270148646) (lf 2080563219)) (node (lf 4362575925) (lf 7084360464600666636328) (lf 4362575925) (lf 4362575925)) (node (lf 53332690018385) (lf 7896125303430559924288) (lf 53332690018385) (lf 53332690018385)) (node (lf 9372063017957968232630) (lf 1130538762238869612) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 125906229469349) (lf 864786796906020910) (lf 1153040265150922822) (lf 125906229469349)) (node (lf 11953940559313576148996) (lf 7084369473998944649260) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798663) (lf 9372081008709192351820) (lf 7986798663) (lf 7986798663)) (node (lf 14093884496544902398014) (lf 1044943972181000200) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15906349229) (lf 14362632278) (lf 15906349229) (lf 15906349229)) (node (lf 42336231399437) (lf 7527136368864564609070) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 107762541953036) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424537) (lf 1044925280483049486) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 8560181045397803286550) (lf 4764852231)) (node (lf 135802102669479) (lf 7527136360068471586846) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 105565330604086) (lf 761939) (lf 761939)) (node (lf 13724936103172250566708) (lf 138005219573878) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 963870386419851398) (lf 918821190502998046) (lf 1153055656166457382) (lf 963870386419851398)) (node (lf 1564735) (lf 9298023796645367906344) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 9371909865326282195008) (lf 843843) (lf 843843)) (node (lf 141303956300009) (lf 127550328242184) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88859811120682653817520134) (lf 864791194952532022) (lf 1153051261475323992) (lf 88859811120682653817520134)) (node (lf 14430052551) (lf 9371810775139363586092) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642313) (lf 9150593984532266614870) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304358969585) (lf 1108015258624950280) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1433773) (lf 17047249022) (lf 1433773) (lf 1433773)) (node (lf 129757137707204) (lf 8855355985369596788782) (lf 129757137707204) (lf 129757137707204)) (node (lf 9298240007368015970476) (lf 138001058529300) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3260709) (lf 6051207677487115059220) (lf 3260709) (lf 3260709)))) (node (node (node (lf 3020005387) (lf 3309929) (lf 8707610890496253411364) (lf 3020005387)) (node (lf 136902151184553) (lf 8855355976573503766558) (lf 136902151184553) (lf 136902151184553)) (node (lf 1728667) (lf 7896125297933001785398) (lf 1728667) (lf 1728667)) (node (lf 66528440377431) (lf 1130522267014070342) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 156136825651212) (lf 783718705078321192) (lf 1108004267937939544) (lf 156136825651212)) (node (lf 17114325175) (lf 131952670539816) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 123158724870216) (lf 1990819) (lf 1990819)) (node (lf 9445854497302812360920) (lf 82468740972552) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1333122667058069512) (lf 12886237248) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57730333745223) (lf 138550008840236) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803241) (lf 10401988616) (lf 136905372803241) (lf 136905372803241)) (node (lf 9482770506747171569856) (lf 140748494503948) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 3691421747) (lf 6715371534432717832222) (lf 3691421747) (lf 3691421747)) (node (lf 7718232147) (lf 9371954891426951331886) (lf 7718232147) (lf 7718232147)) (node (lf 16175194287) (lf 1107970730551590934) (lf 16175194287) (lf 16175194287)) (node (lf 3277107) (lf 7969741118750436147220) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1062930883168305172) (lf 1335431)) (node (lf 134702859493557) (lf 9371720695450234617886) (lf 134702859493557) (lf 134702859493557)) (node (lf 122609976533143) (lf 8265042163909842763828) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175194349) (lf 138001058676774) (lf 16175194349) (lf 16175194349))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 1153040262869221412) (lf 7748434236364146507923)) (node (lf 1564851) (lf 9372062969021915398174) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 9298239977124063477814) (lf 6376054815) (lf 6376054815)) (node (lf 136905775440087) (lf 140751984877656) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1466531) (lf 11544059948) (lf 8707836088069808390212) (lf 1466531)) (node (lf 2105537) (lf 7895990184446622285868) (lf 2105537) (lf 2105537)) (node (lf 16443547845) (lf 9150548943038434689100) (lf 16443547845) (lf 16443547845)) (node (lf 141304224653501) (lf 129754720993288) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1417261) (lf 13690830915) (lf 1417261) (lf 1417261)) (node (lf 127556839325892) (lf 8855247898978539700270) (lf 127556839325892) (lf 127556839325892)) (node (lf 68726792478765) (lf 129752774836232) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260681) (lf 140753058463756) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 828753600967917590) (lf 4630814725)) (node (lf 11437512784544503578662) (lf 98966650126366) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967257) (lf 138550545711156) (lf 8120967257) (lf 8120967257)) (node (lf 16309182643) (lf 138001864130628) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 3506559) (lf 972868784883367974) (lf 5838921751)) (node (lf 4094074925) (lf 7084369471799921393704) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457315920) (lf 9298077853035035983936) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2039929) (lf 1130537662861443182) (lf 2039929) (lf 2039929))) (node (node (lf 6641602578041397330052) (lf 1116988376039227438) (lf 1062968266563715152) (lf 6641602578041397330052)) (node (lf 125907840311429) (lf 8264961094718503436332) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577798375) (lf 138552827412566) (lf 16577798375) (lf 16577798375)) (node (lf 141304358953151) (lf 127550328799240) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 61026049810471) (lf 15033720928) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 8855301942174068244526) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 129752774836236) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440925) (lf 17181376526) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 140747555340310) (lf 11208417415)) (node (lf 9076653869361651925158) (lf 9150449838557864919070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844770111562) (lf 9150449851752004452406) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104933028069) (lf 107762542051396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5972877321) (lf 13087522846) (lf 1062957276547874884) (lf 5972877321)) (node (lf 8523358271) (lf 7896107275837910876200) (lf 8523358271) (lf 8523358271)) (node (lf 548899) (lf 9150666030031676768320) (lf 548899) (lf 548899)) (node (lf 136905775456441) (lf 118753161494536) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6715398561535624495238) (lf 12214362166) (lf 1153055659521900632) (lf 6715398561535624495238)) (node (lf 15503909063) (lf 8855337969871575646252) (lf 15503909063) (lf 15503909063)) (node (lf 108807751488355205487820872) (lf 9372026971011221946454) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304358904001) (lf 81365202747404) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 16174817455) (lf 1135024764781297750) (lf 16174817455) (lf 16174817455)) (node (lf 15973564614) (lf 117659421818926) (lf 15973564614) (lf 15973564614)) (node (lf 69826572574823) (lf 1044920335634071572) (lf 69826572574823) (lf 69826572574823)) (node (lf 3227943) (lf 7305586274501646270484) (lf 3227943) (lf 3227943)))) (node (node (node (lf 5167751181) (lf 3285391) (lf 1044936279626416164) (lf 5167751181)) (node (lf 1116998273120780456) (lf 117658348077086) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810525) (lf 9298077847537477845046) (lf 1810525) (lf 1810525)) (node (lf 69827109511223) (lf 140754334302278) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1288081174635470862) (lf 918826693899681832) (lf 140753059119208) (lf 1288081174635470862)) (node (lf 9371810785588483047582) (lf 8855401018067335692328) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852597349) (lf 139651399532616) (lf 7852597349) (lf 7852597349)) (node (lf 9445854497302006923448) (lf 101166075904008) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 128105521160359) (lf 1008911880586788928) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 9150548925446248644652) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 90170355646472) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162371) (lf 107764488110092) (lf 3162371) (lf 3162371))) (node (node (lf 16308936883) (lf 92369580261406) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771729391762) (lf 9372062977818008420398) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17114718439) (lf 101166076878884) (lf 17114718439) (lf 17114718439)) (node (lf 3408183) (lf 1153012774004375572) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 1044936278552674324) (lf 90119)) (node (lf 64324987412517) (lf 6420241643651337650206) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 9297978767246163886132) (lf 65426780905495) (lf 65426780905495)) (node (lf 1974385) (lf 1044925283906158628) (lf 1974385) (lf 1974385))) (node (node (lf 1215988393071165446) (lf 3482023) (lf 891802891542118436) (lf 1215988393071165446)) (node (lf 1007677) (lf 139648580960286) (lf 1007677) (lf 1007677)) (node (lf 761933) (lf 136351656640566) (lf 761933) (lf 761933)) (node (lf 69826975162455) (lf 138004682096720) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1843359) (lf 1134999476013858856) (lf 140753864425588) (lf 1843359)) (node (lf 175926223028284) (lf 9150593959243499175976) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693605) (lf 9372026963314640552008) (lf 7315693605) (lf 7315693605)) (node (lf 2072827) (lf 101166210138120) (lf 2072827) (lf 2072827))) (node (node (lf 1044936279962468516) (lf 1135012667535679552) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333810761) (lf 9371954890327439704108) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 16845832200) (lf 7449976939) (lf 7449976939)) (node (lf 3293443) (lf 17181376524) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 8781623037976501747732) (lf 7158066364012550996100)) (node (lf 6936804533563976614036) (lf 95668115193886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 112162266251316) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175177961) (lf 1130522264866586662) (lf 16175177961) (lf 16175177961))) (node (node (lf 98966046916740) (lf 3375485) (lf 1153052357497307172) (lf 98966046916740)) (node (lf 1466523) (lf 94569274638376) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 109964048269376) (lf 1827031) (lf 1827031)) (node (lf 135805995245751) (lf 1130538761970434152) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29140078338053) (lf 1080958479508570156) (lf 1153051260133146692) (lf 29140078338053)) (node (lf 1614019) (lf 9371729710346070769708) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 9298167931624653324364) (lf 7449944167) (lf 7449944167)) (node (lf 9445872513900345131196) (lf 107757508788232) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11068532857727317475340) (lf 1080976071694614604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679563) (lf 100067235512366) (lf 1679563) (lf 1679563)) (node (lf 68726792429645) (lf 138005084798984) (lf 68726792429645) (lf 68726792429645)) (node (lf 3326221) (lf 972858889278226446) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3424599) (lf 972878684648833046) (lf 1105927)) (node (lf 101717107957927) (lf 7527091324072197799966) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 9371909858729212428340) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727597867109) (lf 127555698122856) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 100615985488007) (lf 783715955963707422) (lf 8781623047872106397734) (lf 100615985488007)) (node (lf 1024061) (lf 7379562412976084877352) (lf 1024061) (lf 1024061)) (node (lf 17248821469) (lf 136352327729216) (lf 17248821469) (lf 17248821469)) (node (lf 1693419988264583256) (lf 140754334695542) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1368103) (lf 918833290969448500) (lf 140753326932048) (lf 1368103)) (node (lf 1026932878448541828) (lf 7527136367765052981292) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 139653010145376) (lf 16040911015) (lf 16040911015)) (node (lf 9445881521099733975230) (lf 1044953867785797640) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 16040452267) (lf 16644333688) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871749) (lf 109962840309806) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 138004279394318) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408159) (lf 1071975465952673806) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4899020807) (lf 3260771) (lf 1153049058022850582) (lf 4899020807)) (node (lf 106115288719541) (lf 7896107270340352737310) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 7896107283534492270646) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 1130533261996294212) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 153937533632520) (lf 1116982328389730334) (lf 127555697705040) (lf 153937533632520)) (node (lf 8523341871) (lf 7896125290236420390952) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 112163608428616) (lf 1876131) (lf 1876131)) (node (lf 136905641238745) (lf 81369229328392) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1384489) (lf 1116992774085738550) (lf 1153056760107286632) (lf 1384489)) (node (lf 44535120453701) (lf 8265060173910305767468) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915977) (lf 9372063005305799114848) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304224686305) (lf 1044916484389896204) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 16174817453) (lf 1080987068958376032) (lf 16174817453) (lf 16174817453)) (node (lf 62127843418185) (lf 139649654702126) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584176538450182190) (lf 85222218137622) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3375405) (lf 6125057704176870785044) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 140749837598740) (lf 77978150488493595035746308)) (node (lf 11363716799950764670996) (lf 7527046288075924013086) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 103367511432038939215052822) (lf 7896071253637961613364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129722695761) (lf 1071946881670430756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 3277173) (lf 1062939679261327396) (lf 1204243)) (node (lf 417835) (lf 9298122870339612098590) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 8855401025763917086774) (lf 16980353229) (lf 16980353229)) (node (lf 113038991888536552793096246) (lf 17181925456) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 303139) (lf 810742495423397932) (lf 8560181070686570725444) (lf 303139)) (node (lf 1581247) (lf 9372062974519473537064) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 117661435084876) (lf 15906709733) (lf 15906709733)) (node (lf 2072701) (lf 1062940778772611080) (lf 2072701) (lf 2072701))) (node (node (lf 7181033515) (lf 963880277192015907) (lf 7181033515) (lf 7181033515)) (node (lf 99135754527527676485877828) (lf 9298276000423524368428) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 138001997414408) (lf 16040943787) (lf 16040943787)) (node (lf 3482023) (lf 118753162035212) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 1153049057888632852) (lf 2483101701)) (node (lf 9002857884217955877012) (lf 9150368773764572102686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 9150503893848021368884) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913395) (lf 1130533259983028262) (lf 7986913395) (lf 7986913395))) (node (node (lf 98966046916740) (lf 3506557) (lf 101166210482214) (lf 98966046916740)) (node (lf 2056347) (lf 9297933724652820332584) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 9298059838636526469184) (lf 1826975) (lf 1826975)) (node (lf 135805189939383) (lf 1130534364192292972) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274414891845003001860) (lf 810743601377476654) (lf 8560262136579375169606) (lf 88255274414891845003001860)) (node (lf 11953940561512800755778) (lf 98967589650476) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7986864231) (lf 9372026965513663807564) (lf 7986864231) (lf 7986864231)) (node (lf 2089087) (lf 140750642249736) (lf 2089087) (lf 2089087))) (node (node (lf 15906218155) (lf 1135019267223158860) (lf 15906218155) (lf 15906218155)) (node (lf 1663115) (lf 9150404811357684154414) (lf 1663115) (lf 1663115)) (node (lf 110016824868412175078228012) (lf 17181925384) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3293455) (lf 972859988789870606) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 8560172038198548529174) (lf 4764803079)) (node (lf 105015777091735) (lf 9297978755151535980574) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454570696) (lf 9372080995515052818484) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13724936103172250681396) (lf 130854233006190) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 963857191810515078) (lf 864780749256523806) (lf 9076861025044543668262) (lf 963857191810515078)) (node (lf 16980091061) (lf 8265006128515753967656) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 8855401031261475225664) (lf 942181) (lf 942181)) (node (lf 136905775554793) (lf 108856348868616) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 56628540203047) (lf 963869287243235380) (lf 1153049062452035672) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 8855301941074556616748) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870068535266164902) (lf 138555109113976) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304359002353) (lf 1062977062656868360) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1071961176664260774) (lf 17046683683) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 129756131049668) (lf 112161863598126) (lf 129756131049668) (lf 129756131049668)) (node (lf 9298240007368016167116) (lf 698140415546802196) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3178789) (lf 140753326931982) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006739467) (lf 3211625) (lf 828753601907441700) (lf 1006739467)) (node (lf 136901614297257) (lf 9371846796239801221150) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826971) (lf 9298059833138968330294) (lf 1826971) (lf 1826971)) (node (lf 1135043461982748852) (lf 140750642700356) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 156134677839884) (lf 1144003926154002462) (lf 1044953873154637912) (lf 156134677839884)) (node (lf 17114341567) (lf 9371864816135868874792) (lf 17114341567) (lf 17114341567)) (node (lf 1892515) (lf 9298077857433082495048) (lf 1892515) (lf 1892515)) (node (lf 141303956185273) (lf 140747420631048) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 57727112224777) (lf 900825489529700416) (lf 1153056760375722092) (lf 57727112224777)) (node (lf 48933703852103) (lf 123156845821996) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835899561) (lf 9372081032898448162936) (lf 136904835899561) (lf 136904835899561)) (node (lf 141303956250817) (lf 972859988789870604) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1974465) (lf 1135043456478969976) (lf 1974465) (lf 1974465)) (node (lf 1513271052884082760) (lf 8855446057362144362542) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16175194343) (lf 1130533258909286422) (lf 16175194343) (lf 16175194343)) (node (lf 3359023) (lf 1153011674492731412) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1153029266679037972) (lf 1597573)) (node (lf 134702322573477) (lf 8855211861385427648542) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 9371810779537410097204) (lf 119311441649815) (lf 119311441649815)) (node (lf 1657386792527921232) (lf 140748495478820) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14161191059) (lf 3309943) (lf 140748494864420) (lf 14161191059)) (node (lf 1548459) (lf 9298239963929923944478) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 9150593966940080570422) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672231) (lf 1071975468972752984) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1351843) (lf 864785697394393132) (lf 1062957271447371844) (lf 1351843)) (node (lf 1581241) (lf 7379481350381815316524) (lf 1581241) (lf 1581241)) (node (lf 16443613413) (lf 138552156323916) (lf 16443613413) (lf 16443613413)) (node (lf 141304224719085) (lf 12348686344) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745452171) (lf 1135017068199903304) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 7084360467899201519662) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722712141) (lf 138003205521416) (lf 62129722712141) (lf 62129722712141)) (node (lf 3178761) (lf 1062968266563715084) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 1153055654958497812) (lf 4630618117)) (node (lf 65425170161703) (lf 7084360459103108497438) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901719) (lf 123157382692916) (lf 8120901719) (lf 8120901719)) (node (lf 16443662547) (lf 1130538757541249062) (lf 16443662547) (lf 16443662547))) (node (node (lf 2080563207) (lf 3408255) (lf 140749837746214) (lf 2080563207)) (node (lf 4362575917) (lf 7379508369780556333096) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 8265060184905422045248) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9150697582724241866934) (lf 140753327317100) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99517413499013) (lf 918829992434565166) (lf 1153049061244076102) (lf 99517413499013)) (node (lf 125907840344261) (lf 7527091331768779194412) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 123159664394326) (lf 7986798631) (lf 7986798631)) (node (lf 14093884496544365527102) (lf 1062958370958917640) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1062952877763674276) (lf 14362001475) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710733) (lf 105564793733166) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 138001863180300) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473689) (lf 140748494503950) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 972859988790345750) (lf 2617434119)) (node (lf 135802102669463) (lf 105563719991326) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007709) (lf 7896071254737473241142) (lf 1007709) (lf 1007709)) (node (lf 139104933028083) (lf 17181376667) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7896026205551422750854) (lf 10603487262) (lf 1153056755678101542) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 9371810772940340330536) (lf 4362592311) (lf 4362592311)) (node (lf 942187) (lf 8855446067257749012544) (lf 942187) (lf 942187)) (node (lf 141303956299993) (lf 17179967496) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88859811120685952352403462) (lf 918834384642424867) (lf 9003083083436616695896) (lf 88859811120685952352403462)) (node (lf 15503794375) (lf 7527172396562072010796) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 9371954913417183887446) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304358969569) (lf 140753326931976) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 16174669997) (lf 1080981569252753494) (lf 16174669997) (lf 16174669997)) (node (lf 16040681671) (lf 9150503890549486485550) (lf 16040681671) (lf 16040681671)) (node (lf 9298226494919463764140) (lf 85222083919892) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3309861) (lf 6124994653782087483412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 5167489035) (lf 3342697) (lf 1153012775078117412) (lf 5167489035)) (node (lf 864792845495992488) (lf 9150503881753393463326) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056395) (lf 8265060179407863906358) (lf 2056395) (lf 2056395)) (node (lf 66528440377399) (lf 1062958374113345606) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1302559) (lf 819747502097350696) (lf 140751985377368) (lf 1302559)) (node (lf 12819226783) (lf 136350717116456) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 131954818023496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445854497302812360888) (lf 972859988789870600) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11342766245) (lf 12885450816) (lf 11342766245) (lf 11342766245)) (node (lf 48933166964745) (lf 139649520484396) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835670185) (lf 16844439560) (lf 136904835670185) (lf 136904835670185)) (node (lf 9482770506746634698944) (lf 101166210138124) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 92487031301390908245950482) (lf 7084306415907579953182) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 9150666020136072118318) (lf 16309215443) (lf 16309215443)) (node (lf 17114718443) (lf 140754333909014) (lf 17114718443) (lf 17114718443)) (node (lf 3326259) (lf 8560036929110215540756) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1071938082557263892) (lf 1597575)) (node (lf 101716973625493) (lf 6715398556030482104350) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 8855337974269622157364) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419363561) (lf 1130511269750145062) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 3473785) (lf 8707908128071660404772) (lf 1220629)) (node (lf 1564843) (lf 9372080983420424912926) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 9372026953419035902006) (lf 8523603999) (lf 8523603999)) (node (lf 136905775440055) (lf 140754334449752) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1351717) (lf 11543273516) (lf 8781623064364780814404) (lf 1351717)) (node (lf 565315) (lf 8264925065921484406828) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 9298122895628379537484) (lf 16443547813) (lf 16443547813)) (node (lf 141304224522429) (lf 130854232637448) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 24741897609229) (lf 963882481382768716) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258756) (lf 9297969756748374245422) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722662957) (lf 138004547862536) (lf 62129722662957) (lf 62129722662957)) (node (lf 3293449) (lf 1071986461069115404) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3211601) (lf 8707610882799672016918) (lf 11074183301)) (node (lf 11437512784544503578646) (lf 7896017198347805163550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901705) (lf 139650057355316) (lf 8120901705) (lf 8120901705)) (node (lf 9224480056519836713138) (lf 138001998348358) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650327059) (lf 136350381572163) (lf 1044926379995037734) (lf 30238650327059)) (node (lf 499765) (lf 7379517376979811090472) (lf 499765) (lf 499765)) (node (lf 1585320401323098192) (lf 9371864829330008408128) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528440393833) (lf 1108016360619688046) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8412526040113757855906) (lf 1135002774548742190) (lf 1071975465952673872) (lf 8412526040113757855906)) (node (lf 1026932878649893058) (lf 8855256905078282829868) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257863) (lf 139652339056726) (lf 15638257863) (lf 15638257863)) (node (lf 141304358887615) (lf 129749620490248) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 61026049777679) (lf 15033172035) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9150449847353957941294) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 138004547862540) (lf 132507057823949) (lf 132507057823949)) (node (lf 3473693) (lf 140750642249742) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 8560262110191096102934) (lf 13355901063)) (node (lf 9076653869361651925142) (lf 9298023791147809767454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 9298023804341949300790) (lf 1827037) (lf 1827037)) (node (lf 139104933028021) (lf 138001863278660) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5972860937) (lf 963859941058854942) (lf 140750643200068) (lf 5972860937)) (node (lf 4228309039) (lf 8855337967672552390696) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 9298239982621621616704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775325369) (lf 127550328258568) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8486322024707362447522) (lf 963870386754863158) (lf 1153056759033544792) (lf 8486322024707362447522)) (node (lf 14430036103) (lf 9298059827641410191404) (lf 14430036103) (lf 14430036103)) (node (lf 108807751488355205487820840) (lf 9298276023513268551766) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304358772929) (lf 129749619949580) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1974447) (lf 1135024762163740739) (lf 1974447) (lf 1974447)) (node (lf 15973728458) (lf 123156980039726) (lf 15973728458) (lf 15973728458)) (node (lf 69826572574767) (lf 1062934734143586324) (lf 69826572574767) (lf 69826572574767)) (node (lf 3260711) (lf 675621313334919188) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9887797121270128132100) (lf 3342703) (lf 1062950678135930916) (lf 9887797121270128132100)) (node (lf 1116998273120764072) (lf 123155906297886) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6510321741) (lf 9371864823832450269238) (lf 6510321741) (lf 6510321741)) (node (lf 66528440148023) (lf 138003205521488) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12819095703) (lf 11275624488) (lf 1071986466035187820) (lf 12819095703)) (node (lf 1581121) (lf 9150548923247225389096) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 8265105225299742343240) (lf 7047258181) (lf 7047258181)) (node (lf 9445854496202495295672) (lf 90165322481672) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12416524453) (lf 1080969474624847936) (lf 12416524453) (lf 12416524453)) (node (lf 44535120437257) (lf 9298122878036193493036) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150634525732254580904) (lf 137999715434504) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3187075) (lf 12348686348) (lf 3187075) (lf 3187075))) (node (node (lf 16308953267) (lf 7895963155152276619294) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 9372080992216517935150) (lf 1761367) (lf 1761367)) (node (lf 140203773452463) (lf 138001058660388) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424567) (lf 882806691967041556) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 1062950677062189076) (lf 548871)) (node (lf 64324987297813) (lf 6715389548831227346974) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 7379562419573154644020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856946281) (lf 1130531060825522212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1215997189164187654) (lf 3178869) (lf 1153030367264423972) (lf 1215997189164187654)) (node (lf 516147) (lf 8265105202209998159902) (lf 516147) (lf 516147)) (node (lf 1024093) (lf 138550679928886) (lf 1024093) (lf 1024093)) (node (lf 69826975031351) (lf 138005084799056) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1843393) (lf 1144006675268616232) (lf 140753998643318) (lf 1843393)) (node (lf 21475369022) (lf 9371954888128416448552) (lf 21475369022) (lf 21475369022)) (node (lf 7852564549) (lf 9298276015816687157320) (lf 7852564549) (lf 7852564549)) (node (lf 2089211) (lf 91264834125832) (lf 2089211) (lf 2089211))) (node (node (lf 1400875) (lf 1144019869408149568) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 9150666019036560490540) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 107762541953032) (lf 16040960235) (lf 16040960235)) (node (lf 3318163) (lf 972885277557686284) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1153040261795479572) (lf 1089541)) (node (lf 9002857885867424759972) (lf 7895990176750040891422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 7896125296833490157620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248952557) (lf 1044926383417786406) (lf 17248952557) (lf 17248952557))) (node (node (lf 10000416900) (lf 3391869) (lf 1153055656032239652) (lf 10000416900)) (node (lf 2056371) (lf 8264916056523206393896) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 7896107289032050409536) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323415) (lf 140753058881640) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 55528894341157) (lf 1116987276527599660) (lf 972886377069412422) (lf 55528894341157)) (node (lf 1630403) (lf 7084360466799689891884) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 9371954907919625748556) (lf 7986815079) (lf 7986815079)) (node (lf 9445872513900345000124) (lf 972885277557686280) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11068532865973856059404) (lf 1117004865827602467) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772262603) (lf 7896026214343152943150) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429613) (lf 135250333057032) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162383) (lf 1044916484389896206) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1062950677196406806) (lf 1006706695)) (node (lf 101717107957911) (lf 100066161770526) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687688) (lf 9298167918430513791028) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727597867061) (lf 138004280049768) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118208171532423) (lf 810737553727979550) (lf 1153040263003439142) (lf 118208171532423)) (node (lf 12953559221) (lf 7527136365566029725736) (lf 12953559221) (lf 12953559221)) (node (lf 17248821465) (lf 138551351017536) (lf 17248821465) (lf 17248821465)) (node (lf 1693419988264484952) (lf 81365202731016) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 30239724216359) (lf 12080021539) (lf 140753461166160) (lf 30239724216359)) (node (lf 1630279) (lf 105564659515436) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 136355548954736) (lf 16577781959) (lf 16577781959)) (node (lf 9445881521099197104318) (lf 1062968266563715080) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12819226791) (lf 16643981379) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629957) (lf 8855337970971087274030) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 129752774836238) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440927) (lf 140751984590862) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2751537157) (lf 3309923) (lf 9003074039953478221846) (lf 2751537157)) (node (lf 101717107974313) (lf 8855337962174994251806) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827027) (lf 8265042165009354391606) (lf 1827027) (lf 1827027)) (node (lf 1135043461982863540) (lf 1071964473856475204) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1302683) (lf 1116979577060089886) (lf 129754720993360) (lf 1302683)) (node (lf 8523341855) (lf 8265060171711282511912) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 8265060189303468556360) (lf 1925351) (lf 1925351)) (node (lf 136905641238713) (lf 972858889278226440) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 22542605918217) (lf 1135007169977540662) (lf 9076870070726705397868) (lf 22542605918217)) (node (lf 48933166964805) (lf 9150503889449974857772) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803301) (lf 9372081019704308629600) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304224686273) (lf 1071938082556772364) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1974445) (lf 1144037461594194016) (lf 1974445) (lf 1974445)) (node (lf 62128917192781) (lf 9150548926545760272430) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 972862741730230294) (lf 140203907735787) (lf 140203907735787)) (node (lf 3391789) (lf 828752501322055700) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 882786896194338836) (lf 1106053)) (node (lf 101716973740197) (lf 94568603549726) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 8855301945472603127860) (lf 119311441748167) (lf 119311441748167)) (node (lf 1657386792662171752) (lf 1130534359360454692) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1543675923) (lf 3309941) (lf 1071946878650286116) (lf 1543675923)) (node (lf 11585104751533025017898) (lf 9371909846634584522782) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 138553499295948) (lf 9150548930943806783542) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204444672243) (lf 1044953871208480856) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 319523) (lf 819749701120606252) (lf 1153030369411907652) (lf 319523)) (node (lf 17248559295) (lf 9372080988917983051816) (lf 17248559295) (lf 17248559295)) (node (lf 16443580645) (lf 123158993305676) (lf 16443580645) (lf 16443580645)) (node (lf 14020088513050675347516) (lf 1071947978161569800) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11745468587) (lf 963880277192015939) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 9372062976718496792620) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224444023324234301610) (lf 10402529288) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3514795) (lf 127550328799244) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 8781713109969049321492) (lf 4630585349)) (node (lf 9002857885867424645268) (lf 9297942726354516951070) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769431) (lf 9298077846437966217268) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852679219) (lf 1071947981182058534) (lf 7852679219) (lf 7852679219))) (node (node (lf 12080816260) (lf 3539325) (lf 972878685722574886) (lf 12080816260)) (node (lf 9224227824150015983770) (lf 7084333443002902364200) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 9371846814931498893376) (lf 17114587295) (lf 17114587295)) (node (lf 9372063017957968363734) (lf 1130537662727225452) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88255274414894044026257412) (lf 819750793317302307) (lf 8707836089169320017990) (lf 88255274414894044026257412)) (node (lf 11953832472922519257092) (lf 8855247897879028072492) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449927751) (lf 9298276018015710412876) (lf 7449927751) (lf 7449927751)) (node (lf 69826975227999) (lf 108857020432392) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12684992677) (lf 1144026466477916236) (lf 12684992677) (lf 12684992677)) (node (lf 1679437) (lf 9297978763947629002798) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 137999849668620) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375385) (lf 747687700647411726) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 8707745990788493377558) (lf 1543626759)) (node (lf 135802505339063) (lf 9371765731446508404766) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354476007624) (lf 7379562420672666271798) (lf 136354476007624) (lf 136354476007624)) (node (lf 13724918087124272316468) (lf 138004682702958) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 963870386419851410) (lf 900806791725080606) (lf 1153051258119880742) (lf 963870386419851410)) (node (lf 16980091053) (lf 8855301938875533361192) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 9150548936441364922432) (lf 827459) (lf 827459)) (node (lf 136905775554777) (lf 5368807432) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 88858040197222780681601030) (lf 1135006070465912884) (lf 8781713147352444665944) (lf 88858040197222780681601030)) (node (lf 12027736542807803314182) (lf 9150449846254446313516) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 139654620758136) (lf 1908841) (lf 1908841)) (node (lf 141304359002337) (lf 1071984262045827080) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11745468585) (lf 17046986878) (lf 11745468585) (lf 11745468585)) (node (lf 129757137707210) (lf 7896125293534955274286) (lf 129757137707210) (lf 129757137707210)) (node (lf 9298240007368016167084) (lf 747682760227078164) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195173) (lf 140753863868430) (lf 3195173) (lf 3195173)))) (node (node (node (lf 5033287691) (lf 3228009) (lf 747687703466000420) (lf 5033287691)) (node (lf 136902151184565) (lf 112160789856286) (lf 136902151184565) (lf 136902151184565)) (node (lf 1728715) (lf 9371846809433940754486) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 140754334285892) (lf 2023543) (lf 2023543))) (node (node (lf 156136825323532) (lf 1144001175226966046) (lf 1062968271664152664) (lf 156136825323532)) (node (lf 12819292335) (lf 117659019165736) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 9371864833728054919240) (lf 1990891) (lf 1990891)) (node (lf 141303956054201) (lf 747680004065902600) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1333122667058085924) (lf 918839882200645667) (lf 1153056760912593012) (lf 1333122667058085924)) (node (lf 57729796874311) (lf 131952938975276) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474212521) (lf 10401972232) (lf 128108474212521) (lf 128108474212521)) (node (lf 9482770506747171700960) (lf 1044917583901540364) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1080969475363537064) (lf 6346436652957855711262) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 12396716473473078755400) (lf 9150593962542034059310) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114734831) (lf 1071941933532561430) (lf 17114734831) (lf 17114734831)) (node (lf 3457327) (lf 828753600833699860) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 972858889278717972) (lf 1138823)) (node (lf 103916265447589) (lf 9150359766565317345310) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 109963242962996) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192107241) (lf 140754334023716) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 3342711) (lf 8560262117887677497380) (lf 12013723795)) (node (lf 1548443) (lf 9372026940224896368670) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 9298167919530025418806) (lf 6510338079) (lf 6510338079)) (node (lf 140204444672215) (lf 1130538760896692312) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1368227) (lf 918828892922937388) (lf 140750642348100) (lf 1368227)) (node (lf 17248559289) (lf 7527055302971760164908) (lf 17248559289) (lf 17248559289)) (node (lf 15906676933) (lf 139651667968076) (lf 15906676933) (lf 15906676933)) (node (lf 141304224719069) (lf 118759604551688) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15772016811) (lf 13690830883) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258756) (lf 7527082325669036064814) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722712109) (lf 127553751547912) (lf 62129722712109) (lf 62129722712109)) (node (lf 3211529) (lf 1071975465952673804) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 738672807629848598) (lf 2483200005)) (node (lf 65424633159703) (lf 7379508364282998194206) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769417) (lf 131953475846196) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880275) (lf 140748629696550) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691241495) (lf 3441023) (lf 1153029267886997542) (lf 3691241495)) (node (lf 532541) (lf 7527082322370501181480) (lf 532541) (lf 532541)) (node (lf 1585320401457348696) (lf 8855355995265201438784) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957162926262) (lf 140754334613612) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 125906229502117) (lf 11677491246) (lf 9076861042636729712710) (lf 125906229502117)) (node (lf 112713432342661) (lf 100067101294636) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 131955757547606) (lf 6912794663) (lf 6912794663)) (node (lf 115457101795695841518534718) (lf 140750776483848) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1433647) (lf 14362894422) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 7896071250339426730030) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 10402529292) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375389) (lf 1044926379994693646) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 1044917583902015510) (lf 4764917767)) (node (lf 135801968320663) (lf 7896071241543333707806) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 8265006136212335362102) (lf 778315) (lf 778315)) (node (lf 136905641320629) (lf 17181925560) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1543675913) (lf 10940039198) (lf 107764488208452) (lf 1543675913)) (node (lf 4362592303) (lf 7527172394363048755240) (lf 4362592303) (lf 4362592303)) (node (lf 876611) (lf 9150593972437638709312) (lf 876611) (lf 876611)) (node (lf 141303956299961) (lf 90162369511432) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 127005875314855) (lf 918834390481076278) (lf 9076870059731589120088) (lf 127005875314855)) (node (lf 13490512007) (lf 109962706092076) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 9150666042126304673878) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304358969537) (lf 140753461166088) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1433769) (lf 1080981565829988419) (lf 1433769) (lf 1433769)) (node (lf 130856783528134) (lf 9298077843139431333934) (lf 130856783528134) (lf 130856783528134)) (node (lf 9298240007367613317292) (lf 137998642053140) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3162407) (lf 828744804740546580) (lf 3162407) (lf 3162407)))) (node (node (node (lf 3020005381) (lf 3178861) (lf 101166076264484) (lf 3020005381)) (node (lf 1116998273120780468) (lf 9298077834343338311710) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1663131) (lf 8855355989767643299894) (lf 1663131) (lf 1663131)) (node (lf 69827109511271) (lf 1130534361642156102) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1288063580368977934) (lf 864783498371137576) (lf 1062977067757174888) (lf 1288063580368977934)) (node (lf 17114325167) (lf 138549740404776) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 136352864600136) (lf 1876069) (lf 1876069)) (node (lf 9445854497302812229816) (lf 1062931982679457800) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416524455) (lf 963875884313002048) (lf 12416524455) (lf 12416524455)) (node (lf 57729259986953) (lf 8265105209906579554348) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 85222083428360) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 9482770504547611443392) (lf 1062940778772611084) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 12282405043) (lf 7379454321087469649950) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 9372026949020989390894) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 747687708499165220) (lf 140203773485231) (lf 140203773485231)) (node (lf 3391797) (lf 8707610881700160389140) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 140747421122580) (lf 1204363)) (node (lf 134702591025317) (lf 7084333437505344225310) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 9150485879449511854132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175194345) (lf 1130512369261789222) (lf 16175194345) (lf 16175194345))) (node (node (lf 172051) (lf 3539321) (lf 1153049058962374692) (lf 172051)) (node (lf 1564827) (lf 6420241649148895789096) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 9372062982216054931510) (lf 15101321431) (lf 15101321431)) (node (lf 136905775308983) (lf 1062977065811017832) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 29140078370853) (lf 963864889196724268) (lf 1153040265016705092) (lf 29140078370853)) (node (lf 581699) (lf 8855220876281263800364) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 9371909871923351961676) (lf 15369543845) (lf 15369543845)) (node (lf 139104664527069) (lf 135252279214088) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 59926403915789) (lf 963882476215304259) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557845983430) (lf 7084369475098456277038) (lf 127557845983430) (lf 127557845983430)) (node (lf 68727060930637) (lf 130852286480392) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326217) (lf 1108015258624950284) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 8781397859094644441110) (lf 13221666949)) (node (lf 11437512780695877238806) (lf 8855247890182446678046) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509769) (lf 8855401024664405458996) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007157) (lf 16845832272) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 756694358199435294) (lf 1071947978161913894) (lf 47832447049751)) (node (lf 8389107765) (lf 100066832859176) (lf 8389107765) (lf 8389107765)) (node (lf 15101321433) (lf 117660629778496) (lf 15101321433) (lf 15101321433)) (node (lf 66528440393817) (lf 140754334629998) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8412490009117514285188) (lf 1135002771931029550) (lf 140751984590928) (lf 8412490009117514285188)) (node (lf 918844288368394372) (lf 9297978762848117375020) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257831) (lf 131956428636256) (lf 15638257831) (lf 15638257831)) (node (lf 141304358756543) (lf 134148203872264) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11142328850567594852390) (lf 15033983072) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114947140) (lf 9298023799943902789678) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 17181925388) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490077) (lf 118753162035214) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 8707836062781040951318) (lf 13356032135)) (node (lf 9076626847213796245654) (lf 9371810767442782191646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 9371810780636921724982) (lf 1810643) (lf 1810643)) (node (lf 136905641205941) (lf 1130522266879852612) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1261056275651919880) (lf 1008895937332641822) (lf 108863999836230) (lf 1261056275651919880)) (node (lf 4228309023) (lf 9150485872852442087464) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 9372026958916594040896) (lf 1892581) (lf 1892581)) (node (lf 141303956283625) (lf 17179983880) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8486285992611741450374) (lf 963877534855512118) (lf 9076861061328427384936) (lf 8486285992611741450374)) (node (lf 15503777927) (lf 9371846803936382615596) (lf 15503777927) (lf 15503777927)) (node (lf 108807456308923179341512744) (lf 9372062999808240975958) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304224751857) (lf 675621309442588684) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1417385) (lf 1144031964036055126) (lf 1417385) (lf 1417385)) (node (lf 15973728454) (lf 131953073193006) (lf 15973728454) (lf 15973728454)) (node (lf 69826438324271) (lf 140754333892628) (lf 69826438324271) (lf 69826438324271)) (node (lf 3309863) (lf 8559964871516177481748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 25840603750411) (lf 3375473) (lf 140749837729828) (lf 25840603750411)) (node (lf 516157) (lf 131951999451166) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 117659958689846) (lf 8389402717) (lf 8389402717)) (node (lf 69826975260759) (lf 138004279394384) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14966579351) (lf 963862690173468712) (lf 1108015263054217324) (lf 14966579351)) (node (lf 175926223028284) (lf 9298122875837170237480) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 9150548940839411433544) (lf 7047258149) (lf 7047258149)) (node (lf 2056315) (lf 972867685371379720) (lf 2056315) (lf 2056315))) (node (node (lf 15637749925) (lf 1116998271643877440) (lf 15637749925) (lf 15637749925)) (node (lf 57730333745221) (lf 9371909854331165917228) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150666052579047833768) (lf 91269867290632) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195139) (lf 118759604551692) (lf 3195139) (lf 3195139))) (node (node (lf 16308920467) (lf 8855193846986918133790) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254343) (lf 7084369478396991160372) (lf 65426915254343) (lf 65426915254343)) (node (lf 16040911023) (lf 1130512369127571492) (lf 16040911023) (lf 16040911023)) (node (lf 3359035) (lf 891813891221798932) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p34555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe541a152e98056492296cc31f021e14dc0a9835104620ff435a52c9a1124b8c84292e920de013497592c89047421429b810f2112013484992e11052208c42888a10fbe1e540a9806b046e037401392d8a5db20a49698150a5d71e7c403882b0e794ba6844853f25cf41dc972d1ff25c7036c81b52e1863e14cc1ff8350a3ef07248fb52df8392057a226c4c708994b3e9678448a5bb03747f452dba382209296cd037244e3fa2055c00f0032088405552d7801e006405352d5862a09ea969c8510fbd4b4623483c8a59f131c84a52cd8a821ce493792cb89de180a964d2bd00d54b1e27c8560a58b4afc2b052c38ac24b061a792bfa46a21aa95ec02b1fd2024c01380a6a5771c542e792b989de198a95bc31d0a0e0cca213c79f100e20ac1a7434d863e0d32212c42508ce109a95ac6330a3613d2959c44f06a61122958c32523114abe11b8054a55b0d8c1c7856109fa4202955c02d00523dc2954c533080a0d42130c8510f39097e12f829b04c14a9e28786e70af94a96027806d001901560878054a5471f6c950c8910f554a7e20a8360a53b004400780caa537003c06640558a5601540a9422f8c661b4435a422b845e0a4c1155299a2f603e294bc4a506a6107a8dfc05f237d4a5625585ef0e81474617b91d0a5270ae415982b51661034e231845d05e61d12067c0d30032033a336c69923f1199e1d283d88baf19b427186668ba7175c27085d2a5230a64148874f0e8d4a3e0d3928d91561fa644287e88fd720543f5528b8a521582944c8a110461cf2943c18903814a1628f8142a507161c30152818a361992124c24f04920aba93fc093019949f626f927b89c2180a874d0e521d2181c8735279900e21d293bc517236104ae0868033033e04aa93ac09301551ade38387050ee51ace35984e90d6d49ce11e9271916e1ff644d87fca4df150439c86b0a4db1c1c8d4526b864a147c1a252698d621abc12b8420a4cf0954210488991462222932c11903220092931c7390c0549866d186bf1b2549260269248a4bf006c27a473d8a6e0d3e18f834e8397072c39e8602a4bb0c7c02c8350a4b71f4c446c87b111949660fb82aea4af00fc0535255822e151427a525390c21e52928c4a107b1493e4518796a49b2184435524ba46a20ea924c31f069e491e0358823248b22843ca524389ea1c2431b84788faf0c7c08787d71046054c33e8350a4830e542bb523f8a7215e291ec28f101222cc3ff523b821a46dc09748a785ae0c023c4c8a70f12215425b4899856e0c0a3c5c78b11311c3e15c870ea4730c7419852378f9a48d64508822a467119423b83caa4630434095470f8e021c3a31ac7090c6948be18e84fd06f60cc2916c7a30fa148ae0d682ae8c6b18d423c522989fa0dfc2b052278126029a912c4af05f21d1a911d219096d488638384a70d561d1290fc2df016e03e28f8c2d723e1487616185a90e25486e25c9219860a485e42d885d10211ca638382ed09461d743a285410592122c3948587241948562519214a30b120c2cf9184a42b1c1c3ae921385da1d1a422c8450f8d48462468728a41f0eac38584ab0bea1d1c14e858ea41b1c1439387290c66145427a40a981520044057520b807e0cfa3c0c00d0f021dfa904c7070d1e1d14233863ca40f12e439a9205a2f2214a3d9c89b0f65480e17b8748a403144419e51ff822e09440bd8160a3fb13fc09551fb822e05dc1288160a3f30bcc3a151f7822e14fc0bc815ea3eb1a342668560a3e707dc12d51f185720c128f7c03f015547b604980d08e931c1c3a451eb864a04540208024a3d3145c1e383448f0f1e1c44751e78f9e21b28f2c51f00820d028f1c851103d1f3e45187ce838f080c13b407181d601c20e1c1c703860aba8f0c48923af0e941e547c3a3ae1f0a0b1c70702c615142a48748a3bf15240b051dd822e058a8edc0970195476604980caa3af22cc42951d589de19928e9d1b90971474638384ab0c021d1a8e7c1170a96058a8e6c81b0f4722443d151cb8ea21d5c6974879912221e28e4c6330cc5471e24483caa38b122c16691c38e0a1ca28e0c8a3103146fe2a58160a37b214c420c8b3108146ee3dc88548fcf22a43f351b9a3022152423c85d108d21163c58844a36f207c42887d4a2ef13748bb88168e871c1c3a151b59032228c43651b38c8e0afc38851b18b0e173a2c0c4df0d6115fe2bf84df0b0146be18388ac916315043584883916222cc43f478d8f1a220a8cbc2c1232d46b68bc88a4a3470af48d151ab84c60a8c0e651a98232046c15751a78e0a0b3c2e5872aa34b1554309518b8e02462a8d1c701090e191c38851a190161ee645487b8a33f463c180519d85720ad45ae47f791521fda8cdc329065611e28ccc1350369460e8c18614a32f121c2d08712a32b07dc8c9c18f05960aba8c8c48701e1463e8c0880aa31b0fec23c47938f2621042054ba185ae0b545d0518b890e1c428c4c51b0685461e3e6886191421f5a409c30904fd1e463c888128efb1df443084dc8fdf22143f747ed91661fb28c2c6110e26460e44091819152229a8bfc80922fb22cc3e1517b91761f2642e87c8a2f322cc4585177914221823c7c305061322c44598808860f1e3c3df427f861209fc183517589020adc07844bd892e0b6407c44bb897a114425d517385aa0c1a8b8c3ab07ad) (ReplayFast.packedGroup 6 0x41bc842806103063ec4022800f062a09f413d81f70462489c29b810f063e4cb40aa87d90fc2228c40388191056109c84785390c3e15e427b851106664202996c1b7037a423c29c861f0af207bc287932b859608b2969d089210a4b842139093211e14ec30f92d280c34c94030532989421322993c6330d5d4c969928efca6174c2c213532580b640dc007801901ae4c8e0538fe8a63b14342c386170ba14c6e1668224848f091c77e5317822e46fa98ac69f04bd4c4e3c3864ea61f0c941a1530d869e4c2e04392a1104d4c1e29d8578a60b11bc234841ea60320644518059261d4be610c827ca5df095413d52e7874a0f7296cc5850b5545de2c29176a5ab088405452d38af215fc2888398a59314442bc529f83064c72944c53d064e0e4c94f522b89d613b401251ff863e08dc95492fb10474b4c41447d78a224c4a268d08f084f14bc1a74247a116091c977842702ca13dc268853d2642208c2bc44d1a3fe424c21387d720de41dc02581650996421426892e709d214e4847922b02ca41dc26886250afe13dc1ca90810a0e4244983909489a3424c02584f709a2132c701908d0a02140c8489081261a13a429c908f25124224970882910a21f7c98d823125a94af61108278a5130c941ca857f0cd248043318629059a48428ffc42720ee059427b84cb1c0614ec94485790afa4234314861f0a02140c84890810c660e541c89089210a4c5c11786b1094e484c13d47d7884e059427b853f0af215f483b91ff206e1f5c411d0810a064c0484647d7872a4c0a213d2ef084d1a2e1e284788a5b1a3c27a44278a5a4c54842868b2112013421392bd00d5109e26584268d17132c97c452da11a140c840852d2642060c83b452da11a140c84084cb210a0134296853f0a7641bc849882325e20e54035879511421f5c67b452d809a423428190810a02424426784cb0a5a4224964879f100e20ac97090930c661a2a964c06b01b603740139077206e3fa411092748d17133c265879f0f3a201c428882b0fbe0d4496c83fd08024b24837452d809a4bc41ca806b0f3e201c415835107fa112a123d08b048e14b2299c3910af5091e977868b0a1a0594123853d2615091e345928921260594842804d0a664b9c273853f0a7241bc8479077048e48ae84492e1105221443ef92d5021e08c498d424782ca41dc96a86250afe0e5484092f1021e424c299804d063e14347018e0104624c140db82ef02aa1f643f088a3100e2064415833125520ebc81b85d1048e06cc9155305a60a425298fc8a310c61372982ce031c020c5c0f7827d036606b40fb82af05e6131c3bb52e78a1a059498552898a1a059429d86250af1223e08b81608d174bbc345481f805e4adc32487878f0e207a345d2890a7a42340b2931f21124c84840802f2646424c973906f009641dc34593050af2143c84886bf0c5a4adc40f8851111e193c10182788d17424c29a810f063a422411893050af2138428790910d7e18b495b881f10a2219c3ef889509ba05543458585036e1cb4301908ea5cf4a2498f92e6a6470594844907701b640dc12a92d4a64314f41c885110af94c7e944816507264c76982857ea5134a24977d2ff20ed4a26842804d211a059483b92ef20de4a2496a8539211e14dc08782310e7a20a442887df263705540de8fb0a6330884334528982ca4234977906f0a6e4a2484492d5262f013411880db01ba40dc7f48255062a424c13e92e107fe0884414909110a21afc31688950d194a2684692ef251241ba987c8250e794a26978804d063e3dc4986851121020ef41989289102d4c362bc93058c524252977c04d063e045c29f91ff02c240dc129909325522094451881925de4c0e06d9088a5df0c7c97880d71fd24c1484092e58a224bba941c08700da3dc2296d08b1c0614b4986853d261e422498a90770dda1b6c84992e520de043c025853526061e7442887df02a6054406d80dd046206dc81b8fe923b203f407f87451f6206f4847862525054b9629e92e4a62b41dc312853d0a1a060c2bc5313872215da988c25302c14c3e29e8393261e1bc483b530f8a1a4c42986d08b261a41bc842930f25e2422495ec0db257a40da986d08b0a7e4c3483b86f123fe4b8c844530da11614fc296850d261a41da988d3010aed4bbe19292eea61f14dc924530d82f64c2e9808578a60f1c5433153018c464252964c6b504ae40da296d08b211a4b24296906f009641dc98192ff26021e5c4518819260e060c56f5309883a4b8a980c7971146206498093078722420418e802f260b0cc41de8f70a60314f435d9301210214440c1857ca6030c749805303864e01ac013802f21020e442888342a60300bc199452da11a14b4973d0890a7a4b9a97fc6ed21294bf63dc87c4a5eb065c157524fa49e2062979c02f256d14b629e832707260d8420a8413206e424c02492f30f3e1e74403885110fa1f7c296906f021e14d411b81528a5b14f4193839306c2104c849852d20ee1bc40bd8ade8a5b045c35d907702f6057c2bf81b70c0a17cc84785850a5a178a964d08b210a4b2497a908aa5df00fc97752fb821e14dc0a952f78a7e47fa97ad2f125ea424c2999248a5eb4bd483792f704a641da97cd2f124914bde29f811702f2058297ac04d25e24bae975806aa5e701ac978c027005e4204192851125df)) (q (ReplayFast.packedGroup 6 0x3bf4030804920ee3804701816502d641bc033805f0a960584996903701ae4d0a033c0611dfa01240b5906f022e41dc0b29085063e14a41bb806707fa0d4441388910f56106c7f480ab2112036c81b825100b647640ad80f51f6206dc04540ab9dfa0184024907708363fa48428529063e0ddc03383fd06a220a4428889502d641bc0b28315080a424c22684d101564244316868d04624254377827a89a3106c7f48efd00c24214294831f06ee019c1fe8351104e22443d5882910a222547d884d1036e4a0a268cefd00c2012483b816502d641bc18a84052126113408b815f02b613a426f82310d1a18b484a90910dde4c62226c04920ee059435d933088373bf4030804902d641bc83b841b267d019e0308efd210a0ddc024816b20de045c83b816500ce094402d815b09a2209c44887ab00c23bf4024816b20de059402d811720ee09440ad8fb1036e033c07a808a80cf019c0078019206e106c991440584a61b7413d40af822e094c2a4815c80cf40dc77e930300c23bf4024816b20de3804701816520ee106c7f49085063e0ddc1a190932552209445180670a9e10143bf844d073600fc057933d02c11a2e05980848b2b0e941eb4161822e05840af8245038502be10c80ae889b263422381051f623dc453280b32549106e06b8efc8687045c95540499dfa0184024838321020c941c5908906ee42141b18e031c0241dc20d803f24160d0c27b84e309ca137c28b851b211a424422683fd0826105484990370a4e218c35e862d0d1a224c43d87dd10e201542ae906f0c0e05dc02f92df211d11368c68446883741dc77e806100920e2c8448377210a0d8c20d8415212a1bbc226441b8ffe3bf2024cefd10ea41bc025806110ea41bc2959339064e165402490891dfa26449378fe9112e40dc20c841b237e42043ce868aa37f0184914879d90e621443ce9244932301843609309212521d699c90770092422477e817725c50cce18e84fd06651a2e01f80611c0638042b092c709ee42341a291e90d15165602490891dfa018483b8595237e49e484985272576024c4c8805d255a47b48378231021e012c0a987e1100e21d48f74991a576018493c90930a4e46fc2ca90770092422477e854f210a0e7c02692e107fe20a44c88cff15b62144136887323da48a42b0800f210213dc1a152bb9dfa012496e9088a55b05dc9965279a37e41dc77e825524de3fa48f6804500ba421499b9244a4df012484480dd1df946fe44b9036a313468417f48978092422406d8efc8b2b41dc02490891dfa018435d86c10d86424c84890950c661654837852b0096036c81b8255045e49bc2a3908f25da421240cc31f266516562a48253045d0cc631a847901320fea024cefd00c24ce419883fd082610548499037009241dc40c88630b2a201c3cf924490c708c411b906f02ee4c5a40cc0611dfa0cc499c84132126105481b90770d7a424406b92d51fd11656293889686634ce477e90770662012c997817720dd0cc683b93391dfa01848df903706624cec96790930a4e165497f47df821e06f40a8459580ba01848f6823104a241bc08781530fc2201c43a934686634ce48df903700ba41dc1938efd00c21e5c3cf879d2576228c403885120de218c40c88750fbe043c2958153046247b40688fe9002200ac9a590930662158495684f709fa0d0c8404331864e018433a86bd212a42441989081071e4622198c061063a13f419884dd0abe0ebc2c186050b2a423428a9278a69701842a387d7045e0e3c848908109f64d2618e8332a37f41dc99c8061237e41bc29592cf21264abc3f0880710ea4cec9a3c561255a13ec84893458dd2112a8dfcefd20ee4ce47018e01022e017c2a58177237e057c06b824503864d0e7f4821901514aee3cf880710ea41dc99c832700c2380c700811700be152c0bb8361237e057c1c78253048a07240e190812126423c27e85270abe4ab430286070d761af48469095212214540d992baa683043c0a952ffa5fe3fa2976d2ed1f614ce684293391dfa01349225339a672421299fd03700b647ec99ec54507b54bb60878427037a4bb2967d0770dba4b3a99dc6bb259d13460e484d0a6733bf402693378f3e201c415806123eb14a41a7489790ea225c8fa52e3a65a4b8a99ac4fb0d864a2a8f7d2290ac2420427d9091044247ba996c11726594cce2008350a31b12241b08019074a12848c6532f80964cbc08b906ea663018435e9091212a088418c827ca65f012c024906f206e4cb612891bea62314a496052ab8a924c42922d2ab00d51e9e92287a6a64b00fc91352ff805601aa93cc7150b99480e3cf92790abd422e300920280c3422c83b92ff00c14a2602e92888faf0c9c02e841d06c117960878531037a16140a987d70bc9481e24a920687bf187c2bd43db87b611a41ef52d38a0e193a94fc0f501990186030907690fb22843d34061a11601841b1929e8fff3fa406b90368bc7178c3ebc7e1100e21f2123c8b30ffe0a3a030d08b048e018402e90371dfa41dc3eb86f126051f5e83b8efd00ba40dc9818393253d055629e87d680c3422c83b92ff2116091c842932520de14dc77e9077008a01840c1815521124b4c06e88291fd2214418a889504fa09ec97782210462424c84883ff0c5a1afc34652f189ce15e20aad08b1dfa4bc41239077264a) (q (ReplayFast.packedGroup 6 0x45b2031d16700c64c248af933d065e3e7a99ec1652677209c87f5339a2a21bc487f432fa612457c013800f02ca3d4c0b090cd02ce4284020803d224640c496f913722860ee439e882523820cba99ac0dd22a14be629e86f1072615f296fcf5301ae0374834928922a1058629f8f531d663ac496f906901ae036c87f903122a2058418a86f125f14c2600781651ea605ac0b690cd21fe4284020803d224640c47cf8383261244dc026933520d209440ad81b71f9601b4985533581ae3d4a984cf5321fe05ac8668165265a035c8344063a2ce3e7c99a8062904f3d4c99c91510de2209c9849136a6733d4c1c39142a66b01a47a948279ea64c84891868b86fa450a031cf53005205947598eb100c64cd48af830b214204340b390cd21fe14fc7018fcb20d201b406b80db2062454497283150de2448c13e831d0432058402f9137084e2094413878125421a2a185c1650a26050409f82cb21fe06ac99c90691ea63acc758821d041e40c415780dd061609348a886f104f54ce67a980d721fe087481853359ea605947598eb102d605b486690ff21424cd400c805b20d2035c8189337843a029299ac13b02c2137c0a0813f041e06ac0e182af0496056a09dc1af042e04ea1a0c39106814cce376916ca663152c0af532f828204fc10b932383560aba98ccf5326130dc48a147a18ef61e8403e5303907e0fb297fc3b915ad4bee91c91b50abd4bde22e8422a5db144c09f52e38f9e21b42af52df9c0643fa8fec53923f94b7628f813ea5b704b485052d5894a4b9a967d301269147368e6807c87a714ac0b58150879b0f3423083d2a36746cc53252c185e2097240cc05710314aee32a84f4909703d4084468d8c5a4adc346884b10394ad625b87f510a94aae2a4815e8117065c27a408988ce11bc1ee40058116001404452a984a2033a925d24b069d4a96236847707b14a8e29484fd25854a7e25681009aaf10ec2188d56a52b12c408452918a72143430b8578a50b14342bc52838962112293cc3b7245d49be8f783eca4d7187c91f5269874a0f22922c2f3055d490624583faa44b1b8c13e52218f7245d290ec4f90c1a156a046c31d00da299401a881710fa1dec042808d253d019e1a7860b00cd485691a873ca31713e4306855e98cb12c41d783ee94cb00d48c54a439486299405b8c64948702ec05c8a42a42702ec1a85211895a0bc408040878522098a006c00d010d482e2888340a4031bac8f251ff8a761b6c2be51fd8c3a15da006d2a1001947ee96d8350a3df20fc40d51e98a2e13428f2c6290afd477e2578100a39f0ea403851ab85de46aa8dfc3b9247146ce8da9196a34f45f407c519789fa157a8cac54306c1208e4119088a31b14342bb518b877248ba847d08f0e794616233846f07b14256288930ea12746044265091810e4a8c0a8508f90561e740a8508d839222ce2a2815e9137117444d48a98942199a451c54b06c1228629e8360913711841ec4331a3360cc2449c54924d105860bb81608bcb01442f2481f8702207a448c70123092216020926a82c7045c0b1487b86e64cd2434c3252569219e374931890cb01648ff485d863e4aa20e5c6210395216e08691fc90a31c0490e47298e524852427c511248104a60868128825f0434097412d821a04b2196c31d06590cbe18e832e829f043c0a74351863e0d420a8c10f02a11cc638187308e6f1c0c39b47338e061cca426c701232d205638091b28e231c0438847138e021c4a39ac7030e691f2e40a87ca8f8320543e0483790ba216a403c85d106d1fce40387f28f4b201c3d2479f900e1e7a1d1c85107451e1642887849053214441447ad90a21eb241ac885106920be442882e8fc722143f1482d913620b23fac8a90fe91fc645487f0906722a44194801916620023fcc8b30ff11e0e43d8782909721ec449483f912220fa0fac8a303e91dee450877a89bb21a426e483190ce1372401c86509b9116e427845a9003212c22d47f5909a116a1d1c83107450a3e401828e8fe3200414741f58fe207d23f9c7f503e91e0e3f981f4801b1e0c006477b8ef600323c2c7850019422e27785ce884f014c213508980b24bea842c115250904ae282812aa1031c1c94a473d80b21cf283bc4a3252141be3829210a06f0c949054fe98e0e484a7d8c32524011d1e02d91fa813703a404d463d8e1218f20ccc11903311d0638387408e8b1c1c3a247278e0e1d1a0afc11702bd057608b815c828704540a14141822a050209ec115027904fe08a813e82b7045c0ad433f864a0cfa1a2c3250689163e385858e8e4b1c1439347238e0a1c921fdc7050e450d8619383608403046c100432b86560fea09dc1150275040607381008e571c143954f71858a462a1a0c32506810cf6192833c84af016c12b4efd8956422a3ebc5470fad380e02d92f69c030bcc91049918e0e489244bc05f239d225619291e490eb12348d3434b8a520c7c962834a88370dfc20d48718e361dd20a9c52b021e10140a94863840602a2402c46107b91ffe303855a8fc301b404347dd8b0e17323dfc2ef23291eae3df828f10ba20123cec8070fc11dfe12282ae89a30e941e7444da49a157a20dc039245246d41994405a49a158212bc11704ae477a055d2c10abd019e95f855e80c311bc21440499dfa01240b2907700c20134997908480c3) (ReplayFast.packedGroup 6 0x1d1439385b725d149261679248a67f177439a533b88d20f3a99cc517261d4cd68cf8710a66719bc058825e9f3f12747cf532f86024c868c78712a633122c3924807900e0efa938d2710e6549262459248a5ff15140ae52e98a82483296fd1790e694b6e1298422a51b1e4444f52498eca450a8e6c6790e6545ae0988226a2cf0d6c27a515f8c7e08a211dc1470475454604e822aa287170c8e15137915a20dc25a512380ba476287fd28d034543368bd80fa88af028c07843c388ae0f0a850c6c520d31e2c45b50318d0e1cca7e5c0bb04793e7e1708f538cf61cca431c5390af5211e42388ba900f201c45647ef887a01a47a2468b816219bc12e45338a2604f2185c5110a6504ee287813a851f13fc01687970f2a1f3c430885b025a0f4c15d818904f314ac02583d3268207cc16e81c10fde0a3a09dc5390c3a1b7c2bc408d89461d12031cf5302764334031808d02ce0c2c01e90a0811b43fc3458f531f96011c0469123005e01ac13088730f2a218409d90cd10c64d04118827922be13f42b086bb1f3e0c5413b4f9fa1fe1a2c7a98fcb008e0234891802f00d61e5c3e780630406087496d4279827643347a98fcb008e1a2c0469123005e01ac3ca886110c64d0411890ff0f2e1f3c8e080631d663e7c0c190a104f2142c101812c90c743fc3458f531f96011c0469123005e01ac3cb87cf00c604ec86684cb0a56457c759886321413e7e7a9802f0dce4adc8b5482789de19a2345c08d0d16448a185c063027643347a9816702d6428487f92ff22bd02367cf830b22be018c01f808d256245ac27d813b219a3d4c0b58fcb0052011c987851f214240c43cb8826a0633d4c01487cf10c5023609d90cd1ea60c2c8af816b1f960d8c9a88795246a02348a8838f239902361b190ff027643347a98fcb008e0c2c8af852b02d64d443ca8861268208c4130887300c6023418a85610d761b0c13b822122d50c2e7a9802900c600fc09d90cd25ca454481891370a6e0dd4924816706164282818c0630a2200fc990406380c643fa208c02b07024d22200c8090609018e8188f5300c64cd20e3c1c70259018e7a980d700c5023627b84ff09f642848b5804126bd018e7e5840122be3d4c023813b219a05ac208810f0a564ba489b914300c641a402e8415232a0e3c891808d1f3d209e9aa806a88033d4c96f91370276433420090a102ce00ac7e5804703064c64035882700c6187c3ca92350f2e470409d90cd22ce473639e9136a2cf3d4c01591cd09ee14448b351cd80c614e491f857b0dce0e448b592b72245100603185130302187c2005167a692448a759c03d25fd218e431812c88034ccc91f4141807a14741118140869b0e3c98743338a360d12122c52906ee00b40b0c4ff240504ee03185451f963d4c7598eb1039205840b2815f02ba005c00783330c3e457c0b690ff2142092c122813b055e06ac2c681988667018c0e4854502ca057c02f913702ba3d4c19984e10c0612ac1798745069a457c8b385130a224284891802d21fe0c5c0f7819b22863e7c1dc806d239a45b21a6c063039215140b2815f001e05747a98eb31d6205b487f90a1048a0c5c09d932303dd0cce03181c90a8a05940af800f02ba3d4c7598eb10666457c0b690ff2142092c122932e86670594031933b247d058603181c90a8a3f2c0b0915f23ee05e430f805f00b6057489b906922ce0ccc3cb87950f9e48d499f923f226e3d4c7e58047069a100499c533f80c6187c7a984f709c2144c30190a109560bcc01692310e8a066c87f831703dd459e7a9836306d64cfc2bd41619f963d4c0b0935506673d4c9a88f9e82c33d4c7e5804721fe3d4c3ca923500c607242a2817702be017c89b837723e9018e8b3806302c2457c9ab833321424d0c27f852526a54d0e7a9887304c24d0a9a8c029008e01aa199d36304c221cc9ab916702c2457c29280630666448c28f804126a2157c27d9360a6a3459c0b0935122bd4d8e7a99343a6864d5c7a98f9f0052018c03543338f2e47049ab8f531f3e00a40b0833322bd4d7628f935ca6c343fc8b5935f82fa087c0a0535d80824c3a9adc02900d54d66439826100d5480e901806aa6af05848af8411a6aa3d4a207c411081e11e29aac38922854d4e2af93518c16450a9a7c1bd07a54cde049933680cf14940335347807e4ac2990c391261d0d0628883408d171a2c7a952ff8302144c297c21d028105860b0818321fd0cbe285923882c33e7c03191671ea6450c1979151070e14bc87f806302c24bfc9999320865f058419752ffa2863e7c7a99123079a0df497f533ba66643fa0b0c1612142450c1b18f531f3e00a49a3806322ce01ac3cb91c122da4d3c891516d8a1646fa0b0cf531f3e018c99d935122864d4c891933b02c2144c7a98f9f00524d1c03183b900d61e5c0f391c10af248e4283916d0dbe45aa9a9d33b02c2144c7cf806322ce3d4c9a99355269f0e44297d1370a5e4d3a9aac1e70af54d4e99d8f9f00c63d4c9a8c5230a7a44dc9a7c02924914d361d3858ea59f14f42bd41618a2604fc00792cf02c243329a5c1f704b94b3e289813f007a40c40209123027a3d4c7cf802921fe209c10f92df22d644dc28392cea68f3d4c9a1c0471f95485690a8794a54f14f41c892a6a67f1444891533d8a62012c0de806b2613494c0a8432fa402)))) (q (q (ReplayFast.packedGroup 6 0x39c1ca80bd023a14646f581b1007a4ec40078027027a080c06a83432766365c6c98d771b4613f41bf93490d86207444680d925a635e431693c51b4d0d0e1a1841101ba376a208c16b01ba373a1a1ce8f02d6388a06ac055017a14640b281b1027a080c1ca93b1072637ac020803d001e03541a18d9b1ba237a46f18dcd1bce37cc6f886c109fa104431693129ba3036c06b8dd89b37364c6bb80d91af102f60b2847708da37dc05e8d9a81ab03a4236847301ce016c12b8251265a107c06a4395872a38146c14395872605946f5803d1b06374406e8e408727059423b829708ca0a941ca83930a3237ac0d8803d008204f41e582291c5e383470a4e2f8c4a392437292f09c2b3a4c6c14e0d88ee0e4c0b28deb001e11b46cd4393872a360c0b283951bf611dc2368e051cea0e4c1ec4dfb9bf6360a1cac165072a383428692f927c64f22706c165072a003c6f580bd88ee11b405e8df69c1338bc0b38e0c90cf38540b38e36872b0594074829708ca03ac7048395036247ac9d8923327d2174c6dd8724872b38240b2829708ca3a7c31286f10afe15e41ca84e909ce48ac91985cd008636ec43387249d5700fc9de4e9f9bee059484693e69d0311dc1ee4e0982ca137c27085170a1a14649198df702be07746dd81d31c1137de6fb8e811b2d391635582629c4f1e1c9694e198362173a6fdce1902ce37ea702ce4502da37ea6fbcdf71c4e059c7024df782d605b46fb4e939c8a05ac70c4e819afe05a46bd4e758c4a14fc9ee495f81d203ac4ae895f0049398e36d93069c93189428685d09c57189428692ce9c130a5c23285d30ba214543924deb83624dda02ac0551d01377607480eb022e017c0124dc7872247f26ddc0e72775366e84683dc80ab36ec02a8dc68997059c035405580aa366a05ec05f07b10156724805508ee11b41ee817708ee11b40e4933107b10156014804700da11dc23283cf1c56043c2658deb00aa4fd40b38e491c123acc2898ddd27f6023c006831d110a398a02ac0bd26a2494c02a40bd88ee11941e7836307120df474f8fb11cc5015603680471c56424475584cb1bd600a49a887970f2a09848e09235017a21cc39e8e751d624d0402a85351d3e018c7498e489d6306dc014847708ca0f3c118814d046e39240318e931d3e299473188851c124fe427f86050ac23ad435d92cc9d27150c30f81830db60c2c2bc8e6309ee46fa265ce2b0052011c9dc8e9326a21e5c3ca91c1246a1cf473a84cb10c24d0411893fc8997132c29585351d3e3ac43eb8391237e398a749c37107120e1c73a8e9f25123a4a9fec795246a03a4073873d1cea01740655091837a14c484853b99c5611dc236816527ea059c7248e091d66144c6ee83dd0c3e48fc37893b8a7f705940de8eab0c3e48fc3768eb4817b043c43e886102a2053c04184d3017a1dea9fcc167071214ac0b053f7893a03ea9face2b02d63a7a8f7d1ef24714fce27c816b0abd4fc62ad91b514c94fbe24382c50e254fb68bf8302a663017c99853eb8fd2203a9f4c61b27cf11dc23683dca7cb12747cf917b243d4f8e00d801d0a724f329f0cd8b06de363a9efc0d91aed4f462c38545053e0a9428693d125224954349825ca7bb14342bd52e389fe4b8a9edc32707ad4f663118578a7af1d2c39253d59cce393495b93b11d7137be7018deea7a7195431e53d1822e05ec9e653cf81ce04226f2c0d71bc94f3628682a508e6161c94884f50dce1b6c31e51d5a3aa173a916d22d00f9050e01e8142a7971b6c6c14e5ba7960e0c1c48e5aa797363c1bd8d86848b013412253c988ee11b41eb530d80a64c329e3c03f24e94f1612a80caa78701341a853c18a4e1b042b053bf81d2039c20a80cca77b03a405353bb898e0c64084522b81d203ac915481f8a0e207a91dd23b24714ee606e8e92a76f0ef41c19238a76b48e4927806aa767361c0208d7a8507125c1414db785b20c0a6d9cdb707760edc6d94db79b6e0ef472d53b1843e04f22dec07b01e516c62d885bd09e94ebe23f932e8b171c2c2c58478a75b120422b53ab8186031c0124223892a1c0c24087f48287088c0a153a98b7616bc27a53a78cb2198427a53a5892a3d4c90284b6a747124c24a8cd2a74313a426f86689ea70b847a9539fa37612e29cec46f08d2108a141c0fb03531f0c25b41a583520a0c0d2539ba2f24de42ec83e080c3129403083e085d70bac17c8776a733444c79d836b22514e5e1be837b1ea13cb688b8f2d071244829cac35d07b54e4e20783d8a13b494c9a05073856a4d92780cf01213a05ac83941438a3a050a9c8c697094e1d129c7c7530d2e420289bc6971df9214623e913710a14e263ac85f127114e363c8845aa717128c3aa938985ee1c9a9c3c3090e654e162a4815ca70711fc40a538180f6069a9bfc189028e06fa9bec7d71146096a9bdc5dd26f30b9c24e8734a6ef146409f515f813a457a413c515104e1742965c4e925954dd62418712a6e7094402d91d8a6e3103c225536f89563fa29b6c51902794dae34c8744a6d3062445288ab0fda1fa43c681bf034605a430753678fae0f6a7a9c4951ea54d960c481a6a6c7120c42853618be60f729afc76126af19743925355875a01c22dfc785106116ce2df85b309e9473624c91cca6a70b6c3995343908e102a974c48b059e128c3a782f32386) (ReplayFast.packedGroup 6 0x118426447ff893602e407c47e1874a12342e583ce8d2b12dc90287328c3312bc17c87448abb197439145518bde2642299c48701e514b62fd86950e8113ae07987c1115e1c4a208c5cb20dd0f862fa84f487a71a5429643c585f2477a143c3c5078e11e2120c529005e13f4120928b086a47ec9a44241805e21b48e09348847f0904143823e86bf012c1e9434f807e0d120a8c4f90ffd03ae29386bd0ac1019e103812c803b015400e86271b55011602c8066803b0f846cb80bd003a148c0a88d8b069e01149f080eb25860f846cb8055003a139c26f84ff09f635ec6d181b1082103ae0a883e11b2e01549f0801d09ce137c291835f09f615446d180eb08210d7e0a883e11b2e0d3c9f0801d09d602f46c785331b3e15046d386c11b2618646d5434f82a2362c1af801d2456148c1f08d97017a11dc2368d8f06de0f5c1a785410bf6369c3f086bd1b450d7e0298d72869f0d3c9518829276621cc27f928a82a300741af801d0a86367c2a38da70a9635fc29183e11b2e02f49158d6f277e364c3608d73037a01440a8886110d648a49d984ff1b1e182c2ae4d6f803a150c6cf829f0a8e369c2a58d7f07c2365c1528d7904c608dc6c7860b1905257e0be93b08fc31f8402a401d803a4f9a3f0c6bb1b560d0c6c1458382fa08a2299c60b0a4a157c4358861001e01140338d8b1bba35fc3ef8d7281d70f846cb80bd00aa06c42c192e31af500763f08dab07c2365c2998da700aa161c05e801d0a2a1c542e781b10b0635ec3e784ff10da4f0430c8d92803b1f841f08d970a66369c29380550b0e02f407482a508e603ac6d1863d0d7a13ec316856110da1f3c444858312be0c9428b801d09ea173c8f580130e1a35ec3258203040e02b46bb495f9b2e369c29386bd09f6158443691c11b1e361c5328d6e8fc336ac29980550b0e0f846cb82a508e60d8c9f083271ae6396c28b8d6f00da1f8431e84f500264ce23f0c0551ade145c38a93470b9e17346bb819b0b060ebc018922c8c3336ec6c1444d889a0542202c40502a1160e1f08d97017a01540cd81b11ade35ec019885a8a6736ac1f08d97017a015430c81b7039235fc6b9852b00a205443ed92a10fc10f8602a850d0c4a160c6c585330a72366c1f083630aee1b646c9836d1b1d0f8602a8d9b0a6614e42c18d8b07c235fc02c80bd1ba2257a6cdc5330b06362c1f08d7f1b0614e402a858700b2189405e846d053e060c06a93dd0e8a0d8c6cd86028a67160c9e443e18b06015423b846d02f214cc1f0458380aa11dc236858302f214cc1ee45839afe35cc028805508ee11b41ee85871bc606dc30085831af6376c6ec8e2a8fc31f846b74ddb817a01541b1839106a6361c6f38ddb0fb1160e0bf85829bcf05440a785350462369c9e586b29bc701542c3853d0c4a1434236829f0c0637646c18e6301aa1d126edc03b23821f3c1978dcf075e066c7244dd98306360a6e8c1b70c3236aa6e6c50b00763732208c4110b9d373e01d850b2461007600e925e9b9b48e48db92309b3706dc4afc537211d219e236829f054a11cc31e87150e8918662c387390c32180a346d1d30e250e5613480ce8727195c31e40d58a1a1bb49ec40bd80aa035405e43438e2a04f618b877081ab1a3423680d50a7a0e4c2ec847707ad035606a8395027a37ec312850d02ca15e43768866827b0e54312850d02ca0a5c2328deb036200f4283813d0686366c2bc86ed0e4a257a6cdc6250a1a366a09ec50d0362141c312813d1b37139c91985d0827b14340d8813d0a0e18942bc865d12bf48cc2e9468d872a189428681650a76398c2bc8dfb0d9a37ac01e834287270e54312850d02ca11dc14b846d08ca0e4c2c3853925224f742c18dfb0dce1bb439285cd07b20e448eb45838a72161c312850d052e0a9408a8deb036200f400a813d0b9e4f349d3822887270e5406a850d072605947048e951d7a37ac0d885071c9a009c09e8e672762080c1c08eb927aa18b435f8e26872b0e540b2853307263a5406a80db1bde3932299c53f211a072400e805b27a205721cac46d0bb23a0206ac6250a1a059406a853f0af2160c06a83951af2016c8fb93e6872b059406a853f08ee11b41ca931702ba07241f0439582ca02c4286862501aa14fc2bc829f054a4f2c12e40d58726364c1ca8d7927be0e546bc8d7f0726364c312850d02ca0aa4236829f054a11cc6cd8dfb1cc6108c1318da70a6a08dc2018c8d01aa257c9f18d9f0e92324c2ee81cd174d03560b286250a1a398c6d38393004e00fc6c380d50d1a323c95e9260872b35fc0b283950a6637ec6cdc03d1bd514ce1c986250a1a0594074846d08e6039c7318eb31b4e35ec29a853304623aac6c393bd01aa00ec00780cd07fa107c29e85790d1b1aec373868d1b4514ce236847301ce4764067805d083d0e561c986250a1a059414b82a51aee0e542838dfb1af6398c6d38533045a49846d182071872160e3768daa8a67059423b846d0dce4a9c94883d68a0f01046f543958c4a361c1ca8d830a1a0594373857909d2198c208c7151b550e5606a83931aee00e418e8d7f021e189428681651b46141c95b8817103a22341a18e631b4e14d4930862d25a619243be82070e1a160c70c8d7a8687059414b82a51bf608a40d8853281ab0e4c6c9816506c60d9c7158d8a817b01541c9816501d2)) (q (ReplayFast.packedGroup 6 0x13d2a4cc50d0af2139c2e75497818a03040125495844e00f491351e98e1247a2447c545111d4f5e166865d27ad524e1e2841d07b54f46246906f0b6a4f427e5c67d1f9552461fb8478a91f0c24a46c2b50609522e2528594a9131f1ca43c7b301c1459e1ee83db0756459aa0ec2f12839268e4d089a300491a2e24e82e722fa45e4345536b85e64daaa42c2250a3a08a2a41c66f085152060fb947f85e2096aa3ec3ab07b951ee02e80d087930e941ee85e907913af60fb8ebca8f3089c157811d030e068a4f2c2270a32279204ac095014d51de24685c10e5551d68e688bb0f921ffaa39d1791ba151c697981a6a6ef14648d845bf85ca1fb49bb414d85b60c120a5c14d029616faa37c4a9020151b634c825ca8d7463c7b85469876e0cbaa33c2e50bba0702a32c4ad25cd518e2a386b0a8c31d44a29936ea8bf4bcc0d0545d85c60b9454845b185da51721e4c3dd0bda13d42d8851b07911eae0c487aaa8bb1d6c9e541a58f7a1fa40d2543b8a7250eaa29c5f528a5389e3168e26a8670474a1953d18e0a18644c884af0a824f42a2dc67b0d8951660588d9aa8af1514301545589561c9c3a285f5211d514e2fd93a6a8a30b2c33085c70e45513e29f8578a89b17649bc544ba40e1f1aa24c2c52321511e1aa83daa88b0fd4348865724bd510e2d99233a46613d2a20c60103994a66173849d25324de2a1fc3691e5d50f60fb82589e3f3c7c77882371e09501e162940689d70b1424384ea8c3b18741ed543b8a761d22a1cc353286f12941eb540da81a3c42a1ac0a7044950ce04e8224a7bf17649ef54318f9222ec6e843e1895614b41f08726817f126c1738dab017e4a62a17c2e5239950b60fb869904b550ae2ba8184a8531b7c0c254278a824b2c35854258ffa08fa39bc66f0e6d508e97f93850e85508634c8618a83f1264711519385ea464aa0ec69f01920972a0dc43d1a81506625282f30d565002a0bd2ff281d505624e921ea827120c1dd8712884346142105411a70a225c0ad805b0849503e44b83daa81b3c0c0b48f50a8170be43a993caa8130b541815407a3223dc4908c09d2421496e92d864e82c712bc17c8162a80b0ae438854038d561d22a00c5ef0e914ffe2e1875f0ab94ff62ec92e6a7f7462407653f98a821ae29fac2cb1d3e08929f9c571073d4f9e3a5869901a61c929f1c65f026608aa9f0c19724654f7e3378748a7b70eac2fa858ea7b30d4c1cc53d58e2e466c9d353d1a33648329e6c29d03694f2e2f7930aa7931d348e853c589564b9a9dfc5c120dd4ef61a983da8d17374434580f8a77712b42f9c5f325cd4ee608d81f88be317c44c850d7877a435a99dc45d2675063e300818ea7671c2c0c982aea7630b2c09b865f044d4ebe2ec92d4a6ef35cc0df53758d324a8a9a7c5a10312068a99fd18923214c8e09b93138cbe08aa985c4ab0e4d42163a9866c9b0f42146c35307890e0b1407891af1ee141ce83992f38fd21ef2978c33507994b8e02d815ea5bb198c11452d385b24b3e9f687fea58715d4976416382c64b0602d8100a57b02ec07052a78b923ac2951c4ab0e894a4605d9048a4c30a8c14a82269493322c05c8a48a4bf07ec31e4e279c4e00e24f2c227045200f409f49239242248c27a49e393c6279427a4b658b422d92929c1fb0cae48220c7c2f722d6063c6cd81cf04ae0732919c3ab0b1d07e60fc8024a457197c37a52118c7e08b2903c7b301c5423e354908e87530e9c1d48198811746a404582aea3d70b5c8f551fba34209fa8f5c2d5175147a60fd82aea3bf138c26f86b4a3b33a7c11647d190f21f428e9c2af2352064c27a51bf86524f6a8dbc05b02c546ce165820f2645007e00f80d0a30f461c09646378c6e13d2146c28d037d45b610782aea2d712bc17c8748a2bf193c4468802a12317f427a508f8d4613d2842c6991df940c616c80fa9d7b0bc41574eb9817e126c07c4eb58b3e4dd2759cde707413ac619a85209d5713d434e815904b53a7e15181b48427084c0da469d8d261a7427a4e9583e208a2749c5e90bda13d273ac1f72581399e25283dc9cb71c0c9034d6f894235ba120c369048101161b780449c9b014484843438c4e0d0a720c52b27e538de15c93ae9c5f014c9854e2b86f646ca711c2e5267d363e1d28d8e82a314940a840eb89f603aa033c50900cd371e2888dc688af0af422b4e19859645aa122c16d04893856025934e9c1b00cc8b647f382261fca3c1c1130f0507d608981f487470c841d14e09858216f26e8c49d1ba136ae1708daa9c0b12849734df3894235da2aec2cd0ab914ce16285328a5b12ac2964df1891213424afc51d12bd0cbe01d832e9bdf05e473a4de98a3a4ec2185c53d061521761c092f2807300e495b434d807e0d3202bc05710b9366e2568d9a869f146c1a74de780824b72451c05f1145378e02090849bbb0b9c8be9179093a374407c866f0162108a6edc47d07ce12e22dec4850b79376624082bd087612dc8dd93ac9ba30b9c3994dbb858a121c3dc918101e2457c7b84dab893240c26d3c6930d3a16c26d1c49905b619e49c3827e9b3f128c17987449b370bd40804d93892a12da6c7d1e90795362e25582f90e924d9c1e24d878ef247426c1c0b7097935fe2498481096d35ee3a989909af303249084d77891213226b9d1790e6208cc1234d6f87ba) (q (ReplayFast.packedGroup 6 0x46bc9b1559385b21ffaac8c46b08ea0f721b0c05d06c11f0e3e184b8ab1f152c27a5313910a4c4c1a241fb823607ea919ce6706c107ee15181fb246556360b681672179530632f94c0ab17010419f54c1826e1482a21c4f50326510a1b4d10b06d150f60fb82f1298250f21b4cf2706d23d12ac4c4df06c1561e166872a802b0e84a23801506894b7e96f8852ab0b12549a95583892a124c5805581995e2d7c637953f19dd55fe97f815f05e2031494f557d912e35e445153d5859a4f54395557b892a0b6c90d5579897655de90b827eaaeb22141cd557388d611d41eb5571858a2d42ab7c2db234155b61c191109d7b039c75e556ba66a555aab4c0410799559e6dd8854aacb125425c5563856e03ca885d10b22320dac89655619e72415406b901686d30da4798510b86ee0e0c885555f88fa32c2627ccab189e4e94657555d85720532aadc5190ba955669ae83ccaaab225419e90370a3608aa95cc51525721752938c50f0a26089a121d2710485550eaaa9542aaaf10c465f555585b64cd2aa9c4311a75550eaa182d52669550e65095431761554613f82d5102220dc25b84931a3e46845bf5545a08a43cc11b90ae80830104aa2401580260054aa7c2cd274e1caa34ac4950d295276053949caa9b0b8c0d4554b822a045c0c255499d7225daa5dc1f705e609628e9c43b086210e467f51bf859608a286bc2cb23a5123e2f784ab25ce123a83dd0d721cd16f65998c5d058616f23adccb91c122d3a247c48f0bde362c83d448f8bde12c43a6848f0eb61d4c31481dd03ce552425583dd07560eb40cc83db06ae4acc1a98477237e0e8408483c52976477c0688011068952ee1e287070182552c1a284e52975552e0098339211d55268b58108aa8f1ee47045127a24e44e41bb8f389b6736cc02a54f18a2e0cf2922c29b22db0a4411650b185e61a8ca78507b89621d6c0845071877a2d523e1c7c301f106a624b81a901f141b610b916c9e0b1c1c0fb92449df741c477d816902da3c1277dcefb02d641b2838d07b2162059c78c4effaa8e3bfc0b4816d1e113bfe77f816b20e1551e84b8f4502ce430aaa2c2cb007e4762aa1c2d72669550621d843919ed54fe16a91a0a3ff144c8ff553d856a0ae4494485187c62142a9dc47f280954ce23f847d197538aea998e2aaa7345f490f41f9a35207e41575537a31e09faa9ac14721594cd615c9334aa6742bc78b816b21d9436621d8a809eff16a471b4437886e3312715d0af21e23dfc87190ed21b214c4715553188763312a97c2e3050510de21b8ca484770b7411d552d88fe11f468a552b845218cc96e5529906e12eaa93c4312a4b10ec69c548588761b1a96ed48525b9548e2498406803f10c421d8cce802f005c00f5521a5fa3ae20dcc2e30371468670491a12919547e16d878f23994f4617c93d08fcb1f949b241a580f6168c0d28e08a9c314b425594e10b6a483aa8ec78f1c45538695d94e105221d12979c07b0b464bcaa67c2e30ffd527ea4f88b8950f2a1c61a47e5a99e1f92543c31501462a1a93dd23f0a7249eaa8dc4352a3302e4a4487fea35b388c8d68eb4837345f43fc824701ee06e411c5517a35a1c4a543c0a9201929265438a48a36314348d855158a3a1992a89c51d0cd54f8e13893e2a3373d0c3068f548c6f466c31b8478aa23046c011801b019a098aa87c5c72a1b196c39153d181ce1c1c8d493d0aa17145433555098f1e36aa834d0690d8d541e0b48f3aaa0b03246cd55038a6214d4398550185660c12a7fc2b90e2553f634883f5083d490e2a39242a9f7062415d87f0a8eb0b9ca3a4d21a3023ad2102c7e70fe208140d14b8196ca34945c185a31ac52d965c0859f16c92e066908b8088230b3c20854f9a3f6115aa7bc2cf0caa1c92a7ac2cf055d53ce136825aa997028ca6552bd886a4af21fbc4ab09ea423c2fd8748840318ec1fb8200a9670b9ca5954f183fa096a402c45d1009528e16d94a2a9df0fe431e54ed8e1207fc15754eb86a60e7aa74c2bf1d69539e8c48456a4e702ec93954c9a9922022a72c2d505b63262a71c0b901c153768bc94dd26f153861e994d9891a5362a6fc3a503920f72a6ec5d90399536e2c8860ea9b31714a6bc65b07f5500e1799402a577123483787250b6a171495d54d58a7a13d2a69c48d0b821342a68c74d0aa150863a59420a99f45e471152f3a6ca4bcc2de54cd85e61a643ab8744a6eb0bcc9ba52a385e61a643ab92a2a90f521c3dd54cb886a0382a61d4c3297949ce170868724e636aa8eac51523a953268be93f6a98f182438954c58b220f32a61c7c1115e468aa60c0c526f952fe31f86f6a97b121c22b4eb985be3ae2a39c3030c7e51aa6a9c7b901e1194e3298d650cfa3552329c67b0d0e354a326d4731011133632984cd0c9952ee256935523360092848c2b50345160e2c1822c8bef17dc84854b9a44e5272a5bc229007a089aa5ac49d05ce03e29fbc2e727ed506ea0d8cf2a9670c0c8bf9414a96345ac12a83c49a4316a469054af895e52b61d2860107b9454631f9150a957144c287822aa9530d4c21054a79bce0f32210c4a508412a1e05d80b7150d529627784e70d69528e3c78734a94306549aa549f8f1a183a866d37905ce1274866549d844a521409f549b8a32173a755c1f70cbe195c75552f58e164bd22ffc5f90bfe) (ReplayFast.packedGroup 6 0x437483f803b099a1e1c9a4432f8da61b6c289850d0a22554419790dd220241fc2cf85a11b990cbe32195510da61b6c289850d0a2215b486e910120fe167c1978817246a263c4c690b4931f4c5c9c28fbb21c207242139102931b059c79046438ad61a6467d866f0da61b3436d84f70ad6144c28685112aa22a9c91d8ca50d3e1a6460c82b905b655ac4c6898f06024374882910120fe2024321859f0b2645e41978731102e176c3be556b8ad62a9c652866f270d30666119387183148ee10184f721ba440483f859f0b4200ec91d533f85724cfa9c3c2db09324e1caae5551960615ac2b38cf495bb1b6456e90f4a9db1ee4a244b038da61b6436d851121ea437436d86d306f243aa553c5110a1a159c2b586db0d9a1b643698aa7160653b2a87c497097248146e854eda9da078ca878d0316ba07645e483cd05824bcc676550faa1e53b408384391a85543e0348f1696072c0c2b3950f020e34faa87cb030ace15ac36d86d90da6543c67a554396de16a468852d188ce13225b2cf1b20fa059c8594b038da61b6c28691010da61b645b2856b0a1a144458185a103c64b445ab843916d92d9658185670ad6550c08385a10b3e2d940f1843916a92d960f18b64aa87143436d86d3220153be451869f262d2c0e36d86d90da643d2553c56d0a1a159c2b586db0db21b4ca778b031be62a9a56ecf2107024372553c6d30db21b6c2b5850d0ada53bc56e90f522021684acf81e3154d2b7636986d90db615ac2b3856d15b92c0e083954315bb2b74a878b02aa87550c2cf9100aa872b5ca878ae6a9df1b3428686d30ada53baa87c43921e92ab62d18aaca9df53b457b52d189124b4426454ed85921c8aa70c43b0975532605b82df03514bf6a2492fd01f1520622b92fd0ffd49ce0f99272a8fb532413f532185721684990948ca85b1974ac3540f8c221e3442c53e18b821d341fd53ad8e9653829c9d39306051d9e1648767277d4e4ea9488108e870bdc3a1534d8b6a4d329bec2e723994b7e3a88e00885f124c21784b6a46748cc1ed51d385ca1a52759c26928590906026824086871b8c1a14e2b856e3aca6b9c2cf2a1d019e01b8066907b0af49d641ff83fe53ba346c5f927c109e60b58278851f05ac14744b385c235ca1a7c4a52725093e23f868c83f701749be401583ce38ac0fd848f0c42189c31481eb03ba12cc25882690ee61adc1ed880525664cc4ac3821f04420054a93834f1cce093c126939c802b2014ac38661107a042426884ad28fa005241eceff07b60c9c402810909a212b4178833d1a3e0f7494f8043075a525a259c62103d607740fd8e2b04f61bbc36b875f0c52189c2478605100a09ec35d820309a220f425951919aa6202a836c43112ed20f6240906d06c653acaab9553056e16f413f8e372a86202440591790f7203cc41e8889886234f241ec49526a6486c316850107760fb441e88890c9d41b642885bd087233948d08b5690a310e465244b38962042425683dd075a0eac0cc84812b22503c8368eff10a253ac2599583096d21462408851056e16f413f92231022125441b958115da0f8c25d506d89620424073848120da03f49ce84b3096e125424993a32aa2324a259c85f0f2209fc259518985c22e7a78fc2b7231138ae18c81fa995b03a4a7641fb83ce18840fd4aa58d3e107a550c49525be12da370c41506c10ce656a8abb017e27d20fdc1dd03d618a431381ed091e181419c875f03f510b6abb84b683f7201426883db09624acc16695870cc207ecaaa8659266256440448109095a0f741d583ad03323af4216835b069e1ac407e8422885b474c715433989621dcc1ed9331064e20142689591021212b41ee83ab075a0664216835306ae1b841d08de71df6347c55082f1253e47cca4b83390d392a861ed83a12662379c77d83531542555c57185bd23422a92550c3db064e12b41ee83ad06ae0d4c1d581992b2232b455082910cbe07ea68fc8fb11e223dcab789068dc312c43b9842b0dc21b54a408aa1890232b414d829105a608a404e9191056e2a82656c0e709024a7c068801103f20ac425985bd1543488c18284950926202c68f954716fd16f616d82d705aa2ec2259c481274612dc429885522f21ee42de84b31b563322259cb491c1232ca216c4b102121dcc1ed9331085a555455086f90cde1f5c94f829b05220b4c1788229013a38acacf943d090232b4ab884950966317ca9a8bc0995b10e46564aa189621dcc21586d5088e10546bc929f05360a441698229013a3c7ca1e885195aa2b4c5508ac5158e12544284f1f9e3e50f615b93d5860648844054f1f89023c7c42a84b7097612549ea4f1f8f7236ec2de8cad00d23c7a8c8c481274612dc429885522f21ee46dd91910b7a36ac668442d896204243b983db266218fc370865f0cae5554216813f1df6567c715442daaaa12b424083db26620c9c008801322ce50f4a3d929f05a638acab5842cab430b6ca46559f88722b62793cf2706f63d12acec43b08622deaacdc2c30e2155c66dd88b510aa1ccc25c93d5997a0f8c657519199c63acc8c845bd8b7a3142759c2c12ae110b667c842d1a750d3e25282cd07b62014733835b08ee0eac8d493d483f70c9c1aa8eb3074207ec1a755999c122cca8c4d18901e50d3e1a78224951f125424b8493151d565e23583d8ab2b))))) (q (q (q (ReplayFast.packedGroup 6 0x49a440399cb239c40998e7f10ba3a1c8f78db91cba13f41b5803909be00f474282ad02a100f60998e7f09fa0dac01e82ad90da4704445403d8a561c2c383855b0c0a074c3014039826639fc295810f09fa0c74193836b01561c2c23a8709055a11ac2318115248600f427a8e891bae150c316803922ee3a1242ec7090e0a147442e8e3e9b73396473881331cfe20741b58db924263a0c8fa8de91d0d47d68fa8e3ea4271c2c382955aa3eb47bc72e83bd23ea1c1468a51f59cba13f401a91c110da054474283bd1d1a47d436b8e890a4e156c2d08b60a3eb2d9c2d086211a5147be35e86c31d1238fc7dd8e7c9bd302ac6f48e3ea3171bbc3b84e738a5213f49f84e69903a306272cc3471b6b11d4acb4db187760fb260cc70b0e0a14640d885d480a7014c8fa4b03877636d2445c0351b71221e18d8770806b00d458146b78dde1ada358c7090e0e152412986b08a5f1c2c38381c928ad00f601e852e90cb0c6c3ba45079d521af4760436b86c6219444a8507110e0dc41b58e5c910f36441b28d888a0f0d8c43288950a0e363472c837d1ce121961b1935d103b11d423183ca8f471e8c6c68e71070e39ca3d1c7a31b220db46ca47a386e20dd473e450790ca2074099836318324d74730407d815611d42318507079d002e443888b0efa1e8c005807c983320741b183891b61208e35d87090e0e397c4118c191cd5208e35d86bd1c76208c7344db1a6ba3972432c81d06c6219240ecdb1103a04ce08a8513026521e638487070a8e21e240ec81d1b3136c61c18db0a20700bc93c41758e161c24193958e815705d4055417d8e121c1c2a486ae815705f405550e1807a4cda7ddc7090e0e1b7460c4e4da60621ba70ac7090e0e518a411c7090e0a208a6e1cd91070a36526d8c37b1b2130662a384130d5d2a9e3619228931f1c24382821f2a25217610f866a9047087ca8a46b786321ada40ec37d1cfd1e1e38487070d5e1ac41fe823102850c9633c8ec48287208c2d641338e161c2419394d482630ddc02693108157361470d80ab1c761e1c0998e3d0a7a150c7238e4f10ba1e1c2a18e4f0a7a391c098886b10c238546e141318f0e14f4723881d026104ce099817f1c8d04ce6c28e1b00960ddc099931102633904725898f0c4e395a055ce1b026238f40bf8e4709fa36141b585370096059405581338c0a263c725860d1c7d04c63858709022a0c9c0988e470a265352098ce1b022a04c46c2804b0286394c29a832702ca0e0c09985431c9e0c948cb885d8c0a181c4c78e4a864b0e0c017804b26b104ce29a8d85005e05943858709022a13d428c81331c962a9c43691c124f238fa0a1c32702ca1c2c23a8709055a11ac23187070fae10742a3924306c61ae435784f70ada08c435d81531c8d04c60b2870905421c1c153825902fe361470d8e471bc214ac42e8e53183204c471d8325028638f42a380db0d72104c721432589fa1c2438391970ac2181435d898f1162393472541438a56012c4358861246a484c84441319b0a05fc7238c1900961c2c23a82ad08d6118c08a83250a3e490c71e93110f0e1504727846b022a0c94231870b08ea0ab428f92431c7a36140bf8e47183214ac0b287090e0a36c47288143026206c4a8a8e4b0d764b1a6d8c4fb008a38fa0a1cde305321c14153814301b6390c367952a98330e0c1bb8e3b1c7a151c3c3485d9b0a386c6f0817f1c8e0594957886110d6217460c836307064d7471d4c1981d639440a180d71ba521760bf8e471c3605946f092af10c221ac2958d8503622174725838923152a9e384870509fa0e0c2b080eb0d765454728485d82fe391c70d81651bc24abc3ec91c11b0a06c47258db1183238ec40e84f91c363784957886110d619bc295885d0abe2a9c726c6071c9d306601484f9276d2c0e1de923895bb188471c498f8e161c144c74aa78a861e1c72e498f8362526a43cc4130d7121969ae8d8890bb386c6f08e3d10ca394a415c06d1c9920863608e52903b0d8c9ae47a59c7a016470d479f8d82390a3c3c70b0e120454192851f09e90cb628083b706590fbe1db850323de0fba127c3e70b3e093a39ec52b0ac116ae3048585033e16aa226c52b089906e616c82b303e60bfc0dc88088db3364c90b94088c93177472d464385b2125c90d44d5859a122c9af44cd816e522490f432f865e13348998371227d13361ba838722550cbe7a58f4306da3cda049c0930db61b4c36c90f506c63c841ba90e10fae0cba049c6db0da63c8436c86d30db643d419780930db61b4c26690e107221f5a266c6d30db6135426690b489ab05e412b44cd81261b6c3699215099a20ac39e44cd8f4a3eec87584cd1f09132e01684ca899b00a49a8806d02ca059c83f8de70a0e066c88083bb00f9024e36986db0db243d47908093065f036c82440938da61b6c86e86d921ea1b348828f2110ba20843cf8817246a00bc1978123099a0e642ba832700ba095c85a804b00d6059c06e907f201a045401e8093027e00940d59354899b1f5c87084d502f213322d6c53724b9135612b84cd8e7a42d2197c6db0da62b72091cb030ada15ac56c86d30db6144c83f86d30d9a1b6c2898511065e1334091811f065e144428684f70db61b3436986bb220a437488093491036207443c888d0c9213542d683b721d5133627b86bb220a) (ReplayFast.packedGroup 6 0x377c07591e700cd0aae20d8dbf1d1a39bc0008e170e1611d4231870507720aac1e58dcd15ae066c0f594810ba9106e7378dad06fa3a32201c4031cde37bc1938fbb1d8a100c20d8ea90a7a1c2c38488b12a2e13d2458c50f1d821afc67b856d15b1106e0008e171cde00ec72b87090e0a149c360837f0072106c7608ddf0442542c1554403aa2a14f475490711f7654542a5853d2a563b1475486c11c7210ac23582a1054e11c46fa842304c6100c11b8c8f01b222c4379551588563eec76280011c2e11ac23895151d5213fca9493c110d62184aa88df508464abc4518e38aaa33eeca8a95292a5736b40008e171d8a3aa427f93c110da1f3c016812d040603749e38ddeaa5354548388ea8aa2b0c9c38587090a2213d4a8a95179cae060c47c55159b5a0e1c7465071870a3a327ddcdad0fae37d472b8fbb01b63a72458d3471bbd0d462a087090e0e22c435c83fd06a20dcc0498ea89bdf0de474643d1864e000470b870b0e1236b40b681671d5238e408b853f1bde13d42888e6f1d1a0df4155ce6f1d6e000470b82ab08ea0a642318dbf036a0f440cf9070aa270d6c03054d585460a5411254818ba6145c1e5546d8e0a1c1c3758770a3171c14383918aa8c7028c55c529b95e210c45775111aaae33027cac01125353e1e7ca91111f1a0edc7c3511187760ef48884f95a2763e541dc911aa87f19e49a9540f83ee1a2a9f8c8091b6d4ede3af93bea72f12049afcd93242f485c0a65221a44221529acc4a30e81053615b814ca6af0bcc3935349895e3fa2121c1f304854cde21d91d2a58f0ba4963531184ca47ca981c4951c454c0621d8e4c8c930b9432444b5896a3d4a7f4c7511fd14bce3b1855ca58f09949a5527985ce1ffa865d40d02ce05b486543299e86059c8604327864e0ca41ed525d8f121c4a6c4c36f1b11490e16d8f1e9fb33d7c1dc8fd89c9b393441e5107aa2e4de2882c2d9291936f688290fb0d7a441a4e9c751082126fea0784ba91b70b9c5504879a72e3cb242ec2cd26ad1dfe16092f2865317646de89bf10f21dfc193832907b21294240885d10a645e446d937913a526de24685ce90bb217424989b6a4770ae475a522f85665022914c7b910791dfe255877ea43b120415b86429a433484405521586ee3c92909c2fd0211481621880b9035147d624793caa3df551c42a51b585f24e428d7d1bb1079467e05180e0a2ef033412f51438956180c1ed510b859e170c391508d859e450a759c29127953abe07287b3101a0c0a756c0cb08513a86ac980b929113a26337934a9d0f1d445434e83a31e36da738d28d0d9104fe09f822a9cbb0b1c72e4e6b8cba39a616682289ccb07dc179946c9cc3445c1de8f909cbb07dc13282289cb30ae4a044e4da37612ea717c2e51541389616d869490bb217425b4e1d85e63aca25ad205096937a624294809baf122c251874f099136f6193832924a136e62458db1893e13226d2d52911593676885837507160e048864d95894e11e21b3c36706e63ca23e1c49705be1f0a6c6c383287d36261c48f229ae30de41b38f2e903b2074a244c19ab2a3822581c11102261fc2576c487100e4fba56ec2c7154f07dc1328dba931f0274a24488b898e445a43cc327065212b41ec485d886226da411c2c510431ee48c094130a6520768d793ee903718fc04e93068eff0c9c19483d889fb0e2427e802f2472493c35b424b84961dfa3cfc4df09ce174235bc047071201aa2adc4ff0abd151e0368e2e8a070b0c2d0847f0e2500d6281803486d70d949809468865b470c2458108826700ec9a440ab8a8e21a203ec79f10423a5a02fc2c5233e4fba000c05f0001018e26386b680bf01f44424001815636d4000805f154d00060318db502662174000836b065a39840178503076e48e440d883f1c8e1c1438383eb07da12c43028ea9062e1dd2196c06310ba00041b5860d065a3874295816b00963904435886126822c0c1188db5026620741b580ab0e0e2b5c57683a1085621e44118e6b15d21a1c2218ae4865b0004031860d1b6a217440e836b076e440c8e0886d1c82386c4c78e330ab6487419686bd1c4a3eec71a455b8a4a222c71840638002018c7348e65077236f2031c81d00c6306473240639b6a04cc40e806318323a82031c85d005e36d4099800115ba0e8440e80ab0e0e13f4917881723822184436855b15da39a427e855b1b6a21741b58d711c5a14ac025873d268208c433d887900c535c627e855b1b6a0dac08a81750a3a3abc07580631f76392a2adcdb510ba000440e836b015605ac60c8e4b1c5a263c7dd805f211a3abc0318ead0a4e1af4305855a95bb36d4099885d103a0dac055847515ae3064750816b1c5a152c02f908d2465217642e8e590266363242ece591b1a207442e8c191b392a9e8469590865b0cb436191c110da4872445cadd1a21217642e832700020dac055870b0e1204546cc8da11b1218342a183b709ea14746d2888b154e393490e4aa79b3214ac6c0805f2119222e35e86c31b5236547dd8d8490bb00041b58d991b1235c4532881b107e18246d842ad8dda15e201ec6c31ca100e695b91b5154d000640e800118323a0a000ce3f1cb239c40998e7f10ba3a1c8f78e5d06d602ac01c8e21262e017c1298e890002423474240018a4e18b427e831d0b0a054443691c1263e)) (q (ReplayFast.packedGroup 6 0x19c02286290e0a1c1c36f888682a7001c72183871c7d050e31492011c7e04f40a187a3070e0df41858e5e82872b640b38e1b0a5e564209ec0011bf904ce0008dfd1ca2081c6e940eb8a1a188c2e74067800e391a031ce0d249e4d6a02bc04b0995001e02280010e0e050c00384ff09f205ec1a18e0a800f0aac022813300ce015c031814302a603ac003823100021bfc0b0813d10da21ac3e78861246a0d7c16e8319031a384c016812d10b6080c0f994fb0ff609dc11e80db0dde3a5a0c6c0010e0e1b5c1a686b307fa16b46ff802d038d04f629587050e0e04f20b0c143008a04cc033805700c60aac0a980eb000e14ac382870702c221b409ec55f027a1cf20b0c1bb031a050c022813300ce015c03182ab02a603ac003852b021e1f3c0b0931e8377018c4c5418d808a04cc033805700c6050c155815301d6001c11982350a561bfc38287070c5a19d434085611a12342c570886b0dc609cc4308ebb195e0d7c0dd82b9031748f41804161808a04cc033805700c6050c155815301d6001c11982350dfe1c1438381611a162b8418b8caf05720c04404818b16be073c5e5818d048d062e0c5824682c314ac00086ff0cf61584435887310c209841af85df031a3a14707802d025a216c35b82bb04f1001e118815300021c143838df91c4238c408684ff005a182c0b08525062e156c003804d10da21bc70f87cf107e0d3442d8e3503360c9498f85851c5a189c2e98c650ee90c96383862d0cea1a0471986e31a11054e000816b02da37e2075c2ab0286018c02280670266015c00087050e0e03ac7078e31062e13fc295804b02a64d0435d88610ee221ac302855a81d70aac0a18063008a000438287070a4a0c9402580eb26820d4443080491c2621ac18b860b0dae39043b886271c150c960a185250556018c099804500021c2c23a84630e0a37e4710802d0c16156c43687cf10b6066c6d7812b064a38b20b0c0011bf200b4292860b02c103ae29280010e0e012c9a0886110d603ac1a880491c22182c1a18e411c150d46292934110c221ac382870709fe156c0a9813d8c0a1aec09e42ab8286018c02280670266015c0008d911b0236846be860b09fe05a41558d74869b1b5c70a43258c4e52042e742ab837a0144226414380ce366403380450266015c75180011c0e38a40b38063005a4cf46e24063808a019c031814284a753ec40540578e0a1c1c18b86210ee2462c35d86e30dae015a0bdc00109fe13ec708405788ea11ac1ec80010e161c1c2a18603036e050c02b817b1b5235f46ba8d810a4e13fc0288169080905ee0bd84ff005a05b4155886b04a621841af8e2085571cf42b085271c69094e435887310c209841af86b71b8105ee0008df91c22384c0b5835f249a03aa02bc0011c0e38a47528dc50a6a01446cc816700ad050e0a18e7f1d220e1c6cc41439b860e241c58e7c82670114ac886210a5d04c6294855a80cf0114376818323c9015e98484ca808b0f440338e7b008a36b41b88e8c808b011475480671cf6395c383805707fa04cc0988e3902f605f4570832515bd04c672b80451d52060c09841338db61bc476283ff1d3904c619380451d5204cc75f853900ae0ff40338e7b0002385c38587090e0e23e457084f509ee144473781310fb2422411886870d723b12099c0670bb255ca02bc0672ae60c9c02b80451d52019c73d8e570002385c385870908d611c429c818311f213d427b85111cde04c441285ad1c72380c21481230d6104c68e0813280af01147548e5703062b6a022c0671cf6000470b84ff02623a741b980451d8a0ffc360834d069501160008e170556015c75f80671cf604c474e8e5702861ac471c80671cf6015c75f80011c2e13fc022414386e614a40008e1709fe1aec2b0886b246a109c6e5405780ce39ec0988e9d06e614a472b80011c2e1c24235870708e2050c71c854500ae224c12986d10d7236b476083fd02da4f0c95f887a82870dcc0008e1709fe05a402c81431d8a4f0495f92e0828701640008e1702d20dcc29484ff0a821e1c35d873d02a621ac118923506a104c66d68e5700ae1b743588e39069a019c73d80011c2e13fc1bb87870a823afc022c0451d19015e1a680671cf6000470b8ec51b5a00b40268377026237d492380568263019c73d8dad06ee000470b802d1d8a0d3429484ff0a9e0c7c08687050e0e100c71c813125161aec28388290462106c84481431d6e1f643ce86790ce61f3c26e8d0b0b36216a414c0671cf60ddc0008e17005a14a427f870711622af433e8829278648dc9184abd828619e463748298336153c28386bb06ee000470b802d0a5213fc18f810d0e0a19f433a93c3104a20a43e7931f10e604b42cd855b04063adc30291d491631c143838d0b0cf631b220dc7090e0a145433144038002385c27f80671cf6395c383825102ee0ddc2948ae1157a1a1c33d92c527850d360008e17055705b46d6406787a2100c74e82ab00ce3aa494492e51bea377c06b8dac80cf019c74683891b59019e0008e1709fe0aac2018e9d1f763b1472b847508c6106c6fa88b100ce377c1a68517079e40da458c7cd0f9e218443692af01d638e476081170a3605d2033c0011c2e00dc3848705025a019c1018ec10dd24a0220dc4031d3a0aac7dd8ec51cae000470b86e1082a137c9a2834d1d82) (q (ReplayFast.packedGroup 6 0x8c08d80cd28fe0342451c4a11145264e405895fa3020f22498c2d505ae24c247cc5ef1add23a63aa91b491630b6416d88ec91471dac2644893822e046c17880c90d3e098a283c507110f028c4a44507820e141c4a48973057a041444388e90a52512447687b90eaa0fdc40594091195221e16c8865090e2722283c86f0882141c43dc10511ad141e4d989490856126c05c810712e6028c283486f8ec2148a435d54912a5219615e94e690c3004c011811b022a50d242dc80908a2469a41fc777238520a6051890a904b26744d489711b4626ba40cc6ab1df9205e17781cc853b16bc14e872708ba11a48e182950b1d0a76148829d238611842c747fb830a47e2297c6a70a5d1e9602e889a8f47125c1274369a086400406b8f1486cf36741b48d7106ce3c8a3cec4a50f0f0d4c3334729a90e512237fd3ed01f11b7e16b91a08db7065c9a646b188420f6c05885d925311a7628791c88d0310c425b467580ce1d12339c6a70d42014a332c80b04fd188e2188d7e8bff1804a498efc86134734184814c8bef12046c945b38942108c22f84c88b5b0ae499745618d2e195423a852e8abf0adc8c8814c8ab70274a76452f894e1d02294c2db0a4f0acc24394e68a47122c994450785b213fea4480f889f31d3c27ac2cd0e49132e251848b0e8a019c39344758bf617d4029406386fa018a226c8ff123e047c4a644278e4a117423287452352060220dd185252d1016017837d00964ed2201c2cf29ee35cc8e185b700a5019e2a091c30b0e019a1fbc6991b3d0f862c3854300a50f5e15c8db686a312741a843d3914a0f221e8c35f00bd0f269f7835f8b2237c21a8c2e722f21cd42ec8e04869b12ac1d585f507b90d2e35a8f050d5d0d0e28d872a864f0c9c86b4325864e510a155c3272a9d0a9e19393b883f30c9c0fc4299864e4eb2147c327292d09e619383f684e70c9c95d4261864e3aaa121c3270bfd090619385f6847b0c9ca294235864e0f22119c32722cd073e1938e92838f0c9c1f041bb864e51820c6c32728a9022e193808a830b0c9c8474181864e0f4a0bec3271b4d05ee19385b282eb0c9c34e4153864e4eaa0a8c3272751050e19393a6827b0c9c9744133864e4992094c32724a901f6193872880cf0c9c9064053864e13d2012c327004901160c091fe806b07ac0ee81e70c0a44f401a914f0c4a452c02980452132379c88e8f491f2e0dec0b590c521e24cc4057895f2262455c8aa86bd1ce5014e7a4914b227a3f140298f9680af012c147805680a70e249a887970f2a09848e0923510e62994029911d2262379c9989099218a14ac2ad4035a27a07ac0f38fc500ce3d2401a9099005a3e5c1dd806d00f903ae25386970e8100d66f3911d1f2e0df401a924f26a102ae019807d833e48b4095406783d607740f38067229618a48ac4067a27a011484c8de7223a3d241bd816b2206431440b9331246a014c898404582da3d22005c00b0c9d00f613491f2800f001c022847508d61c1438380390c420f7201dc47f092a497201cc4c710c9001e03380070e1603ac08b8039025201f401e80ab007504a60948165007203ac033854f000e04cc09e86f929de36d209ec327022e1c2c23a870908d6146c0ba925507ad04ce01c800700021c2414c8705054e04cc28d9347044a1992099c039000e054c00082a70532089c60f8133007e02743828d070e0e3424075846b054211c493a929f14d204f40be8ddd0f6e512209ec2a102a611ac3838d09000e0a9c238842304ba33fc05f8c6a825300e400380eb022e04a40ba851b02a6019c01e8001054e0a64113854f027a1be460f8133007e11c4451846b24ea108a09ec0070252050c3eb8de101b63612094c007027a0c9c03384ff000e03ac01d81530e121c2c08b80390252146c27a85490286394c71e83ff069504a6193806709fe001c075803b028600e40a98117028a153c000870b0e120a642358707054e11c411381290a2e13d429185490ac2107c37c886b19fe2b7c6848c1f246a12640ab8e3d103231ac1ff82e1048504a60038e4b00020a9c14c8007044e019c27f80eb0076050c01c8153025238f40998529251600fc4359235103249d46f0412980020a9c14c8007044e019c27f80eb0076054c2a78ab5183e1be4337817b02522ca43e781e110da14bc94581511ced05ee383815318461c1461080450b4230743b5876d1836301c24a82db291e4d4a0a1c0071c8500e60038e4300ce001c01c813d1c7638f40a1816d1b09050e1208d8480771c24235870708e21aec449807c8073001c0008dfd01d6045c0ba815300ce001c02284f71c76361401d816d028600e431386211c9638fc72783b70a4a4bea01cc03b028613dc3828d030a5e393c2928039232e4bec728886d0a2a1f3c72585a91b9d050e302852f1c9e149430380391c96145472840eb80ce001c0a180ea807b00f472140eb80ce153c0038001030a03ac56c4179915a0c1c41e416188fe4cd2075c00101d637f20a9c00700ce050e72183851c7d03ae0b48e1a80cf001c6c28067008a18a4075831b28d903ae00380011bfa019c0228007028605e40b2815302c205ec29e802d0c52394470d804b01d61e5c03540eb864e142438587090e0a47043e792b7246238ec0cd851101d613d472589930b4226520bdc02d1c7a386c3d292ea82c3) (ReplayFast.packedGroup 6 0x23dc4be895312f625c4357897e8da313b42728579022e045413d827f1df6202445f88f5120245f46c146af87ce051c2aa90bc8cc70f9c90e402183a6077c27884ed03960c3c16982f105f212b408280fd07ba1dd41d28715004224cc33189388043045c01088f712fa254c4c3897b12e20f9c0a385dd217d008627884ed09ca045c009801b004613cc0108663120225844d189e313ce051c24285dd207e3c3c06b855e8cc70adc9ea809d12ba221a2adc0cb0ee910bea4f9378845f08bc40d82c712290c2641b862284371ee442a86228217252408580cb13762af44e28481056e27248d18da71b2222b446b82db05aa20dc4e78959085e36044d9410b82162524240888722ea21943dc82d905aa215446b89590c46224c4d9410b9376032e00980230216032c053821b110e110455e84e509e6198c26390348437272408580cb0882139427986630046004c053895d087e4c3c4c7821b298a017a10dc2d910f5032e08580cb13920c2410d811702360454357881b0ab60a4412d86ab139d156e08a86af0792243c4b48c19133a255c6d0896287930adc16a94090ab6364210dc9c904362592184c9c9043625944e480cb045d086e4e4810b0196141c43082910596086c28381150ed61d54357830905aa22c444989688437141c24f811527221abc6bb894c81970f24368866f0216272428382690026008c05388e504361b8c45e80cb139d0f261e4896513910f2608282b709ca004c01184f3014e198c46b895d07911b46368810b139223b447040cb8036008c47480cb0b6523b628382b70026008c05388e50c7e086c3718d911d863b1416991a891cb141c08d8115045a0a44463850704d223943b5899891c327244b289c911c20b6c16c86d109ca004c01184f302360454053866311ae08b447689cf0eb21862470c2b706063644405863f0f72512404e896512ba0f444c746d18216238428386d70da227244ccc49f0026008c6bb80a712ba263e4cc8c19123525364d78c19125523962438119022a23944f58969133a0b5449585ad059616440da48e5917a0534165880b23022704426891a91c323844e4810b12ca0adc08d811511ca1aac4768c1d1ae20c0c6c8880b0c7e1ee44c7822c91db0b2c4e0899d1235239624389cf05b622f416589c12642246a470c8e104fe20248bc89cf1ba221ea470c10b05fa1aac0f5827a861304543578308918f1d549c8422f8596206a085c10b139208bc08288e10eb236b447082b70236045446388ed118a0b5c6c888e5060523b615b811b022a0b646db8d9111cb202c31f87b9289202748b693ca91c32384463c487056e231c457871111ca0b6496994e71299231e15b87910f8236dca2480a3118d23868fd9449013a238431f95371ee123864ae88ed05b22384460899daa6e2132476c487056e0c0c405918111da4b4c47093211181259655a8887260d257608d8115265508be4e4810b094613b4009802302360454283875526d604144ae89650e8a267411780a7045a0b2c6b88487056e270499083c911812676085875509464dac08289c90a0e35c415b80130046045405394730455259614885070eaa128c9b58d71056e004c011811b022a029ca39822c92bb042c3aa8eb30eaa141c00980230236045443080a7045a1b44840491f845a1ba4112455b8c7e202c2ad822a8613121c4f593210612206e08d8115103523b648f884d13a90c26165892a8217042c28384ed022e006c01184f302360c2435c826910c20a4412c810501991abe16d82b7090e1aba45ec2db12b90c26085850706120adc45e81051162259496788ec92cb0c0c40491791b564b4c465495d856e046c08a84871b2248442af48bd8216141c18482b712ba277ca59810511b91abe6c891510abd0c2608b82690d5d042e15b810b12ca273c16d8309117a27b44ec84990a52053402f8d91101214048bc873526a61614342867f22bd1abe4ca825e8613273c16d86af0612276a357c9cf05b613cc27686af056e045c08d8115090e368c6c8855f0c7e191c04e894d045a0a44082951092cb25944ef896922e620248be8eb9020a23b24b2c2b70236045416d814d1012202c8bc87b9230225948e689db00be3644a2485332346164431f809d129a08b46f882cb133a01ec48f496593b236ac4b24da1894636826d6c4a3271136a63148f209b4f11fc15c8e83102936863ac8d769b3b045c08d82f329e5366624b921e9b2351ac1814d8588764e926bec4350cfa1b1260ec0e7183925de3ff8976925b3d2c83080d7204d242e485892d1b0212042178d7c925b215442f87b90f220c0c16b883d125936061788117023603247224d7da9f225326bac48d27c135c616c82d5119533fe24b843b08fe12da1e4cdb71016460448d82d9234226641e489c898db19bca42490b85660ad44854c65892a1cd2610c0130036008c01094e52342268a4a2c83d128916fe38181890bba16fa60fc6c5251a09fa60ec70705f246a260dd44b2969301e1818b29a51a1b1a570c64d029924a62838108924303fc33347a3922a23044948921124a245c15c87a295bf48a445a47ab83e61eaa472c8e50c8e231a40dc2271036089256dc43b299127a64f48929124a167c48b4ad78e6a182425c49e995ae27a42d189ac95af16a42d089a4957b272455ac9490c8e27124cac1170036)))) (q (q (ReplayFast.packedGroup 6 0x59427684e5022e046408d8115062237ec77d89010af2032c283822f13050c460b284f109ca045c08c811b022a0ab46fb89010b9a06d4165850704f902b60568115022e232c276832902ca13942bc88dd0de237cc1ff831103a6078c08484f109da12b430c844d8c064b9a056c32909e2139405685cd0622074c0f18165065213b4272844d0af20ffc40f48dda16a263483f481f8cc613c4276801300460424053861913da180c443880510b9113608b8115119502b61888115023206d41658013004602b21ffc4ed02ca139408a81171196024c2bc431182ca0ca427884ed09ca045c08a88cb0af215ec35d836311ba1c3455e8e49091a30841ff907520fe024c37386f12152429c3928db50c5a14d4188881f03de420c7b98fb5036e0c2c036930d210d0ffe61088dd09da0ca40b284e5022a045c465857909e22af4724848d10ba1c3435d857b02ce42d404986e70de243548698db50c5a207c85b879d061611341ff90b898432374276832902ca139408a8117119615e42788abd1c92123442e857b1e063c8404986f11eb236d48eb879d061611341ff8f36957b2374272832902ca13b408a8117119615e400980230aba02b6056888713db045c08a8eed1ff6059c7f648dd89ca0ca40b28115022e232c27885cf11ba27a41e684d10616226a46ec117022a433c85181671ea90d0608b8da086530d041948da9022e045446e88cb09a2187c402434186820ca46d48117022a3de47b981671da90d060f381dd0682242403d893486830ca46d481eb03ba139408b8013022a23744658abd0c3e0f6c6ce83411b8236fc0b38db525f242d24d9c909234224d2462c2d705b2231249cc91500f625c2491c933122a260c4b88189058616a4947936286531884402862703da079c26883290eca032c48a8983183225c240dc4f109da1394279897b1246268436f893886530ca43e8c1ed02110ca66d481ed03ce07ac08b811501ce12b440d810506521884314959125ce3bec4d989ed05a21f4413a49ed8ea613c427684e509e60054134897b1842248a4d9c773296209ea194cda911ba12b40f581dd09ca045c00981151196187c1ed92e71b3a0d046e083291b7e36d497c8b6521ba27b41be89b29b83045c08a8fb520ea237c0de89349b7f045408b88cb0c3e367446e81e703ba0ca46df8abd1b0624226dfc167070e433c4d990b69b6b045c08a8dafa18e426c0b38f4a903736a427281170026008c279811511ba206c465861f100a0fec8e182cd014a19a444386e72019206e38281ed03d6045c08c81150c521d7c40d8efa9b5307ac47e4da78b52120c2d64da1a19e43047bc819f0776245a6cec117022a434485281671ead363616193630b5243fa6c1ced5033e3d5246fc0491ee60eec85148dd822e045431386251197432ca06907502d6427a2e5c3a51c0a172c73388df1196237434395849b03045c08c82f7288135c638382f323512af608b8115281a3c4476f861f037a3d5a55ac2cb021527b608b81151b523bea4f5c46308ca46a24f3c5ef2789278e323933493b345e48be849d13b203e24efc2cb1e09276e058948293b34ccc6e848b9814e22e24ead2ff270a1d024e7c76b1b61272633c91cd086a41a24e2c7612481270609a82a6801b013c036800c9377060c28786e724d526ce1db94690c1249ba098c37702611f4617891a88b571bdc04986fc87bf143c28683fa8023004400780d082ff14e4289817f07bd04ae1dd850502561f442d5485b85b2523442d932093471254a51421b843620f24ccc28f1b3510861a980b10841263e15b9222930f129c34b874b05ee1d124bfc2b71012202c8be87b9097a036407848bda006035c78b426184d20982234c469117925de24a943e92db039c8c9437b86f63632124c2cf049125a634c8d9c853b1d3414e46178c2e46c24b2c2e926210fde1348e6485771d541fb4205857608120a5c10f0295098617782608467129411944b38e0612ca4b1d4f12b1525862a2957e864b073c192495d8362556213cc2f304f1256600091b292a70b0c9a7418d85e606324a6c4a712930b241768674928307f431e46758ea219d47f445f3894a17ca494c74d277d243e17687572721132e3a784ca92031c14a7a48e1894a2382476c2b725a52396019922d2461238600d802306a650e42378eac91af142c20242ad89da139415642498232045412448cd892a4e7a45ec46f07aa107a435c86b119922e608d81152635106e1a9841a912709ec77d482587f6470c1668668903709f413d82cd1d79205e16d82d712811b4617782628d5f25f449985dd130d198e26a85068b97045c08c88168493172c0da40218522046408a80210369035647b8903117e240433188fa804313c427681cb01120f6c010859103a6077c18782d305420a7c14884e5022e046408a86af05e61b4440d80d50af21ddc3b88efb094238142638715049a092413e842304fe2574412880b013a21ee3dc8861856e1214078481b920623cc45f89071027127439fc8131c45035618781df03a6008427884ed03960f6c35784e5022e006c011873f01aa15ec369835322ed1cfe1878117022a3bec13489288da324cc47b897d119a261c24e85dd1c4622e445d878d0f92183c2ab896d06a625da357c4f109da139408b82fb0e7e0f741d285cd0e961d3c2bc86d11266) (ReplayFast.packedGroup 6 0x18a009c4e5002600841a240239f0a43ac1dd91008043034404581d7003602b419484e5002604541d78023004213446f88805261e17641c880571e063b5476f8f551b0601b428288e480af045405581e9022e04647dc8fb51b92015c7e44119822e045402381191ef23dcc7d08f9b005a1414295860d24050466023806d26a21e5443e884b010902ae7c880491f82451403680aa8043022c0ef84e509e20ca42e783c703ae07a400d801300424c3a011c4f109da450c3334021804613cc3ce832b0e0a0e9408c802108f212b4084411989e213b4073846d254a4b9c1c786031bae0422068c4e500260d8c987808b03be006c056832909e2139406883cd021726dc8eb40d189e2139408a85d1019603448928fbd21063e24282819f077601b447240d1822a0df47818ed51b060ee448b40cb9f2201247e09117228a01b4285819f1cc22392052cf2d10f245041c18f42811702b447e4021891a0e942508df30cc60f641c7937080370c6c01080a5091a0e94056832909a2022c47b81d70196022c05688f7014a008424684d123ae0ca427684f103960a7c0eb83a50036042a045c021014a12348eb84d1074a0ca427884ed0036022c0eb80d1053e072c085c3dd055a381491984ab095a0e443bb82fb04da552a068c08b03ae0294010848d09a20e9419480cb8e0a1c6c8d4846d01ce13c427683dd0c061d3c084408b814a008424684d10e36092438280ad065213b42728117023213cc08d81ef11e2360415a890705b60c1440480cb0116537407388be819702b46c0890705b60084052824911e20ad4182880922f213c427681cb05ea0bbc2e592d511ea02fc47f40a5815a029406581d303be23dc47982d701a21644482805f11ed034608c8115156a06d2065c0a5015a0ca406581d71b02156c47b40cb814a0ca40f780d1019625f2068c0a50042139427883290b9e0342065c0a5122a260c2d080cb27dd034627280131be20f343bc930f021615d4138954a8197029445787910196260c49e953d114d032e4578791014a032c48a91f11211032e27284f10652173c02a80a503de008408b8013022a0b0c6f883cd01961de4168930f04e250aa065c8af0f2222948be80a500420ca427884ed09ca004c6f884d1079a1dd44f58c1d1ae24c3c16981cb0e762384182886a814b008419484f109ca078c189830f0b9e27ac2684021863600840568329022a029409580d101960adc3ba87791b0230740f782d112d20ffc40d8271126208ac04e93d482570084056832903a6077c479890311ee23ec48282d701ab167c02f40a5804202b419480a503be08ba052c021015a0ca405280d101961dd46c0881a81a323dc49c81d71245029601080ad065212c424087750ef203543d18d8112d202944ab89a512e226b416a9320814b11f41b582b7118a02941f3864323422302052d1a112490086095874f1b020ca40568311103607bc3a5802102120f1460e82cd014a552c13b80d106d6242c49d86df124d0dae226897c81a330741668971121626a2052c01300460294056832909da139408b8115030615dc06883db0e72265420d884f110e3ffc8038fef20023f9c1b58ffc81a313b427285770026008c052872d022e006c944835301a22654a93888704621ce47d29023204a17947f943ff822e0454371942882570ca4056831102560ffc082881b08d6141c4be893312e21dfc48a4507856e205c182446b901245e4283846b134a26bc98189348a0f24944959303121111aeaa3880a87ff02b40eb8d1e82570ca405683110256075c47b88fb11e222c48d0412b865202b401083110212122c09582910e560bec3b081ef09ca13cc1ff8668889b24543bf893287ff004c0118267117104ae27884ed0652180c05683110e0a0ffc8d482cd08d613c427683290c06004c05684e5022e008c08a80a5068a221c283844d1fe23f947fc812b1ec1113627884ed0c060454028844d1dd6404c7b3901d00c63faa226c44d0d5d141e08a8f5b1f46067c48d446b89e213b41948603015a008408b8013004611ac05288871f5240bc4158ff688d713c42768603022e3ddc7ce86af1eba113645881bd13650ffe2508e808623008408c8115059e06d2010c4f109ca046408d85cd0ba2078c01081d303be2404479890311ee039c16b82b701aa22fc3a78305120e20248bc937a855b13c427683db0cce072c23584ab094221c48d4422f91ee032c06a40ad865202b40b284f109da0c6c11781ef055a0bd40e582ef02123814188876113d2032c4c1893909d50c460b284ed09ca045c08a857911250ab60b28329015a0c6c11781ef1b02141c08b8115089a366c08287750eee1c1418891a9055a1bbc166871d0e363bfc13a84d11af20ffc13f880b0f721bac4308e0910511bae4a289a0889b059427684e5022e0454084897301961c1433191a90af20b34193c27d1df508be2268117022a02b477d83290042046408d850712020c6c11787790dde3bfc27684e509e61dd4383832702ca042413a8d7902164442117c1d3065202b4010831b0a0e13c427684a1045e4b9c6f88603036649b2226c1d3065202b4010831b02ca13c427684e50af21bb4188929f0212128411787550899141e0b28117022a37ec1568df687ff41b44bd431182ca13b42728117022a3bec2bd86eb0da6106c4ca422f8336)) (q (ReplayFast.packedGroup 6 0x1ba43778724899709a4265448f828e08fa03ec07d020e25d21e9c74f23a10f4604e8e5c80fb142c03e86ae877f19bc9ac407d877e266c03e89c30b2a534c4e5432b86a20f4a03ec0f500fa198c1e882b705b20c0c40483510e5a274203ec643091e1aec3028553098e01f418e831f065644d48878539109d01f61d284c7098601f418e867324d24484286853d0aed19ce26384c300fa001c0aa8ea726e10f4616c83d10c870efc4cd459585b20f42247c9c7020a1654339848f0c8519ce1df86728b2b10ac220859511b1190e4e883bf13361abc16d8351101254048828643139613543b08411121919ce244899a8c87127424386728783122c45143bf877e270c32183c10feb1d6447c47cb890a2192339c2b906420c8c38186728c8704141df89c313a2236424e870306460c8424288010f6e38240f3891c87831f2c32187f513c210ac1e0810511dd1fd63e589b5098e1fd421583c10aa223623fac3bf08561f2c4eb81050782238a3e5c3bf13861104321807d13a2271c3ac8e0112b60b543e589cb2492468448e47cb856e12141d794c300be364460c8f1f129618fc48e83bb12c639823d1c33f067a003cac44769867a53c439dc51b07f5190e357849d0e060c8c19086428b2b0f044da4407863a0c8420343bf877e142e03e898a877f0efc07a83af0cc610ac1f283c1098e26d403e831d0882271c2a991411f62445a1e0c49b0a162114ac943bf80fa0f041df848500fa0c7418f8595020a23ac47788cf05b6219446484d511ce154c21e873b02991c7616d8864877f0efc03e83c187ca041446743bf856e121418e83210b2a0f0414882d305f223ac245874f23860efc18243c18b2a121418e83210e3a09243b482cf0f4620e41e0807b020a230a3d1c2b70f221f0470494091221165618e83210b291da6068810511861d768fd8e088e3b041447546638cc61c744cd473b901e20bc1c643bf901616441df4297853e0a5c124471d8e3a272c24e8dd713a11c7638e872d9bae272a38ec71d0e06274238ec485056e0c8c19086728dff0bdc124466380fa1bfc24386630e370b642d646ff863a0c8446788d307ca165203ec07d0d5f041446c44078572120c2034637aa6e468a140c2811f9517960fb941c880f167c4038eb480fb179403e8dd713a2179435787610ed218dc4c0870300fa158420389788c6f1abc2f287610c6e01f42b086eb1356368c4cf46eb86a220240a646af8bca122c03e9328877f20cc1df463780fa179424593290bca1da403e85610c6e12743818323064225e4321c14d090a4e3231bc49d05ce1c0c05c84850d5d179637585e5139626d4380849b0172274424386370d5e271c16f82bb12b5179637585e5017226d22f2c49d05ce190c03e89cb0e02179435746eb80fa190c371c49f09921ac61a9889a8d5f0c8c190845b0f9603e2334d3052871190e4e586430cd212744e84407863e10d420386368cd3190c334467585b21bfa334c70100fa0c8c1908487058a20043fa87b7101222943e2944908ae1c4490f863f0cd236dc4ba4669813a19a4a5a89511cba25aa334c0d901ae0c6478b46438eb219a4321467390024fc2334c2d913860f4402f86638b3e266a321c75d12e918de1918321093610d43fa88430a15179623d93288b9b1a5c94b45cb8b3e4fba2cac59f15d915861a986b0891f128c3aa84c8880f101c423937c80fb123c21f89b50856126c28588490f96564c05c897500fa52d44e8448f887e15844da842b091e121c4e5448f8936142c42487cb091e0a2c3ff4561887e158424d89b48ac3210c215850b1369156e17982488a170c8c18f80b90811141e16392588a0b0b3432e93e689e712aca0044f18a7a0f6a276c43b2af1062e16d870303120ad40c544e58882273a265c1f71cd1123e19083230fe9101e22984510cf2101a23ac2b301464fea236c5b500a511ae309888326f111363a7848b0dd21b74392829101191016245872a8807125424b8a8480270bb4164848d00250ffe0fb91be87c33c5c0b39078878f204441b880922f20b6c24a847f15ae38da1b5c10514d90d063aa9358865712842ca43298146305a103c2071c4d0c96103925b02590c4e29d86d30aed004e00986748623004c4a4430f80262532156c01313310aae00987fa8533004c1f0428f802611d213cc0130ce5019e009806684e7004c201426180261582124c0130995090e00983248483004c155423d802618da11ac013053108ce009828e845f004c13c41cf802609ca0e3c01304c106ee0098242831b004c1204185802608f20c0c013046905f6009823282f7004c0e741758026071a0a9c01303750546009818c8287004c0c2413d80260602095c01302f9046e009817a8233004c0ba41178026054a08ac01302a1042e009814281a3004c09e40cb802621a203ec01300f9014e0098052804b004c01240ad8d2e45aa055c48f0aa1022e780808b2192059c7a6408b82da05a47864063a43e45fc8b940578312519a00dc07b20e63822009c4f109ca0ca4056801b011607a40ef81d70026015c08585d080af045c08a83cd0196015c4d28971122e24d415a82d7060a20243f68063219e008485140638312167430481bf00c6067c78184052105018e7b98ed511ae3e2202bc3cd022a237c1a0802107760edc7c440219f9a3d547d0912500a2) (q (ReplayFast.packedGroup 6 0x180a335d27d259619ac43186f488e3117c48b9123083d080610084a5252e256c00382ae840311c410082ae92c711fc23e8bd692b7080420f842306ba476a1bfc38b06fe3c924abc5fb0a5d254621d8ce0886f10dc62746a193221864350828e929f12046648cc3129b19245da494b87ce19224a4c3db11360d342fd81850482211c33149458cba5254735493f8596466249ed29d244d24ee19e851b12c524e616a8ba4926f04dc32f856b254d24d6246824092670eec71b454d8ea646d21cbc74b2369090e221839683ab0754252908d1ae6442c22f8655048605ec34d856306b61534214805b03c203240ad4397894a0d4c2b88397108524c68bc892ba7fa4de2493c0e9292124962888344924722542888efa923b461421447fb894e1fea48dd45901c1179613485e4922f117c97b42138546084a48ac1f704c524462e485b900a51b2eaaf8b9f274a2ef210ac215120108a636586d7045124369cc837b242a4422485c2e52311045e0638117026601c2484c0db21c5241e2b2856b00a5241621c8cfa9207064c0da48ff87ea18f247ec3db25661cca47dc3f5252d23e621d8d4e8237511408d869b0bda544a08dc11b0486159ca6048f7888619a211cc147047123d622490f491e7035c80648f1aa4e34d2368c1590da123be2da81188d1f16241ee4181874a18d40c0429d8bde4f2c840852d053a0a44347813d022a5432475cd7302791d0e09e874291cf10ec9cb42738e9609ca45bc68f0319026604c947a8cc7171c2db80528c9b19348b94175a84a22da091c4ab02ea1d1409185c90cbe198a472c4e32115238e61986471a7122e616b88b89063505c86043a3874620c23c2c785106123860d581af055d237e2cf85a116c523662b986f491af2ce4a598a1091a7193c4468802801b050c30c4003800600320a5c00302951dee001877a9063000c41848cf80064c7a26ec00309b9200e00188028efb000c3be478580061e123c0c0030f01232616c82d7144d231621e85530d8d230e6f8933923c123060518c32917f195c32f817a91730b545d348b18bb235ea451cb7b1832346a443d1b929c10d2e8f4834a910720f461f44d98ea6136243cc1f71b7521c622b8c0290d321348c7948c909f0b3c124481f8b52006a40dc4ab02e9205e3a58d7302eb1d1434781748f430b6ca8e4789901639623c3c78910291ba616b921a8ce701ec92144db83ee0994ab342738a5a09ca26cd0810bde1a3c296811b0486159c31544d7809e01fc269c7b92302102600182c5090e51240798eb5011e00c43d0440783ee36ec18f43c7878e55721c6d1ef1bb50c8e148868a863f1f1445a8dd1296a0a2e33780b1258d0a16174822384ca503a03ec2b91121000e03e8003103e213a03ec07d0006271a03ec07d10d20be442791f51386088c145884f090226d42498284863b0b544324223863a01f443484af109e088c1f3898b0f0e266a111c84f0516088c25d885f0f2245cc4ad428b851625d2111cd7900f9000e11189d100fa0a2c4278003063e1a5c8da916b0e961d4c2698975138647c42038937295e266a18fc00300fa0be4145884f09020c8c18f838d102e214c42a88410f72115c4a58975136a45cc249952312b61024337826901624d2a269c28b130a0adc30088a7127d133e3db8853114a14cca0984b880070a2c4ba884f090201f44088837071a46d43a589cb10161ee429991811ee21d4c35d84db09b2000c26984cf09ae270c22b8407109a002a331c1371d610e3642788171afe26d218ec84f063a0c7c2a983e90ce60e3203ec07d11b10a2e03e810311b101f64278481092e01f4434881b0dd212dc380828b10a621540d4917d0f7202c443889850172115c90f89dd129e259c22dc6ab258d01f622d80f5044601f4084875113a1116e22d884f092e03d4111848100fa0c7c40d86e90cc63a6c73c838f0212113c48789d090e303d403e921288230b3c208833d29e2146c391481b81ea01f440d810890d3088c4e8481b8446213c40d881e88b7213c40b884f09021ba4145920513690c8621587328447213c24a848106460c8438192b5103e213c240832306421c0c24a92b508b61f0422b886904460b9c17088d9102e252c4ad80c910d71a7c9634223909e120419183210e06125495a843913160c8c190884f092a120438192b5102e213c24083230642088c3818495256a10ac417486992ea213c19183210446202c0a6445b909e120419183210e06125422d44678d324dac233886901a619b42f585e7022a535c029486983fa4f4a3a0c70527ae1574166865d08be11742dd85af084e04f414d863d0e8217ac08a484f80fa26f2425c59109a121264ea8efa908f0fd492f46a7859e1a9c13c810b0b8e04dc8ec48458bce0a72421c35329151cb6255872c90732024419d1790cd120be45a8668905b12a408b810090533bec0f38de68e674e74733466986a61cd439985d90cde19a239cc73900cd207e21d89c6903710c44e8890f1369205e21889b4872f53f41cb833502f51fee35587fb2805201e2f5852e8ff70f54214472d8e8a1d242f78778880f0f9c20346e986460c8424b92b48d5f17ac0754673897620b442b464390ae12ea142c323064212dc3218853050a2002331c31d06460c8473692b48c870c8c190922305164ad22cac4ab00250c4625583108a17) (ReplayFast.packedGroup 6 0x253c94a4963835202c44b4494fa9a2010466183e71961019e2528353277a4614033842884c3196c13049398b3e53fa47ec66f11f922667048b52910f198432c817b02f91fee1a992a50ff51846a2280528aa3023c00144b5857248621e4c2d71efd0e5e86c84ba83c331749b18b328083010494a407d88ae28d2020c1e11af201f41cb896300820f245d28e59102220dc25c849517c90f264f48bfc808335e42798be300820f2416a8ba318322c421e4c3c9162e21a45e943c99832035458f404197c613cc17c8d7901860f248da80ad12720f244b18bcd01aa01021e4c2b907920b545d18bad1756221c75a43c9857227445fa852117a901f60f083c900fa12d415c847f2af62dd436f8d16896b01f41e481e1072e120415b957b17221b7c699407d879235e40f0839709020adc2798551096a46d405685d900fa18444088837097610ac21c89ab16b630646744611935a396459e407d85ae47c4990807d102220dc25d842b087226ac5aa44b585ae2744453880b230212d44e38d288aa30adc16b89d109e615448da8303101620443dc8837097610ac21c89ab19da38245ae45519a5e1b7c5c644f385f213ca25ac5031d6a26a21e4c1e1079212d40f384810aa2125425c885f0f2222622a8cd4b05ae38dc2cf8d168a43167c71b44b583ce0f241cb848103c212d44f48d6a896b19246a843c9872e12040f082d71af20be406185510572274425a91b5015a17649c783c923e201f44088837097610ac21c89ab19c90f2616b80418bf617d49c78865190630dca22899f026a0f2471b828f0dda16440208520896b0f1417c84b10e5a105c25a8779132217646a3807d1a25154617c80c30aa24e3c05685d90bea17ec16b88651a920adc16b8305287a203c04e878d18761844165899f026a1a6e11685911d3d15461e282f909621cb420b84b50ef226bc21d8d4c83c307845da44f38bde524c27941e1872e07842a8869a90632d4c60c8cbc8d3754cc664849509722154321c7b9138632c22a8c1e7129e07860f08397196246d49c78cc70c8612ec2a88cc28c8710ac4d588508aa321548c085ca83c30e5ca9984b11af215443b981e105ca396c2ec8fc107b6225c0de90c083c312c43b98ce3197a254462f8ce1097626d442a87b9230214cca248f7127de172c03c8075013e1914320859919be07840a588308aa30e5c25882f9078a1cb420b84b50ef254c44d744b58aa217bc30e8d8a872f190c1cb84b513da26f46bc85bd17b2468434d81d5164927b63218397096a35e42de89ed137b125424089bc93db2fec15b89d0936f07ac13a4643872e12d432182d709020adc43289b70ebe55ec4028c3c936f12044db89e9892a26f690b84b8936f0b5c34dc2b70606204441b84bb085610e434d8cfa8c870e5c25a82d709020adc4e8957b1a9d0e5e32184b51af20e5c5f082b712722742321c4b5072e190c16b82b713a2344c36f8b708c870be4a68839703be09fc4088837097610ac4b59540896b2ed425a8643136e26f44f4875f0152407c4f5c0a3181527a66bc8277136a43ac21584390876187465549b7896a190c4db89bd13af1d7c40249bd890226f44f58e090efe1ee466f88552ac926de6bc84b50c8654c44dac4810976214c42a91790f721d6c4da8cbd274a31424dace092b323d4c5a944b58c8635e425a89b5136e07563af81d4936f12044db49b583ce12044f489b508764c049d28c14896b190c25a955f13ad27ae65e8649196d275e9ff89b6896b190c6bc89d7197232f462884810969275e6bc81e708fa54c44f489d7136927a662c864918bd275e9d28cc88c870e5c4eb8bb3177a538442a87b90c8638245894643872e2ef498086431729278642a87b913bb382422b8b2693af0e5ca9884bb13ae32c228bc5170ba1275e4eb89d990aa1ee44e149d785f20e5c25483c51af246dc321827703be54c425d88550f7220f45ff95351565190e1e280b1072e1a9c4eb95310f66190a353c2f9018604d46bc839703be09ec1a693f504561a9c38a861893af0274a9880e093a310ec9c9489985ae22624e7c4571879272e21d898e938f46845c349c39c122d1a4decb4d0c922d4a4dbccc30c9233223d5c2bd0f5526d666d864919c126ce16686610e4526be30c83c5082e44fa4d6c2b5114d26ae1a989668d37218c34d841a900b1574a22885d0b7605ec402461d86a618741cf44b58876125425a49a989da2d9a4d2c43919c926865c5859f1721267ea22865f00a5266ea558578933317d498e8240932b225c8ee85ed07b50a6693e82988daf1b5c377842284031b5c3778200931b4cc44ec498b8bb24ef24c2c2c5049d10962538e0113a902be99880af04a210924c1c5dd1c5d2606227913e90c70d4c9528353094a4ef4358918510c525f62158aa092f710ec6894979a43e2eb2038c071138206d208bc7071b29030e94f80c3105a0eb408b497588762bd24b9c4a7280525c61cf83990a2248fa4b4c353254a1fec4b4496b86a612941cf93d928764b222c0c4e30b0123ee25294030d5623ec147494187ea25023fdc4a50d620f6c1ec918508521fec356886292d312941ed9185259a10a24b3c4a507b60f6498283ab12cd25063528940902b2a0440a8a8292cf1504931495b80923c540b390ac87c30f848574917a1f63c840b590b491e723cc82448638b16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c2528ab30bda28942ec950f135e3774337873295db382458c4ab380ce12c4227847d1436125425b88530082040c25282e523a62a8433785d903c61e2430e8ddd0e6710643994a1b8a2e019c5598a1a95af38245a04ab387c60f9c6824a1b80ce162e258844f008244fc18c90e2851712ec429917922fa28ac2b78e4d296a37441458b9a80cf019c2c580670a2e2522033c06713db07b402049db9c12286a30ed17922fa12949cd94b50c3a37424d7c4950972214c8be84a52736543ca5a861d88de276a033c5170082019c30e89af0856218a30ec495020611f425c88530c3a275e0f18788935f0f9c24a810308fa12dc429861d14562a4c17288f9931626ba44dc31b00811e2623e8495097221543dc86d90c920e3450246d99c122852033c0410a2e1b6408182c911f2078c23e89c70f120d4c171889b00cd1b6602081030a2e078c4e388f90db1271e5fb8a31164a125c1c646d988fa1b643c4ca1b0efe2a5a36cc2e312c517b6550937905ca28922b7ca2b29922eaa28bc47d008212c4487875125be10dc22785b12a82040c89f83e307ce31a4a648a66886f01040eac6b1061d046e21d8be116e21dfc6a34041886e046c0ea80410a2e162c2b789a5272d15be08d8d168a2f075421b811b138e344a0eac041096213cc0844041a52a07542408437023601046bc85170db2010408d843703aa35e42f685170902218c9de84430bb227b468b45178962145c1a991850b9a1de42b741d58962042408d84370f1207549c78ab313ae345c2408ad70872364c42f8d790f2245cca808c0095af07543c4811b086e4e3c4eb858b1a2e1204593497f890225fa08dc3af02350a669658298815f02bca084a6d882a0f12475c74b11d5084e1658212902f12ac40b450785d2141a2e6c4430b9904c60b68130853b1d3414e47418e961d02357c7530d5d119e3a684668d3b1b3434e44278e96109a130c74b04c11cfe67783e91a591b6668b84950db21cfc5e146d987d210e463b82b70db11cfe39f8ce883ab075494a49cb811237720eac78903aa046c21b94d1139633ac6988439272d272e21b811b0f1253444e3c8e71a2d253e24089ca8f13010408d81d50a2d17b616b82d51745145e67283e91a2111a653a88e714f107560ea929487930b5c16c8a2283ab046c21b81d529a2120456b8d1683ab046c21b93bd0bb207545598863085612045508d1683ab120408d8437179a0b5c432943d184a027428b411b808210dc2f6846903aa25ac4a7811b07c611f4531891d19f1046e9c7873908fa0f8c6858bcb07922d7c9c78a6d120a1e240d4893b0235253e21b81d50bda0104234896b271e1ce423e83e30ebe201458b478994da24146118497129d075623485ed008210dc4e3940b03aa1e2416d83e303ce2bb458a8f7f17912bb667c83c916ad1e261f18d0b1af21e2463741d5a81611f41f1875f03aa20145768b2785b62c5e4328c1695db0f8c5e586df16bd271e234804112d70f9c1f18cf488d311a42f649498886218a234c4430b1611a4431d3bd10c6150420d493385ae0b64516473985ae0b6c16c8a308bdb12c42f681088d4f0b5c16c8a2a8bdb01041f184370d4e17b427987391af22e844998d070f1231aa499c3e3056e11f455a8303092a202c4118d0a8e7335e42de847d15ae11f478f89331aa117b6353804107c610dc2f694d108fa35e439c8d0918d60adcaa086d88e73239c67d45ed8d4e10dc9de85ed0bd21ac46bc847d15ae53442de847d10ca468461e8b750b860902353c47d00820f9c1f1843709621a9c3bc8d790e7231a43c48d028e7335e44cc93bd0bb21ce42b7c6a10c320be41a983c5082e0e7c2b7896a8d4f01041f383e319ea11f402083e7086e1a9c6bc93bd0b7a176439cd427083610ac5508d4a8d4f0d4c23e804107ce10dc6bc86b1277a266435389c710ca0b3c62587391291266616a8c828d4f10ec15b83c501620c0c40687b301c2027428b8865186d145e1a993bd0bf60d3435886a71332090428b839a95af0d4c16d93bd0bb22a84215861f073d1e264118788957b1d3442282cd12fa042c22f87230b76045413c925e956b10ec9114ab385ae0b6c5ec49ed935e344a4dec481131d26a6411880a929f0acc911491d90460c8208dc0b102350c8624b88b50f8a21546e89379296a12dc33785d901620c8221bccb1008210dc1f18ca49217287c52d933714bd10de2588437021111a634b841a886f10dc22180410b1611a44d591b48d970d4c9f94437996212c421b81088c3b0b9c30e44378082242c2799531086e54cc6bc93bd0bb2332471786ca92170f9c66148fd81464bf2410c2c51042215239bc2e50962474c550873703511eae252891c8e6f176405888fc80cf06a40588066886f10dc94a461d86a612948be917901f202c49de91850bb21cdc2144437996226a402083e3086e32942c5c35308864fca21bc041129e0f8c23e8d79086e35e430e894f135211f425480e706a61ac49de9185211a162c2ec85ed12fa3324381890b135e1eac5de49af88762a823d5cc5b18222d3c3d5875a92fb0b3408587248c3b01044a789a907c611f43af8d79086e35e49de85d91992242c4be861c9353253c0208469252925a605887fa88d332c425483e307ce11f46548cdf06a635e443193bd07b231642a084690856110c9d28cda929f) (ReplayFast.packedGroup 6 0x35e44b1847d13d10186466866b11f201040818d7903a6100c1f183e718b2337c5a68ca905c21254704844300c1100e02088f90cd6074c081847d12a2337c5a988990b460e3403d84030f79254602088f903a611f424a84b910aa1ee408189c2919b19ac47c8041020635e4466896912a20f9c4cc897923422e2a4bcd1a111ce2e1a4b4c1d30081233623e81d3119a0f9c62c8cdb1b0a337a4b1cb752a7e32224a8c47d12a20ad44b18969193e01ec16a8f1e92c70ad423e957a92a327a45c78b41056e258a466c9b508762544466875a92d310ec4e884bb05aa21543dc8ad692c70b544e84955856a46841448080928728542d48a94923b0bbc92c48fd8cb206ec0be47958ef61e5247cc73f252923de15b897f1b6d226e1f394e09067115c7048b30905f2a541c68a18899f0b1423e84ce904302dc16f88fc8ff710ec60c87ab142a0f9c6d285ca8f57530c1628c19087611f424b8cff2992093c42a8b2f15ba2cf239fc1d900811aae60c82c5049e2e1a335c1dd008119a60a390b3062e433a2f6c2dd26fd10de16291ac8813214c42a917d0f72487c3d541d58b5235aa040ce0900f651c2033c4571655018641987b6808301845e6848100ce0184020810314dd019e033804100c202044878d16810301844bd804100c227b4033866b092e5324aa680b1010210241f4843718fa31ec0ea8c60886f1fec39f92df19d91026033804100c212c42048c7d18f610dc3a88980881301040308067081202c44f687fb0cd21aac96f85ec8cd333bc2a984b710ae1e2c0588dd9186231b496344099a62472c7008c788103125c25b88552a9a54bc040807f2302140c3dc8061104219a44aa84088cd346049c185030f7202c40338061008219a435592c712861022410c50300c2269c204466b892e34b44878d29087612dca64954d10aa31dc058918125be1aac3358d2a80cf1204020810300c229bc4f6806100ce3442399c83d1855019e981864911760fa43e4883700ce3392335d2c7270630aa334d18127062b7461845ed98f64b1c6ec8c2e8517115c5cb4067892e0b8c07c828b096d018603083e700ce27b45ef406780c20f9c1f1804113da17b4487806712923412033c5ed13da01841f380670082352408182e5092a0f9c1f186691042299a2f6c9ed00c20f9c1f1806708fa01042f681030cd635a46b58d03152a10ec17189632992380464d466b82060f9c53f83e70e6610ec6a345ed93da01841f383e300ce11f402082e5020617b46b488f91a0517b624a847d0cd617b2410c823116a23da399c47d092e17b2335c42b05ca12543348a1b104620ba334c47d123917b641084b6880720d41e1422397f24d8c590406180c2088c020810314490e5e21d8be080c301041cb890f044627b403080670206110c23e85ed080612e22f6c85310aa45e48c089db092a0b94334439780ce27b402081e303d2088c081839710aa21643dc91810f1a1b644c6894b0c2a155454c9363142d088e030806708fa010424b84b910a621548be91810bda088c487844303c619ac21094b48cd72ff49b18b248b1720f45cd42238bda11f424b84b910a645f44f680610446162c215866b13563802335c47d092e12e4429917d0cd625a4a5a42238bda11f424b84b910aa4604033804103c6088c576936329922c42111c04104460c6c70042238082019c4f681e30bda03d4111456f88fa2bb407a85cb0add17b623e84970972214c8be806105c603e405885ed088652a22f6c0610bda11f424b84b910a645f417180f9051702c414545ed88fa0b8c4f680610082258c2f6466b88762fea2c5c497087625e2145c42b295101860208061051619ac145804100ce01840f684bb020621548c08a2f0b9628aa145c0610e6e11f424b84b910aa460402080670b1601840f6890f05162fdc2e58bfc851711f4020806700c207b43998aed08fa125c25c8855230203d42e5828a8e6711f424b84b910a645e46e8866f22fa52d4058804100ce01840f692c708fa125c25c8855230203d414585cb13fd19ae081843914410186020858b121e01840f6847d120a192430e40618b16010403089ed0976243c42a87b903c6040c3c4406193da0184020858b121e019c25d885523021ee423e866b1c122acc9f781e3134119ae07a847d0c92078c3994061897621543dc80410b16243c08181ed00c2078c3c4406191360104033858b0d3e07b4135890f08fa553405881e9258e4c54998866b00c12bb6a648bae956753246504a1b887610e453449ff9c9a2e722f6c31521d5088e25d885523021ee442982e90f1217b411189c68b1755042c549db953a172c54b47898f12276a4d7c54525c5263650185cb13fd25ae7268a409297167c2d18a188f57382458845ed9c9a2e742e58b9a8a2f19540294067808207b4033851708fa17b430e890512961cde21c8bc48c3b10e467a45ed80ce25ac02085ed0a2e18745f281e3020612ec42a87b910a645f423e89db092e0b8ca6480f901622b5c34f826b03d2097c99887aa8c3b1cdc23e864905ca040c25d885303c607a43c48733131a1872399c4bb10aa1ee423e878929921cca39bc1e30e6d2636135898c8e6f12ec42a87b915d917b6033954100ce11f40208103143617b41f183e7178e1cdc53347339c122cf22f6c0670962113c23e8a1b092a12dc42991790082)) (q (ReplayFast.packedGroup 6 0x366452b82f9102e502c44d8cd0899f074c26743ff88fa242c429885522fa1ee4438921f07fd133e03e847d008200ec2678431092612dc42b87b310aa1ee42d886490ea2040c06785a509b20f9c3ad80bb20b51d6e22b8a328c93010401d84cf0b6215bc081847d0862124c25b885523021ee426c83e70b9625aa2b7c47d0862124c25b885523021cfc2b745a588621cfca64864901462e4a267c4b1099e040c2d8875b1216125c2d28a888eb7133c2d884b110aa1ee444185a587ce1d44176881711e21d6a267c5b102ae040c0bcca89147a05e42d24157892e133a03ec03b0e0e12c403e81f702ae07444b6810882af078c03e8041197e11f42188493096e07dc165803b05e626944da850513b6039c25793b302ae330c6628ac913bb0f9c42c415783ee0bcc133815693b711f452a873f176926d64d2847d0862124c25b8855230207dc16589b5138e331c4ebd1810f72501a4dac47d136a172c5dd873f14b1271e38382cb1d7a064409a8233078926d65df873f14b9055e70c810b0d52055c8f949a585e647d203ec1d30076010403e89b51349270e2249026936b01f40818c0b08fa124c21889a7a35e12da3cac79500d52696257847d020630344c787c1115e1244a10936b19a21d4c44dd4e91999124600f8e4d07ce079c666407d88fa12440f18493086212dc42b87b310aa1ee403e873f0c92028c5ca44d988ae28fa248c9a509b2124424b8a570b625334544889b1515136623e84b71bb6269c0f184d91999269e00f85b11aad269623e88550f72078c4c7c4571819216642b878b10b21e342aa91a527be5212418c431244500ee418803b008234f44c6c47d092610c4216489985ae263a3c4c1f705e2039c480819105964ecc3c44831807622644184987963e24e45914985813e244e3c188029063244c01d80411062261440587b91c122daa4c2d5a1129b45cc59c4831906200ec0208495129a053440588110f7220dc6ed8e0916f1253616d847d129a053440588110f7220dc6c991a122ea567404e84ca929b25340ee8981963630645f4494d892a11f44a6880b10221ee441b84b91c12208c5be494d935a2daa489c03b03ce010444c827f092a204441b890b9bb634da418c03b0082226441848d388624e5a44cc47d08624d7a418c47d05b6219461944cb8cba132a3e8c3bb1da11f0e34393428f034bcc32e89e48c9310c4a7141338f021ea201dc03b02661924664478984d219749d894b7023208cc9a5475b889244fa324c0410206076423e8a8f0c9210c425b88550f721d6c1f381e3138e1cfc3c4475b952e1cfc5fb4649951e356c1c681e316fd04ce01d847d008212c424a875b02121f0c21884b710a621548bc87b91b5604ccacc8c5907ce19240e98b9e826711f424a8431096e21543dc8e090266074c5a3413388fa125421884b710aa1ee422b813307ce2532099c47d092a12dc42a87b91c120bc4429917901ce2eec6078b4d285e0b2c0fb8cdb253e09a406080c51b763374480865d296e04ca3e1c49508fa33341f38649071a2edc0e98b488eb7040c3ad81d908fa125421884b710aa07843e183e713ad1f0e3dc81e30db11d6e23e8d3707ce19240ec8bda899f11f43ad80b7243e1f0c8be83e7099e35623adcc91130a323233fcd5918322de22d2c5cb15190ffe22b8a3c8077077401d41e185ce481201dc75b00821f4401d810307fe334c31188550f7207821ffc7d1020611f41ff86230862214c42a91790f7236ac70481e716662c4c4ee91d304d20b340fb866f128a39d201dc0410fa200ec4c0862310aa1ee408181e183ce226201dc0410eb61f4401d85990c46214c42a9179230236ac08181e703c1166602083ff92161f4201dc47d020600ec6698ce30c460b1441888550f72460422b94490e22305404e863f04d20ffa01dc1030d7611f44858623086221543dc918108ae38240f38b511c56244c589803b0e22474c2cc85a50cfe1a1446947d189621f4241cc6fb04ba096c2b9856325c51d6e23e80411072040c9d1801f096e214c8bc875b1992040c485942f1769242e0818cbe8eb711f4020883902064e8c00f84b710aa1ee40f3875a90732a3c23e8839087612dc42a87b91c12242c4c381ed17821cfc52f498783da334a485c839130e51d433c81ed1215261e0f381ed169120e641c89870c46214c8be927903da296a4c3c1ed199d26060818cd2907320e454d48a3914635724bfc103199123e621a867923a520e65fd8d5f0e7f0b8c902466b901252322ffc3e9097517de16d82d914f10186a9994c918a1010602088f90e7e19ac2ff80610bee20e44c38d16907335e40e9883912fe0b5489b8c7c92ff120489b8d3326422da241cd1371a5917de39f804100c2125416d81d3242e17dc5b0842b134a20e4a4648f7856e120424b82d911ee488a39fc73f00c232c24b4c457181117fe02080610e7e23e44b485ff00c2345a4b4cd7903a625a24bcc481299125a6240849512d225ec25b496990be1e444b4843b274a0534628496990be1e4442a87b9029a1d6a234c46914a5258e3b1885c92a333fc8dc8502919b20f4600480188ae28e2221c4571859107651c8dd914e9100e20e84150de50fc62d18cdc80c3018447c85ff00810f8e1f8880080c323e40208d790cd601840e983e307ce26648d08b6e87c7010447c806103a6) (q (ReplayFast.packedGroup 6 0x12040f08a530e3a28e225cc491003e120401d885322f2344c4bb8cb0896b124423484950472007c0208d191966120416d82b711ee239c43287a114e2346c6138bcf1b360b340fb826912891246081801f07ee12040f08a6e88fb12040f04469aa5a010400f823908d211f401d885322f236ac42a84310922345425a8c51078e31da25ad1810f72039c25a93030a060f1c4b48bb3168a07dc3df82cb0002275a25ad35f196d1246081846888fb346468e8103078e32ca234c4810472007c1fb81e1007629cc53b885310aa45e43dc91811b564c0c400884d148a288c50681d10596093c23443f7803e010468643e7892a1edc3dc87c122f221544579379298e12e21a2cdab01761f0a14ec43b0f0d08e62408041003e08e4686803b242e345a11cc239003e040c6584281820632ca11cc599003e120411c8a6e849f09a443c42398076214c8be92790e7e32f40ed8bd883f319b470e89af07ed063e0519486802f26442f385f10c320be407387070c6618e488582af002e06620abc4971041046e166865d0aba09a40fb85bb0b5e279408c88d88077124c340401f8236063c00f803b08fa010415b81570e960a748e8937503f2124c311885510be1ee43c88e0928122cf458883e70dd107e645c91a116d5055e00f811b031e00ec0208157092610c4311885310aa21043dc8e09049e08e458c8d9b1dfa180405881f8849f382415b847d05ae2ad45b8415782ae53443ae8b7b16f20f9c276415791ee0d145458a110f7210ec36f88550976289c1f393c902ad046e140818f003e0adc17e803b008212c408d84930862188c42a885f0f7246043c88e09281208e417c940b096a12446c38b3d049e2cfa25ac47d05ae488a08dc2b705fa11f4258811b281619fc25a89811b0e133c4059409129a306464844cf8f724604704893916f912d616b86df0a422df2140c18f003e00ec02082812aee188a248c47d23ea261a140c2fd09620adc4518281130247440ee877885030b5c36f830313a226a45be411b91ee046c60c8a10831f007c01d8041031e263417e84b10502205c17c810885030a041f384ed1a710a060f38d3684470b541409408831f007c020818f1a76088c0e98be2844711f424984311131063e01d801f03ce11f415c8491092610c412784b710a6215442f917d23021e44ac9953b1cb218fc25a84cf044613640c78409175513660e98a2a899f0b2c72c82b9049e0bf4258877923a247c45158bab138e07dc4eb44b588fa124c21884b710aa217c3c8885322fa564c3dc82b9049e13640c7858b05ae540461b44918082007c0f381d317b611f48f8880b230224e469b440981ce277c13489c724c10ffe1658ebc8787217c3c888550f720adc22b940918090e3616b950084730bf494a4223896e0b5c25a415791ee2a2208dc8f71519005e00b83c4803f007c01d80410236055c111847d092610c44ec84b684470be423e8b491c1201ec3de87b9106a21548fa823882af4a5408dc1030076046c00f804102ae088c3a8847d0862124c25b88550f7212c40f6838d0db20f9c89f844927ae157422e8591137e17647f4438d896210c423e8493096e02e439f875105ba4184224850503b2102216ec2c7019e3e540fb826503d252e2111c03b099e174c23e8431092612dc42a87b904461d5c0ec82dd0db2252c1f3914485bb4dd42b7422388fa10c424984b710a621041e180b905ba11f439f8431092612dc42a91810f72088c3d5838c878720bc3fd86aa871b382459141578236007c01d81570ea201042d8838d04de34dc1f390ea871b00ec0ab8751058e0bb402084b12a4e112474c84ab02a64c2c3a287230bf617d41a585d10546477c28c8265044d055e01d80410b62055c25594cd071a2a343fd8a8a871b19fc24b838d16fa1eac5bd43459c12284216ecefd0c0207e61ed866f068e10320bcd5431a91046e00f803b08fa010408d810303f205e423e898f16921ef43dc807b106a2154a688239999a0f9c6ed85a30785046e258811b021105e623e817903f3124c21889e1096d05e65a48c1919a1046e00f803b008216c408d847d0862124c25b88550f72382422b8b2c823705e43a884ab23a202a4460811b299a34dc1ff849714221dfc513411b8962046c4e1417988fa05e433f84971bb621543dc91810b9620ca03ec2dd0471007e03e849103c60b2c01d847d00824a5417c8649003e1d6c65f8493086212dc42a885723021ecc1a280bb078a005c00881d303be058c2d280e1013a226c99181f9121706aca6a41f985f2039c38391e903f2017414783da91370be4073895910b21864438c0931195216637786ed1dfd1d6e16587070e9619742ae8d730b6e109a2d2cad30b962b3a1a2cc590b96317200fc64900764a5425782f9059611f402084b1003e074c0ef816304f6216424984b710a6215c3ad87f90f661e2c05d83c500220d145578ad105ba35f443880e0868b077c070809d068a169477d4345826e06c422483451f0d220e17c80e7059618644c894a523be1504029834b0c6606ac9304859999a333c56583e710b25382438cfcb013a18fc74a475b98b2316c4ee8aba8c9300ec05592948b4b50ec4cd44cf8b6200ea0abc15714f5124603e803b0082133c23e8491092610c425b88550f7220f4605449188fa303462a898f09221edc3e0917d115e) (ReplayFast.packedGroup 6 0x11540cf819d0409045e253848d074a4b9c1a683cf1b1e0a3c13c83f510ce045a2b7c14307f5139e25594ac839f1cec934418d85ee1d2ca6c84e7039e0a4c2b7818d0b0f1b6c029456f8e96195490444e789ce17f43a141438b6a17140a145378b8a24d222cc80908b254e2247c75d16d90ed615a848e87670b648d043b1876a0ec41d9911489b319e4850942e82371d7c08d42ab8e9a201c55e40d3908a1d3415580d30d521362290c2db2a11145e2428f1e829b0adc16d8703029a202c581849d056e121416d814d1e3e19d42af880900f2023c8be800301f509ce3a582728a0b064c9ed44fb84f2211a276c19126a9133e59d877f17510f0e2aa83c284e735cc167852d102e09cc14d84cf241e145c39144cf88be16dc331871f11d618f225cca91193212e45c244cd8efe2fba25ec22b0e2a4fd225cd5211c1108fea1d823f0af104460888113048d12d616284992359123e247936489231774883448fa7d626b2124c2cd04910f8e24e870307c63772229c1871239110e245897c883b01eca2f8e0884a70b5c0f982531359102e0fb822c87ef1214ab143f38e4a470c28a85d10b0e1a3a1e1c60f0776469218ec43f27b10a0633d864c847f0b3c2e3850f0e55088e242855e83a3444c89c83811e75063e289822c80cf1d5422086970b65016634b8340802f186400b86b4809b063c22b401f8056055c0058469003e0fdc02c804d27ae11ec01d885f0f2245cc658404d80b20fdc015800b0e1a055c101801f009901862298792809b02ec21884930c46214c42b885f0ff221043d9878b0f2245cc65c867d1afa4af42069485081608fc07180a1009a05ac27d837707e601ac328888d0f3501661fb802b00ce007c0e8402b82061204033801f008231c46868431299229ba005c3f7090201640158067003e00ec429885f22fa1e440308223001645cc65d400b817600ec42f879110aa46043dc88530ff21aec0ab820308d2007c72c896f0a6651249f78f7101421404a058cb70a4216842c981d303be2ecc563800b091d088e00f806700b20fdc0e8c4810076217c3c8827f18a101862188061056612e425e8e5914890166015815700ce11a400f804105da09bc3ab810303c6033c0f681e903b2508c02c82b3209101662e98d1d18e62b9468c8bcf11be19a2015c06708d2007c020831d0786074405d84810076217c3c888570f161ecc42a918110a621043fc843109260384071802b050235f4111867d197625bc2069485047e4fbc320864500b10a061408cb883a3007c0338481063a010423483c3092631440e88c78878712c468e8c731a3632cc1628e5909220b5440682f900be27443c580ab0e5a3464337860d29090c7608184810082007c033831d0076215c3c587b310aa46043dc885310821fe4218849305660f0ca6488d114ee29d416294490e224fbc33e80a10c82191411f840d290a038c02cc53700b20ddc0b5806b24061e5c2c988ce87871204522873f03b22e8a18ecc731a3610eca6484b482af019c00f804102ae040c18e84310926086c1e1431d98e61204613831d19650f0e6008c0905030b544de415782ae019c02080cf08d2007c140874b1a1a0acc054842d1fc50a061408493086210741e180a3099a376463c43c392f23002140ca71184e346c24b8dd882af12040ab8067003e0a0401d885510be1ee43c8810312d20f0c72c88cc864b142419242818082007c03381571a3a31cc613883d0f72202c72c8280856702ec05c8a4480c30184529415780ce007c020848102ae10c401d88550f722004a6488cc82af34746398a7102ae309a155c74d108a25f426f82aa85170acc60386c50c1a0812033c469003e0104033828b088650842408d0d0926133c0e88d12899f133c65844d98d46050c08a89b2899f1c1c1668ebd0ea24d2413286190b1a1aa40a1810b13661464930444380ce11a41459421003e0104267942109021364249803b10aa1ee4221896889b312046598c271a36219441e80a308760b5c3dd8bcf0f66246a267c469003e0104258875112f611240549027085b028c612428b80ce12c4145810908d2141400f804109621d44132897b11e90aae2f582aa8517007c02084810516124401d885310aa45f43dc84570859124665988f714e10a2e240806708d2007c0208751092200ec42a87b910021cfc8e8828a892329c424b8490899716c423444918922309a033c4810082007c23480671a1a00ec42f87910996133c27684d904fe32ea26cc85523021364abb8521996e140c5a244ed899602ac23444d983ee271c16589d6899f1204020801f00ce343401d88550f72115c42f879104fe3022221c1d10885132e0339294897329dcac98cba885b3024ac98800881309a40fb80e70812277c0c993b10cae08ba0e8c43b0859019e08184810082007c686806703ee0994163803b10aa007c6dd8d1480cf1204020801f1a1a00ec42a91810f72200439f828b03b61ccc22b8c2f0a06074403344b5820629c2248cdd92546346a005c6830d12002a234c469003e345a234c49108d2007c0208d0d068a234c6284345886212541708687068a114c34a4469896a12e4218849108d2007c26582f1099e0b340fb8269196212044a28e891c49133e00f84810076215442f87b90f2205344b444cb899e132c04e848103c200ec9108a52899f)))) (q (q (ReplayFast.packedGroup 6 0x11ec069874b0cba0b3c09a81b5054608b404e82ab1981010e06984b9099a03b400687890cba0b3c0d88095045a0a6c021815b00b64a7a021c0d309721334076800d0f122f74578865d03620b3c04a822d03e2320425e829b253e02c403e87fd101a216402180c704fe4442021c0d3036203b404a84bd097200343c4874b0cba0b3c11693ff0dde0a6c02184ed054d032606c80dd1ddd010e94f801110c624ec0214095813a0384660400d8192133425c800d04f608546408163042642d42548897270a056c02d8429001e3c8404a88f2842b03b4069945109721a84441400d81da032406994510972039c16781f705e24ecc0068d791982162c6a242138d66194c224820b21e5032606981e70191058e5ee8c81028e2bc2070c27f101621ec68740c989721ddc0648163099a09ec25782eb01a6039c07682130e2e08fc07081ab0429084e3bb84b9078a0bac07380ed01a60b3c10981b10356561c4808461045f1e94038421389721ddc25782eb01a603b416782270456084c38c823f01c33bec57840c98eee12e41e282eb099a034c07380ed059e1c140fb8ebd138e03249d981ad0416038432c8661045d03860fb80b12b0e08b4113847b013a0954070916b0f621ed43d985d90f721e34406827f196a335c66a8acd078603ba266c1df01a512e606981e302110aae2af8d4481db034c0f180d303a603b2099c05102660212105c2ab11e103b66608c351a1e121443282d717b9034e5b680ed01a61d9c660820b01a6123407685c1285a133c25c82cd28ee18fc15a82db060635046408809101a133433d91790f161cc4a2d85d91086506a267c0ed01a61d9c66084b901da082c069848d0b8250b42678d790b1713346a044cf81da0b8406944cd9b4634d225cc0ed04160b3406989291a890b863b3810881a72db407681ed1a1e12e406984cd05c2468466044cd81da1d7c105885d08c211742ae85910236315c00d9361175112e607680d304161d0408d8d270972040c66c94e5234112e63a0811b0ebe12e44028d54855710d46a040d381da07b41558cc0802f1d3406980168557133c105858b021203b42c9801729ca133200bc2cd13220aac2f580168b27082c07680d31a4e38243dc880b135a164a2c5c58b099f0ad416d84cf0605162e076874d0b160b5c2c9c1dd17e5162e3a684cc891f0624040c2c1010108369d0829101974cec1e680cb0e89082e07681ed16da30d4660820b03e63202105c0ed03da03b40ee8cc116da082c2478c3501da119c1069501135a162a106c2b701da1d7c40587f7099e12342e083fb014618fc106811f15e1133e2d2880a8417133c084848f04fa0bc407694d1160e2fcc5c28c49023e0b5c05191a11a4e082c2e0933b079a3f9c9e381008a77129449544d981624a7a030c0a301c2018402644cf9a820adc08482db060620248bc91cd1af234d2266d1a11a4d123e0f580ed81da34fa23cc4a508f10f3e13281f724e215e4a27853b12c9054e24685f081db054c08180ec875315544e4431f85ea039c2568d9b074a0f3c04c4279886a1362030c0610f5d082e6f1936d0799054e5b68a7d021207641058153063e042413c876310ba12341d4848f282a16943e243a997e61dfc693427982a60c7c2c983a9091a09e464a94750412322a13cd4150f9222ec9f2937b17dd082e08481d90212054c13c84cf091a133410585b4899f09e418f8109150e1d8c1d4c3a927ca123e2678c7484f3054c13c8108863f04240ec8109091e054c2c9831f03ee09942d985d1041749e4a3a917b0415174624685b5841234d218fc109091e0c7c2c945b3859207a43c0431f863e16963dc8e091a1d164e0a98d44899b1d8c543448f8212109e18d8a8684f32fcc62480a328ba1dfc6938a87091a1d8c6b2951b041235520a9cb6d01da054c3a884a70026474413c43a9899a348a13ccd0f0efe2f720a9c0ed0b2a03b41d4827905da1d44166870526de054c8e8848f0bea1c8c13781e9084e4c7497f85191df62ac43bf8ae6891f0bb43a882cd09564dbc0a987450bea1c8c8ef85d0875309e416681f701da099496f81e905ba0764a5d92c725560064007949c81db03b466042799d0e04220f9c2d5056a16ca076cd3f16da0adc24782fd0e0a484c07381f30752164c687848d01da16942e28279095211e61d292d508f20fd40dd40eda9ca52344058c8101da30d22c9d2130752123ca578d0e875307cc90982b7091e0ea42c9848d05fa16d42f8c5a50b0712b42c1459398ea2f4469385bf1012164a2dad1eb0b6a12341024583a5ce0a6433343a9875212340f992130e0a045c17c80988753123c68741f3a426123c687848d03e60cc66bc84ad1b360e941ee80c50cce4654a5091d7066e0ab20f9d213091e343c24681f3040b12b41d2820507b907ce90984af091e343c07382fd03e60b3478280c18e0a123407383a903ee0b34178929f1af2030419891d724ae160c0f741f3a84209fc40687b305e24a7c6bc80b11a6a30d4a658d4081db028c0f980ec8b6b30a463a85b3814654040f980ed10151696166942d107d166642590908b270c04453858b85b62fca1e7c4790832199a13cc2f5091a1c1404cc4ad0131082e6b2941f17dd026607383a5253e11e404c91848413129496a82058cce0a64268419d8cb2211a076c7f70f7203c407682090416) (ReplayFast.packedGroup 6 0x12c4a3285d9154210ac888886310a10056005897f05ca120408194650bb254c4550400b80162e640058157001602b435d82d7002a549ca1e89bd0926230200ac015022e005a065c74d019502b600580ad02ad032e4c886190a820be44228d750b82032a056c015002e045c15b82350265005e00a800b13ce005c05682d723e250f44088309118102b616b8c432aa6124c4de40178f3a0b5c61d8c3723e250f44088329106e0cea00ac469002a120400584ad25ce176400b8c45007646ec4e74017856e268a00ac015091a534c10440158952002c17e80f50962199c3ce8d7925ce55f42ec82d5165a079c3ba8583079a077c13a8ab90616245a005c00b002a007c17e8205015a054c00b80c082a702b417c82050d760bf425881530ef2186435d84b10892549c94f818104aa43d2102c0ad040a054e05580ad91ce2f9200ac01f0016054c00a80ad17c20bf4060818108122f6c311885523022f7c5f18503163106065ed862310be1e4411c40ad8156005600a812b015a0bc425685830cce4a7c973854306c2180c2c683cd26aa0cdc11940ad895a4b9c2ec85bd090202b200ac01517c104ae2188bda802b08bca3280150bb2060200ad4650bd222fc256866705e207dc134929f03f615c409580150de904ae09592f10231060624085bd03022a845fe8bb1042a2faa0c0d553056e268c1b34153801606041028152847345cc5d2420585f212a417e84b1022e199c9738161253e0d341ad8a6d0e5a267ca22828f03824f8c0f780c38952199c1ad89110185070699283cd0b9214340f782710df1060600584f302a751943ce8d790bb216f42408737015b2a845f2400b8016007c0a980ad05fa06040e080c1891a0b3425782f90e0e039c9738099030a3c1443a80c08383060408b80ac8303054c05682f90d760b5c17e80e709621de44c886190a820704165818106964a7ca1e809d1216077c97741c182a6120416b81c1129e124c213837e838302b40a982fd09621aec3bc81818c32058625782f90cce4a7c3ce87d682a702ac056c469015a054c11c80ad059a0602056c46903820b5c473820480fb09ec87a400b85d6007c005807d056e02b4099c2d7060a204441b86231a7102b608b800a80fb0b343a593d1003d005e3a080168017002c09982cb01560be438382d705fa039c258807d0ef2264430c85411a9a02b41a582a3253e058431f81df11c24bbc11340ad8c3219bc16582fd1af2077c13d91f11012202c3fc8dbb190a2bd40f8823a80fb02b420481df06e612bc17c82d723e2202440887ed0ff220dc3118aef18fe051c1d2929f07ba02c42ec828d00f90dce23f82f905ae05842d6863f0b22030a19dc4390bfd030eab480c2815b0e74a2280ad05f2030c14785c906760f32099c0f501560dcc17e84b10ef226442ec813308fe0b5c5b893211a8d04ce15b82d7171a0624240943d02660c121b9c00b06e60e7424082d70852124c213442989020b5c4de8431084f34dc9908b6a873b0b5c1bfd553137a124c69d4373815a1a5ca2284af05f24a7c2fd85f5051e199c4cf841506e609c42b686f886e70bf40f742eb86e60baa0a9c2fd0962054a1b9c37305fa12c40a9801e86e70b3400f8181891a51dc07384ad03010bae00f82eb03820b5c102c2051aa106460c891ce86cf322410a8d3c840b120416582fd096212b41d292e70cce150c0f387750b06081493e92cb0c06077c1e6846303260c2ca1e93351d7a24fc04e863f261e0d5c1c7836700e209ec96e4367a59625249fc86f285d7007c155c2b705550b5624082d7031226b4a1e81339012202c3f6809f0f724a1cab1806d006204ca155c9a304e71764a3241c1803e0704a3285d9056e268c5ba41c189020b5c07a8189135a50f4404880b0fda1ee4ab1803100e6027c09985d928ca007a099c1bf0382043c099423f8bb2210c39b422f8ebe088e246885c842b124c16a82b908fe20c2109c243182d0526213814882c705ac7d741499982052461a415b85b221a20a4c149001a350a0a4c27f10161ee4a5e4135829206fc292816e819303b406440878526021a097d0f720fa05a48594101a0fa3c6c0b690f681db03b41bf81d081db0de41c283871e5103860c1827c81a73cec89383731e5d03267938f38818f017406640a7a53a0cfa04ad33107b5010e83f90fb02da3c82006c0d30fc2003200cd0f12012037478e400d81a6074c25c81030086034c25c80ed001a1e24266801919022f74578814710ba11742ae865d0f12080c16781b1045a029c14d80948087133406980ed097200343c4801925ae056c04e82731902157432e820317ba010c0a380a783621aec0cd870d21a63de483a8509006604bc3e9888d0c9618b443890d4812b4b040ad4043959a2b9c1118b068033034c25c84cd01da00343c4874b0cba0b3c021942d08ba11ec04a80c70356221400c80a70dde1bb40648897073a0d9c67940c981a60b3c07684b9001a1974021942d08ba025406384cd0f122f74640874b15e206ac442847b0032029c07389590dda1bbc0a380fd074203840648f871e1201a467340e19fe63f5406d8ee0814f03b4a16846108ba12e406982cf1cd60a6c1178100803322145ee8c8115e2051c04e80a7043a00640ad90b321563dd41de82ab1969031e063922723b1031e9e68100812b00340768043285a)) (q (ReplayFast.packedGroup 6 0x199c22f848d232a085419b83cc80fb065402083fd2a4e12c4224810300f9055e3828156832b007c10180130962040ca5787768083040c00f820300264eec00f81950082080c00981d303ca12c43bc83af01ea039c0db95251f8e3e6474e913f040a366c07f805d28ca0264002919508be1ea443e8363238220ec1f6821522a60f3430683912299085674e82870c2e447c532914c840b24846cd41e5832a010494141a98a1a173a020c4b10ef2080c00982f509520104a378d79007620b40d481d704f6199c98b90f52a8225d41ac8337122e4a141e641a98406004c02081d3096210540eb844f066e0f34a4c839a832b007c38282030026055e246809986620c7a01dc195239d005627184df0d71004e009802b002e0264005802b002608540d481ed254607dc00f801504de10c416381570076559c10241a9803e0264005802b0026085400a826f047e096411d876d03ca11fc01d885523020ff4067843109624a445038a4f2b36474c31f866f035109665268345153908ee11d843102ae260c542423f8b62007c10a801502ae00ec42a918103c62a0c53f8503141d085600b82148477292c1a28a9684530c5418d9048842b007c16382150ece055c01d8855047608a40fb82651b762a7447c8a98847716c410ac2150862120401d823b10a645e4a178a8484772a4c4c18a9a84532a141a28a46842b0b1c10a847f0076215455383fd0962112421880cf148e02ec83083192089085600f8595150506a637a86f70ae2111a00bc4810e7d004e04c81ed0132078c005802b0132004c53d801f002e2dac16381a92a4a09bc69b81a90902554c160818905c61c0442688a5115622b412387e9060e07c44a9943301e106a669b8481092e12dc42a91810a0634ea00bc481002a123400b8b792b3a260c1888b7e802f123400a848105c6125c16081a91aae12dca648853191a0ba40fb826506221a2c00b41a9802a123424084b10622085413281a91abe2b6c64942158582120417184b1002e06a64788982802f120424b8d5f087612dc0d494c910aa02c464987b905d207dc12c92c701e2152499383d08027085404c81ed00560b1c009801708fe08ec114823f0c3a24142ee8321253210e412780b718c508fe3ce80408477005c23f80410026129417181a901624b543ce86670bb249f41ad82991c5e180c2c6847f0e1a12c4a64823b10d6322211dc007089e1dbc2bb9153227e3a648a685070c1a3272114c2290081005e0098041002e10e409582398f3a33e200bc041092e04ac96a84810bb212dc717885503c6005a009c04105c6243c00982290902125c25b81a910aa02c48c0845b03c653249f78b370b42320a009c041121e004c114c79d2a81004e02084a50026120417181a90162116c24094c9190d085604c802b001608540f68228845f090c0c84229921e010400a8a83150a29fc98188b52302140c11442158132002c0f682150453078c5074215841229fc02090d91506140c456883709760fa43ce8a62841304ac0204205952a260c54e41c198322d1a0c8c43914c50606a2287530d2e1abc07585e7133e014c2b386f282c30b34494415788fe2a0a0a9c5dd085d04ce2d082c3092101fe4ab897c809f1204171849703520a0c25b804f00fe21548c0884d09a504ae2468117041103063b384ca80572e6400580c1013207b4015801502562894099843117b600ac00a8be317ca00ac13782c702a6101c5d24153816e08fc94c413397c611fc24b84b702662154163824e8267078c0ab412b8056005448787570266054c0f181e903f204ac0abc47f092e532425b8b111756424c42a4153805600545f14133921e28ac5178a2708fe00ec42a91810a06078c502411ba7fe046a060c00b013203045f0843b00561d9c16385b1090204cc24b94c9096e214c42a917d22f21ee48c0815305d207dc1328dbb0d162ff20a9cbb1175e24bc9fb94b526f2374429994491ee24fbc03680b5016616143388677006219143c24133890210ec1638a2f146212546c284b709b62872060c00b01820262091d3af11b503060608a2d0902048c5fd8397092e532425b8bad050a214a091c397005612045168497058e12c4a6484b702662eb442a8aa717f1030651280c1092e10ec09182e903ee099424084b710a61a2c5f2412388761204a648ba4818300ac512843b096204cc0f1843b092e048c25b885529920b1c06081f704ca36ec5f14133858e12343a889d3061e41bc16e844920c202e405b8ba702864b1a091c47f17c503065d78b1112a22eaa04cc00b2529005624689628017040c00a800b1769005608180150016302a00ac01500160262055c65f051d026608184af05f212c400f80ab253e0e941ec80b1068e0264a98812301821cb43378cbf0926188c8de840c82470be408b80c382c21cb204cc01f095e4b9c2fd82f9253e0e941ec805d069a1c1c09982cb03221024061836101320044091893708be489c153822907260a3a061d445133e030a099c01f046a02ac0818133198632fc311885523022d1c2818cc68267007c25792e70bf60be494f83a507b20d34055810302c2511420a899f051e07049f181ee815b47a44884017a302354424082c50e262dd42d08d4a802b11a4240800b12fe0b9400a8017020612c4a3285d9154244441218850802f25fc17284810206) (q (ReplayFast.packedGroup 6 0x29543b38a82809f005c015c0c31509005e02780170056120410d883d0f720c845ed404f83b6005e0098017009e007c24b847f03c2030409f8c33094a24c442984b719fe10e41098c38827f02a424b847f03c223dc16282e3096220f405187b9260e4bf4019832111c602dc06d911118fe09ac77140c188fe078411a83210f72115ca248c370bba260c06c9298809f005c009804f058a030423f801f092e030c1138c3d01463764019813f1a9d013e00b801f08fe1cfc0618227139a352c02782098f3a241200bc209002e004c1118c3b09020af441e80a300661ee41909552802f12040098017047608d419087b908ae30ea11dc01f002604ac11acc33107a1edc8bc937b1a6d082610480c31aa2534c00f4209802e030c11382091aa1089e0618d3c8447007c25882e0841f086c51d420b88fe125414e41db81862f9209fc243120904a6051803281971d4c34c81288187076c0618013001628ec47b8013018604fc60540c381861204a7c40c3827e030c06582f90146086c00f8cbf253e1e7405888510e51032e41e87c1115e030c9f785910f6e45f4051821b057a120400f813f14aa32fc6cc803318a610ac42883cd066a23ea061c01f018604fc11a8cc68187082c061820f003e139c06581171a71083e1058481041e007c273893310c9083e00f820b018604fc10d8117199d082e105843b05f2120426c804c832f0b640cb40c3803e04fc25880c3041e086c69c420fa98612c409f801f043634ec061c20b05f2030a105d295027f04fc0edc4e7003d04fe09f8595003d04fe009813f001600ac24081db121e30cc39f8a3a83b716c461d8c37187210ec51d8947009d04fe081813f121e1d5c41e87b722fa086c9ba8a7b1b3231fa09fc1db020620f43dc88550f6e45f4a6182bf08fe12c4107820b072e04fc540420f907a1f0445780a3006620520edc21b107a1edc8be81db0eae243c0819375151a366464841db820620f43e088af03b6125c6ec8d4c83b7120440a413f892e0b8c25b80f908561084aa0412985e642140fc8e1d24a6179c2b9922b025103fe8d0811f0512083a04cc0990211032e10d800a818304fc10d80ff019611fc060800503b61cfc0ee802a83b716c451a413f843603fc2188493019611fc25b885322fa0014ac98a3a81970304065821b01fe00145208005090223dc39f8c1303b600aa060c21b0182001461e821b01fe11fc00281e11475030610d80ff000a04fc0608a4108fa313209fc21b01fe001409f8a3508fa305209fc21b01fe001400f88f729a6290207fc01f043604fa065c01f0ece032c94a40418d0e03fa016c02d0081085e16b81be842b0b1c1e7420f85821072105d527041503b621580ec840f0004470420589c613ea0bac2d902e9004e101801280e30a8c03841fb88ba11c20f2c165105100de01b8324839b4d8c6124033892e00cc25b41a98b520fc20cbc2d7145d06562d08d3282eb0b9c1718bc082b302c433a408f811e000e8be870305ce0444001414f891a1b5436794d911de0fea09fd3bb001504e63cf918c81ff05d46d5403b807651e207ac323049d039e4d08b68800752d400193f681074c142a2943680fb14f42be406b82b22452025c3a7120d001625880050212080c0ec80128083012c0b39187029d00f626f84e10a6d00ee00082268067354c42a4005803e080c00993bb000900461b8912c800b080c009807d23a2080c0098041002209a42f281f700fa0ebc17a80f5036e00ec6cd84ad28ca17e433394df055a07ec01e8027066e0d8c3498119120e13dc09c8917000a04b40198048800b1f343ea887d23c6001491c8fbc80673ed484f8f0309fa420a00ac6e504550046020801104e209bc03e822301ea080c00981b703ca01ac37880e7002a03fc8ad8fc721363e647a58509006601b402380830f5204fc3e78daf025904fe0db931703920cbc899854722b103fe25891112aa610c469e83c71a6d005613880e703a60bd4254946f002a380c07f81cd0cce185c18583cc81ff0a8c14a8197045a00fc0d483cc80d70794101801309620104008827100fa088c07a81b7027e039c07f929b00d645347e3909b1f323d2c89f8033040901ae35d86dd00d503fe465931701fd01ae258844706c603d40db8d9b018a0174a3d932d23da0e3c0ff819509ee081c00287ad25421e64439820f008e4d440358f69006e3dca107cf510e7a3c42103cfbd1f6a3f3c7e882071f55081635b87a70009039e0e98de701ce37ac1e6413f8082080c009807d05ea12a4a3784030ccd03fe0db88cb039203fc76a8f7302da3e6a07fc13f1ea23b7c79b8f4301fe3d5a09fc13f226a3f248b0914106e2151a09fc16d1f6a012484390a501ff0dbc2a340e783a60bd4073820f042e379c09c92f50b9e0f32062c4ad0ccd0046101801303ae004200ac2f5007620b2008c2030026074c020807d0406004c0f28d9b002a03140089227027d031607f8667082a16aa00ac6fd0dea105c00a80110189079610180130082197c32b81958376519209fd2ed04550316913813e80fb080c00994af0406004c08184b102ae1dd2020c01f0082080c9dd80128083007c101801303ae080c0098d9b032a01041fe80f501ce080c00981b709621124a938e9d1f8e03fc03e80c50f7e00ec7cc913f1e9608cc036804701061ea48e094650132) (ReplayFast.packedGroup 6 0x9fc405918104120a0c2e582a686eb515c465434585720d12069c0d3224e0e2c1ba912885d70dc4175424b84964bfa1d1c2cb08150e7613d89df04f90dee14893cc862b0c54486837b1b110e5e24e91ac87272b24009c2b70026280c9698afe80270adc4fd8db725a6202c0098afa8723436c87383b91f050dfe15980b714e10dce112891f04f50d9e6618bb5096a33221b2c27f10161ee41fb880f0f1a2bdc5f18d4915060f0c4098d4d0eaa35421acc2d913e10d2e16c933e840f27041034347976a0b8c52a415399a6054c52b43459a420f5a18dc3e50b3e0d0218ac90d062a0df41b28f32862b3ca41b8910c861b45a48b0860d228d0bd616785b7120509ae4768209020a29fa11cc00d05d108be24584f8842b122c27a41238882511402c86970df61bdc287828e81f7041415540f58b3e03ea05fcb6f01ea048c26a8b7d056e02fc0828a18817f048c26a84990f422c8c16d80bf167e07dc13482ef0d161002091c00d047503d65b782150246121c38682db01ea08e4aae85ad1016257c19840f585720b6c182826903ee202407a880a82470ae446b848705b655749c385ad1016048c343859f12be2cd210ac4870e1a0b6c10a810504d6126439a85d928ca0c442d6421585720b6c3c7420f893e04fa0dccb5f24f22d620d2c43f0ac1057605b827f08b206e2080c5551ce209fa03bd3dd1df5010e0ec81e9061a0c6c18a81e3060e01dc0e881ed000a00341078043023a379c0d28213079a4ddca4d87270b1211741e54043841e0c1c00682f10b4208bc021810116ca14fc0ae81f90429010e00680430c2e4dba021c043045d01de03b81ed041e168400682f080ef01dc0f6820e80ef078c0068103060e0bc417a82c1109a13ac40e88a500ee027c0014341a3064fba19dc3a5094222a414c83dc83ab401c06b8f1a832b3bc482280dd1fad039e07381d50b4606520eac1d51a590cc64a58a0d0b4229da197c94314e50c966f28dd48103061c0404323a94e08aa10fc21f24490c8611d82371cb208fa07dc2c50b96207427588a5006245f408880f90aa203ea18fc20b028e0af218cc579247e511a0a4c37d063101ae17786ad00d500160028148801b00140064319800a0fba189c00514910c460028b80861f0014a724309800a47aa183c00516390bd60028a2885e300145f842eb800a0faa174c0051ac50b860028d2485bb00144dc42d5800a34d215fc00518cd0af60028c56855b001464b42ab800a33ca153c0051a1d0a8e0028a7c853b00146404295800a3302146c00517b90a160028d40850700146a1426f800a3512135c00516ed09960028cfc84b30014665424f800a30d2121c005188d08fe0028b3a847700145c14239800a284a11bc005169508d60028b6c845f00145584227800a2b32111c00515e1086e0028b04842700145e8420f800a2fb2105c005177108260028d3e83c3001466c41db800a359a0e8c00517e507360028d00832316041894157a06e00fc461413f89161d84264413d8e121c2c029412b893a10da049c5710ad615942ba84450eaa0aec095815d2652206c22f82f905da173409f81570322024c0678c53028e40ec05b80bb14ad024e2ba856b0ae211143aa932908be04fc6eb82bb0aca04ac0ae845f0b9a15ac40d82f905a60a6c23d80cf027a024c52688ed1921024e15c82ff1016460404994bf280906462ba856b0ae211143aa932908be04fc15d85650256057455f85cd0ad6206c17c80cf0ad6206c14d813c82af15d42b58571088a1d54994845f027e206c17c829b02560aec2e680cf0aca15d40ae813d174904fe3aa881b0536398c37383410c7a0a3a09ec34d0ad61594029813d0c7a551432b80a9027e402c7f782371fad04fe06c80dd1de104ae3aa812b05ee0232095c8b7271504a61f288908247001459d868716ed0326a1894b48187060c2bf4099819203b404c81d106fa446204cc3892ad900ce0e68b2c80570b6c8e6401faa8616842cf8b60801716842cf8b44800b001404c81030066002c1628099003e00aca3285d91346302a005c0990206030c04c801f0056002c1558c128017026400f81570015030e0058099003e00ac06181571899026604c802b1475026604c801f0056048c21c812a824700cc04c848102450266240803303c200ac6194033818630f4015c00b03ba20f43dc802b087200cc240801f013204a4294879d0642329408181908253007c0618208813320f421882bd0902030c25888891a6e14a41f39111020629ea019c033005610e400f82392aa500ce00581d9003e1234382800b09620262015c13f025200cc0ed81030055076e240883d0f72202c005820b009a48bc05881da8417030c64441db8186366c52f412989020af40944033806604fe24a813e8247048c00f4033857a120400580c30436028c019802b2a0a34f209fc481134d04ae3ce8c168183142c12f404f8ce20e8a009d1812475002e0098103009e030c23480c1092a004c00594650bb20af4a518bb48183076c027c0c308d2013c1728013001651942ec8adf18c9013e00981030186004c005883d0f72202c1c68cc8802f534c0954013802e289402780170026007c0608a3b08fe12541058a81297a083c3db87b914f645e442a9303096e08bc53f40c1809e005c009801f090228ec172883d10ca1edc8bc930314fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4140ef81d303c6330c3538019098e13040528dd714fe344415b84850a2e0c14404917d110a533c1d88d3707c6352a052c07103c6074c0ef81e7020a026c0d881af0002330c00c84c70d4e09fc40587b91a22145c4308d4900be208c1de88851f0e03747924019865a352400c82b914fe4b4c4428d371ade0c740bf8cf48033221453f8d4905724b4c69b8441087e15fc0528cf48003026c038810503be074c0f18001179a006465840238bba4dec94c90cd09ae22d200cca6f05ae0adc182880f0fc620248be811d299e22145718d0d063a06d4672400180e2000408281d30032008c07a874f043503d639c82b70a2e0c1403c880910161ee4430809f144a000c5f24023803201c400081af036204140f381df03a6078c50f8aaf00462f040ba80ef198e1d842028bbd043e14742aa813681df127438180f4804701c40f181df0002131c0d581b10e9e331c2cf8055025100660388001098e06bc0d581b1013604140f381df03a6078c0118019198e167c02a80ef0253064c87781cb1e3503be66485dd02560b148d68129093229444318a5680331d842028dd7043e14740a0801902762b54242937b0bba22d494c87b90162075445e80d902d20eec077413b826e153c2ab855502da32ac67085d9034a4a6405c8cce826f089407bd0f721ca0eec7c040198c7e27d452d8a5f0aaa09e42ee8a57003204eca7590ed087a2942011c11d00461d846eb80f713f609fc40787e305ae06d428b8a85101e1e3440491790bba507c1e18a8b10c629a207bcdd705ae047413f88131012203c8be87e30ffe2be40da88851a7a0c7467d4023823a008c09b82d701aa047457b82d704fe20248be87ff101e1f8c06a81b5045a15540b78173101e1e3440587b9101245f416b851710c20f0c0de80d701ed08b66ae89ab1a0d089618c857e826f0b5c06a811d14062a6413f85550f96145c405880f14821ee43f1878d026e21840da816f02e60f0c53580dd037a0c647e1402385ae03543aa8023153a17741b2402385ae008c13f88131012203c8be87e30ffe06d46b088631a15008e4098b0e8027204c6a84001835e06ac0d8809b00e204140ef81d303c60cb400980230002086c16b80d51506204c6a882b7090a4b4c4328c3b1a76141429681370c21086e13f880b230248ec5f1400195c60adc1e4811d05fe203c3f1821b000205bc5e6814718e20aec0b5ca6f1026345a000c0010a9e05ac112860d0c0e43ac8608e8b04960c32112c001017a451430590cf2202092c8b4421ba33605ca0dac0690aae05ca011c01300e204140d781e303620cb404d81e703be074c6638023036a111465280691962167c1f28f3c836b026c0f18cb1013622140388d6f02fe04140d781e303620cb400981e703a63294663859f07424f642a7809306ce054c5db417f86c605fc04c4023998e2b1c4fa8aaf058a0e5c56a888507260c7422080eb02fe0264562401380e204140d781e303620cb404d81df0026008c0da8ac7198e167c103d1531eaa072e06e881c836b09fc4058af7230248ec57140238026008c2aa809b03c6074c0ef81e700e204140d781b1065a072c4428d6f24f602640da90fa839701c40f181ab03be128c264846108ca0e7487d851324d60f720dac3a10369008e0388105035e078c0d8832d0356026c0ef81d3110a008c662401383ce077c10380130a260c62011cd130436008a009c1df03a601c404d82072aea4cc40f181e7020a06bc0d8832d087e004c44281ab122e09f413d81cb0aaa331410dc27f1012202c8bc91810435072e10e81ca8437344c6d9923b073a2fe454c937b1ad9004e564801315c5081e038809b110a130c08281af03c606c419681e703be074c2bf8207014a2b62103c44b0afe000405281b5122e4cc421283db254a0d3c1d59456836b09f410e827b036a15540e5c1b31d4e09344ac41b59a2632ac683834514d106ce8328f5101ae40b20b6d0e902da43f430690f883271d541ce416da1d205b430590f682db18248744169a086242478a416382c63b747db81671f65058e0b18ed902d23b5a0b1c16d02c504f6056836f1e8903f69ab89d481d3011c92582ea818b0124ac695071e0d02b60698011070a0db4799401187120e1c008409b80e212240f381df03a6078c4548e050fc247846f88d8f035a06c40d985b905320a3c2c8830b26620e94250809b053e03a492b80c51bee02b2062c755103502b615280ad04fa08b431f8ac904fe202c8c0870f15ed02b61528473216208942eb863d259a395204dc543027a1224143823d0c6a0fd431d83f9055e495c17981cb045a132413a838f0dea112a038c1e302120f1c1d381e3279e001416580c506aa026c17c8071035a02b2038c1e3279e0f1c1d380c506ae13b4002809b05f2081c1e29465074a0b2c0ef83cd00e206d419b8335264a242c119828f045a195c13d409b878e0e9c062835706aa074c0ef946512c21e741d284ed03c64f3c00282cb001a079c3ba858324fa4b2c30184d1079a01c409e81932766117c19b830b071e0ffc0da80fd004a1ae404d8141043a36f4379891704350f1e1d380050596079c0e981e312ba042425694650cce150c1e385831206180a1e3c3a703c600140849465095a199c2a184ed001a0d3417c83c50fae0d84396882d288a267c4889568874f079c0f1800d052a) (ReplayFast.packedGroup 6 0x97c12d805d012e03320b7c105001905ae0a5875f03ba003408989c5238618ac373816a8297052c006416b8dca1b3414982911071054e051824e8297052c30d89c481bf1114215924909aa18140828ce5090a03c43db87bb22fa1ecc0a98fdb1fbe3f4c12280de82a703fc5218467017206e41d98ca681ff27dc51b8a5101fe282a0a5c6550cb605ea0a3c2d905720c140ad880b230248ec9f7835f16a9050633291812476257c530413d85b6369a041c747027a152c2a48082827b4ab409e825100b605dc447825722d64aa209ece03073e04f41288145016205041288105019d050613282bf0082073209ece03002104ee3b28db8825330dc0948d46826f1274031412181b219d2069c2b9058608da056c2c30242169c0d1401181a602b4008813d1e6104ae1bf82b318e504a63238d488227122c006410391fe07fc06641018202040c5568aea820716842cf8aa28203344455485a9161103f600081ee81eb0ba4077c05f021103ae07580dd01b23b22075cf5f01b63b1a068c5310fbd02960518c3681430cf4a7883428137026c10582e503c1026e16d82d703a10246001800d00be040c6bc82950122026c11c82ad048613cc05280a10f960b82050c5f303ce0bc4129823a8137024408182950006149c127409182060a546bc805f133213cc18740038006017c104400389e60004048805f000608249dd828c800735e40818295061e017c006809b000608e204dc0911af2040c14a830f03ba0c1c8d08212812300340818295014a35e4187820304de008c075809b001a0adc081805f01a220244059179048e1ee48c09503021e512429993ef1ee2024405085010c5e03bc11f87f30b361372077c10f0966177c3be814b10ee01cc03a92d881d7062411a409b82060a546bc80eb001a0adc18780d1101646040778487280a1c4c28083110c5e003406888090fda044c0db830f040606fc2ec85e10bbe4e544018995111a193c35d81eb013503be0068103052a35e406888090fda51942ec81be81d7003415b80a5061e040c123880901a326b419040a58e061c040ed409b8ee609ec85a40718b8a11b202fc05f00462674000823480bf040c14a4023801a0a0a001c31100bd000600181e300e2041452a800303c6026c0008cb080272b1c65c857f0fde328a000c00303c6074c5da800303c6004c052800103be0b8c663859f159233142aa831b0682329441187c511021ffc307898b197d000600181e30026331c0528001013601c408281e703be074c0cd8a550046128c15d875513aa2ed45648c53016e051c07580cf2081008e52a8175199203444b7802317650346162839701dd004e001809b00e204140e981e30026135403b807f99620d1c52a8c0b1bd232fa03bc4a1088204fa009c07100060294000809b020a079c0ef81d303c62ed45648013098e1d3c6588cc514aa33242aa9475197e17742b0846b07ca3292009cac90026331417a8ac9059e0cb42c885c7035a155403b8319059e0cb42c880bd0a4612fc03f80d1073a212203fc37507b6511c9988443064d01de2bf844b0822375c04c8caf02a651d452840138916127c264843f196233142bf8555194a01a41f28f3a80070294000809b00e204140f381df03a6078c15b8003002601fc9698a6f00ee0adc17f880d0f164b4c2428865147613545408555075210d43648a850c7e08ba03fc8ed13f5004e17a801313f62b8c03b848b090a219400c8aef15f22ae43a7807e8033204c0a6401380ee0bd416782b700260bfc40587b901ea29bc00c8a7a81eb028c4308a6e80ef0b4c4278738803328ec26a8a25056e0b5c17f8a81101e1e3428b83c30bba00643a78a8480270b3c15b82d91b6e202c3dc8013090a2184432809d00ee23045ed881301ea34f203bc2cf00ee2e640a68be501eb375c42780d105360dca03bc2f5059e204c00c84c70ec21d3c61e84bd12ce09ec1ad810b0745006624f848b0e4a132431f842b088204046a7807f1871004e1678d0d179a05ac3a78dd701a20cb42128957088210fc13d807680070294000809b00e204140e98003090e09fc40587b9230251242e5809d0792006421640038136345404d81e303a6077c0f38071020a00040528a83056e065c17f880b0f72218404f80a107ee202407a801300062ff207ac0f5032e0adc96982ff10161ee41fb8861101e1e3407e84c70eaa04a42ec812b0aae1554116412b8c1e0eec3094129812a0f6c09483e11df6256c06e830b07723c4a094c27b12e634ea07ec4a3025235341e185d901fa4d5c13d88dc825303ac69d40f582522bdc24394f901aa2adc07a933e82530b5c1ac40eb88821d549c880eb0d2e255c1bd87dd08364f7428a86f2814b079c0f18cc30136079c68884850002029417a8071091604140ef81d303c61a9c4328c3709aa04a44be945109d22bcc1358d3702fa255c935837482531a9c2428865186e135453f82b705ea131c1828809101645f43dc959310c2027425e827b0746042c69b835b12cd029604d81e71a220004038810503a6078c0528a59152a1a9c15b84830a4e30dc17f880b0f72218407ac09d003102960f180a503ce330a052c1e703a6026c5ef82e31a2212144328c37056e0004182880b0f72218404e8d4900330b2c99a85ad0c7e1a6a000c1e703a600045ef809b03ce00040d781b100e2)) (q (ReplayFast.packedGroup 6 0x7b40ee8023046209a4065809b052a0a0c11a82dd051a0b54243826f0b5a4cd49c3855f031614042cd86850c5a2612011c1dd000207b408480410612008c069830110121fb411a828d053a088c16a85210bda22c4137404183ba07b411382bd04b20c7c05d8041281607820d8c29505464b4c16a41af8c3649da0d6c141024a44e20d5c1931989016e1c0805a8347155c02d41958706016a0c9c43d00b506461be805a80cb019402d418f870e016a0c6c43300b506161bb805a83030dc402d417f86de016a0bec36d00b505ee1a4805a82eb0e2c02d416f8712016a0b5c38500b505262ac805a824b154c02d40e986e203a2091c6d3032100be017814881a30144068412189de081208fc11312f903b6089824081cb061405940b5842a0032059c22f001902ae124800c811b044cac3407389aa003202cca7b00022dac16c82fd1bae10ac15b8db7101a1e2c02c89b10f66202c3f384890d7602345ed81890b3202ac61988c108ea467c08f812501ca02d4059807281571d3c117863f030a0efc362408d8e9e023416686fe811b23040548067a01a075c13e40598e9e154c46286c90cde18fc04682912631013624e84870242157a001c0ab11d2110415d87550006243c34b80671be60164076929d127a0ccc4f5804d204e407c80a929701df0de402d40ed80b2098405588c708824e3c3aa8df305a6000c0768c370f96344202cc0ab118e0a6c02c844105761d54001890f0d2e1bdc37988ff051e15b413a40ed8156231c34b844100b2019c3aa8df305a623a415d84a70c7e4a74264804d066611ec94b933500b634541f2913f21d626ec07640ab8156243c08440ab80be1534104409381de0822001c093121e000c08440938d2e1d54220809311d20aec25381fb0991024e34b875508820604463829b05220164a2281230156024c29c857b0cbe063a091c271024502ae05586f282471d5409140c981ce0324198832e82b3067403840d9832a22f406c80db1dc5052eab0814b01b20374779414ba02e3f7406d8ee4813302641d0805a828f016c2bf809882830f9402d412b998634dc6a58da31a8d046e1dd907a823347f42788576822b028c59641039506306450740538ad2014a07fc269038e08aa034c06900b500461cf801100b500de316803681f7041402f81dd0411037e1c88f7b076e3df2050c39b062a016a039c0730f2901fe443821480b7016c65281070555016e07f810319ca01fc06f8bc50556016c07d80a11bae10ac60b82ab00b603ec3a7815d1d42318c7008cf0820703fc672832900ff016c07d82ab1bae1d3c26a82cd045e196403f906e81ff00043ae8b5680ff01fc22540fb8002467407d8cf901be0aac1828b57178a202c40f895f19c903ee16b80df05560b640828a2081bf016c07f80fb01be040c0ad91d10556016c251874f295a33b2081c2ab01fe016c6d684a3295a344207fc0df076603ea02dc05b19f5037e02d80df06d60aaa06fc0fb0556128c6d682f701be299c07f8a6b0e9e122c1248745146e19bc3ae8a61031a33dc6eb842b183e07cc31f856f18c503fe0a082aa81f7016c07d800116bd03ee15583d301f6074c5ae40fb855636b407d81d316b503ee07d81d30556051c50540df9b3618049b38efc819b070c8d5405b80b6033406f80a101fe00645aa40ff83a6016c15b80a1093a1e8406f80191785037e06680fb01be000450540df8dd60aaa066c75d19ca0aac16d948d101203ec1a88a6280b733d402d82ab24920b6c5ab91a129a6339202dc0a119f20ae424e82ab00b6127c67a94b318c6033467b84410ed61a7c0268159084503364c4803080b7016c050c2ab020a298a04bc0a122c6025c8b740a181421af4361915c8143459435f914c812f1b048ad407f92ae01c202dc2b725a633c2018c2b905b60c0c404917926f212748be90310cea202c8c087b928924fbc7b885330a0219040188ae1016a02cc03686770b0a1e12026c45f25a1006e386802309161d7c994870d0036008c26a848b009a142c16489b6809b1c3400d8023088a01dc08280cf24921354245875f00fe470c9db872501421b940ee81eb26da025c02d8efb112e0c5467283291486013204bc70d00461354054405b8e1a008c0f58105019e518c02d812b1fad01fe386801b0046111403b8105019e492426a814b0ebe0ac416480a9012e18ac2e094f10e4207740f586f5270a4db477d805b00fd025e38680230dca18944e2405ba8c6013402d89f3017627f202dc0b9016e2b02026cfd91fb9006e3af816b0b7616bc08c800d091605bc066801b0ac61b9437881150e4a07f4148825b04ba016c081401b82d600342e080cd088a53c4215811b0b8607ac9b6807703da05bc24585bb0b5e04642c8846703ba037c05880ff062a013428582b100fe025c52a8175003601a460d8cc8812f1ce417f801b101a01a4903407f80fe29bc9698d0c809b4cc404b8efb05a6006c4fc8ac7056e4b4c572401b809a27bc4fa801b13e10136a318485009903fe006811b01be01dc0b780cd088a05ac2e181eb0162077421585c103da119c6728329090a03fc0ba804d89fe013424e849b1889037e08d80a902d6170c08d800d03d607742dd85af0232122c06680c12662170422294f126da01dc0f683150652037c16082b71685030604380c0819b0f040064097a662) (q (ReplayFast.packedGroup 6 0x33c82440c18e9e12246cf8143039e054205ec4891be2363c1a685ce80e3128403840bb867637c2056c49f1395028e24f84411549026e348835329d6241c2fc9170812b3e3476781751f1d024e2c280d10a6206f42f14091803611ec0008b61264234444cb80310fea345a015cd170056265c018408f8afe05240348f18811b041c00240799e760eec7694071a5ce186c6f8406b887e1b8a033c193029218a47a240418aaa19e41d4843505121b1c0d387eb113d006e151807100d6006c53f8001141e019c512818900f22a0415184a3008228ec08380a914aa028c31b81f3071a0b5c5418a4729f2202c406848b0e9e367c22a878b0992407c337842b0515019e03c8a81008228ec151810701522954051863715061d3c033407985460aec523807914aa0004507804103e628ea020c2a300e2006c0468a8314fe2674020408d8546041c52a82cd0546023451286ff00d502360358001141e006c53f82b500e62a0416682a309161d3c059855b238618fc5238591114e0ed4406807b0f1629bc6eb842b183e1b2433e8125087e0162035ca85005700ac00dc01b00830004507401b80362a14151810714aa01040358a6e80f3041c151401b85460004507801b00e3041c52a4041803655bc542401b85461d646d68a2505ae006c0208845234229bc6ba8161277e1704106404180360a8c6d68a2503362a0c0818a6f03d62a044d6880b0f72512404f809d05ae121c2d68f1f033e203c3f182b503121c0433582470fda166c99a86410a02278c51d82fd033623544fd8041026a09ec40182310f05006e1518dad144a006c541881f13ce29ba035d4d300e100ae0008a0f05b60a8c53f806b291a122c3ae8809101e203453784a122f21e343d9802b150201cc09f8077147610ac53d9273233e507c52380b1144a053ca6f80c080570a8c53f802b14f61e74092805e80e32a0c0008a0f020629bc16d82a313265232035ca7f15060ae416d82a3060a03544c98a6e80bf38146f885d929b500f6000800501f60bbc055805f00d60b6cad0880922f2001401e82cd03ee0bbc07d88a91c0a17642a181c9038a17e40dd8731021632b44a0866f018e098a035c0fb05de02ac54282b7059a0bbc055870503ae001416c8db7101245f43ff88a91c0a150c0e285f9123a03b42c8806b017a2c02035c1590d4a01c202fcb75056e0b6c182880906a2283a011c02303ba34440ec805f1a9203ec17780ab04fe20248be91791a960bbc0558073007a07dc53f812b296a37449bc80b10cde1764368819d0b0d017e0ee81d91985008e17781d901f6075c0ee81b70002008c02f8079198e2b3c52c82ef0156337c24e82e700e6336c166870503ee38243db917d22f203e46e8937d26f202c43378ccd0bb201aa03cc001036e077407d81d905de008c02f8079010202ac1d98a9681030ecc54a4079800206dc0ee80fb03b20bbc011956f00bd01ae03580cd055211dc05e85910b1e03b202fcb89169a285405582d9090a0adc5c585171b6e127403c88090cea023c2af402383b2000402f8cc7168e0b3417780ab00e61c140ec81d70b46008c44087e7011a2b5404080bd08a5023600284a10e0a01cc17780ab059a008c43f91790b46076407d81d7011a11dc05e83dd289a27d2046c70500e60bbc05582cd004622043f385a3123a061c040c2c12701008e2d181d903ae008c0408ad08047168c0ec81d7000a008c0408ad48047168c01180fb011a27d4a3a81a5159502362d18081817a020448e405f80be1d7404640238282008a046c2cd00e61c1407d81b700020adc048814d142e547c50880930b22023433088fc812703ec0eb8001036e05344f780bd123a071416d82b701f606dca8f814d0602284440793bd0f1a0032048c00105de02ac5ba405f81f606dc00082b70eba28640a68b9101f6286440c92d316f9010e34680fe801b050400640418b5a4cd42c8863f064500ee958822a801b068c30a4005801a000400281eb03d2082402f80408047049430a4005800a00340008283046a088c38082c301220a8c01182090b4202f404981d9058e010c17180bb03120bb404d82a70ba63ad46c688a511564da408e82470fd21764255936f03e21d2418b803b012a1a74097409b812600040118209008602ec04882a305c6088c11a800d05061684161884d26d217649e24093800200340118209012201060208294804702441518001046a003414182c300460a140f681dd052a0a344d6881f10120a9c8bc8093053a3e7c4f3826e81270a8c0d89419094a24ac1374091800208d4006828305861c0411182dd00460a14002820301f6017c1468209031207b414a89ad05ae2024405880f0fda1ee43f391810fc602b42438f7127de091c320859b012208c478f9449033e027c09a8912812303ec1468001046a088c02f820903da0a544d688090fda0034141881f054e0a7413985ec8047000401180030122010c0f680bb041102460118001000600341418295046a09bc06982db06022024405917923024d8c15380910a760a8a011c00d0046024c07a80930002034c04980230412017c0d840938126008c104805f0626033c114409380460824002800101260764021809b0177017c0068283046a0a8c13784870265026e3ab81f88127008c0494041850608d40ad82a280470014101800d0002) (ReplayFast.packedGroup 6 0x45b88055133a353202ac055000a128c38386050002122c3a782971bae10fc08b83f3069e037c3b4907707aa028202ac0430c0a00540428001000a2bf45458b7b191e075c05b8be710b605746ae8c410e9e00e402b4043802a0214000804315fa2a2c5bd81d717ce204c6af805d010a005454582d900022dec00280c12342346a021c05f000a0024700874f0012021449986050002001405e8042801302140008055145a285c0048a9a80ab000402a8b2110262e3a02ac0050c0a02ec13f880922f2021449986052342015202fc1d715e901760ad8d5c80af0014250800109160b341f9405594ea2f54688937b1a61010e15b83051016460402191a100ae3442021c0ff170d01060eb8038802f000400280bb002e02f201cc0050002042406980bc805b07ac0468ac8802b044c00a8071021600540ee808d00022ed4a6786430f89005600a80431b4651d400a80430cf200e421a8085011a00046638a5914120b142d0884d005a229403d917914a650bc0208a1e8087042c4768042809701a40714043800200e40468cc7010a330c5a38cc9109a30644528cb122fa1ffc27383468073023408980391992021400d947500290106042808d000a075c4fa85550d8e22743c6805e8073042c05c849b02260054042808d000a00e416680b30156156c31f82d30ffe1f1c3c58d7d18a500e63a784350d760ff401c8d9f0cde0184605403984ee031a016c499010a02340008a090fca010450f81d713e9005608a8105000a00b42228001021e01cc00a85d3021602e41fe808502363e541ca833f01f100b607480050096005408e8105021e01cc08583fd010a023400080bf00e6174c10180b909360ff402a80391dee37b406e90471fc209c4134821d0442086410880fd2072419c0e181b70a1240f4016816700c60ce201cc0730ba6033c7ca83950072017493f804326260262021c5752586010c07e40399f2a00e4492801081d30ff40828085021e042c05c8073023a005407483950002174c8778115802a0474082810f00e6042c1fe8001017f03540739593017e45f440495a081d300042e98f6d20aa417c1dd80e7024e3442025c01507fa041408580b9021e06340748011010a012c7ca920b000201cc2e98f871a220ff40828085021e042c05c811d002a0634074804b072a000403985d321c6045407381278c124a6208ac1151e8d03a63d180990a7a0d84825905503223bd2025d05120aa060477a4039888a0e6200ac005021e04740828073021602e40428001002a00e401dcdf1035e381201cc445079a471c04c88e5009500561d783fd23c24d7400a8f95072a489c01d4015831a0ff49ae8039212a003c01f88a1024e00548288ef51f5a05ec07440158de20052093d0550de20da201cc073024e415401c905a824f01cc093905d00724192093c16f1dea00e477c411d820a043c0398001000a02f41fe8085000a041415d80cf0eaa042c05c8001021e01cc2e9811301aa41aa08dcef720b2046c0b781810f463ec4829411ba09e41640c88ef6822b0604897410f80020234082810b022a043c16292d3011a27ac05c849b000a4bf417382df19920aec6294115822a044c085811b085602344f582e72a31046e082886f0009045608983fd020a001408580b9010a023408a82bb019e02a44f58fd7089a375a08ac113011a3322089c8ed0215043e663929325a5042e042801a821302ec0024107a27643bc7a3816f03064522082c085003623b4081c08d198903fe5b0923b171901c6038800481eb10bc56a40df81be03d207dd1a11719033600080cc810302045c440f981ca439a07ac3df0aed03b60c8818f2235039678d819121b5037e27484df0f3e2092042c105000900be76a8f911f4200bc7c4406d82922ca4a46405796ce21a469740518722046c06f4009856a06242ee870305ae5234404880b22f21fb42df87e70e62015c10b853500a2043c9a087f10fb21f6c31892a1010a002403681f5076a06840938597119d03560468001198e002c5a685a103523442069c005017603947024037885a054c0548fb129e200dc069806900b6518c00080d5022a07ac05285a3098e44ea06ac15302de131c06540d3806e53c47d8842d02a601e4069816b098e02ba069d4f1067a147c0248f3d1d9e067c0008114806f02a421694f1067a137c06980d5014a07b47d8862b0a360cfc007851f02a607ac0ee9463116601a4491808b018a09d413e83bb02fe00dc22087a31d9903560a08f4300b6035c0c2905b227e1b8489540d3a9e23ec4216807900d2518c0f580a502824502065cf9322920eec89c4037815e064c03c816b1e7e052c78a804904aa09447a080c5006d01e603c8f4c815f3ce43e88f4680b7037402d8175031e403c7d89018809b32c468b804d1a2901160898005020a041c26284c31c02032c134826700fa02640a3853d008a18142be850d015e034c0688f4b227e447c017915281a7034c6d781ab0036353c0268d4c81a7064c6d740af88c211749b080ae819700142628e010986041c244811308ba117c7d8833d0a3e24ec81b95550a3600441348267012e232c99692da812f0344065809704aa24b2068c19315e903368d08b7281972ba45858b0d155604f4568404d856e013203ec45d08be032a022c45d08be0114289807d083d032e933841e818f)))) (q (q (ReplayFast.packedGroup 6 0x122c382801d011a00240b280fd0f3a059403481a30afe365c02f400d801a12140068451000a002c3a7800f010a023465882b704fe345c40494a30bb202b400d400d801a0064009800d00320004042801d000a002c3a78761001e127c15b85f716c2344c68b85970b3a006c13f880922f21c0ca3e83e326f23744088806f0bb6013a00cc001010a0074002800b0e9e168c011801b00322dd2011c01d0b4600040468b46801b00340118013800a002c3b080130039008e006800500161d840078001004600140058761003a003c0468057035600a2006c00500161d8400e800f04fe203c3c6802f00ae00e4689800d001100e60c9812521de030c8a4402f800a002c3b08001001e008e02b8022805b408406b905c8043202c3dc80dd01e1002e00e800f000a127c6bb802d08f6122c042808d0002174c0058cc7005e3d548a980db01ba4404835903321c24dcc99290a3219e3d540b38021228900be15b83311b6e202c3dc80f316e601ec68a400b8002023400580850002006c00f871a805b003c6d880048017174c00582068053050489d401d803a000c046802919be00045a6808514b200b4663800518320cac688402d801e083c00240298002021400e8003000a00a468880770036352c1958d4880531214a7c8c3700e6020460c8b6e803b351c00e80a501520234007802d1ec63b9c7d29017200600a4023827d04ee03840bb8165046240847f986b70a564272016c0570325007602b800f003a075c01c8d11001e00740b28009032602140008023015e3e1c7d89555067e40dc0658267253a05bc0a54023a9e204e404c401d8afe2bcc0348d47032605247a2400f803a01740028441011a008c016800f01fa330c13d8af3056e07dc1778d47000a10fc0a4806900ba10ac042800100362dbc6db82d9101e20343f187b302e2012c0a280b104c619bc036400f83ae007400b800e805b007402e8005001e008c21f844100822bcc0478d4680470074007805d000a110421f80a9014a008c0eb8016804f3fd47d38f65105640aa011c08d0afe09f4802900102de3b8a00ec071001f001426380050002008c01385d309161e7c21f844102720234003800f00c602842098415003a09f413b882702ee021c98c401d814210542c880b5023e08842c4840f003a0c940b78060804f008c0078063000a110421f842b011a07ac0ee86270c4a09ec13e804503ee02849f48413082a4cc413182a1081e162403f81f703d6077431280a12662098c169862700024ae42ea8519248a027401391171e8606548a04027919600b415b8eaf02de06448904023801e018c0138005088201740118183014210542098177011a00bc13b84c7238900be2458087098e470a011c70d011a001413d827d238a1d9401180fc804f009c007806300ba0014220843f011a0004263806504f6380401781c1198d00be00284c70856021402a81dd0e720adc17f880b2302001406684830b5a00bca0983bd11150196013805d000207ac032817912aa2dba032c08d1985009e002805d1a2202340f5843f03ba021400080270a9e480465883c916c20adc17f8ae3101e01a43f18d8302e5009e002805d1a2207ac220843f15c6344c0348149098e3d42007c05d000a10fc7d8935d067e0cf400784df004e34440f581dd02be2b8c26388ca804f001421f833d29e2018c035935d206e080c27b833f004e3ec402e80ab0166012405b806900ca035c09687cd0f9e21b404f813100ea3e3a04fc0751ed610547c54075821a01d404f877a816f131c7a140b3800a10fc059816f016e0eec2638f54816f131c76a40b3800a10fc03c818101ae131c0598415226902ce7b783bb20c502ae002843f098e407c055816f1eca0eec81440ab9d8e0eec774406b800a10fc02e8441011a09f40f58037087e0cf428d90370882130c2638769025240d2031c05d000a10fc0358fb1206e0cfc19e94f1001e137c05580f701663c541b4818500c502ce0b78ecb07763c6a055cd1103d607740af81e515c501ae002843f00d5018e20a90de80bb001421f808d0c0a017407e80630156181402e80168157060c0028fb100d7131c79090dd032243aa031c00508820234302805d01fa0594004843f024a131c7a89141032206048909135082a055c0d940618142105403080d72022064480c4061a0ae0644826405d8c0a0014220843f03ae15fc02e8063000a1104004843f024a18140eb857f00c24502031c0050882002421f81250c0a075c2bf808d000e05040308ea721f609ec13e804500be2b8a030c4c700090176002843f00c10156000857f00aa12146a5867316dd01561d78001000a050402180550011010e03481a31e75004e3028057000a010c0eb80130afe0174030c4c700d2068c7a840438c0a021404680fd002e05940218a52802718140468057000e00140eb857f00ba01a40d18d970026122402fcd8f08f10176042808d008627d202bc0570009010e00286050086015e21f93bd06a601ac4b881d712cd010e00481930086001404680011962015630280551f6204e4061805080ab050409281ad098e4502021c009000a1224302808d002e4b543ce84d103ae139c2ec81250b2203d2004c103001207ac57a40099a8e010c02a805700ba075c004405d958604dc586400980aa002202bc055010a28040eb800880ab) (ReplayFast.packedGroup 5 0x3d3c0de8bd48017001c0f581dd000a003c3148011266218843b58605000200240c98035001a005c0b7800b1db5005e7e180932185003600893310132379c04a90bb00923efc0de819f153d000e0078005093e001c0ee81eb0002000c26484e50c4e188431480990022379c998808b00124ef40c980168007003c0028007098a000c30d8d6e80173b444158f088007003c001913b1e8e1ac40b780ed1f624522001c00703ba0234000800319622d1c2478bb48007001c0ee80850016000c39c82b708f60bfc35880211e7a03bc0b58f2b1f623d32005c00b21ce3c6c358818e8017001c00781eb011a09ec13e807d06a60112003c007000a131400540078002003400985d3001e001400e8007063a026400c857f02ca060c0118051003e345200cc005001e001c04c831d0002003400985d30016007400186ed0da60064044918506ba10648fb80d902d2097c04e814101ca0214000833101aa039c1a5813718f500660028007001e026400586d30dda000c18e800d0026007424f8423016200042e980f9010a0234000833101aa039c0648e2b25321cbc33a4007801e001424f800708de11dc1d683ab0032009402b809b252d0096000800f000a001c2378477075a0eac00c81d71bce0034009801d093e0214046802506620354080827f034601a4404880f1bba1f8c0738171000618044b981450afe224a012c00f000e11bc23b83ad075600640eb8001001a004c2e9801d004a068c0348f471e7a3d340be830b1e6900960078005000e11bc23b83ad075600640eb8001001a004c2e9800b003a127c0428023004a0f54185816d0dae020c0538269015200dc013902f0c16406a012c003093e028c20f812300210066000800d0026174c007800b003a021404680fd12ce06640b283530032008c012810721ce063c78d4025800609c413682d105f60802011c03900110066006801306a622540078005003a127c042808d00020cc406a8e2b1b6e20246ee80e70006055400c8008800f003c0028001001a004c2e9800b003a0234733925106a6225400387711b8e180407e8165001200e400cc193024a06b47c99097033e2d82003c005093e49441a98007124e0d747338001001a004c2e9801d010a023400180190046144493e81d72942009401f805b003601340a0804302023cf2011c00524a20d4c0068013067900660018005001e49441a98e67001a004c00c927d0679006644a80010ba6075c0e4830b1dfe040400bd149227605bc7a34013800a000424483a500760f2a006c00b003a003c002870509161d840068013002e363c3ce805f0232064c0928e8e80270014006800b0ec2)) (q (ReplayFast.packedGroup 4 0x245b591a11a72343469d803d00b231fc1408d3c801301cc69d4007802a000c5ed808d001e03f40b2800d010a000c00a88c900020014009800916d6001c434801b001634ec40980591a79004e0018015001e34dc039800d010a000c00a88c9000234ec008c86916d5003e0068085000600540ee88c900022dac8d080711a19003600a8003011a32fa005cb6b197e1d7468640078006005469b4003800a003c003813b0026002c00780070d96000c0078005000e04ec0ee8085011a00040068011002e00640cb80cc8033002c0018591001e00140038085000216a4241827f101618dc8c0801b123200cca0280310c7e2dd409094eb0eb2483c2f7852f00a5005e49980fb0b522dc2008c007001e001409d8001011a000c0068d151a26021400381dd0792003c002849f012213243ac802a801b331c5a385a91961002e0078005000e002c006861f1add0036003800f0016000c0ee81eb000202640088de7067a4cc428d800d0806232c04c90370296005c07583bb15c5005e0a58f4b02de00b2006c00700061644002800b0c56003c04c80110bde0cf428d81eb03ba4cc481b80011bce04ec04688cb01a243d404b827a8017001c0f581dd000a003c31480112662000404c8de70c421dac0018591001601a40b180c51dfe019c0b58f0b00f2) (q (ReplayFast.packedGroup 1 0x30cc0ad81f32a0234ec8d08c7f1012343400482bb00b234e2004c3511a79001e042801b001e000c00a8d37001a0b640038001010a005400180050022) (ReplayFast.packedGroup 0 0xc00a808500020014006800f000e042c16c8b6b1a6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34555 : (runProg 6 (evenMask 217) (s34555,get4 s34555 0) p34555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h42 h64 h72 h76 h80 h88 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34555 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R (R Z7240 u28 28) u104 104),(R u1 Z6 1)⟩,⟨Z1304,Z5205,Z1304,Z1304⟩,⟨Z2198,Z5589,Z2198,Z2198⟩,⟨(R u103 Z2833 103),(R Z6370 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z317,Z3827,(R Z7523 u104 104),Z317⟩,⟨(R u29 Z1469 29),(R (R Z5295 u42 42) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5688 u42 42) u106 106),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3012,(R Z6610 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R Z776 u71 71),Z4294,(R (R Z7726 u28 28) u64 64),(R Z776 u71 71)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5407,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2527 49),Z5782,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6801 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1030,Z4543,Z1030,Z1030⟩,⟨Z1833,Z5499,Z1833,Z1833⟩,⟨Z2680,(R Z5980 u68 68),Z2680,Z2680⟩,⟨Z3320,(R (R Z6986 u28 28) u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,Z7272,(R u65 Z29 65)⟩,⟨Z1349,Z5225,Z1349,Z1349⟩,⟨Z2237,Z5615,Z2237,Z2237⟩,⟨(R u88 Z2875 88),(R Z6420 u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3866,Z7559,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1492 93),Z5316,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5707,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3037,Z6656,Z3037,Z3037⟩⟩,⟨⟨Z896,Z4350,(R Z7758 u64 64),Z896⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5428,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,Z5807,Z2574,Z2574⟩,⟨Z3202,(R (R (R Z6838 u28 28) u64 64) u68 68),Z3202,Z3202⟩⟩,⟨⟨(R Z1116 u24 24),Z4602,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5522,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2749,(R Z6016 u68 68),Z2749,Z2749⟩,⟨Z3372,(R (R Z7030 u64 64) u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7331 u64 64),(R u65 Z71 65)⟩,⟨(R Z1385 u28 28),Z5245,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2274,Z5640,Z2274,Z2274⟩,⟨Z2947,(R Z6506 u28 28),Z2947,Z2947⟩⟩,⟨⟨Z550,Z4194,(R (R Z7611 u64 64) u104 104),Z550⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5357,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u80 Z2471 80),(R (R Z5733 u42 42) u106 106),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3060,(R Z6708 u64 64),Z3060,Z3060⟩⟩,⟨⟨Z933,Z4418,(R (R Z7807 u64 64) u104 104),Z933⟩,⟨Z1761,Z5453,Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R (R Z5844 u42 42) u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3258,(R (R Z6861 u68 68) u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z1172 u24 24),(R (R Z4658 u42 42) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1946,Z5541,Z1946,Z1946⟩,⟨Z2774,(R Z6120 u71 71),Z2774,Z2774⟩,⟨Z3458,(R (R (R Z7151 u64 64) u71 71) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3765,(R Z7382 u64 64),(R (R Z139 u68 68) u71 71)⟩,⟨Z1411,Z5268,Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z5663,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2990,Z6548,Z2990,Z2990⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4238,(R (R Z7704 u28 28) u64 64),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1566 29),Z5381,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z5751,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3090,(R Z6751 u68 68),Z3090,Z3090⟩⟩,⟨⟨Z986,Z4494,(R Z7839 u64 64),Z986⟩,⟨Z1815,(R (R Z5474 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2652,Z5862,Z2652,Z2652⟩,⟨Z3302,(R Z6904 u70 70),Z3302,Z3302⟩⟩,⟨⟨(R u88 Z1240 88),Z4691,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u103 (R Z2029 u71 71) 103),(R (R Z5569 u42 42) u106 106),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨Z2805,(R Z6252 u28 28),Z2805,Z2805⟩,⟨Z3506,Z7183,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z7244 u28 28),(R u1 Z12 1)⟩,⟨(R Z1328 u28 28),Z5211,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2211,Z5599,Z2211,Z2211⟩,⟨Z2843,Z6382,Z2843,Z2843⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3843,(R Z7539 u104 104),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1474 29),Z5299,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),(R (R Z5692 u42 42) u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3019,(R Z6624 u104 104),Z3019,Z3019⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4314,(R Z7733 u104 104),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5413,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2531 49),Z5787,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6811 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4561 u42 42) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z5504,Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R Z5992 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3331,(R (R Z7000 u64 64) u70 70),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7278,(R u1 Z36 1)⟩,⟨Z1356,Z5230,Z1356,Z1356⟩,⟨Z2241,Z5620,Z2241,Z2241⟩,⟨(R u88 Z2884 88),Z6428,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3875,(R Z7566 u64 64),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1496 93),Z5323,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z5713,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3043,(R Z6672 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z905,Z4362,(R Z7770 u104 104),Z905⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5433,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z5811,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3208,(R Z6842 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R Z1121 u24 24),Z4610,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1906 109),Z5527,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R Z6024 u68 68),Z2754,Z2754⟩,⟨Z3384,(R Z7048 u71 71),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R (R Z7352 u28 28) u64 64),(R u1 Z90 1)⟩,⟨Z1390,Z5253,Z1390,Z1390⟩,⟨(R (R Z2291 u76 76) u106 106),Z5646,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z2967 u42 42),(R Z6514 u28 28),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z557,Z4203,Z7618,Z557⟩,⟨(R u93 Z1530 93),(R (R Z5366 u42 42) u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2482 u104 104),(R (R Z5737 u42 42) u106 106),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z6715 u68 68) u70 70),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z943,(R (R Z4442 u42 42) u106 106),Z7818,Z943⟩,⟨Z1773,Z5458,Z1773,Z1773⟩,⟨(R u113 Z2616 113),(R (R Z5848 u42 42) u106 106),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3263,(R Z6865 u68 68),Z3263,Z3263⟩⟩,⟨⟨(R u88 Z1181 88),(R (R Z4666 u42 42) u106 106),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1971 u104 104),Z5549,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2779,(R (R Z6167 u64 64) u71 71),Z2779,Z2779⟩,⟨Z3465,(R (R Z7162 u64 64) u71 71),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3774,Z7390,(R u12 Z161 12)⟩,⟨Z1443,Z5274,Z1443,Z1443⟩,⟨(R u109 Z2319 109),Z5668,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2996 u106 106),Z6560,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4246,(R (R Z7708 u28 28) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z5387,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z5757,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3094,(R Z6759 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z993,Z4510,(R Z7845 u64 64),Z993⟩,⟨Z1821,Z5480,Z1821,Z1821⟩,⟨Z2666,Z5869,Z2666,Z2666⟩,⟨Z3306,(R (R Z6916 u64 64) u70 70),Z3306,Z3306⟩⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z4714,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2047,Z5575,Z2047,Z2047⟩,⟨(R u103 Z2816 103),Z6270,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3531,(R Z7207 u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z7251,(R u65 Z21 65)⟩,⟨Z1336,Z5216,Z1336,Z1336⟩,⟨Z2220,Z5605,Z2220,Z2220⟩,⟨(R (R Z2864 u24 24) u64 64),Z6392,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R Z7543 u104 104),(R u1 Z414 1)⟩,⟨(R u93 Z1484 93),Z5306,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z5696,Z2382,Z2382⟩,⟨Z3028,Z6632,Z3028,Z3028⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4323,(R Z7741 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5419,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2551 113),(R (R Z5798 u42 42) u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3181 u64 64),(R (R Z6817 u64 64) u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4568,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z5508,Z1847,Z1847⟩,⟨Z2734,(R (R Z6000 u68 68) u104 104),Z2734,Z2734⟩,⟨Z3339,(R (R (R Z7015 u64 64) u70 70) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,Z7285,(R u1 Z40 1)⟩,⟨Z1360,Z5234,Z1360,Z1360⟩,⟨(R u12 Z2249 12),Z5624,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u49 Z2908 49),Z6436,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z512,Z3880,(R Z7582 u28 28),Z512⟩,⟨Z1500,Z5335,Z1500,Z1500⟩,⟨Z2435,(R (R Z5718 u42 42) u106 106),Z2435,Z2435⟩,⟨Z3047,Z6682,Z3047,Z3047⟩⟩,⟨⟨Z920,Z4374,Z7778,Z920⟩,⟨Z1735,Z5441,Z1735,Z1735⟩,⟨(R u49 Z2588 49),Z5815,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3233 u64 64),(R Z6849 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u88 Z1134 88),(R (R Z4649 u42 42) u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1928,Z5531,Z1928,Z1928⟩,⟨Z2763,(R (R Z6060 u28 28) u70 70),Z2763,Z2763⟩,⟨Z3433,(R (R Z7087 u71 71) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z7363,(R u1 Z100 1)⟩,⟨Z1394,Z5258,Z1394,Z1394⟩,⟨(R u45 Z2297 45),Z5654,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2971 u42 42),(R Z6524 u28 28),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R Z562 u76 76),Z4217,(R Z7629 u64 64),(R Z562 u76 76)⟩,⟨(R Z1552 u78 78),Z5370,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2494 49),Z5741,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3082,(R (R Z6724 u68 68) u70 70),Z3082,Z3082⟩⟩,⟨⟨Z959,Z4467,Z7825,Z959⟩,⟨Z1789,Z5462,Z1789,Z1789⟩,⟨Z2639,(R (R Z5852 u42 42) u106 106),Z2639,Z2639⟩,⟨Z3294,(R (R Z6873 u64 64) u68 68),Z3294,Z3294⟩⟩,⟨⟨(R u88 Z1229 88),(R (R Z4671 u42 42) u106 106),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1975 u70 70),Z5554,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2783,(R Z6190 u28 28),Z2783,Z2783⟩,⟨Z3491,(R (R Z7172 u64 64) u71 71),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3797,Z7494,(R (R Z244 u70 70) u71 71)⟩,⟨Z1454,Z5279,Z1454,Z1454⟩,⟨(R u109 Z2323 109),(R (R Z5673 u42 42) u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3000,(R Z6572 u104 104),Z3000,Z3000⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4254,(R Z7714 u28 28),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5398 u42 42) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),(R (R Z5768 u42 42) u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3098,(R (R Z6768 u28 28) u68 68),Z3098,Z3098⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4518,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1825,(R (R Z5491 u42 42) u106 106),Z1825,Z1825⟩,⟨Z2671,(R (R Z5956 u68 68) u70 70),Z2671,Z2671⟩,⟨Z3312,(R (R Z6951 u70 70) u104 104),Z3312,Z3312⟩⟩,⟨⟨Z1254,Z5194,Z1254,Z1254⟩,⟨Z2083,Z5579,Z2083,Z2083⟩,⟨Z2822,Z6282,Z2822,Z2822⟩,⟨Z3555,(R Z7219 u104 104),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7266 u104 104),(R u65 Z25 65)⟩,⟨Z1345,Z5220,Z1345,Z1345⟩,⟨Z2230,Z5611,Z2230,Z2230⟩,⟨Z2868,(R Z6406 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z447 65),Z3860,Z7548,(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),Z5310,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),Z5701,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3032,(R Z6650 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4341 u42 42) u106 106),Z7748,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1651 80),(R (R Z5424 u42 42) u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2555 113),Z5803,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3198,(R (R Z6833 u28 28) u68 68),Z3198,Z3198⟩⟩,⟨⟨Z1091,(R (R Z4594 u42 42) u106 106),Z1091,Z1091⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5514 u42 42) u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2742,(R Z6008 u68 68),Z2742,Z2742⟩,⟨Z3353,(R (R Z7021 u64 64) u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,Z7315,(R u1 Z44 1)⟩,⟨(R Z1381 u28 28),Z5238,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u12 Z2260 12),(R (R Z5635 u42 42) u106 106),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2934 113),(R Z6448 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3884,(R Z7604 u64 64),(R u12 Z519 12)⟩,⟨(R u29 Z1504 29),(R (R Z5345 u42 42) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5722,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3051,Z6690,Z3051,Z3051⟩⟩,⟨⟨Z929,Z4402,(R Z7797 u104 104),Z929⟩,⟨Z1754,Z5448,Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R (R Z5840 u42 42) u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3242,(R (R Z6856 u68 68) u104 104),Z3242,Z3242⟩⟩,⟨⟨Z1160,(R (R Z4653 u42 42) u106 106),Z1160,Z1160⟩,⟨Z1937,Z5537,Z1937,Z1937⟩,⟨Z2770,(R (R Z6072 u70 70) u104 104),Z2770,Z2770⟩,⟨Z3452,(R (R Z7106 u64 64) u71 71),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R Z7372 u104 104),(R u1 Z104 1)⟩,⟨Z1407,Z5264,Z1407,Z1407⟩,⟨(R u45 Z2304 45),Z5659,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2979,Z6536,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4227 u42 42) u106 106),(R Z7690 u28 28),(R u12 Z569 12)⟩,⟨(R u29 Z1556 29),(R (R Z5375 u42 42) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2502 49),Z5746,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3086,(R (R Z6735 u68 68) u71 71),Z3086,Z3086⟩⟩,⟨⟨Z980,(R (R Z4486 u42 42) u106 106),(R Z7829 u64 64),Z980⟩,⟨Z1799,Z5467,Z1799,Z1799⟩,⟨Z2648,Z5858,Z2648,Z2648⟩,⟨Z3298,(R (R Z6883 u64 64) u68 68),Z3298,Z3298⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z4682,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),Z5558,(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,⟨Z2787,Z6206,Z2787,Z2787⟩,⟨Z3500,Z7178,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z3813,(R Z7515 u28 28),(R u14 Z265 14)⟩,⟨(R Z1463 u76 76),Z5284,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2328 109),Z5677,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3005,(R Z6599 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4274,(R Z7719 u28 28),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z5402 u42 42) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2523 49),(R (R Z5772 u42 42) u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3102,(R (R Z6778 u64 64) u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u88 Z1022 88),Z4531,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1829,Z5495,Z1829,Z1829⟩,⟨Z2676,(R Z5966 u68 68),Z2676,Z2676⟩,⟨Z3316,(R (R Z6970 u64 64) u70 70),Z3316,Z3316⟩⟩,⟨⟨(R u93 Z1286 93),Z5199,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z5584,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2829 103),Z6352,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3572,Z7223,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,(R Z7241 u28 28),(R u1 Z7 1)⟩,⟨Z1307,Z5206,Z1307,Z1307⟩,⟨Z2199,Z5592,Z2199,Z2199⟩,⟨Z2835,(R Z6372 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R Z321 u8 8),Z3829,(R Z7530 u64 64),(R Z321 u8 8)⟩,⟨(R u29 Z1470 29),(R (R Z5296 u42 42) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),(R (R Z5689 u42 42) u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3015,(R Z6612 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4298,(R (R Z7729 u28 28) u64 64),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5408,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),Z5784,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6805 u64 64) u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u88 Z1033 88),Z4546,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1834,Z5501,Z1834,Z1834⟩,⟨Z2681,(R (R Z5986 u28 28) u68 68),Z2681,Z2681⟩,⟨Z3321,(R (R Z6987 u28 28) u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,Z7273,(R u65 Z31 65)⟩,⟨Z1353,Z5226,Z1353,Z1353⟩,⟨Z2238,Z5616,Z2238,Z2238⟩,⟨Z2877,Z6422,Z2877,Z2877⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3868,(R Z7560 u64 64),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1493 93),Z5318,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z5708,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3038,Z6660,Z3038,Z3038⟩⟩,⟨⟨Z897,Z4352,Z7761,Z897⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5429,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z5808,Z2575,Z2575⟩,⟨Z3205,(R Z6839 u68 68),Z3205,Z3205⟩⟩,⟨⟨(R Z1117 u24 24),Z4604,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1894 u39 39),Z5523,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2750,(R Z6018 u68 68),Z2750,Z2750⟩,⟨Z3375,(R Z7039 u71 71),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3718,(R (R Z7345 u28 28) u104 104),(R (R Z87 u68 68) u70 70)⟩,⟨Z1386,Z5248,Z1386,Z1386⟩,⟨Z2276,Z5641,Z2276,Z2276⟩,⟨Z2953,(R Z6508 u28 28),Z2953,Z2953⟩⟩,⟨⟨Z551,Z4195,Z7612,Z551⟩,⟨(R u29 Z1509 29),Z5360,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2474 80),(R (R Z5734 u42 42) u106 106),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3066,(R Z6710 u64 64),Z3066,Z3066⟩⟩,⟨⟨Z934,Z4433,(R Z7810 u104 104),Z934⟩,⟨(R Z1762 u106 106),Z5454,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2613 113),(R (R Z5845 u42 42) u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3259,(R (R (R Z6862 u64 64) u68 68) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u88 Z1175 88),(R (R Z4659 u42 42) u106 106),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1948,Z5542,Z1948,Z1948⟩,⟨Z2775,(R (R Z6128 u28 28) u71 71),Z2775,Z2775⟩,⟨Z3460,(R Z7152 u71 71),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3767,Z7383,(R u12 Z149 12)⟩,⟨Z1412,(R (R Z5270 u42 42) u106 106),Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R (R Z5665 u42 42) u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2993 u106 106),Z6550,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4239,(R (R Z7705 u28 28) u104 104),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1567 29),(R (R Z5383 u42 42) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z5752,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3091,(R (R Z6753 u28 28) u68 68),Z3091,Z3091⟩⟩,⟨⟨Z988,Z4498,(R Z7841 u64 64),Z988⟩,⟨Z1818,Z5475,Z1818,Z1818⟩,⟨Z2659,Z5864,Z2659,Z2659⟩,⟨Z3303,(R Z6910 u70 70),Z3303,Z3303⟩⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z4694,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2041,(R (R Z5570 u42 42) u106 106),Z2041,Z2041⟩,⟨(R Z2810 u39 39),Z6254,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3512,(R Z7187 u64 64),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3615,(R Z7246 u28 28),(R u1 Z14 1)⟩,⟨(R Z1330 u28 28),Z5212,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2212,(R (R Z5601 u42 42) u106 106),Z2212,Z2212⟩,⟨Z2846,Z6384,Z2846,Z2846⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3845,(R Z7540 u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1476 29),Z5300,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2358 109),Z5693,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3021,(R (R Z6626 u64 64) u104 104),Z3021,Z3021⟩⟩,⟨⟨Z830,Z4318,Z7734,Z830⟩,⟨(R u88 Z1637 88),Z5415,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2532 49),Z5788,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6812 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4563 u42 42) u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1838,Z5505,Z1838,Z1838⟩,⟨(R u113 Z2719 113),(R Z5994 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3333,(R (R Z7001 u70 70) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7279,(R u1 Z37 1)⟩,⟨Z1357,Z5231,Z1357,Z1357⟩,⟨Z2242,Z5621,Z2242,Z2242⟩,⟨(R Z2887 u104 104),Z6430,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3877,(R Z7578 u28 28),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1497 93),Z5324,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5714,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3044,Z6674,Z3044,Z3044⟩⟩,⟨⟨Z906,Z4366,(R (R Z7775 u64 64) u104 104),Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5434,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z5812,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3209,(R Z6843 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u88 Z1122 88),Z4611,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5528,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2757,(R (R Z6026 u64 64) u68 68),Z2757,Z2757⟩,⟨Z3385,(R (R Z7052 u64 64) u71 71),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,Z7355,(R u1 Z91 1)⟩,⟨Z1391,Z5254,Z1391,Z1391⟩,⟨(R (R Z2292 u76 76) u106 106),Z5647,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2968,(R Z6516 u28 28),Z2968,Z2968⟩⟩,⟨⟨(R Z559 u76 76),Z4206,(R Z7622 u64 64),(R Z559 u76 76)⟩,⟨(R u93 Z1531 93),Z5367,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z5738,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3079,(R (R (R Z6720 u28 28) u68 68) u70 70),Z3079,Z3079⟩⟩,⟨⟨Z953,(R (R Z4443 u42 42) u106 106),Z7819,Z953⟩,⟨(R Z1786 u39 39),Z5459,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z5849 u42 42) u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3291,(R (R Z6868 u64 64) u68 68),Z3291,Z3291⟩⟩,⟨⟨(R u88 Z1183 88),(R (R Z4667 u42 42) u106 106),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5550,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2780,(R (R Z6168 u64 64) u71 71),Z2780,Z2780⟩,⟨Z3467,(R Z7165 u71 71),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3793,(R Z7391 u64 64),(R Z164 u8 8)⟩,⟨Z1446,Z5275,Z1446,Z1446⟩,⟨(R u109 Z2320 109),Z5669,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2997 u106 106),Z6564,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4247,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z5388,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),Z5758,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3095,(R Z6760 u68 68),Z3095,Z3095⟩⟩,⟨⟨Z999,Z4511,Z7846,Z999⟩,⟨Z1822,(R (R Z5488 u42 42) u106 106),Z1822,Z1822⟩,⟨Z2668,Z5871,Z2668,Z2668⟩,⟨Z3307,(R (R Z6924 u70 70) u104 104),Z3307,Z3307⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z4718,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5576,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2818,Z6274,Z2818,Z2818⟩,⟨Z3534,Z7211,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z7253,(R u65 Z22 65)⟩,⟨Z1341,Z5217,Z1341,Z1341⟩,⟨Z2223,Z5606,Z2223,Z2223⟩,⟨(R (R Z2865 u24 24) u64 64),Z6396,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z3855,(R Z7544 u104 104),(R u65 Z434 65)⟩,⟨(R u93 Z1485 93),Z5307,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z5697,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3029,Z6634,Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4325,(R Z7742 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1647 88),Z5420,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2552 113),(R (R Z5799 u42 42) u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3182 u64 64),(R (R Z6829 u28 28) u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4574,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z5509,Z1852,Z1852⟩,⟨Z2736,(R Z6002 u68 68),Z2736,Z2736⟩,⟨Z3341,(R Z7016 u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R Z7286 u64 64),(R u1 Z41 1)⟩,⟨Z1375,Z5235,Z1375,Z1375⟩,⟨(R u12 Z2251 12),(R (R Z5632 u42 42) u106 106),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2921 113),Z6440,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z513 12),Z3881,(R Z7583 u28 28),(R u12 Z513 12)⟩,⟨(R u29 Z1501 29),Z5341,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2440,Z5719,Z2440,Z2440⟩,⟨Z3048,Z6684,Z3048,Z3048⟩⟩,⟨⟨Z924,Z4378,(R Z7781 u64 64),Z924⟩,⟨(R Z1736 u42 42),Z5443,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2589 49),Z5816,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R Z3234 u64 64),(R Z6850 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u88 Z1136 88),(R (R Z4650 u42 42) u106 106),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1931,Z5533,Z1931,Z1931⟩,⟨Z2764,(R Z6062 u70 70),Z2764,Z2764⟩,⟨Z3434,(R Z7089 u71 71),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,Z7364,(R u1 Z101 1)⟩,⟨Z1395,Z5259,Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R (R Z5656 u42 42) u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2972 u42 42),(R Z6528 u28 28),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R Z563 u76 76),Z4219,(R Z7631 u64 64),(R Z563 u76 76)⟩,⟨Z1553,Z5371,Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z5742,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3083,(R (R Z6725 u68 68) u70 70),Z3083,Z3083⟩⟩,⟨⟨Z960,Z4470,(R Z7826 u64 64),Z960⟩,⟨(R u103 Z1796 103),Z5463,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2645,Z5854,Z2645,Z2645⟩,⟨Z3295,(R Z6876 u68 68),Z3295,Z3295⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R (R Z4672 u42 42) u106 106),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5555,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2784,(R Z6192 u28 28),Z2784,Z2784⟩,⟨Z3493,Z7174,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3799,Z7496,(R u14 Z255 14)⟩,⟨Z1457,Z5281,Z1457,Z1457⟩,⟨(R u109 Z2324 109),Z5674,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3002,Z6576,Z3002,Z3002⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4258,(R Z7716 u28 28),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5399 u42 42) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),(R (R Z5769 u42 42) u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3099,(R (R Z6771 u68 68) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R Z4526 u42 42) u106 106),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1826,(R (R Z5492 u42 42) u106 106),Z1826,Z1826⟩,⟨Z2672,(R (R Z5958 u68 68) u71 71),Z2672,Z2672⟩,⟨Z3313,(R (R Z6958 u64 64) u70 70),Z3313,Z3313⟩⟩,⟨⟨(R u29 Z1255 29),Z5196,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2095 45),Z5580,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u103 Z2823 103),Z6286,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3559,Z7220,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7267 u104 104),(R u65 Z26 65)⟩,⟨Z1346,Z5221,Z1346,Z1346⟩,⟨Z2233,Z5612,Z2233,Z2233⟩,⟨(R u88 Z2870 88),(R Z6408 u28 28),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z455,Z3861,(R Z7551 u64 64),Z455⟩,⟨(R u93 Z1489 93),Z5311,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z5703,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3033,(R Z6651 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4342 u42 42) u106 106),Z7749,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5425,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2556 113),Z5804,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3199,(R (R Z6834 u28 28) u68 68),Z3199,Z3199⟩⟩,⟨⟨Z1095,(R (R Z4595 u42 42) u106 106),Z1095,Z1095⟩,⟨(R (R Z1867 u68 68) u104 104),Z5517,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2743,(R Z6010 u68 68),Z2743,Z2743⟩,⟨Z3355,(R (R Z7026 u64 64) u70 70),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R Z7321 u28 28),(R u1 Z45 1)⟩,⟨(R Z1382 u28 28),(R (R Z5240 u42 42) u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u12 Z2261 12),(R (R Z5636 u42 42) u106 106),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2939 113),(R Z6496 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3885,(R Z7605 u104 104),(R u12 Z522 12)⟩,⟨(R u29 Z1505 29),Z5352,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5723,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3052,Z6692,Z3052,Z3052⟩⟩,⟨⟨Z930,Z4410,(R Z7798 u104 104),Z930⟩,⟨Z1757,Z5449,Z1757,Z1757⟩,⟨(R u113 Z2603 113),(R (R Z5841 u42 42) u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3244,(R (R Z6857 u68 68) u104 104),Z3244,Z3244⟩⟩,⟨⟨Z1161,(R (R Z4654 u42 42) u106 106),Z1161,Z1161⟩,⟨Z1940,Z5538,Z1940,Z1940⟩,⟨Z2771,(R Z6082 u70 70),Z2771,Z2771⟩,⟨Z3454,(R (R (R Z7127 u28 28) u64 64) u71 71),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R (R Z7376 u64 64) u104 104),(R u65 Z128 65)⟩,⟨Z1408,Z5265,Z1408,Z1408⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5660,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2983,(R Z6538 u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4228 u42 42) u106 106),(R Z7692 u28 28),(R u12 Z574 12)⟩,⟨(R u29 Z1557 29),Z5376,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2504 49),Z5747,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3087,(R (R Z6741 u68 68) u71 71),Z3087,Z3087⟩⟩,⟨⟨Z983,(R (R Z4487 u42 42) u106 106),(R Z7831 u64 64),Z983⟩,⟨(R u103 Z1808 103),Z5469,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2649,Z5859,Z2649,Z2649⟩,⟨Z3299,(R (R Z6884 u70 70) u71 71),Z3299,Z3299⟩⟩,⟨⟨(R u88 Z1236 88),Z4686,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R Z5566 u42 42) u106 106),(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,⟨Z2792,Z6210,Z2792,Z2792⟩,⟨Z3501,Z7179,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3823,(R Z7516 u28 28),(R u14 Z267 14)⟩,⟨(R Z1464 u76 76),(R (R Z5292 u42 42) u106 106),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2329,Z5678,Z2329,Z2329⟩,⟨Z3006,(R Z6600 u64 64),Z3006,Z3006⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4278,(R (R Z7722 u28 28) u64 64),(R (R Z748 u13 13) u16 16)⟩,⟨Z1604,Z5404,Z1604,Z1604⟩,⟨(R u49 Z2524 49),(R (R Z5773 u42 42) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3103,(R (R Z6795 u28 28) u68 68),Z3103,Z3103⟩⟩,⟨⟨Z1024,Z4534,Z1024,Z1024⟩,⟨Z1830,Z5496,Z1830,Z1830⟩,⟨Z2677,(R Z5974 u68 68),Z2677,Z2677⟩,⟨Z3317,(R (R Z6982 u28 28) u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1287 93),(R (R Z5201 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),Z5585,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u103 Z2830 103),(R Z6358 u28 28),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3574,(R Z7226 u64 64),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R Z7242 u28 28),(R u1 Z8 1)⟩,⟨Z1316,Z5208,Z1316,Z1316⟩,⟨Z2209,Z5596,Z2209,Z2209⟩,⟨Z2840,Z6378,Z2840,Z2840⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3830,(R Z7531 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1472 29),(R (R Z5297 u42 42) u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5690 u42 42) u106 106),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3016,(R Z6616 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4306,(R (R Z7731 u28 28) u64 64),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5409,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2529 49),Z5785,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6807 u28 28) u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1039 u68 68),Z4547,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1835,Z5502,Z1835,Z1835⟩,⟨(R u49 Z2682 49),(R (R Z5988 u28 28) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3325,(R (R (R Z6991 u28 28) u64 64) u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7274,(R u65 Z34 65)⟩,⟨Z1354,(R (R Z5228 u42 42) u106 106),Z1354,Z1354⟩,⟨Z2239,(R (R Z5618 u42 42) u106 106),Z2239,Z2239⟩,⟨(R u88 Z2879 88),Z6424,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3873,(R Z7563 u64 64),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1494 93),(R (R Z5320 u42 42) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5710 u42 42) u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3041,Z6668,Z3041,Z3041⟩⟩,⟨⟨Z900,Z4354,(R Z7762 u64 64),Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5430,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z5809,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3206,(R (R Z6840 u68 68) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R Z1118 u24 24),Z4606,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5525 u42 42) u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2751,(R Z6020 u68 68),Z2751,Z2751⟩,⟨Z3380,(R Z7046 u71 71),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7346 u28 28),Z88⟩,⟨Z1388,Z5249,Z1388,Z1388⟩,⟨Z2285,Z5642,Z2285,Z2285⟩,⟨Z2957,(R Z6510 u28 28),Z2957,Z2957⟩⟩,⟨⟨Z555,Z4198,Z7614,Z555⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5363,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u80 Z2477 80),(R (R Z5735 u42 42) u106 106),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6712 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z936,Z4434,(R (R Z7811 u64 64) u104 104),Z936⟩,⟨(R Z1763 u106 106),Z5455,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2614 113),(R (R Z5846 u42 42) u106 106),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3260,(R Z6863 u68 68),Z3260,Z3260⟩⟩,⟨⟨(R u88 Z1178 88),(R (R Z4662 u42 42) u106 106),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1956,(R (R Z5544 u42 42) u106 106),Z1956,Z1956⟩,⟨Z2777,(R Z6148 u71 71),Z2777,Z2777⟩,⟨Z3462,(R Z7154 u71 71),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3771,(R Z7387 u64 64),(R u12 Z150 12)⟩,⟨Z1440,Z5271,Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z5666,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,Z6552,Z2994,Z2994⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4242,(R (R Z7706 u28 28) u104 104),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1568 29),Z5384,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),(R (R Z5754 u42 42) u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3092,(R (R Z6756 u68 68) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z989,Z4502,(R Z7842 u64 64),Z989⟩,⟨Z1819,Z5476,Z1819,Z1819⟩,⟨Z2662,Z5867,Z2662,Z2662⟩,⟨Z3304,(R Z6911 u70 70),Z3304,Z3304⟩⟩,⟨⟨(R u88 Z1242 88),Z4696,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2042,(R (R Z5571 u42 42) u106 106),Z2042,Z2042⟩,⟨(R Z2813 u39 39),(R Z6262 u104 104),(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3527,Z7202,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R (R Z7247 u28 28) u64 64),(R u1 Z18 1)⟩,⟨(R Z1333 u28 28),Z5213,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2214,Z5602,Z2214,Z2214⟩,⟨Z2852,Z6386,Z2852,Z2852⟩⟩,⟨⟨Z406,Z3847,(R Z7541 u104 104),Z406⟩,⟨(R u29 Z1477 29),Z5301,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),Z5694,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3023,(R (R Z6628 u64 64) u104 104),Z3023,Z3023⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4319,Z7735,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5416,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2549 113),(R (R Z5796 u42 42) u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3158,(R Z6813 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R u29 Z1057 29),Z4565,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1839,Z5506,Z1839,Z1839⟩,⟨(R u113 Z2720 113),(R Z5996 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3335,(R (R Z7009 u70 70) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R Z7282 u64 64),(R u1 Z38 1)⟩,⟨Z1358,Z5232,Z1358,Z1358⟩,⟨Z2247,Z5622,Z2247,Z2247⟩,⟨(R u49 Z2895 49),Z6432,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3878,(R (R Z7580 u28 28) u104 104),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1498 93),Z5325,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5715,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3045,Z6676,Z3045,Z3045⟩⟩,⟨⟨Z907,Z4370,Z7776,Z907⟩,⟨(R Z1733 u42 42),(R (R Z5436 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2586 49),Z5813,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3211,(R (R Z6847 u64 64) u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u88 Z1125 88),Z4614,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5529,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2759,(R (R Z6028 u64 64) u68 68),Z2759,Z2759⟩,⟨Z3388,(R Z7061 u71 71),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,Z7356,(R u1 Z92 1)⟩,⟨Z1392,Z5256,Z1392,Z1392⟩,⟨(R Z2293 u76 76),Z5652,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z2969 u42 42),(R Z6518 u28 28),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R Z560 u76 76),Z4210,Z7625,(R Z560 u76 76)⟩,⟨(R u93 Z1533 93),Z5368,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),Z5739,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3080,(R (R Z6722 u68 68) u70 70),Z3080,Z3080⟩⟩,⟨⟨Z954,Z4446,(R Z7822 u64 64),Z954⟩,⟨(R Z1787 u39 39),Z5460,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2626,(R (R Z5850 u42 42) u106 106),Z2626,Z2626⟩,⟨Z3292,(R Z6869 u68 68),Z3292,Z3292⟩⟩,⟨⟨(R Z1200 u71 71),(R (R Z4669 u42 42) u106 106),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z5552 u42 42) u106 106),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2781,Z6170,Z2781,Z2781⟩,⟨Z3488,(R (R Z7166 u64 64) u71 71),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3794,(R Z7490 u28 28),(R u1 Z195 1)⟩,⟨Z1448,Z5276,Z1448,Z1448⟩,⟨(R u109 Z2321 109),Z5670,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z2998 u106 106),(R Z6567 u64 64),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4250,(R Z7712 u28 28),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1583 93),Z5389,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2514 113),Z5759,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3096,(R (R Z6763 u64 64) u68 68),Z3096,Z3096⟩⟩,⟨⟨Z1005,Z4514,(R Z7848 u64 64),Z1005⟩,⟨Z1823,(R (R Z5489 u42 42) u106 106),Z1823,Z1823⟩,⟨Z2669,Z5872,Z2669,Z2669⟩,⟨Z3308,(R Z6925 u70 70),Z3308,Z3308⟩⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z4722,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5577,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2819 103),Z6276,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3536,(R Z7214 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7256 u64 64),(R u65 Z23 65)⟩,⟨Z1342,Z5218,Z1342,Z1342⟩,⟨Z2224,Z5607,Z2224,Z2224⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6398 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z3856,(R (R Z7545 u64 64) u104 104),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),Z5308,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),Z5699,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3030,Z6638,Z3030,Z3030⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4326,(R Z7743 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5421,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2553 113),(R (R Z5800 u42 42) u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3195,(R (R (R Z6831 u28 28) u68 68) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u93 Z1082 93),Z4582,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z5510,Z1858,Z1858⟩,⟨Z2737,(R Z6004 u68 68),Z2737,Z2737⟩,⟨Z3351,(R Z7017 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R Z7291 u64 64),(R u1 Z42 1)⟩,⟨Z1378,Z5236,Z1378,Z1378⟩,⟨(R u12 Z2252 12),(R (R Z5633 u42 42) u106 106),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2927 113),Z6444,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z517 12),Z3882,(R (R Z7587 u28 28) u64 64),(R u12 Z517 12)⟩,⟨(R u29 Z1502 29),Z5342,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u64 64),Z5720,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3049,(R Z6686 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z926,Z4386,(R Z7786 u64 64),Z926⟩,⟨Z1750,Z5445,Z1750,Z1750⟩,⟨(R u49 Z2590 49),(R (R Z5838 u42 42) u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z3235 u64 64),(R Z6851 u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z1146 u70 70),(R (R Z4651 u42 42) u106 106),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1934,(R (R Z5535 u42 42) u106 106),Z1934,Z1934⟩,⟨Z2768,(R Z6064 u70 70),Z2768,Z2768⟩,⟨Z3436,(R (R Z7094 u64 64) u71 71),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R Z7370 u104 104),(R u1 Z102 1)⟩,⟨Z1396,(R (R Z5261 u42 42) u106 106),Z1396,Z1396⟩,⟨(R u45 Z2300 45),Z5657,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2973,(R (R Z6530 u28 28) u64 64),Z2973,Z2973⟩⟩,⟨⟨Z564,(R (R Z4225 u42 42) u106 106),(R Z7632 u64 64),Z564⟩,⟨(R u29 Z1554 29),Z5372,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2499 49),Z5743,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3084,(R (R (R Z6730 u64 64) u68 68) u70 70),Z3084,Z3084⟩⟩,⟨⟨Z962,Z4477,Z7827,Z962⟩,⟨(R u103 Z1797 103),Z5464,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2646,Z5856,Z2646,Z2646⟩,⟨Z3296,(R (R Z6877 u64 64) u68 68),Z3296,Z3296⟩⟩,⟨⟨(R u88 Z1231 88),Z4678,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u103 Z2015 103),Z5556,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2785,(R Z6202 u104 104),Z2785,Z2785⟩,⟨Z3495,Z7175,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3800,(R Z7500 u64 64),(R u14 Z256 14)⟩,⟨(R Z1460 u76 76),Z5282,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2325 109),Z5675,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3003,Z6582,Z3003,Z3003⟩⟩,⟨⟨Z724,Z4266,(R (R Z7717 u28 28) u64 64),Z724⟩,⟨(R u93 Z1593 93),(R (R Z5400 u42 42) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R (R Z5770 u42 42) u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3100,(R Z6772 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u88 Z1016 88),(R (R Z4527 u42 42) u106 106),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1827,(R (R Z5493 u42 42) u106 106),Z1827,Z1827⟩,⟨Z2674,(R (R Z5960 u68 68) u71 71),Z2674,Z2674⟩,⟨Z3314,(R (R Z6960 u28 28) u70 70),Z3314,Z3314⟩⟩,⟨⟨Z1278,Z5197,Z1278,Z1278⟩,⟨(R u109 Z2121 109),Z5581,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2827 103),(R Z6292 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3561,Z7221,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R Z7268 u104 104),(R u65 Z27 65)⟩,⟨Z1347,Z5223,Z1347,Z1347⟩,⟨Z2235,Z5613,Z2235,Z2235⟩,⟨Z2871,Z6412,Z2871,Z2871⟩⟩,⟨⟨Z459,Z3862,Z7552,Z459⟩,⟨(R u93 Z1490 93),Z5312,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),Z5704,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3034,(R Z6652 u64 64),Z3034,Z3034⟩⟩,⟨⟨Z883,(R (R Z4343 u42 42) u106 106),Z7750,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5426,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z5805,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3200,(R (R Z6835 u28 28) u68 68),Z3200,Z3200⟩⟩,⟨⟨Z1101,Z4598,Z1101,Z1101⟩,⟨(R Z1868 u68 68),Z5519,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2747,(R Z6012 u68 68),Z2747,Z2747⟩,⟨Z3357,(R Z7027 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,Z7327,(R u65 Z69 65)⟩,⟨(R Z1383 u28 28),Z5241,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u12 Z2262 12),(R (R Z5637 u42 42) u106 106),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2942,(R Z6500 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z524,Z3963,(R Z7606 u104 104),Z524⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5353,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5724,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3054,Z6694,Z3054,Z3054⟩⟩,⟨⟨Z931,Z4414,(R Z7799 u104 104),Z931⟩,⟨(R Z1759 u106 106),Z5450,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2604 113),(R (R Z5842 u42 42) u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3246,(R (R Z6858 u68 68) u104 104),Z3246,Z3246⟩⟩,⟨⟨Z1167,(R (R Z4655 u42 42) u106 106),Z1167,Z1167⟩,⟨Z1943,Z5539,Z1943,Z1943⟩,⟨Z2772,(R Z6084 u70 70),Z2772,Z2772⟩,⟨Z3455,(R (R Z7136 u64 64) u71 71),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,Z7377,(R u65 Z129 65)⟩,⟨Z1409,Z5266,Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z5661,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2985,(R Z6540 u104 104),Z2985,Z2985⟩⟩,⟨⟨(R u12 Z580 12),Z4230,(R (R Z7696 u28 28) u64 64),(R u12 Z580 12)⟩,⟨(R u29 Z1564 29),Z5378,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z5748,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3088,(R (R Z6742 u68 68) u71 71),Z3088,Z3088⟩⟩,⟨⟨Z984,Z4490,(R Z7832 u64 64),Z984⟩,⟨(R u103 Z1809 103),Z5471,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2650,Z5860,Z2650,Z2650⟩,⟨Z3300,(R (R Z6896 u70 70) u71 71),Z3300,Z3300⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4687,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R Z5567 u42 42) u106 106),(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,⟨Z2796,Z6214,Z2796,Z2796⟩,⟨Z3503,(R Z7180 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3825,(R Z7517 u28 28),(R Z270 u8 8)⟩,⟨(R Z1465 u76 76),(R (R Z5293 u42 42) u106 106),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2331 45),Z5679,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3009,(R Z6604 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4286 u42 42) u106 106),(R Z7723 u28 28),(R u80 Z756 80)⟩,⟨Z1606,Z5405,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z5774,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3104,(R (R Z6798 u68 68) u104 104),Z3104,Z3104⟩⟩,⟨⟨(R u88 Z1026 88),Z4538,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1831,Z5497,Z1831,Z1831⟩,⟨Z2678,(R Z5976 u68 68),Z2678,Z2678⟩,⟨Z3318,(R (R (R Z6984 u28 28) u70 70) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1293 93),Z5202,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z5586,Z2189,Z2189⟩,⟨Z2831,(R Z6360 u28 28),Z2831,Z2831⟩,⟨Z3575,(R Z7238 u28 28),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7243 u28 28),(R u1 Z11 1)⟩,⟨Z1327,Z5210,Z1327,Z1327⟩,⟨Z2210,Z5598,Z2210,Z2210⟩,⟨Z2841,Z6380,Z2841,Z2841⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3842,(R Z7538 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1473 29),Z5298,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5691 u42 42) u106 106),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3018,(R Z6620 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4310,(R (R Z7732 u28 28) u64 64),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5411,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2530 49),Z5786,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6810 u68 68) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1042,Z4550,Z1042,Z1042⟩,⟨Z1836,Z5503,Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R Z5990 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3326,(R Z6994 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7277 u64 64),Z35⟩,⟨Z1355,Z5229,Z1355,Z1355⟩,⟨Z2240,Z5619,Z2240,Z2240⟩,⟨(R u88 Z2881 88),Z6426,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3874,(R Z7565 u64 64),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1495 93),Z5322,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z5711,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3042,(R Z6670 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z901,Z4358,(R Z7769 u104 104),Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z5810,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3207,(R Z6841 u68 68),Z3207,Z3207⟩⟩,⟨⟨(R Z1119 u24 24),Z4609,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1905 109),Z5526,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2752,(R Z6022 u68 68),Z2752,Z2752⟩,⟨Z3382,(R Z7047 u71 71),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R Z7348 u28 28),(R u1 Z89 1)⟩,⟨Z1389,(R (R Z5251 u42 42) u106 106),Z1389,Z1389⟩,⟨(R (R Z2290 u76 76) u106 106),Z5645,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2959,(R Z6512 u28 28),Z2959,Z2959⟩⟩,⟨⟨Z556,Z4202,(R Z7617 u64 64),Z556⟩,⟨(R u93 Z1527 93),Z5364,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2480 80),(R (R Z5736 u42 42) u106 106),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6714 u68 68) u70 70),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z941,(R (R Z4441 u42 42) u106 106),(R (R Z7814 u64 64) u104 104),Z941⟩,⟨Z1765,(R (R Z5457 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R (R Z5847 u42 42) u106 106),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3261,(R Z6864 u68 68),Z3261,Z3261⟩⟩,⟨⟨(R u88 Z1179 88),(R (R Z4663 u42 42) u106 106),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1967,Z5547,Z1967,Z1967⟩,⟨Z2778,(R Z6150 u71 71),Z2778,Z2778⟩,⟨Z3463,(R (R Z7157 u64 64) u71 71),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3773,Z7389,(R u12 Z155 12)⟩,⟨Z1441,Z5273,Z1441,Z1441⟩,⟨(R u109 Z2318 109),Z5667,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2995 u106 106),Z6554,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4243,(R (R Z7707 u28 28) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),Z5385,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),Z5756,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3093,(R Z6757 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z992,Z4507,Z7844,Z992⟩,⟨Z1820,Z5478,Z1820,Z1820⟩,⟨Z2665,Z5868,Z2665,Z2665⟩,⟨Z3305,(R Z6913 u70 70),Z3305,Z3305⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z4706,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2044,Z5574,Z2044,Z2044⟩,⟨Z2815,Z6266,Z2815,Z2815⟩,⟨Z3528,(R Z7204 u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R Z7249 u104 104),(R u65 Z19 65)⟩,⟨Z1335,(R (R Z5215 u42 42) u106 106),Z1335,Z1335⟩,⟨Z2217,Z5604,Z2217,Z2217⟩,⟨(R (R Z2862 u24 24) u64 64),Z6388,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z3848,(R Z7542 u104 104),(R u1 Z408 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5302,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5695,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3026,Z6630,Z3026,Z3026⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4322,(R Z7740 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1641 88),Z5417,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2550 113),(R (R Z5797 u42 42) u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3180 u64 64),(R Z6814 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4567,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z5507,Z1846,Z1846⟩,⟨Z2731,(R (R Z5998 u68 68) u104 104),Z2731,Z2731⟩,⟨Z3337,(R (R Z7010 u70 70) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,Z7283,(R u1 Z39 1)⟩,⟨Z1359,Z5233,Z1359,Z1359⟩,⟨Z2248,Z5623,Z2248,Z2248⟩,⟨(R u49 Z2902 49),Z6434,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3879,(R Z7581 u28 28),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1499 93),Z5329,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),Z5716,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3046,Z6680,Z3046,Z3046⟩⟩,⟨⟨Z908,Z4373,Z7777,Z908⟩,⟨(R Z1734 u42 42),Z5439,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2587 49),Z5814,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3228,(R (R Z6848 u68 68) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u88 Z1132 88),Z4618,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1924,Z5530,Z1924,Z1924⟩,⟨Z2762,(R Z6052 u70 70),Z2762,Z2762⟩,⟨Z3432,(R Z7082 u71 71),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,Z7357,(R u1 Z99 1)⟩,⟨Z1393,Z5257,Z1393,Z1393⟩,⟨(R (R Z2294 u76 76) u106 106),Z5653,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z2970 u42 42),(R Z6520 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R Z561 u76 76),Z4215,(R Z7626 u64 64),(R Z561 u76 76)⟩,⟨(R u93 Z1535 93),Z5369,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),Z5740,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3081,(R (R (R Z6723 u68 68) u70 70) u104 104),Z3081,Z3081⟩⟩,⟨⟨Z957,Z4463,Z7823,Z957⟩,⟨(R Z1788 u39 39),Z5461,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,(R (R Z5851 u42 42) u106 106),Z2628,Z2628⟩,⟨Z3293,(R Z6870 u68 68),Z3293,Z3293⟩⟩,⟨⟨(R u88 Z1228 88),(R (R Z4670 u42 42) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5553,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2782,Z6182,Z2782,Z2782⟩,⟨Z3489,(R (R Z7171 u64 64) u71 71),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3795,(R Z7493 u104 104),(R u1 Z207 1)⟩,⟨Z1452,(R (R Z5278 u42 42) u106 106),Z1452,Z1452⟩,⟨(R u109 Z2322 109),Z5671,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R Z6568 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4251,(R Z7713 u28 28),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5397 u42 42) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z5760,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3097,(R Z6766 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4517,(R Z7852 u64 64),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1824,(R (R Z5490 u42 42) u106 106),Z1824,Z1824⟩,⟨Z2670,(R (R Z5954 u68 68) u70 70),Z2670,Z2670⟩,⟨Z3311,(R Z6926 u70 70),Z3311,Z3311⟩⟩,⟨⟨(R u88 Z1249 88),Z5193,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R Z2056 u8 8),Z5578,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u103 Z2821 103),Z6278,(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3540,(R Z7216 u28 28),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7265 u104 104),(R u65 Z24 65)⟩,⟨Z1344,Z5219,Z1344,Z1344⟩,⟨Z2225,(R (R Z5610 u42 42) u106 106),Z2225,Z2225⟩,⟨Z2867,(R Z6400 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),Z3857,Z7546,(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),Z5309,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),Z5700,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3031,Z6648,Z3031,Z3031⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4334,(R (R Z7747 u64 64) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1650 88),Z5422,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2554 113),(R (R Z5801 u42 42) u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3196,(R (R Z6832 u28 28) u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4593 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u104 104),Z5512,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2738,(R Z6006 u68 68),Z2738,Z2738⟩,⟨Z3352,(R Z7018 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R Z7312 u104 104),(R u1 Z43 1)⟩,⟨Z1380,Z5237,Z1380,Z1380⟩,⟨Z2259,(R (R Z5634 u42 42) u106 106),Z2259,Z2259⟩,⟨(R u113 Z2933 113),(R Z6446 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3883,(R Z7596 u64 64),(R u12 Z518 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5343,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5721,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3050,(R Z6688 u64 64),Z3050,Z3050⟩⟩,⟨⟨Z927,(R (R Z4395 u42 42) u106 106),Z7789,Z927⟩,⟨Z1751,(R (R Z5447 u42 42) u106 106),Z1751,Z1751⟩,⟨(R u49 Z2591 49),(R (R Z5839 u42 42) u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3237,(R (R Z6855 u64 64) u68 68),Z3237,Z3237⟩⟩,⟨⟨Z1148,(R (R Z4652 u42 42) u106 106),Z1148,Z1148⟩,⟨Z1936,Z5536,Z1936,Z1936⟩,⟨Z2769,(R (R Z6070 u70 70) u104 104),Z2769,Z2769⟩,⟨Z3451,(R Z7101 u71 71),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R Z7371 u104 104),(R u1 Z103 1)⟩,⟨Z1406,Z5262,Z1406,Z1406⟩,⟨(R u45 Z2303 45),Z5658,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2976,(R (R Z6532 u28 28) u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4226 u42 42) u106 106),(R (R Z7689 u28 28) u104 104),(R u12 Z567 12)⟩,⟨(R u29 Z1555 29),Z5373,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2500 49),Z5744,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3085,(R (R Z6734 u68 68) u71 71),Z3085,Z3085⟩⟩,⟨⟨Z971,Z4478,Z7828,Z971⟩,⟨(R u103 Z1798 103),(R (R Z5466 u42 42) u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2647,Z5857,Z2647,Z2647⟩,⟨Z3297,(R (R Z6880 u64 64) u68 68),Z3297,Z3297⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4679,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5557,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2786,(R Z6204 u104 104),Z2786,Z2786⟩,⟨Z3498,(R Z7177 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3810,(R (R Z7514 u28 28) u104 104),(R u14 Z264 14)⟩,⟨(R Z1462 u76 76),Z5283,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2326 109),Z5676,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3004,Z6588,Z3004,Z3004⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4270,(R Z7718 u28 28),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z5401 u42 42) u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,(R (R Z5771 u42 42) u106 106),Z2522,Z2522⟩,⟨Z3101,(R Z6774 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u88 Z1020 88),Z4530,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨Z2675,(R Z5962 u68 68),Z2675,Z2675⟩,⟨Z3315,(R Z6966 u70 70),Z3315,Z3315⟩⟩,⟨⟨(R u93 Z1281 93),Z5198,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z5583,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2828,Z6350,Z2828,Z2828⟩,⟨Z3564,Z7222,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R (R Z7271 u64 64) u104 104),(R u65 Z28 65)⟩,⟨Z1348,Z5224,Z1348,Z1348⟩,⟨Z2236,Z5614,Z2236,Z2236⟩,⟨(R u88 Z2873 88),Z6416,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3864,(R Z7556 u64 64),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1491 93),Z5313,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z5706,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3035,Z6654,Z3035,Z3035⟩⟩,⟨⟨Z894,Z4346,(R Z7753 u64 64),Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5427,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z5806,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3201,(R (R Z6837 u28 28) u68 68),Z3201,Z3201⟩⟩,⟨⟨Z1114,Z4599,Z1114,Z1114⟩,⟨(R (R Z1869 u68 68) u104 104),Z5521,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2748,(R Z6014 u68 68),Z2748,Z2748⟩,⟨Z3359,(R Z7029 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,Z7328,(R u65 Z70 65)⟩,⟨(R Z1384 u28 28),Z5243,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2273,Z5639,Z2273,Z2273⟩,⟨Z2946,(R (R Z6504 u28 28) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z531,Z4190,(R Z7608 u104 104),Z531⟩,⟨(R u29 Z1507 29),(R (R Z5356 u42 42) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2468 80),(R (R Z5732 u42 42) u106 106),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3055,(R Z6700 u64 64),Z3055,Z3055⟩⟩,⟨⟨Z932,Z4415,(R (R Z7802 u64 64) u104 104),Z932⟩,⟨(R Z1760 u106 106),Z5452,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2605 113),(R (R Z5843 u42 42) u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3247,(R (R Z6860 u68 68) u104 104),Z3247,Z3247⟩⟩,⟨⟨(R Z1170 u24 24),(R (R Z4656 u42 42) u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1945,Z5540,Z1945,Z1945⟩,⟨Z2773,(R (R Z6100 u64 64) u70 70),Z2773,Z2773⟩,⟨Z3456,(R (R Z7145 u71 71) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,Z7378,(R u65 Z130 65)⟩,⟨Z1410,Z5267,Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z5662,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2987,Z6544,Z2987,Z2987⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4234,(R (R Z7697 u28 28) u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1565 29),Z5379,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z5749,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3089,(R (R (R Z6747 u64 64) u68 68) u71 71),Z3089,Z3089⟩⟩,⟨⟨Z985,Z4492,Z7835,Z985⟩,⟨(R u103 Z1810 103),Z5472,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2651,Z5861,Z2651,Z2651⟩,⟨Z3301,(R Z6901 u70 70),Z3301,Z3301⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z4690,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R Z5568 u42 42) u106 106),(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,⟨Z2802,(R Z6232 u64 64),Z2802,Z2802⟩,⟨Z3505,Z7182,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z314,Z3826,(R (R Z7521 u28 28) u64 64),Z314⟩,⟨(R u29 Z1468 29),(R (R Z5294 u42 42) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),(R (R Z5687 u42 42) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3011,(R Z6608 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z757 80),Z4290,(R Z7725 u28 28),(R u80 Z757 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5406,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2526 49),Z5776,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3105,(R Z6799 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u88 Z1028 88),Z4542,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1832,Z5498,Z1832,Z1832⟩,⟨Z2679,(R Z5978 u68 68),Z2679,Z2679⟩,⟨Z3319,(R (R Z6985 u28 28) u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1299 93),Z5204,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,Z5587,Z2197,Z2197⟩,⟨(R u103 Z2832 103),Z6368,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3589,(R Z7239 u28 28),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34555 ok34555)
