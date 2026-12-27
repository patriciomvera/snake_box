import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s24034 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1080956280485314600) (lf 155655) (lf 155655)) (node (lf 122058542669974) (lf 756691607272882206) (lf 122058542669974) (lf 122058542669974)) (node (lf 1026937276495052932) (lf 7969741115451901263886) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1080992019110461640)) (node (node (lf 79791760605869319544422404) (lf 16107724912) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7046766601) (lf 8264961092519480180776) (lf 7046766601) (lf 7046766601)) (node (lf 130856783528078) (lf 8560118003799113007142) (lf 130856783528078) (lf 130856783528078)) (lf 16443662517)) (node (node (lf 96217938911367) (lf 98965710602256) (lf 96217938911367) (lf 96217938911367)) (node (lf 3020234769) (lf 11677564974) (lf 3020234769) (lf 3020234769)) (lf 119311441764505) (lf 3178789)) (node (node (lf 87421443301523) (lf 8265105198911463276568) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813353) (lf 14228111444) (lf 31339772813353) (lf 31339772813353)) (lf 106994141370981130044981282) (lf 3178857))) (node (node (node (lf 7158066364012550996100) (lf 963865983540641827) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 8855220868584682405918) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 118757322850326) (lf 57729259987013) (lf 57729259987013)) (lf 110016382146554406048989228)) (node (node (lf 7379382255801213173892) (lf 6641530507245635469328) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936279962452104) (lf 123156577386536) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 102762974726248130400632852) (lf 8560262135479863541828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248985325)) (node (node (lf 9731948680) (lf 123154966773776) (lf 9731948680) (lf 9731948680)) (node (lf 1482805) (lf 1008905279020564532) (lf 1482805) (lf 1482805)) (lf 1827037) (lf 3424567)) (node (node (lf 7896026205551489900690) (lf 8855148809891132719132) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516157) (lf 101164197019656) (lf 516157) (lf 516157)) (lf 1876069) (lf 3359103))) (node (node (node (lf 10000375941) (lf 900827140072210486) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 954849988058906654) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906181) (lf 127554489745446) (lf 128107668906181) (lf 128107668906181)) (lf 132507192058031)) (node (node (lf 42333143965709) (lf 86871082516496) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 8264961094718503436332) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 140753461313646) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17248952545)) (node (node (lf 86321931657363) (lf 7379454317788934766616) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098979476296319140) (lf 116560447045686) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1810645) (lf 3342663)) (node (node (lf 101715094462601) (lf 95667980976156) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341855) (lf 107761266884616) (lf 8523341855) (lf 8523341855)) (lf 16443547813) (lf 107212048416784))) (node (node (node (lf 9597689991) (lf 13087260748) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 131951999451166) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 1949806) (lf 59928551661581) (lf 59928551661581)) (lf 1153054011731837160)) (node (node (lf 774704907479523460) (lf 94567664025616) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131403384971431) (lf 1008900882987483180) (lf 131403384971431) (lf 131403384971431)) (lf 9076798002144061571270) (lf 3277077)) (node (node (lf 6641530511650192507012) (lf 98966247473176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091751) (lf 13422805064) (lf 105015777091751) (lf 105015777091751)) (lf 1585320401457348696) (lf 3490135)) (node (node (lf 1279072875734867980) (lf 85770363306012) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 680003) (lf 91268860657676) (lf 680003) (lf 680003)) (lf 16577847527) (lf 10469531676)))) (node (node (node (node (lf 1204357) (lf 878297596391964716) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 774706002426953758) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 82473304375316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1080992018976014504)) (node (node (lf 92919001325703) (lf 5756068777307456864272) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 7896107275837910876200) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438002440724053245970) (lf 130853024677926) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1103514964915290292)) (node (node (lf 6420178585566483398790) (lf 8855256889685120040976) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1369119578441187344) (lf 8855401021365870575662) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 1008925627905638600) (lf 3260711)) (node (node (lf 100615985504407) (lf 8855446045267516456984) (lf 100615985504407) (lf 100615985504407)) (node (lf 11511025036863824265240) (lf 131955757547606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1876163) (lf 3309933))) (node (node (node (lf 2483101701) (lf 11677319203) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 8264952079822667284510) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 140747555733526) (lf 57729259986953) (lf 57729259986953)) (lf 16175177957)) (node (node (lf 7379454317793767399556) (lf 7822122127965194256400) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745468587) (lf 11275321384) (lf 11745468587) (lf 11745468587)) (node (lf 119311307530389) (lf 127556637229126) (lf 119311307530389) (lf 119311307530389)) (lf 17181802716)) (node (node (lf 10134659219) (lf 6420169582758764707864) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 117659824472116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1827019) (lf 3440955)) (node (node (lf 13745439023113) (lf 8264898035527627112476) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 140746616209416) (lf 1564843) (lf 1564843)) (lf 7315693637) (lf 3506559))) (node (node (node (lf 13221666949) (lf 100066497904694) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707719) (lf 10603823134) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044953874296258756) (lf 127555697705016) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1080995317913796782)) (node (node (lf 42334217805837) (lf 7822176171160722800656) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119165653132) (lf 954857684640301100) (lf 95119165653132) (lf 95119165653132)) (lf 65426780905495) (lf 3293443)) (node (node (lf 117108525670547) (lf 6420241640352802766872) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 963870384271835190) (lf 1499191) (lf 1499191)) (lf 8523620447) (lf 3440973)) (node (node (lf 119309428007061) (lf 7896017197248293535772) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292335) (lf 8560181037701221892104) (lf 12819292335) (lf 12819292335)) (lf 7047274567) (lf 10201096216))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (node (lf 7046766631) (lf 7895981175048344272936) (lf 7046766631) (lf 7046766631)) (node (lf 12249124504285601153036) (lf 127557845188696) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 140753663525096)) (node (node (lf 25840603766799) (lf 7379481334988652527632) (lf 25840603766799) (lf 25840603766799)) (node (lf 855780147877691534) (lf 7896017207143898185774) (lf 855780147877691534) (lf 855780147877691534)) (lf 9076798002144061472918) (lf 3375389)) (node (node (lf 7822230220957683957892) (lf 100065759117336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 117656200593484) (lf 135802102669463) (lf 135802102669463)) (lf 1585337444088905816) (lf 3318163)) (node (node (lf 120956816359564) (lf 8855401011470265925660) (lf 120956816359564) (lf 120956816359564)) (node (lf 1728707) (lf 127552744914956) (lf 1728707) (lf 1728707)) (lf 16577781927) (lf 783715955963707422)))) (node (node (node (node (lf 1204359) (lf 11543085091) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 774706005782396958) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 1212436) (lf 13490512007) (lf 13490512007)) (lf 15906726091)) (node (node (lf 92919001325701) (lf 6641512492847125954576) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168319113) (lf 954855485617045544) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430134419) (lf 9445705834526858215462) (lf 14430134419) (lf 14430134419)) (lf 69826975031351)) (node (node (lf 1140973577) (lf 109960827043856) (lf 1140973577) (lf 1140973577)) (node (lf 3691421747) (lf 123156980039726) (lf 3691421747) (lf 3691421747)) (lf 1008925627771322520) (lf 3457325)) (node (node (lf 118209782161559) (lf 1080947481909264408) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 1080987064327864416) (lf 12416639145) (lf 12416639145)) (lf 1892547) (lf 3195253))) (node (node (node (lf 4630618117) (lf 95668451393582) (lf 4630618117) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 7822239229252087496734) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745161) (lf 101166076067876) (lf 57730333745161) (lf 57730333745161)) (lf 1080994218402152620)) (node (node (lf 11476770955) (lf 6346391609265000529936) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 8264925065921484406828) (lf 15772016811) (lf 15772016811)) (node (lf 119311307415701) (lf 127557845188696) (lf 119311307415701) (lf 119311307415701)) (lf 14093889002893308837950)) (node (node (lf 945853788350218387) (lf 85772107743256) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101716973740181) (lf 1008905281033994292) (lf 101716973740181) (lf 101716973740181)) (lf 6510321749) (lf 3350935)) (node (node (lf 48929945329673) (lf 6715389547731715719196) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 8560027915313891016712) (lf 4094074909) (lf 4094074909)) (lf 15906709733) (lf 878296495001272336))) (node (node (node (lf 1543577607) (lf 13422362691) (lf 1543577607) (lf 1543577607)) (node (lf 6715398561535624495238) (lf 954849990877544478) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044953874296258696) (lf 118760409858116) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7584211049)) (node (node (lf 86321394720901) (lf 756683910691487760) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 94566456328236) (lf 1433647) (lf 1433647)) (lf 119311441748167) (lf 3178761)) (node (node (lf 117108525703317) (lf 7379481339386699038744) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633258007) (lf 131953610063926) (lf 65424633258007) (lf 65424633258007)) (lf 8523603999) (lf 3375445)) (node (node (lf 972878684850667668) (lf 7896026204447548293148) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1556664) (lf 8707836055084459556872) (lf 1556664) (lf 1556664)) (lf 7449927719) (lf 711654507528044572))) (node (node (node (lf 13355901063) (lf 1080987068958376032) (lf 13355901063) (lf 13355901063)) (node (lf 3825541157) (lf 7379481348182792060968) (lf 3825541157) (lf 3825541157)) (node (lf 13624729743) (lf 140753461313646) (lf 13624729743) (lf 13624729743)) (lf 16577896691)) (node (node (lf 96216999387271) (lf 8855220860888101011472) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664227982) (lf 7896026214343152943150) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 48934106603545) (lf 3490077)) (node (node (lf 17044108140551) (lf 900803496814116888) (lf 17044108140551) (lf 17044108140551)) (node (lf 135801968320663) (lf 16107044940) (lf 135801968320663) (lf 135801968320663)) (lf 140752589668572) (lf 3473761)) (node (node (lf 1302559) (lf 1008892086894460956) (lf 1302559) (lf 1302559)) (node (lf 46734412128261) (lf 81373390077966) (lf 46734412128261) (lf 46734412128261)) (lf 108807456308923179341512744) (lf 10940039198)))) (node (node (node (node (lf 1335435) (lf 94568939765804) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 783713201681711134) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430036103) (lf 140747421515796) (lf 14430036103) (lf 14430036103)) (lf 1941613)) (node (node (lf 110511187435657) (lf 83572547584016) (lf 110511187435657) (lf 110511187435657)) (node (lf 828755251310133384) (lf 116559507521576) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327403610133) (lf 118760409858116) (lf 64327403610133) (lf 64327403610133)) (lf 135805928259798)) (node (node (lf 79724123619464) (lf 9664299024) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282388627) (lf 11677974574) (lf 12282388627) (lf 12282388627)) (lf 778323) (lf 3391797)) (node (node (lf 118209782210711) (lf 6420178592157042720796) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 81372987424776) (lf 12416622745) (lf 12416622745)) (lf 1925283) (lf 3449251))) (node (node (node (lf 9463472261) (lf 12080144436) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 900806791993557022) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 140748495257636) (lf 110514274869385) (lf 110514274869385)) (lf 13503521126143666995246)) (node (node (lf 13624500363) (lf 7379409277394614468624) (lf 13624500363) (lf 13624500363)) (node (lf 3020201997) (lf 98967589650476) (lf 3020201997) (lf 3020201997)) (node (lf 8117540287063797563540) (lf 129757942218856) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 70927023743073)) (node (node (lf 46731190542357) (lf 711652309108768792) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 900819989488533558) (lf 134702591025317) (lf 134702591025317)) (lf 6241820701) (lf 3293509)) (node (node (lf 10330573028832560988168) (lf 774704906270769180) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228309023) (lf 8560036922513145774088) (lf 4228309023) (lf 4228309023)) (lf 16443613413) (lf 1080971122617221136))) (node (node (node (lf 2617368583) (lf 131954482479180) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 963857190132301854) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996939) (lf 118760544075846) (lf 5167996939) (lf 5167996939)) (lf 141303419363565)) (node (node (lf 702640716170477700) (lf 774698305845559312) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468943) (lf 117659287601196) (lf 7449468943) (lf 7449468943)) (lf 122610110881943) (lf 3211535)) (node (node (lf 99516339626117) (lf 8264925054926368129048) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 116561655005256) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1826975) (lf 3539285)) (node (node (lf 1286173) (lf 954848888547278876) (lf 1286173) (lf 1286173)) (node (lf 2097336) (lf 1146892) (lf 2097336) (lf 2097336)) (lf 16040927463) (lf 810733699330375708))) (node (node (node (lf 22541666230281) (lf 123156242088032) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999397) (lf 783718702595293224) (lf 57728185999397) (lf 57728185999397)) (node (lf 16040845455) (lf 9445480653445977653284) (lf 16040845455) (lf 16040845455)) (lf 16309182643)) (node (node (lf 11745239183) (lf 7379508356586416799760) (lf 11745239183) (lf 11745239183)) (node (lf 7583686701) (lf 819750798149206062) (lf 7583686701) (lf 7583686701)) (lf 53332287332377) (lf 3440927)) (node (node (lf 47830836371475) (lf 83571340050456) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 963886876946251860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 827459) (lf 3195235)) (node (node (lf 1288081174635470862) (lf 6346436652957855711262) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 117111478853765) (lf 1163278) (lf 117111478853765) (lf 117111478853765)) (lf 128108608430249) (lf 878296496611885096))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11275624488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122058542669966) (lf 6420241643651337650206) (lf 122058542669966) (lf 122058542669966)) (node (lf 1630279) (lf 130851414065166) (lf 1630279) (lf 1630279)) (lf 1080992019110461608)) (node (node (lf 84122371432583) (lf 1335422) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999369) (lf 100066832859176) (lf 57728185999369) (lf 57728185999369)) (node (lf 130856783495310) (lf 7969876236634862157862) (lf 130856783495310) (lf 130856783495310)) (lf 16443547861)) (node (node (lf 10671480967) (lf 810727106220032016) (lf 10671480967) (lf 10671480967)) (node (lf 7583670313) (lf 116559910174766) (lf 7583670313) (lf 7583670313)) (lf 123709622509721) (lf 3195173)) (node (node (lf 100615582834835) (lf 8855401009271242670104) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 8855446079352376918102) (lf 31339772813337) (lf 31339772813337)) (lf 1892581) (lf 3211625))) (node (node (node (lf 1089541) (lf 963877534318641198) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 95668115193886) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 130851950936086) (lf 40136939708425) (lf 40136939708425)) (lf 16175177963)) (node (node (lf 7379454313395251101828) (lf 6715317483540607893520) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 1008898683964227624) (lf 1400875) (lf 1400875)) (node (lf 102762974708232082422267924) (lf 8707836088069808390212) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17248919773)) (node (node (lf 9731932296) (lf 131951059927056) (lf 9731932296) (lf 9731932296)) (node (lf 64325255864341) (lf 12080218164) (lf 64325255864341) (lf 64325255864341)) (lf 1810643) (lf 3178809)) (node (node (lf 7896026205551489900678) (lf 86871887822876) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 417835) (lf 1114120) (lf 417835) (lf 417835)) (lf 7315726437) (lf 3383707))) (node (node (node (lf 11074117765) (lf 12215148598) (lf 11074117765) (lf 11074117765)) (node (lf 100617059377319) (lf 963857187447865374) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502109321) (lf 130853024677926) (lf 119310502109321) (lf 119310502109321)) (lf 16175194287)) (node (node (lf 42334217707533) (lf 711647914417700880) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 100067101294636) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761367) (lf 140753998184566) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 99516071190675) (lf 7822176175558769311768) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319124) (lf 8265105215404137693238) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 14832803997) (lf 3457353)) (node (node (lf 119307280507017) (lf 783712105525526556) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564855) (lf 7969876220142187741192) (lf 1564855) (lf 1564855)) (lf 15369543845) (lf 783715955561054232))) (node (node (node (lf 10134560903) (lf 1008922871206674499) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241189) (lf 1080950780444147742) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285601153092) (lf 1998964) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 132507124990184)) (node (node (lf 1171471) (lf 774698309201002512) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 131952938975276) (lf 131404458746023) (lf 131404458746023)) (lf 8191327264458147414166) (lf 3277079)) (node (node (lf 7822122132367603810436) (lf 810731504266543128) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505339063) (lf 1008922871206674508) (lf 135802505339063) (lf 135802505339063)) (lf 12987084341976450695256) (lf 3359067)) (node (node (lf 10478164998020038557708) (lf 8855392004271011168284) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1614019) (lf 9445615748240659480588) (lf 1614019) (lf 1614019)) (lf 16040911047) (lf 13087506460)))) (node (node (node (node (lf 1335429) (lf 900827139401121836) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 7895981169550786134046) (lf 352291) (lf 352291)) (node (lf 12027736550504384708614) (lf 91269397528596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7449976939)) (node (node (lf 110511187370119) (lf 5829855753602429288464) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335497) (lf 8855337967672552390696) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430150867) (lf 140748629475366) (lf 14430150867) (lf 14430150867)) (lf 2023543)) (node (node (lf 1187857) (lf 100065222246416) (lf 1187857) (lf 1187857)) (node (lf 1369155862459154472) (lf 117659421818926) (lf 1369155862459154472) (lf 1369155862459154472)) (lf 8265118743802991411352) (lf 3309863)) (node (node (lf 118208171548823) (lf 123155503644696) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 1080981566769725526) (lf 12416639157) (lf 12416639157)) (lf 1876131) (lf 3285391))) (node (node (node (lf 4630585349) (lf 11678277678) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 8855247890182446678046) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 9076770944255903072278) (lf 57730333745221) (lf 57730333745221)) (lf 132507057823917)) (node (node (lf 1006739467) (lf 8855139796094808195088) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 783720898263105580) (lf 11611234443) (lf 11611234443)) (node (lf 134705007239381) (lf 129755660517446) (lf 134705007239381) (lf 134705007239381)) (lf 16376496348)) (node (node (lf 12013707411) (lf 702645109854011416) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 963869284760207412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1728715) (lf 3473723)) (node (node (lf 31337759301653) (lf 92369446043676) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 6125057697579801018376) (lf 1466539) (lf 1466539)) (lf 7852564549) (lf 3539327))) (node (node (node (lf 13221798021) (lf 107214598553654) (lf 13221798021) (lf 13221798021)) (node (lf 127004935774343) (lf 86869874933790) (lf 127004935774343) (lf 127004935774343)) (node (lf 972888033719779464) (lf 140749837434936) (lf 972888033719779464) (lf 972888033719779464)) (lf 1974385)) (node (node (lf 86321394720907) (lf 8264898028930557345808) (lf 86321394720907) (lf 86321394720907)) (node (lf 129753983303844) (lf 963864884029259820) (lf 129753983303844) (lf 129753983303844)) (lf 103367511432038939215151174) (lf 3449251)) (node (node (lf 117110136283283) (lf 7895981166252251250712) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 8855446061760190873654) (lf 31339772698647) (lf 31339772698647)) (lf 6510338079) (lf 3457357)) (node (node (lf 119309428007049) (lf 8264952078723155656732) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292319) (lf 118756383326216) (lf 12819292319) (lf 12819292319)) (lf 7047274535) (lf 13087473688))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 8264916056523206393896) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939107644646129676) (lf 129756868477016) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1990771)) (node (node (lf 9961448974183116652550) (lf 783705505100316688) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071961176664260774) (lf 8855247898978539700270) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 9076798001593970114710) (lf 3391773)) (node (node (lf 7822230220957885309060) (lf 7822320290746845429784) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 1080987063388209228) (lf 100617327796375) (lf 100617327796375)) (lf 1153045214564942040) (lf 3375457)) (node (node (lf 14765236372) (lf 117658213859356) (lf 14765236372) (lf 14765236372)) (node (lf 1613893) (lf 129751768203276) (lf 1613893) (lf 1613893)) (lf 15503777959) (lf 878297595452440606)))) (node (node (node (node (lf 1335431) (lf 11544059948) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 6641611579735509680158) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 118757188632596) (lf 127008023060679) (lf 127008023060679)) (lf 15906726059)) (node (node (lf 110511187370117) (lf 6715299469142098378768) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160357) (lf 1008898681950797864) (lf 128105521160357) (lf 128105521160357)) (node (lf 1744981) (lf 118759604551736) (lf 1744981) (lf 1744981)) (lf 13798700558169410289718)) (node (node (lf 1140957193) (lf 900799098767605776) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 1008901982499110958) (lf 12282405043) (lf 12282405043)) (lf 778333) (lf 3178801)) (node (node (lf 118208171532435) (lf 10201579544) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 15033417824) (lf 12416639129) (lf 12416639129)) (lf 1892515) (lf 3228021))) (node (node (node (lf 2483200005) (lf 107214061682734) (lf 2483200005) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 8264961087021922041886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101532535098123534344) (lf 1343524) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1957999)) (node (node (lf 13624254603) (lf 6420178585559972954128) (lf 13624254603) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 8855220876281263800364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134704738771093) (lf 129756868477016) (lf 134704738771093) (lf 134704738771093)) (lf 14093889002892771967038)) (node (node (lf 1220629) (lf 702645113209454616) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 131953475846196) (lf 134702591025331) (lf 134702591025331)) (lf 6510321741) (lf 3547567)) (node (node (lf 48932092846089) (lf 7895981168451274506268) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094009373) (lf 6789149491433807593480) (lf 4094009373) (lf 4094009373)) (lf 16443580645) (lf 783705503086960656))) (node (node (node (lf 2617319431) (lf 13423370312) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 8265105202209998159902) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1044953874296242312) (lf 134153572876356) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 8657969263)) (node (node (lf 95117487743109) (lf 6420241635954756255760) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154468879) (lf 116559775957036) (lf 3154468879) (lf 3154468879)) (lf 119311441748119) (lf 3211529)) (node (node (lf 99516071190661) (lf 783709903146827800) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 1080963974583681078) (lf 65424633159703) (lf 65424633159703)) (lf 1843423) (lf 3391829)) (node (node (lf 7969822186296669536392) (lf 100066027552796) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17181425848) (lf 8781623031379431981064) (lf 17181425848) (lf 17181425848)) (lf 7986798663) (lf 878288799225069596))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (node (lf 2751766537) (lf 7895990182247599030312) (lf 2751766537) (lf 2751766537)) (node (lf 16040681615) (lf 6789149506826970382372) (lf 16040681615) (lf 16040681615)) (lf 16443662547)) (node (node (lf 9731956871) (lf 95667175669776) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 8264961095818015064110) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 53332287348809) (lf 3522845)) (node (node (lf 30238650343447) (lf 954846689524023320) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 131949851967564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 140752589668568) (lf 3490145)) (node (node (lf 1288063580368977934) (lf 131951865233436) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 55530505150469) (lf 82472901722126) (lf 55530505150469) (lf 55530505150469)) (lf 13282128667113555558440) (lf 10603749406)))) (node (node (node (node (lf 1597579) (lf 107213927465004) (lf 1597579) (lf 1597579)) (node (lf 29140078338053) (lf 7822203200455068467230) (lf 29140078338053) (lf 29140078338053)) (node (lf 8486466154191170060422) (lf 101165002326036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129722662989)) (node (node (lf 110512261177481) (lf 684626316653428752) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044936279962468516) (lf 8855401018067335692328) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 64327135043605) (lf 127556503011396) (lf 64327135043605) (lf 64327135043605)) (lf 135805928259766)) (node (node (lf 79724123619464) (lf 116557896908816) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308953267) (lf 100067638165556) (lf 16308953267) (lf 16308953267)) (lf 778315) (lf 3424565)) (node (node (lf 118209782145159) (lf 6715326497336932417564) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973658265) (lf 82472499068936) (lf 101716973658265) (lf 101716973658265)) (lf 1990851) (lf 3187075))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 8855337962174994251806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906183) (lf 101166210285606) (lf 128107668906183) (lf 128107668906183)) (lf 16175194347)) (node (node (lf 909820592747806859) (lf 711647911062257680) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7315234853) (lf 810742499382820908) (lf 7315234853) (lf 7315234853)) (node (lf 9003002018649834406036) (lf 130857453863016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17248952545)) (node (node (lf 46732801155093) (lf 8264852997332330070040) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 1008906378532192310) (lf 134702591025301) (lf 134702591025301)) (lf 6241755165) (lf 3342661)) (node (node (lf 10330573028832560971784) (lf 7822203199355556839452) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523341879) (lf 9445480638052814864392) (lf 8523341879) (lf 8523341879)) (lf 15906676933) (lf 10939924496))) (node (node (node (lf 4764852231) (lf 622659) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 8855446048566051340318) (lf 1384489) (lf 1384489)) (node (lf 1925323) (lf 1769560) (lf 1925323) (lf 1925323)) (lf 141303419363561)) (node (node (lf 774698310208405636) (lf 7822194185559232315408) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 25841409253391) (lf 963864886713696300) (lf 25841409253391) (lf 25841409253391)) (lf 135804250415303) (lf 3244303)) (node (node (lf 117108525670533) (lf 8855220865286147522584) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 117661166649416) (lf 101717107957927) (lf 101717107957927)) (lf 1843297) (lf 3359063)) (node (node (lf 1279055281468375052) (lf 963856087936237596) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 565315) (lf 118756651761676) (lf 565315) (lf 565315)) (lf 16577798375) (lf 819740898585133084))) (node (node (node (lf 40134926016521) (lf 123153758814275) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 8264952085320225423400) (lf 57727112224777) (lf 57727112224777)) (node (lf 130856783528134) (lf 8560118002699601379364) (lf 130856783528134) (lf 130856783528134)) (lf 2007157)) (node (node (lf 96217938911371) (lf 810727102864588816) (lf 96217938911371) (lf 96217938911371)) (node (lf 3154452497) (lf 109962840309806) (lf 3154452497) (lf 3154452497)) (lf 48933972287513) (lf 3473695)) (node (node (lf 47830836371463) (lf 8855392002071987912728) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653869361651826838) (lf 123159530176596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 843843) (lf 3228003)) (node (node (lf 10551960982613777367054) (lf 756691603917439006) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1026937276696404162) (lf 130851414065166) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 132506789388489) (lf 783718705078321192))))) (node (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (node (lf 999903581552427150) (lf 6641602572536254922782) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12027736550504451858498) (lf 8781623034677966864398) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1049465172316979368)) (node (node (lf 92918464454791) (lf 1032259) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335525) (lf 819747499614322728) (lf 101716168335525) (lf 101716168335525)) (node (lf 1071978770662473870) (lf 118758396592166) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16443547829)) (node (node (lf 11745222791) (lf 7822239221555506102288) (lf 11745222791) (lf 11745222791)) (node (lf 7583670289) (lf 954858786970566702) (lf 7583670289) (lf 7583670289)) (lf 119311441666201) (lf 3309861)) (node (node (lf 118207768879251) (lf 117657945423896) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772715033) (lf 123159664394326) (lf 31339772715033) (lf 31339772715033)) (lf 1925349) (lf 3309929))) (node (node (node (lf 872488965) (lf 1008901984982138926) (lf 872488965) (lf 872488965)) (node (lf 125905692598437) (lf 783713205037154334) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745223) (lf 140747555733526) (lf 57730333745223) (lf 57730333745223)) (lf 132507057873069)) (node (node (lf 7379454317793297612932) (lf 7379400270195359711248) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3154485291) (lf 131952670539816) (lf 3154485291) (lf 3154485291)) (node (lf 102762974726248130400518164) (lf 8781623064364780814404) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17181868268)) (node (node (lf 1543675923) (lf 9664708624) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 116560312827956) (lf 64324987297813) (lf 64324987297813)) (lf 1810635) (lf 3359035)) (node (node (lf 7896026205551422750854) (lf 6641584557038233780252) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371881738282) (lf 118756383326216) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7047258181) (lf 3408255))) (node (node (node (lf 13221601413) (lf 12214362166) (lf 13221601413) (lf 13221601413)) (node (lf 96218610196615) (lf 1008893184392658974) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595131529) (lf 140748629475366) (lf 128106595131529) (lf 128106595131529)) (lf 16040943791)) (node (node (lf 24740957888517) (lf 6420223621556246741008) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739125901) (lf 819749698637578284) (lf 130303739125901) (lf 130303739125901)) (lf 65426915254295) (lf 3219847)) (node (node (lf 117108257235091) (lf 92369177608216) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 8855401025763917086774) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1810589) (lf 3375437)) (node (node (lf 101715094446217) (lf 6715425576528734748700) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564847) (lf 108860778528776) (lf 1564847) (lf 1564847)) (lf 1892455) (lf 878297595049787416))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 11208302727) (lf 11208302727)) (node (lf 3825541159) (lf 10604232734) (lf 3825541159) (lf 3825541159)) (node (lf 12249052438445024641036) (lf 2015350) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 140753663541484)) (node (node (lf 17043571204107) (lf 6641611572038928285712) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403384938639) (lf 1080958477025542188) (lf 131403384938639) (lf 131403384938639)) (lf 9076798002144061571222) (lf 3375385)) (node (node (lf 7822230220957885309074) (lf 819738700165857304) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 14227767372) (lf 101717107859607) (lf 101717107859607)) (lf 1585337444088922204) (lf 3391835)) (node (node (lf 121506572181645) (lf 116558702215196) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 108861046964236) (lf 1630403) (lf 1630403)) (lf 16040911015) (lf 85770363232284)))) (node (node (node (node (lf 1597573) (lf 107213927055404) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 8855211861385427648542) (lf 417827) (lf 417827)) (node (lf 14430052551) (lf 107762072190996) (lf 14430052551) (lf 14430052551)) (lf 7449960491)) (node (node (lf 110512261111943) (lf 6198790635077291409424) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160359) (lf 109962437656616) (lf 128105521160359) (lf 128105521160359)) (node (lf 14295916691) (lf 8560262118987189125158) (lf 14295916691) (lf 14295916691)) (lf 69826975260759)) (node (node (lf 9346855575561) (lf 7822320286348798918672) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369155862459121680) (lf 963865986225324078) (lf 1369155862459121680) (lf 1369155862459121680)) (lf 1008925627905638552) (lf 3326247)) (node (node (lf 100615582834823) (lf 1008889887871205400) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974313) (lf 14362329174) (lf 101717107974313) (lf 101717107974313)) (lf 1925351) (lf 3342703))) (node (node (node (lf 1409392645) (lf 13087653934) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 98966650126366) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166948361) (lf 9445840933719586553878) (lf 48933166948361) (lf 48933166948361)) (lf 16175177901)) (node (node (lf 2885804043) (lf 85771570872336) (lf 2885804043) (lf 2885804043)) (node (lf 15772000427) (lf 7822203208151649861676) (lf 15772000427) (lf 15772000427)) (node (lf 121510599237781) (lf 8560262136579375169606) (lf 121510599237781) (lf 121510599237781)) (lf 70927023792239)) (node (node (lf 12013723795) (lf 7822122132363240767512) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 8855446060660679245876) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 122060556353738) (lf 3506491)) (node (node (lf 31337759301641) (lf 756690507761254428) (lf 31337759301641) (lf 31337759301641)) (node (lf 12752142506) (lf 6789140484234552836104) (lf 12752142506) (lf 12752142506)) (lf 7852564517) (lf 878287698908119056))) (node (node (node (lf 7231862348606289805445) (lf 109964249628744) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 8855392005370522796062) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044945627757707400) (lf 108864805060676) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856946281)) (node (node (lf 95117487743115) (lf 8855193839290336739344) (lf 95117487743115) (lf 95117487743115)) (node (lf 129753983303820) (lf 1080958476085723180) (lf 129753983303820) (lf 129753983303820)) (lf 103366625961301253300994070) (lf 3514795)) (node (node (lf 86321931657349) (lf 94568200896536) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508519) (lf 123157516910646) (lf 65424767508519) (lf 65424767508519)) (lf 8523604055) (lf 3490125)) (node (node (lf 828746454143238280) (lf 98966515908636) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819226783) (lf 127552476479496) (lf 12819226783) (lf 12819226783)) (lf 7986864231) (lf 89620399243288))) (node (node (node (lf 13355835527) (lf 117660831432790) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 94569274638376) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285601103884) (lf 140751984918616) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 7986913395)) (node (node (lf 96216999387275) (lf 7822203192758487072784) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071952929991475342) (lf 98967723868206) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1777753) (lf 3440925)) (node (node (lf 1237015) (lf 8855337958876459368472) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 15033172044) (lf 135801968418983) (lf 135801968418983)) (lf 123709958095064) (lf 3408225)) (node (node (lf 14765236364) (lf 963856090620674076) (lf 14765236364) (lf 14765236364)) (node (lf 46734412161093) (lf 130851279847436) (lf 46734412161093) (lf 46734412161093)) (lf 62129453998121) (lf 107212987531294)))) (node (node (node (node (lf 1597575) (lf 11543273516) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 6715398556030482104350) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 130851816718356) (lf 118210990497927) (lf 118210990497927)) (lf 16040943819)) (node (node (lf 110512261111941) (lf 684626313297985552) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447385737) (lf 11274911784) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327403610181) (lf 108864805060676) (lf 64327403610181) (lf 64327403610181)) (lf 135805995245751)) (node (node (lf 1224988445433233416) (lf 954842291477512208) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12148170899) (lf 131953073193006) (lf 12148170899) (lf 12148170899)) (lf 761939) (lf 3211569)) (node (node (lf 118209782145171) (lf 6198817663272125448220) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107875993) (lf 16107159664) (lf 101717107875993) (lf 101717107875993)) (lf 1990891) (lf 3252619))) (node (node (node (lf 4630683653) (lf 900827139937992756) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 8855256897381701435422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 118758262374436) (lf 119310502125765) (lf 119310502125765)) (lf 69826572574827)) (node (node (lf 11476787339) (lf 6641539514444890226704) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 95669054717996) (lf 1417261) (lf 1417261)) (node (lf 134704470204565) (lf 130856380121176) (lf 134704470204565) (lf 134704470204565)) (lf 14093884494345342271550)) (node (node (lf 29139004465171) (lf 6420178589958019465240) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573461) (lf 1080962875072053300) (lf 134702322573461) (lf 134702322573461)) (lf 6510321693) (lf 3195205)) (node (node (lf 10330428896601853558792) (lf 8855211860285916020764) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 91268592222216) (lf 1564735) (lf 1564735)) (lf 15638241477) (lf 107212048007184))) (node (node (node (lf 4764803079) (lf 116553870311491) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 8855401012569777553438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 140750642741316) (lf 1663051) (lf 1663051)) (lf 7584194665)) (node (node (lf 95118293082253) (lf 6641602564839673528336) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154436111) (lf 954857687458938924) (lf 3154436111) (lf 3154436111)) (lf 122610110881991) (lf 3293449)) (node (node (lf 117108257235077) (lf 7822203197156533583896) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 12214845494) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1827031) (lf 3424597)) (node (node (lf 972878684850667656) (lf 819740902544556060) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17181425848) (lf 81373255860236) (lf 17181425848) (lf 17181425848)) (lf 7986798631) (lf 756694358065217564))) (node (node (node (lf 7305658333200028598407) (lf 15033172035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046766629) (lf 8264925063722461151272) (lf 7046766629) (lf 7046766629)) (node (lf 14966907023) (lf 7969741127546529169444) (lf 14966907023) (lf 14966907023)) (lf 16443662515)) (node (node (lf 96217938927759) (lf 783705508455759888) (lf 96217938927759) (lf 96217938927759)) (node (lf 3154485289) (lf 8855256906177794457646) (lf 3154485289) (lf 3154485289)) (lf 53332287348761) (lf 3359007)) (node (node (lf 47830836387863) (lf 963853888912982040) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 1032268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140752589652184) (lf 3514795)) (node (node (lf 1288081172555022350) (lf 1080949680932519964) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 97926681079912863791333380) (lf 9076473702282449567758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132506789404873) (lf 13087522846)))) (node (node (node (node (lf 1335443) (lf 819750800632234030) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 7895990176750040891422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 91269531746326) (lf 1646665) (lf 1646665)) (lf 62129722466349)) (node (node (lf 110512261243017) (lf 5829873768000938803216) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 117659019165736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102762974726248130400632900) (lf 129755526299716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135805928128694)) (node (node (lf 79724123619464) (lf 954842294296150032) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308920467) (lf 819754096684089396) (lf 16308920467) (lf 16308920467)) (lf 680011) (lf 3506485)) (node (node (lf 6715326495144419672198) (lf 711654508132024348) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416524441) (lf 90169080578056) (lf 12416524441) (lf 12416524441)) (lf 1990819) (lf 3219847))) (node (node (node (lf 11074084997) (lf 98966986276916) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553314) (lf 109961766567966) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 119310502125705) (lf 1359910) (lf 119310502125705) (lf 119310502125705)) (lf 132507192090799)) (node (node (lf 1155085) (lf 8264852992934283558928) (lf 1155085) (lf 1155085)) (node (lf 7315234829) (lf 7822239236948668891180) (lf 7315234829) (lf 7315234829)) (node (lf 9002984002601856041108) (lf 140753058660456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105585)) (node (node (lf 46732801187861) (lf 8855148807692109463576) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 1080963973643862070) (lf 134702322458773) (lf 134702322458773)) (lf 1843421) (lf 3162439)) (node (node (lf 84122774184073) (lf 7895990175650529263644) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228243487) (lf 101164197019656) (lf 4228243487) (lf 4228243487)) (lf 15906676901) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 1597516) (lf 2617434119) (lf 2617434119)) (node (lf 2751782949) (lf 123155906297886) (lf 2751782949) (lf 2751782949)) (node (lf 1663115) (lf 1900648) (lf 1663115) (lf 1663115)) (lf 141303419347177)) (node (node (lf 774704907479523466) (lf 8264916043329066860560) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 61026049810447) (lf 8855446056262632734764) (lf 61026049810447) (lf 61026049810447)) (lf 119311441649815) (lf 3326223)) (node (node (lf 117110136348821) (lf 95667712540696) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 123158724870216) (lf 101717107957911) (lf 101717107957911)) (lf 70925010313305) (lf 3408215)) (node (node (lf 1279072873654419468) (lf 1080949679992700956) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 581699) (lf 140746884644876) (lf 581699) (lf 581699)) (lf 15638257863) (lf 107212853313564))) (node (node (node (lf 79790579942186610048679940) (lf 16107462768) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3825541129) (lf 98967321215016) (lf 3825541129) (lf 3825541129)) (node (lf 122059348295822) (lf 8560262117887677497380) (lf 122059348295822) (lf 122059348295822)) (lf 1675403390463279156)) (node (node (lf 10671480971) (lf 7822230214356251344912) (lf 10671480971) (lf 10671480971)) (node (lf 7583686697) (lf 954858784151928878) (lf 7583686697) (lf 7583686697)) (lf 53332287234073) (lf 3490079)) (node (node (lf 47832447049751) (lf 116558433779736) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 131955623329876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 876611) (lf 3309923)) (node (node (lf 104464276177038) (lf 8264898036627138740254) (lf 104464276177038) (lf 104464276177038)) (node (lf 1026930679425286276) (lf 140747018862606) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 128108474212521) (lf 819747502097350696))))) (node (node (node (node (node (lf 1138821) (lf 92369916510248) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 6715389548831227346974) (lf 303139) (lf 303139)) (node (lf 12027736542807803314182) (lf 82473304375316) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1080992019110232232)) (node (node (lf 110510650499207) (lf 1597566) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919941079177) (lf 7822320299542938452008) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839167571) (lf 129753513033766) (lf 5839167571) (lf 5839167571)) (lf 16443416757)) (node (node (lf 11745353871) (lf 8264961079325340647440) (lf 11745353871) (lf 11745353871)) (node (lf 7583637521) (lf 8265105211006091182126) (lf 7583637521) (lf 7583637521)) (lf 119311307448473) (lf 3162407)) (node (node (lf 87421443301511) (lf 963853891597418520) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339638497305) (lf 1008923972731666518) (lf 31339638497305) (lf 31339638497305)) (lf 1990885) (lf 3244397))) (node (node (node (lf 1409359877) (lf 1080959579020197934) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 810734799445983262) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 101165136543766) (lf 48933166964745) (lf 48933166964745)) (lf 15906726061)) (node (node (lf 7379454317793767399558) (lf 702640711807500304) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884478223274941366282) (lf 1080956278002286632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134704738771155) (lf 118760544075846) (lf 134704738771155) (lf 134704738771155)) (lf 17181868252)) (node (node (lf 5570224147) (lf 5829873772398985314328) (lf 5570224147) (lf 5570224147)) (node (lf 93089501971846011145191444) (lf 8855401024664405458996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1827027) (lf 3391803)) (node (node (lf 1253401) (lf 7895963154052764991516) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 127552476479496) (lf 1564851) (lf 1564851)) (lf 7047258149) (lf 3441023))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (node (lf 127005338443943) (lf 1080950779504328734) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906121) (lf 1507384) (lf 128107668906121) (lf 128107668906121)) (lf 16040911023)) (node (node (lf 42333143932933) (lf 756683907336044560) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (lf 65426781003799) (lf 3227907)) (node (node (lf 99516339626131) (lf 756688308737998872) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296204436) (lf 117659958689846) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6510338135) (lf 3391821)) (node (node (lf 119307280490633) (lf 7822230220953321111580) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564831) (lf 7969885227341442498568) (lf 1564831) (lf 1564831)) (lf 7449944167) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (node (lf 2751782921) (lf 6420241649148895789096) (lf 2751782921) (lf 2751782921)) (node (lf 12249124496039062568972) (lf 2097280) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 140753663541480)) (node (node (lf 17043571204103) (lf 6715398548333900709904) (lf 17043571204103) (lf 17043571204103)) (node (lf 131404458745999) (lf 11543756844) (lf 131404458745999) (lf 131404458745999)) (lf 9076770979996205891734) (lf 3424537)) (node (node (lf 7822230218758660702340) (lf 8264961083723387158552) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 14362001484) (lf 135802102669479) (lf 135802102669479)) (lf 1585337444088922200) (lf 3539291)) (node (node (lf 10537304204) (lf 954848891365916700) (lf 10537304204) (lf 10537304204)) (node (lf 1663171) (lf 118756651761676) (lf 1663171) (lf 1663171)) (lf 16577781959) (lf 107212853723164)))) (node (node (node (node (lf 1138823) (lf 1080971124496269356) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 94568603549726) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 108861583835156) (lf 15503794375) (lf 15503794375)) (lf 16040960235)) (node (node (lf 84122371432581) (lf 6420151563962208682000) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402121) (lf 900812292907139112) (lf 128104447402121) (lf 128104447402121)) (node (lf 16309215443) (lf 8781623047872106397734) (lf 16309215443) (lf 16309215443)) (lf 69826975162455)) (node (node (lf 1140973581) (lf 8855337954478412857360) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 8855446057362144362542) (lf 1466419) (lf 1466419)) (lf 1008925627905540248) (lf 3244331)) (node (node (lf 118207768879239) (lf 131951596797976) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 131956428636256) (lf 101717107974297) (lf 101717107974297)) (lf 1990887) (lf 3482023))) (node (node (node (lf 2483134469) (lf 95665967710243) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 819741998700740638) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 91270471270436) (lf 57729259970569) (lf 57729259970569)) (lf 15906676909)) (node (node (lf 9597722763) (lf 702640715162943504) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 7895990184446622285868) (lf 11745452171) (lf 11745452171)) (node (lf 134704738771141) (lf 8707836089169320017990) (lf 134704738771141) (lf 134704738771141)) (lf 14093889002893308969054)) (node (node (lf 14161436819) (lf 7895909108658213191704) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740197) (lf 123157382692916) (lf 101716973740197) (lf 101716973740197)) (lf 1810525) (lf 3522875)) (node (node (lf 31337759285257) (lf 6420241642551826022428) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 7969732104954111623176) (lf 4094074925) (lf 4094074925)) (lf 6778560549) (lf 878288798419763216))) (node (node (node (lf 1006706695) (lf 1080973874818842696) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 116558836432926) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262138234951729288) (lf 1605700) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7584211053)) (node (node (lf 95118293049483) (lf 92368640737296) (lf 95118293049483) (lf 95118293049483)) (node (lf 129753983254668) (lf 11543347244) (lf 129753983254668) (lf 129753983254668)) (lf 103367511432038939215151126) (lf 3547567)) (node (node (lf 99516339658901) (lf 774702707247513624) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508503) (lf 1008906380545622070) (lf 65424767508503) (lf 65424767508503)) (lf 6376054815) (lf 3342675)) (node (node (lf 972861642219094152) (lf 810733703289798684) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17248542905) (lf 8560262102494514708488) (lf 17248542905) (lf 17248542905)) (lf 7449927751) (lf 107212585287704))) (node (node (node (lf 11208417415) (lf 1080987066810892384) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 774711503340535848) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040681671) (lf 140753058660456) (lf 16040681671) (lf 16040681671)) (lf 7986896979)) (node (node (lf 9731956875) (lf 8264925050528321617936) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260750) (lf 810743598894448686) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 53332287348821) (lf 3473693)) (node (node (lf 17044108140563) (lf 109961363914776) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968418967) (lf 123153758814284) (lf 135801968418967) (lf 135801968418967)) (lf 1153045214564942040) (lf 3440993)) (node (node (lf 120956816359564) (lf 123155772080156) (lf 120956816359564) (lf 120956816359564)) (node (lf 55531042086981) (lf 140746884644876) (lf 55531042086981) (lf 55531042086981)) (lf 13282160193960349040712) (lf 1008895937332641822)))) (node (node (node (node (lf 1204363) (lf 13087637548) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 7379481342685233922078) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 134150351650836) (lf 15503909063) (lf 15503909063)) (lf 1071986469458493610)) (node (node (lf 92919001391241) (lf 7822104113566684741648) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160329) (lf 7896161319033439420456) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933972254741) (lf 7969885260326791331908) (lf 48933972254741) (lf 48933972254741)) (lf 135805189939383)) (node (node (lf 79724190736521) (lf 1080943082922934288) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308936883) (lf 1080959576537169966) (lf 16308936883) (lf 16308936883)) (lf 761931) (lf 3375413)) (node (node (lf 118208171532423) (lf 6346391615862070296604) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622761) (lf 81372987424776) (lf 12416622761) (lf 12416622761)) (lf 1925315) (lf 3342711))) (node (node (node (lf 4630814725) (lf 12080930868) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 100066161770526) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 127554355527716) (lf 128106595147973) (lf 128106595147973)) (lf 69826572574767)) (node (node (lf 13624270987) (lf 6715326490739862650896) (lf 13624270987) (lf 13624270987)) (node (lf 3020251173) (lf 783720901618548780) (lf 3020251173) (lf 3020251173)) (node (lf 9003002018649834406084) (lf 135254426697816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105473)) (node (node (lf 29139004497941) (lf 6641539518842936737816) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 12080627764) (lf 101716973625493) (lf 101716973625493)) (lf 6241820749) (lf 3260741)) (node (node (lf 10330573028832560988180) (lf 94568469331996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228309039) (lf 7969741112153366380552) (lf 4228309039) (lf 4228309039)) (lf 15638241445) (lf 1008895936393117712))) (node (node (node (lf 1543626759) (lf 123151745384515) (lf 1543626759) (lf 1543626759)) (node (lf 8486322021408760414342) (lf 117658348077086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181279307) (lf 1622086) (lf 7181279307) (lf 7181279307)) (lf 132507192107241)) (node (node (lf 95118293049477) (lf 6715389541134645952528) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 8855401020266358947884) (lf 7449468967) (lf 7449468967)) (lf 135804653084887) (lf 3326217)) (node (node (lf 117110136316053) (lf 7895990173451506008088) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 13422395464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14967038111) (lf 3473749)) (node (node (lf 972878684850651272) (lf 109961632350236) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2097342) (lf 90169349013516) (lf 2097342) (lf 2097342)) (lf 6912794663) (lf 878297595318222876))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 95668786282536) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040648847) (lf 8560036937906308562980) (lf 16040648847) (lf 16040648847)) (lf 16577880243)) (node (node (lf 10671497359) (lf 6715425569931664982032) (lf 10671497359) (lf 10671497359)) (node (lf 3154485265) (lf 100067235512366) (lf 3154485265) (lf 3154485265)) (lf 53332287332425) (lf 3408159)) (node (node (lf 47832447000599) (lf 10201169944) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 117661971955796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 843877) (lf 3539297)) (node (node (lf 1288081174635470870) (lf 10470015004) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 97926681115941660810297348) (lf 91268994875406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132506789404841) (lf 107212987940894)))) (node (node (node (node (lf 1597587) (lf 900827139535339566) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 8264925058224903012382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964805) (lf 1228822) (lf 48933166964805) (lf 48933166964805)) (lf 13429734148749317144652)) (node (node (lf 6198790635083801870468) (lf 6420169578360718196752) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044936279962468488) (lf 8855446054063609479208) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102762089264516544363790356) (lf 130855037943876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135805122822326)) (node (node (lf 9731948684) (lf 117657408552976) (lf 9731948684) (lf 9731948684)) (node (lf 8929043885775664726162) (lf 109963242962996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1558297154291384394) (lf 3359031)) (node (node (lf 7895918115861830975622) (lf 7895918118056491204636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 833265998702641304) (lf 91268592222216) (lf 833265998702641304) (lf 833265998702641304)) (lf 8929278100447367282850) (lf 3416479))) (node (node (node (lf 13221568645) (lf 107214464335924) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 900806795349000222) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 118758396592166) (lf 128106595147913) (lf 128106595147913)) (lf 16175194343)) (node (node (lf 24740957921293) (lf 8855148803294062952464) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238057828838834188) (lf 7896026213243641315372) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9003002017000365523092) (lf 130857722298476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105569)) (node (node (lf 83418980840614172431630340) (lf 86871619387416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 828761849185206420) (lf 12214435894) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101304989) (lf 3293511)) (node (node (lf 101715094462613) (lf 8855220867485170778140) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341871) (lf 8560117987306438590472) (lf 8523341871) (lf 8523341871)) (lf 16443547845) (lf 89619862372368))) (node (node (node (lf 4765048839) (lf 8456339523) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174565) (lf 1008893186406088734) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 1933420) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011731837160)) (node (node (lf 774704907278172292) (lf 8855211853688846254096) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 96218744414351) (lf 123156845821996) (lf 96218744414351) (lf 96218744414351)) (lf 135804250415255) (lf 3457297)) (node (node (lf 117110136283269) (lf 783709906502271000) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669491) (lf 131954818023496) (lf 135802102669491) (lf 135802102669491)) (lf 12987084341976450695256) (lf 3424599)) (node (node (lf 1279072875734867988) (lf 10469605404) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 614467) (lf 9445471633052583362572) (lf 614467) (lf 614467)) (lf 15638257831) (lf 1008892084880957468))) (node (node (node (lf 79791760605864921497911300) (lf 16107044931) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046897705) (lf 819747496258879528) (lf 7046897705) (lf 7046897705)) (node (lf 130855441318030) (lf 9445705833427346587684) (lf 130855441318030) (lf 130855441318030)) (lf 16443662549)) (node (node (lf 11745222795) (lf 8855247882485865283600) (lf 11745222795) (lf 11745222795)) (node (lf 7583686673) (lf 1080959575597350958) (lf 7583686673) (lf 7583686673)) (lf 119311441764553) (lf 3522847)) (node (node (lf 84023517546404981246148614) (lf 954846692342661144) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 1080980467258097748) (lf 1515577) (lf 1515577)) (lf 942147) (lf 3342691)) (node (node (lf 122056462221454) (lf 92369580261406) (lf 122056462221454) (lf 122056462221454)) (node (lf 8412670170696942895236) (lf 9076536752677232869390) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132506789159081) (lf 1008898686447255592))))))
set_option maxRecDepth 524288 in
private def p24034 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12026d8c0ab01d517c613485f09a971484292847c99c716ec6d846f18792338a171c6f1074a1dd43964257851601941088d4b0bca0b8417182568e1b1cc4386425784ae371e1ad83ac8be3082416b86510be133163078cc4871309b41c44dc58a5613aa1b3c21106ce17a41294da5842236923a9c79f0ea535966c9869887ef0f6c1fb4241841209021b8c06f04220dc46b24cff842233fa6e1c027036202026e0c0ff004136461048d9099ff0d9467f4dbf816614b26d2c5e91b4936f616283ac9b771cd4040478d838a1e323bfc70d0b021cc43bf478b80e21e2a254c4a90a5911d623a852c82ff01740bf469384d6014c2ea86929a6f152469b448389ee25f223fc47f0a52120a310c2bd0b52118431046398bae017c10482d70c710c36104830c8f1b00ec05246398c1608fc31c870d0e621e32392c7a30e4a0e922b5c5530ad536e633886989b6f071c01d80a08f2f084467f46939ab219b434987970e1913062598510897b12f429184c087ff0f8c1ff4db58a8607a26d9c5db0c051c4e295852909c10c3611f830d0e0f1c4c3834db187c601141fe4daf867612cc3444dad86620eb26acc2091ab1188630586209b5719dc34d478b8bba0f9421d878a8e7f1244272435d86ba0eb236ac3dd06a61b546cc870b8e161cfa695c3e50bb610ec695479d8a7a15b23cbc7310f2d1de63ce87790b0136a610882569b4f08240298d598baa35626d2c36704ad368e1ed802b07ed368605e81229b3f175c02a4d9d81f204826cdc6eb0ded1e6e15883ac8e6b1e6c39a4d998412175c1204d2f8bbe34ba371c76d0ac10e261a5832307121b8a6cbc4b30676059a385c7690e1536562f08cf51b27165432444d389b2134c29647818be635043c04d9185ae08fa6a2c3db0b5612541fb44e987ca10e46a244e789ce149c2744d8f891613926c6c511081a143266cc3e319b11b562e984c908110dee3b486d486f30de41d3837a9b1700e408b869e9b1316cc30246e384121b8a36dc7950db51e2e26e841a8e130024002819c833f00140cf46e38b960174120417f841204940d5834b048205fc384878b0dc5361e2a483c10d62361666681f69b07155420684e099ff01cc67f41a38aa615c20d0c1a3002206826c0cd811b0630dc13b8c489b0709ec1418c309b032e9c5d08279173935fe1078043045935f609481608e231e3c3884d7b890611ec05b81089af3170c11a43638c1e192207ec0fd00410d7e1b1835f075909661e583cd04b135de1e483729aeb04a40cf4d738b0635c62c286489adf04a40b34d6d82ba0d0a6b5c0af021135a62aa852c8d3f02bc06d469d8d3a163c34f4d5d829235726b3c2111acb17a412c4d63878a34223d5c5210a4a11ea2bac3a907ad15ce2ba85210ae51cbe3d583a50e661cba6b0c3570f4f1e9c390c7990e41357e1f185bf0802150c25a81ea9abb150c0f54d03879a340a6adc0af01b11e463ce87908e7b084c155802080ab015439e4d59869a09026abc3c507a1355607981209aa7004c2cf44078bae0f742034d5186260eb26a7c2110bca167a6a6ccd50da1352e14585e500ca09526a4c06101691e6e3ce86d28be317c411f8cd50f011c4e3cd87128e7b0f74203807f0e7a1e6c3684d4785520ba23aac7990ea9351601f83fe9a87176430143f587b60fd26a0c79b0e7934fe69f8c4104ba30da69fc27504d230ba10ec207043934f603180a09a7709f44464d39842217942cf801504ad15b62a9856c8e4719cc296438987121c1c3cd8722816b0aa405a8108821f2f640878bf899b71a1c35340e18252058a06ec0dd000e0382362c3cb19b5145e1dc817303ed11b6341867f0b3d119e233851708d905ae26786cb0df1059635386a90ce216e42cf40a982ca00240b540a78152001405346c380061b143614d378aca34d63598d338f421daa698c1bb0ede1b9e3cc86e69a5f08441b2828d04ad34b6259850c9a57136c20d42df816a0b7c0844d2986360eb2693c31306e9349602481669a4733244ef80c3136d34862dd83fa9a3f170c02583fc8e731da439c47038f3a1c0a4b5c49712d5347609583ac9a1f030406189b48eef088c01046cf8dfe159436787768deb343c37a4d1b8c660bba68cc76b0ac9345e2de86309a2b084412c4d13825a0672688c1290339343e3d1876a9a1b056c0a480209a1705140aa80209a130aa417745698a8615a2683c37f07a5341623b8c569a07156408382028e6f08442f582588dc3264c1ce8aa8827f04fc39b878b0dc11e1e3ca87869a031e7439a4cff8bd6095a3adc7a30eb51d86375876c8ebf1dd43b046cb8d961d7a382c7390ed21c1267ec71b0f321bb267dc54503d933e615482ea99ef176c30046098b061a6a303c6070b06182267ac5e10d3533ce1ce83d099e30e641e84cef842608541d64ced85520b32375c79f0dd533ae11082c88e331e7c38c4ce987ce0fa42964ce7890e133a672c32f19c1338e1898ce185520eb266fc133036d33760a781ea99b706241004cd98b7e0ffa66bc70119ab1e6c3834cd382520082668c48b0975333e3d186f4999b1ea437ec7750df91e863d187a099970e5c1e846cd8d9a1bc25f5cbeb0c9e2fb2664ccc9159e03044704cc9817e032448c4cc78b2a16142a281eb0ad21aac0a786888ad305440f54567813a075a289c5690a26159a662c45b08f5) (q (ReplayFast.packedGroup 6 0x3b6e0c9819700413b662a485350e513b5e27384eb0916144276ac48b09fe12e2769c33d1d393b4615782ee9d9f18a4311859e9d9b1a04342859e9d970f2c2ab819904013b262c785830d113b1e29a8eae83130f2c0c481fc9d8b155c0c581fe9d87155c0c582009d8314d47578ebf8ec2158a75ec5351d5e3aee3b085649d7314ac29484e49d6f07e475ac6f50ac53ace3d08ccf07823a1c0fc863301c612126e2c5551b8a1212758c48b0aaa103427f8d8309c6361e345816d1b0d3abe1d980bf03c13ab664d8bcd084632a2755c58f0b22164c3448d5d00413aa6079841908fd092612483789d4f021409044f1890e13c42504ea58a8a1aa2751c54503d53a8604b81229d3f01b42754e9d8b8208d274dc54519b90bc61ca824905310bb617883a905d93a6607c864305dd3a5e12183788b9317241754e95831e075237dc74b0df53a4e2f482528263050424881309d230f146794e8f80d60942746c53d03453a2e3cb847e9d1318dc743c3c10aa21aca742c5df0ec90ca638d83289d07117405d4e81829e079a73fc3c519e139f62dc8e079c0e18c26c9c58f1b2539ee122824d073d39e633b8e089cef14f435f81a28f4f1e9c35a4e7586221cba68dc0e31a3539ce03782509ce316f41174e6f8a7e068a736c4690a36157a735c6bd07b139a61178e678b8216f435542b787460adc1944e658266127a72dc6330d6518ae22e8e5a8c4b18ac312859e9bab0f0c6ea44cf8ebe133a731c39107a139861108315067d394606a81e70282053404180970e7a394272ec0d31cb9397e31b86b29cbb03340104e5b81de02ea72cc2210531395e189834287ff16ec1ff4e558e421be2729c5e504a5123618c848d02611d6637987589ca303540f382cd059205347264e4f859239362de82329c970e7404481d49c9308847228e478d420b2a722c2210681390e24584e29c83035467d456d882e167a281c5030ad938fe0ab83429c7b01ac01046c18a7e1b0271dc62d0d5138e607c8d628d831b040d14e3787821ac466681f89c6b1c8c3444e338d222e22718c13703bd38be1a283ab059538b61d482ca9c5705740f54e29878a0f5a253c4a70a59389e29f81ea9c4b1a443584e2386221c92710c3af0a6e032470fc13d03c538761ce83d88ebf1d7c3d44e1b8b8208ba70cc0d503d9385e1e1838b07a13856023822c9c2705b434583769c23090c1744e0f8b6e08ba706c3c307260f52017c5af005d382e2db803d046101f6027811100f90796020816903ca14b2669c06919a53826095831e85cb01ac1724dbb805606cc3c2cdbb1a8917ce2db86028b57126c2d544ad80d612b22e5c7250e2e0caa1bdc37b0f0a172c2f94e078b2a1a22702c027085a379219bc047066d380e2ab82029c0300141194dff8cea0c7a6fec06f06ca36a26fdc0470b820cf41194df98eba132a2d3c5a7005d170e2e1804b080137de15983ac9beb00ac04045858b2a161434444d5850a33fa268c4d509a214b23c7c0490f1d1bc614486f087fb16d41fe447588e211d26c8c5d11b210cde14985b7066e08ca6f9c5b30c0137c61898376825304a41004def8bba10ec30243fd886e0ff22f5c5eb04a9070e0e18d3c805f00bc15c821c9bdb17041194deb8a4213926f4c5b7087e17743024cd182ae33426f3c185026135a62458d689bcb125c1fb440984ea10ac382427f84fe102236dc5d90db51c162d7821d0e0a0fda378c5df0b6e36a412a82330de208c26f1c5c3046537861e883a90599377e2e182309bbb00f41164ddb8bae017c16b84069bb3247c4908dd789de246a172c2e50ecf179468a44ad85ca1d9a254c4ad095137561c983d09ba70b1430980b09ba30f0c1e9470f857e1c443874dcf8ac61ca43b64d998bd209526cbc4f5123d359625a8400816302c41594cd9878e0f5a3d1c98f09ea2e223cfc5d90b62195c30145ab8b560fda3ccc2d5047d000e00180ea8f2b0f2c0fe46db8cb61802132c26518f609a463940038db6000a3c7c4b519b11df62ac81fe8ed3178c20d405b80b61da2203c27f080d1dee2dd83fc8eeb149c295847c8ee7032c0104769880e175c16a827f8e821c3411f426584fe099463b47678bca09523b2c5b10c011d8e2ee841a8be3172c2f8474f8bc23592399c1c91b2d1a4e1a686928c43193c31046d580be1b5210fc207043d08ee104823a88130f74204423f841208fa11ec2090479102e1ee840a8dff1ccc37f46f38e661bca3a6c7750ee51cc63ba874c8dbb1cc436e46d78e621b5a364c7690d911d2e3c7874a8e871e3c3a146df8f1e1b7a38dc7990e351ca63cf87288d8f1e7c36347478f3e1d1a395c7a30e551c7e3d1871e854f1e5415345818efa1602396c77b0b01147e3b3851e8e571d8c28f47298eca147a244c74f09110e9639683a48e4f1ca41d2470f8e560e92363c72707490a9e38782a680071b1c00146c98d92000a6bcc05f1b31096610882589a5f083c6bc440780be101a690c3e31a410b7e03582de8567084c159425584220952129c21104a508d610782348467083c119422f841e08ba118c20f04610946108825088030f8c200441b87ca106a18fc215063d08b6107822c87fb0f8c1fe43fb87c60fea68fc06f1a5d1cde03987368f030f8c68f45c987560ea41ba44058b4a17241ee87810809373624584e09b9706040104dc98a4a) (ReplayFast.packedGroup 6 0x17a434d4fa38d9a1ea2624c22915bd2ece1de83bf14bd09e65d98bab04f22ee261dcfa3174230ec1378c4895630c045584f65819e3d940104fcf86763a8a0b5c4870a9e05aa7a5c5391e953f366b580051ab53e0e2a28ea306761aaa7a5c13903bd38b6030806505d134e63238da905d108a6114839707a20e5c1d383a91c920f62670c6bd0c5a38b41e9422995423f3c7c183c505523d0c313862f1c521af41c58ce1065e0c5c1148d431a7234fa114cfcf1f060f141548ce51c521af41c5839902160bac6b1822900d63f147a58fcc9f072a847c18fd49b7b15147998ea506760ccc6de81ee865f0cbc1614f839e2e3f3c1d483cf1f0618b47ea4f839f061a927e7cd571f9d08a615485df1ea6350c3cf822905953f7e1e383d49fbb17943244fdb8d0a18bc3524fd99eb619227d0c5db1f421a6a7ebc0c103b93f5617d8307161d3f4e2948fd1819e02ea312c40f08fd185e31286170b3d3f3e55082fb162136161e085511b0a3a1a088cba302222fe27e6cba719c209d41978b9c9f9710845e24ccd87823332161c2c307593f2606c82c89f8f0804034820282b3056406b81e69f8b00e404f4fc381fa07f27e0c5210a4a12127dfc06303393ef605a8d6b05993eee2068fb98aaa11ea7dbc03901413de62aa8f789f6b17a403582549f671e947124fb180c23eb404f4faf80c2028c7d6c00702113eae1a98c3a9f53153c1e08e2502fa36127d3c3bd1f313e967d2827704d630ba7d2cb9f04be2e727d1cfa304da09ac5d34fa398820a0c5cf4fa18b0e180a7cfc03905913e7634586b4999b0aa41748cf901c618cc6668ef69f3701946d44d6780ca359a3b3c0650ecd3e6631b8f4d199b33347434f9781ae0b227cac17306ad3e4e0b682009f232d7427d8b7a9e7f150c79f4f859ca63e127c7c5510a2d3e361b38e530e6e09447478f8b80de37127c4c77509c53e1e749873704a201bc2734f858e6e3a3c23f4f8386720b2a7c0c68b1e453dfe07e82029efb08841674f7b8562185a7bccf5509c53dde206844a9eeb33a40b2423f93de3c2c5b6405d80ba08fa7b9c40d08fd3dc63cb84e69edf063c20a84e69c273c8c70981f69ebb1bdc0f94d1b9d0e346c77b4f4d8aa23d326e5c1871b95040e7ae8b0e81fb040c07e4f6d877a07e26e0c1051b813dae18a8ce09ed314140ea410189da075207dc10101f53d9e1138153068d3d9614d806505413cf607483bd1e793d8e1138d5a828f051c0ac80209ec33b6c1004f5f8c1e0b2a7aec0e914b53d6e15683ac9eb30a8c1d64981930205f449d4f5787560d0207dc0fb0041259e4b38b4302ea28ca438c3410686011c118486f90de21c42cf461788b6185a77dcccf03f10d1677d83449eab14ac23d4f5385d63d4c1774da580d636927a9c06b1b513d460f681eb00821a7a7a7c31707593d3607481f89de30f9c7784f4b80f2262a7a4c04508013d1e032825099cb0aa467282c89e8b089c1674f4385963d0619783ac9e7f05740f74f278a863c9a79ec54f03f13cee3758f0a9e730f2c1d64f3782fa153c0fb463d8c7a0baa78fc63b0c7e167a775c5550901394615482ca8c7b18f4320859e92d73c7c7284409885a25aa03ec05300f902060298080856f0ebc15b4037806e102272fc5bf07f5339e1df8e5e85e3151c673421f8b5a087a044c08905e13a9e0788ea69c6f153c7754e318aa238da6f2c3b11c611c1601b87048f3300d46f2405980b21e62244c3e109110a9e10582a6871306ac1c44f3587663b9a791c5511e4538961dd8e249e0317847804ee98b823ba22d5c0350b5538ae2a18e2a840b15641024f098b7a3c22783c3351e0d35962df8d649bbf012c6ef4f338a8a1a9a705c2951c1534be0258d2e9e630f0466787a11e613b0e1e38ec29e63154479181f70d1605b42724f2f848e33e2796c5330ac93b9e29d8ee69e571e0467182c89e5307b476e80da9e4f07ac0f680af1a193c960ad81ee9e470f04358415782ae1a1c1a14d77848635da712c54d1c493c8629c8eae869f154466787a103ee0d3c3584f0b8a763c2a102c3cd020e081278fc0d51d013c762a385350ac505ae0b581f69e37153c0ba81f69e33152c35c85651a6e1dac3198ccf1ac6038c0fc4f178d7a0f5a78ac5591e2703dc1014f118ac63c3e69986b099cf13bc6734e118792384271ec2eb05de02bc71e4f0d80d6359a785c0c103c13c2602182c70469096612c82009e0f04ac6ff4d6580923592192c17502ee28da10fc325043d16be1ce8298880f017c203421d806e16bc10e4d53802a354a203c5d7080d3c1632b864892d706c44b54f039e06224409c88a09e0704f409d88889e03183c32c86489df7010c77d4ed38b623b4a77fc5ed12453bf60de809e9df716f416382309a9b1a841a2423b8e6a370a03ec26705aa06b41a5807d1a9a08ea77cccd704393bde2a881f88bd701cc2f54ef5999222b2779c651109d3bc61f2847a9da719743014d9f84ce367a11fccd7047d353e0238ed28f13032446947398a02106a2f8c05f0be1169e13a85a68e2b183c6a7408184d606cc04043f58f121ce41fa47038e061c5275bc54b1d6d3bbe2ef82549ddb026c2ff844c9dd705d40fa4cdb8a82336a774c339045d3b9e06481e09dcb13dc48846158c2a14b2771c21304220ba2770c543016e14b276fc5351c613b7667d80411d45))) (q (ReplayFast.packedGroup 6 0xe748418f13171e420471485451e663a9472085b915c218c458881a112ce183c31b8c22a1030e741bf9085210e262c18890811f1d421e7898a5ca10b0e445a64f138ab20f1c789508382062482840c6f70dd61c644f783b1026e3794195852f0cf61a9a1aace551f1d07ce667871f0e4a07cc16d8354a0ff1ba46f2507d86222cb283dcd7f1c2a079a83cc3ad06b60ba24c0c15103dd259e4c089669eeb15147ba472187721c8283bc54303d941d61c88397063d3eb60308fad01413fae2de823494a741bc7f5498194a626027cbc2231f2d0dbe06b814d03cd04b61b7812ca0e737b411985bd0d4941c601e809ea0df005c0088108825b04b4836c677063d3fc62a086a89c3f0ec429c8e1e9fdb08645504f938ab23e4a7cac18f00c207527b0c5571ec13d3634580e30c663ae675c8eea9e4b150c06b8f249e630efc7cc8a5c9ce301bc689410382062e3a703c1ef1bf60b2235ac3bb0d69040e081830715412b862dc8ae09bff086461c4d7798722dae70d8e710d492c3e05e8cfa836b0eec2a88173036a07da570cadd1c0d1dfe2ca86308207096c081423d8aaa3cc2104c2090efe08f23cdc41900e918f6247852c840b150c6b44103840a040a278c13b09e108161148b2f040a414c66c8f331d4a16e43168bb30f3640dc1bf83c514ba2d2c5a6863d13151c8637c8721161d18f60b9831119de2b7c5c98877075e3e3c37b86f90d8e1c841518355075a08dc33a863c8f3708a45978a5d16d61e6c5704bb3873a39aa570cae105ee2c4a3cdc3111aee1e6c37b8adf165a2c425b5cac105ee2bca5a5c3b907822d3a596c2a5075e1b1a587c31107063e5250fc5830b7a3fb23cdcd771e9a287a081ccd9040a3a9479982290206189c82982b10b720f141548cef16d60eb433a859f048e403467c42b1961e2e3a081cf331d4a15148298103078a08a408585b90c62183c158879b05de3c1c6ff81ef00121a7a081d0531726040c587c2ff16212b766b4845b0c61296e1c1832a820708a45968b4b062208a456e8b0f02062cb452d83af054a2ecc7f88ef6a0d73a8c76e816696d72dac1d650698b7e1a22833c06b1ad5419600c801302110d5e1c183569c470edc7115063876e0c441715061876204dc81e8de4840b08145c9505b8cf2124418f4dc98c5a40d43524205840a2a823d3c5211b910d661dd87a706b140ae8158b4ca0970c741d64b6b8b36007c18f423f802e0362102d05b16d608144f78e290d6e0f141148b2f05520ec452e8e110dd208fa708cccf0f42346a102c9ef04522cbc1d8823f16d6416c1e282a9075a384418786e91d22412c1d883c5169a0eec1024e118552041c708505b972627bc588905b04522ecc8308b2f1e9a1bdc37583b1047d418682d8a5c9cc70f0c73146b58a9a1ad282fc5410916140423a84e2a0bb083c108829aa0b72c4466c86bd20b30bfc5c7505580720362807c3c719e53f860bb8d609eb33d64392437786320dda5b5cb6b15bd1c9e0ba81b685e7333c3d08ef71d0e038c179432986521c9a773c5ff0cd1153e2a78b8685e718cc1794b6b93de2dac5504b918cf61aaa5b5c3b320aa1af435b8fe1078a340c1828a5b16d62e4477385c9201e1ba282bc6710d3541567148fe0a0a70f0c1c883d29fc33f8456f50518ce23b2434d504f878e3c5a826c31105c63b9a6bbcfe515e60eec58945c9878a0e442e486b707a517261e48243072235dc37e87a91e463a1c34586330b9135de1c883c10aa23bdc0fb80e302da38441d58d76a07719dc81d42058e3e1c941518205020e05b4174823706a935861dd86911ac23892825c98b20930e0c5a650458b7a41121b5c36b05d1411e18c83aca08b00f411950438b6e0b3a820c3b10a7204f40ef4d1b8782346a79bc3b91e6d40fe37581de9bc7012c6f1503d8dda1c6c193503b80120c7a81cc2a30e4940de1e283d2a06b0b341659033808637b2818c01900160362817cb9320571a445c250039f1e31266cd8f3484533124114902d20560e5c801502d878a3c5a815cd57189140a600281628b833fbc35540e181c21702813c343008e0d02812cff11f1d408e007800501b5408680286e8a03f15441e081f6a03b1a1c2a086aa869f0f041a74ef787823bda80dc5f5081e113280cc5c1007a0cfa7c8cf91131534f63848d3ca02f10347c4c5551f11294e0bb817314a5405631980e305d93a2e74582eca027084c10882eaa023116c6b44e559caa0d522e0c33f0b8208c2807cb4b1722401452d46b58d221ad2806c6450c8e167a7aec6c71eb940163d090050c663a1a802c3b9199e1e8477b900501c61c9415182eea0173f541765009820e0814803cd3900de0ba2802c3bb0aa23c8c1a881f6a007400c5358305153d400e180830715b934e669c82eea00311747944fcf9f9e3cca7ffc6190d493ff62ff86669ff71bac7574ff9891612fc25d84ff19c53fde248852c9eff15646748f7e9adb1a1c6b64ff58b7a0d022b6c6f90dce06da240c48108fe116c2b64a1f943e2c4c4ac8f8f15e5384e2a883c1199e1e8470945c1867e17041a14ff38d1613aa79cc3131e713fc637e83a49fdf0d042de8870836b1be437381b489f713ec1f6849d0a3a118a7f6c29b0542019468a4feb80d206727f4c3c704053f9e2f5847e9fcb0edc1df8b4e9fc715643624c4998923f8617b8b109fab) (q (ReplayFast.packedGroup 6 0x21ae2b087611dbd1bd637a856090830ef486848358a6a14cc3ee481f8f9613d443545cb8d7a3ccc33d8ea50c5a15142c4859b00363a8c7148f2902663c5c1ec83b507860dfc7e78daf043a4354405881f108220d41d782a50622172a86acda30cba0e7a85ec545217a3a92865c62d0d4942f63168f288eb341043ac84a09c0715046e8c6bd1c75369e3168e509af31af466d4d59872e0f626a3c38b1ba134ce2a084be8317155c0c54cb78132075a65ac541097132ce2a28ce899470c4c1c5834286e70c4c1c583c306e5326679a8c938ec2144a641c0e303e92f2e09c90da8e0734cc2af465d87ca0f8c6d3465b852a08ca31cc21d10a5107e43b84fd0f950c261e38e02805f0ae4184802e861b0f146a3421d843a0c341f2841f18ad0c361f18c4e843b2f2c1f190cb04b6435464c828f043a320c381830d0c96326432d865d196a18e4651430da1962f2c1f190d519320a5c1ec421d87c6435464c841d0b22162430090d5043a32cc5e590cb07c632641478c850bae017c14a8c3304b6003400d864b0cae32d416b830b061a0ad415c810b01b62f9a10ed0d51796432c1f18c99051e321402f829719260a54619825b0b22166c10e870119aa35e46ac83490d3632da10ec2bb04393bf629081ea8e071c0c77e8c688e0743541f190bc86131c0c18450d587ca3162865c3e518b210742c885890c0a0f8c64c50bd8842314264ccc99084232c260bc59121952f2e60b8bca994f314462c842317492f2e5e583e507c632642118ca6a067152c1dc90bc9de3154c7784fcb8842317277ec41d1ddb16442c48600982f305c1f283e31be938fe2178fca9beb2f0420f8bc4982f10b460b4dc781822f626d3c0990895368e1f283e31dd9314e1f283e70ab203dc23e4c1787ca0f8c3c6c427192901fe2d2842f00fe368a1b0c3611b8d16ae307861305dd126e2c1858d0c610c8e032878c827f126c2d58323027d303661a8273174912663438e3e892f125c6068495182d125e24c849718a52a3e29e90d4951713fc2e1473580c63bf203fc73500fd09ae1358da694e32a3c545863714e1182e2178df484130b5c305820899af175c12e805919ae08721b5c3ab06d51c1e31b8d368c4305cc28b83830ad90fde01585a907ed0fd619c90328617017c16b8d910e0e0c2a03fc05304ce01fa018c46100620fd43104d419a82102a4c4c54b0d7215946998f2292db25ec4c484f712d93c3e2a48f0ea053004481450dd87520f4a86dc1dd21b31d842b04f61878e3d8286bc173077209da86ac6bf0d4d434e6cd81f6a1a337946cd8f1a9fc30c447f050cf8d7e0f5a71fc313071e38fa866c21918651cbe152872f19cd3f5e1d881de83f70f040fd4f7b877e3ad2700c25304a2160c700421f8a763f5a019c033043d3b7e1d88ede8c8b19147bd5013805230ca78cc3c11e313aae2c18eaa9c7b404c71e4eb38aa23aca865c5890c0943262a48a649a6b0b047a04c8f877e1faa543c5491a6a158a4a0c94109fa13e45434941928613dc4a04c05929a13d456c4c01991e300416b8c04a18f0ecc0f050c58a92152c50050c3801e001406f4c77828631da7aac5db1ea943062a4854b0a8e296285fc0e90ba135d62a4854b118501be0378d74890b15542424f6d81d23db284bc55509c5149e2939096a17b09e42b250bb8eda159285cc993216f13f45b04a97919213e44464a918a6614c45484a89952e2a1c2778a88952f13dc2798a968c2f167c15686168837160c20d50b58766077a850d0a10f513c3e7878564976b09741398bb4a153083c8544f6385963d8c16650b38a8a1aaa858c51118f6316a1c4cc5d18c6307c61e8389182131ee63d8910914f14d429988a6a15f313c2118704a15b18b480e50ab8a921592854c213059531de2488c76922b14cc29889149eab3d5427550958b4a17c2486cee518f624327d2c55b0a22316a34fccfb1dba1a7a7a4c3c3078a1cda4ecc5350a6614c44ec4f11971a13bc5c04eb58a923c426f3c16d04ed09662f4837104b12efe1078bbe9b2f238444e8f3511753236060899698fb152c36781f498f713f444c4c77862a379a63ad09509ea13f45ad4c31800e001408444ab9b2e2262253c4ab094d2e867d28ba104e630c2639c0df023d2efe1088298976f1bac79a4bad994e32c42148bca84f716ec7a4410d97f22f640868ba284f31bd40fb42778a963ad40fb42639176032444e425f84be2eb413b826304f609e25d6c25f050609b413c4277975a09bc639425f976e2efc12f827704f12efe6408261177d2ede63d8c7704d62ec25d7cc7d175e098c13d8bb6975f2ebc1378c7498fb31f45e782611919429e4a284fd15194296849898509de25f2089cbd902262e8a851c4f909fa2d620c5c18b0a0a138a621c2d905aa310a850c74d0ac9427e772891a991f0b6416a8c8ea13b24fc27c8a4ea137295c2778a4ea133159437a81f88ba30ef475b417f8ba205fa84bc52b090942564c284f312dd424e27a84f916ed42461f68bc2a11f151c2654d1b8f42333c15483c91a3542366cd8f3683e70ef40f9508b8b3616243445089812e0482843c3cb1e2942162dc8630a1030b340238e4c92cf2e3c4b38e2905fa2c4281ec3c307ad35c62a0846d0d4d259e4b38aa0984704f481e904086ab0f040b9835495c3350c2ec8d7092cf2cbc5c983d90722) (ReplayFast.packedGroup 6 0x34686473d801a3972397c00d12d51c1e006873c88db00342364165801a05922cfc00d0b3d008600680208e03011c378465b807a196a11dc23b1c0919766fa842d0f1919562588d24806700cc6a087008c9b0d4c5a345f18076018c0de80a08baf04e40ee45a3801a0b3416580af0eed165e20b8dc4867f0eac19f4485801a03443b943e784f641a435543e5801a16f438a419f8012067a140c281174e099c6204281850209a45cf42bd81c63bea0c4c16d1b89036e07a818880631d543a4401f8d160bc200dc2d9150d00562a4870319cd003606d800d0b4620ec43b801f057a165c01885d70aca1dac66787a107ca005423083e7090a310c00d8832890b3bdc0fc83bd10650f9e3fb8ce70fd50f9600685a31c8217c401880db107621dc15e85d70aca1dac3d085970b46003400f83e50fee339c71c87ea87cb00c406d883b10ee0af42eb85650ed61e846678597003e0f941f386550c9a0ef467381f703f21f3c0ba80e3090a21b232ac03101b620ec43b82bd0bae15943b686eb0ed6333c2cb800d1e321f3c28b8edf1096385c41f464d999e0f941f388330f8a0f047598f1b0aaa208a2f8c03101b620ec43b82bd0bae15943b587a10b2e00343f387d319ce3c643eb40db8b46003441d88770a5e14d42998e190fb900c641d887701b600c22d1c7bd01b620ec43b80310b45172e3b585128b470af406d800d107621dc44087f5110e21741e08f990a663c64416459781b62202287c6b90a1d0a3e1e1828e8b230e2c69345898a92339a287c3bf0e0d0056006801f0b2200541e282a91d2233a47a940158b2200546ea8d1488c30f1467c43e981aa0b221f1c17320650af600f83e507ce156423d40db801a007c31680da857704cc0ef42b987663d2a147c38b1be109d61e08f1a84e33fec3b6426584ca09c413a825d190108c61df872e843b384468c403191021ae4443401b803e1524673882d01f20bb2006c01b18be165c2c486311cd620ec018800d10a608741ce90df0a1e15541f44031801a305c2cb85890062211c31840318036003400f83e507c632ac65f8c9d197210844238ef2803700c4006801f0c3208c47e5801a84631af432f40318c32007c01880db8d7a1992018c00d1dd9006e405884d0c3a213a006c5970b120f9400683e3003610742e58631051e113415c8c3304620a1c12d809b01b60aec15e8461193600c45f442bd803e2fb415e865c88c3168c006801b01b60f943268859101e1ee40618be50be22f8215dc01f07ca0f8c6558cbf193a32e484a8c8685730f941f1828f0b96007c006801b0572195464d8cbb0576203c40d880d0c6e11844048be908fe03e406d46558572172c32a465d803e0f8c64f800d003620343fc84610136036c5f646558576195440742b98b2e16242e5863118bd0a3e2e5828f07c60f942258e0b1866165c2c48631003e1644006801b0c06026c06d888117d60ae440b428f851e111c006801b01b6172c67d800d0036036c2cb85890c62007c08987b50f621eb43dc80c917d50a3e2e5883b003e0f9c32e85451f760a3a32ec00d0036037c43045cb900a211c00685891b4608c4619883b10ee172c00d80df10c2197442e88170fc643543e580c91af2219c5f34805908e17fc40b87bd06022012018c5a90061219e27c8866976b02640914861888e048a423c01f0d7a199a41dc01f1de120d65da8c328d77071c0f5447984e6097413a8bb8883f1adc746401f883e21dc00f86bb083e3a3443b441f883e007c00a800d003611e443080d9205a042408787bc88f30f1c78b801e883f314c00f88870a9211e464988350d6e156c1f283e30b961f2c3f187f5107613b420f84f910a6219c22485410cae1aa241dc56110d61dac41d8ccf1a8e145c4234c93803e323e35e8c6690c3172c00f4479803e11e40718835191e1adc006801b1796047c2e58c92906b172c41a447997f2007c23c90e51966323c35b8d330dee1bac3f1885d1e6a2f2c4304d33910e314c77b87f4991f314c00f8643110e152431990a11d0e323c3594cb388f232ca674c3931aad324e7f880de98e7059c0f74bcb87320f62430cff1102d207e1dd8d368fdb324c76f47c181821ebe27c8bca8b370e647ef42e79e6612cc751427f8d720f0454342578132048200fc5970b220b9c00f864908f209fc090830d04ae355a13fc2e70aa609fc2908555003e0a3c23c800d003631ca147c5970b12390475186310d56422c696401f8b22165c32482e70a42154c43b879d08f2007c2cd801b051e3a8c79482a9078a355c83c83ad1b5a0c7a3cec6b71c510b9e2c885970c920f941f3847d19660b9c07c8ce90a7a21dc14786b707ad0fa61f383e307d212a42538d328c733aec79a45d78a92152c3fb427f8b2e1644324863905a209fa147c01b001a03642cb85910c92340c319828f0fce21846e387c0851f20d42a48d370aca0e841e0876d0f5e1f4c79d87ec84ff316c1f28c570f3a21dc10e85910b120f8c225844921d2180c40f825b051e130c61e85d700be09fa874c5910b120f941f18449013a180a873c53510d53f2e1f283e3189e3f2c62b4db39b6634fa872c52f19d1436686c904082d705f40b550e388522f02870c74b0ee1422e66e85692115437e20e851104392ede5db876c9fe3432c3168ff12115436e0618bdca1ab201441d8219102d)))) (q (q (ReplayFast.packedGroup 6 0x311c6318027067a353c01a8c4f01020f6c015843b0f1612cc6f98c1f0d1201f41a5866b0ce218b45fc8c6518be11dc2ea85a90412318201ac4370f1d009e0258c11189e00d4000825b052a0a2414980ab174630f46238c63010210ec3c58c1f00fa2fe403684770ec63184261817e800337a45d185b71bde316c0008337182206c4013807300da01c461e81110242073c133888c804f37a45d18001066e304401385b71bde316c0d8804b189e020425e8497085a318c6a2873b0dae04fc1338c3d0de233fc02181cf0246044c44b413f98b62e8c60881b11286370c0e7805309aa30f2000c5b71bd22e8c6f78c5b188e09f40d9820f0096313c040842d0056318c39a800100a604fc61e87011821083e0368071022204840ea888c81570a541448293174630f462380ab08761e2c60f804b189e00ac03e8bf900da34ac3b18c6509861a4a055c29517460a2461e80530526311c12d8c5b0cba012c62740818b6e083c6278c5b01560a541448293174630f4623842d0056020436986d11a0233542d2826b18c2319433885e318be16a41fb87990926304419e8688815737a46fd80ab187a01cc3cb8eef0de20f240218123022608ec1ad8ee9058633b211dcc5b174630440d88c4703ae34ea055cc5b189e37a45d1842d1bf6304402982671b8608ec368857719aa01642d28bf908ee3182001c0570156000a1fecefd04010ce619c8f088097012c1fe47b7867237b23c2c4b104f51cd6015842d0f0919762168dba8cb70f2477183c905520ba4126865b208e1cf232dc3c9055234a440245298a5220aa0d7c501035d175e2a087f48a7314e42eb436b874e0daa30bc3831fc1162635c85888b4b014c2d2459d80761cd22c8c3c30b210c8e145832283f715440fd45998b6e196a2c9c0d70f79162e1e490788ad7155482f44818aaa120229fc7cb0c2d140e2d88a1e883f0f34804421587863c5a109caa50d722aa2108c48b09fe202200cc5331529002e00c800a803b14fc28140139dee0b64743400b8b26162c108820f0026002c12d860319de0f3c132400b99de004c35f841f00160f141e183cf0b5e390400e88010ff61f5440387ff0ffa18dc29a881e803b164c2c5905d177e026c3004013842608541d6841f0422083c0098c4504ba30e2009c859083e38a41e185990b2619241088c4518e20b5c009801d0fd220743fd8e1d033a22043e1441f90fa107c35c8882883f107c439400b80161eea00cc62d2151002e0858019001615ac32e85ae8ad71af485e400b80160f14677400b90b2002c08585990b26162c2ce856b104a1fbc3db886f077a1adc40c456b90b2042c2cc85930c92204c42c8cef076a15ac2cc85930c92042c832821101d22fdc16b8bfa8ad720c441386b90ad520ae295846f09c11fc61d88f0a8c171034305456b90fa1fc44418f991055002e35f88371e6614f4005801d1c4e0f64399856a906f20dc109820f059216ba41bc10b206120667cc88789027004c00c810904221fa46218bf89007121c12047cd9dee405474347c78dd23cd23dfc44b052e11220f4c54503d116be67785af078a1efc1cb87c68f7f33bc1e287bf0f8f200c41547bf977e16bc4358cef042a083c1a083c5078e16642c9858b0026006473586490c02218421f810908fd16be67785af078e1fc22d7ccef078a1f1c40c88310f9a0bd440385af05ee1efa3e6ccef078a20c440c82a5107a0ebc1e1884906220ed43e681731026038c7ae4813878a20c41e188490f9a05cc00e8013078e06741088c1d05aa2fca3e3ccef0f8e0f1441547c78f8e33bc1e18813108516be04b85ae902733bc1da8887106d1f1e1088cef0aa21e941da86f703f225ac35b83c310863e3c3e38e1d1007204c17a880292d70ed435986331885221e1888b2d102522060b98c2490ef0b8c710486d854a4132435c39720b9219e2b18761218d21862c9858b0c0637cc1cb809b177d21761348bb08b5f084410785ae90b30f1c677465d8016084c10780191f910f9632e8ca686af05b46b0431b8d220c441ab42ef87920aa417783ad06320c6c1f280cf01ae00820d7c68719a106b606180c1137106ae0d58b9b184e06bc60441ab83562e640d68c1a835706ac0d48bbc90a70bbc38a82e8909f1e5c230484d87722d52425c00f000a0362423c3c7219d20fe2a5853509fa21aa41dc4650a3a127a419c17509ea09da3bec0f70ef920b61e680f503f913ee29b84fa90473e2423f816d0c66361240dc3c51995205e27a8562901f080c7e387b48fcf151c3f3480d89ea3c72405c54b1ed92026206909687cb0aa41f24805855234241f2c2e919da0f9416440ff8552033c07f8e828adb15b40fb4759881a11f2120c539027a1d62014c02904c2014c77c82408f6f040c3db47f98126022c010460b8eea360a2d2c2671b210dee2d2805304de0dec30547f7815e010400647f58d0e3fe480e47eb8bc21aa430781648bc7183c2f1859e8fcf14c42b142798a9609e42b047e3808a09ec20085bf0d5500360068cd28fbb00347b04617801a185a3ebc00d1ae1051e00681468fa700346e547cf801a4032240c00d09011f2e0068f1e8f8b00347e147bd801a3d923dcc00d1b8103f600680fc81f7003407d47b5801a3c9a3d8c00d1c791c5600687148f5b003476d478d801a342a3bbc00d1d9d1dce0068ecc8e93) (q (ReplayFast.packedGroup 6 0x3ec19e8fd304050ff60c0814107f915f61d881e08af315e42be457f93d2267c78c89ec854f0a9c2bf459196160bdc56c45818b262d9a0a4c149018603044d94149959602fc4ed40038292000a2bfc1490e5915f60a485808af705243bc457982921b222a6c1490d850d761e282a906ba355a29bcf6d0a2e2bc228fc45d1fa1142e5a1869d205e319224ec5490aca1db437584b50a1e127225acb271dbe27a224ec9bd1dbe2ba2236c17304f1110650e850f14a901be147806f0b2110e63d08f8087ff3a8c0058cfa87f715146e843e79f9e0f621f0c7210a2d0f7e2868c6c87bb0f1c2ac869f04050f6e865862d1fb61a04144846d0bea197a013c22d1c36009a13dcbb71e5908f6345816d051d07fe04b811c83530fec69085bf0d49052644287630a9206a40a4853507c20f7c76c90ba835305243b1853507be0f8444285490e561d440ff86f3047a216c35b83db1e6a20546e890cb0a8219ec4329041093a20e45e581a8847b22141ff876283ff05243b1853507c20f7c2a4851e8317122c11e41499cee052443a4151878e155c220830882931f840a88149035205440a481ff029210e40a88149110a062c02483db07ba3a8c67d8edd028209ec76280af004201b4626427b8a9213b43f983c10dae197413d816d0f4a1bdc35b8f231d0e3d3477b418b82a20524442854509da0f6c1ee8cfb1d36103425a86b70a161fcc0c5848f07ce3132285c54907821b5c32e816d0f4a3e0427344e98bb612f6251860284f733ec752827b07b6313a25acea507b60f7467d827b189901260248e5f097a07a2251c5b30b6242ca222c419212d05260a88445110a15a43e484fd10a213b475181490fe63ac475183db07ba1adc35c8f331d4a21fc33f84b50366104c626444590d213d422241a983521f22235c0451abd07fe43484ef10c906a627c886482b71ac4359868b0c661b4a0a4c557091605240ad81a91dc2083c0108415094506a62ab848b0a8607fc0f68dbf041d05460a88869110a1d8c3f0844303521fca1ffc6b910fd06a642d85450a920f6c1f083df0a6606a439586b70e8a3a9430c86f108d50126024878f07fe42ca266cd691d5211740bf43cb8916150c1e58687203a057479f8ce3097d12f613d90b2896313fc6c1446583d215147fc90b2888b15a43e444438aae0c241e38cfb1d461106005820087971514245868702ba13fc25d41a987c20f7c2a58dce82a31f843b181a908823a8c2a383db07c204cc0a8843910aa127c1e58750888306a4751813302a233ec05e874910c910fe0c1818d090910e673b84390a6e218a21cc5310a6621521e5c3e107be1caa0fec3cd01f607f20d4c7c9087205d40d487d102ee1f6c1e58f92835310e40ba81a910ca1fcc0bb816d108a1e54751822500da0f6c1ee8c4d0962316221cc4390fc23b7435b8f3307b6357c62744398ec6151c1ee83e1099a1b2c3b785630a66216a21bc17f1b69106e1e384bc835339dc0d487df0836124c21ac5450fc607a40248d65080216ec859441b8926130c73b83db0a1a31420d4c75708ca14c42a68493098615fc1ed83e10af615e42be83dd07be1d7438086ff0ea2127c24e813b0352373c35c86ad0cfa1e4c3c887870f06187c21f841b083a17bc2208435087210dc5e7444188862f1c2208bc88887110c2228cac883739dc1ee850b083632bc5e3803f07fd106e20d8bd317a21da400283fe8837019c20d84e8887f39dc1ed83dd087e142c6528c971786019c3b4443f87b615ec2bc83dd083a17bc3b98c97178610fc65047739cee1432232c4650ead1b8e1e383fc88cb14c42a683db07be1dcc05e84650e8e1b8a3b9c5310a9a158429883db07c20f743b5876d0eb61d4c847849f093a1a44099813b0cf6079c3ed8ca30fb11d5e3ab87e48ec739dc43a475787b60f842a287630a8e14c439a87570ea61d2c3b685630d6e3a9430c885f07b60f7c587846a8ec739dc43d45378a6e215a3a4c3db07c20f7c3a4475d87c20f7c2a6872a8e030f841ee87008e9314dc018c4650062127a2b8c6bf0ae11cf620c80a08adf14f435f856e8dff0f841ee86fe8e77131479147018cba37e21a4c3490e011cd673281ea8e530fe476a47018d3a1a4463246ff8cba1d7426646f1817a07b236bc3e107be147c37f81f68da710343898fba894b103441144a38aae390a1a9c4a30a2a1292014c35300510d1680e868706891b4666787a100251a4e2c9866b8ec21fc232ec3df07c21ca22f1cb5b09ee2dda2d7c141090916a62ed836920ad168e2a4854b14a1167e2b285490a9629922c9c53321550586010816102ce033c83b4117822e3f12005c00b0fed15de00587f88a7f002c2f144d580161faa177c00b05dd12f6005880e892f002c2d1448580161212006c00b0019120600587dc88db002c29f443b80161f5a0a3c00b028d0fde0058f74867b002c3e9433780161f3a14ac00b09010a2600587ca84fb002c3e242738016164a135c00b1efd08ee00587b881fb002c07e40fb801603ea112c00b0f69083e00587ac8413002c3c641b380161dda0d8c00b0ee505fe005874882cb002c39e413f801611b2055c00b02c90206005859e8043002c010407d84e62eea005c00b0b5d01ce2999032809705b47f94035844a3942013cddf008e12f2000c0010b6e177412d829505120a4c0558ba3187a) (ReplayFast.packedGroup 6 0x1147bb47bb94a61eec40345a989221c1c3f04371812a0a442bf820f015e0b22162c7ef18b50b061fd82c0832f15541008193032d0b061e7839707220e743e885451d4633ec0678805091605fc04688091b060dc409683ad05820b1414e85a90d55201e5298808900b3b7475185bb1ade2022400c41d081a376c62b47d1856a316c3f784930a863c946ae81eb03da05843e8906d075a0b1416086ab1866357c82b8c4f0bb600dc62e47d18aaa1f423f7d0a30fdd1f2667687c905951ffe6348269187d08fe11f819c8813316c6278c1108122e8a3fec7f51f5a3f3408947fb80d6018414f47f984460a6a3fbc2a91c9e33b23dcc477109d00f61548e2d014600f47cf45a38b460ff427b87b90a1e28ea3f7c55b0fde0bfc4b647f58222043c4258fb688f301e423c47f38e6e3a3c72982511d263e2a37ac54b0dea202a23cc47910ba2eaa3f7c95509ee25423c7c6150c9109867bb8c5b187a2e8c6198261128114a62aa82950a523fdc3c7847c8fd741bc61881668fd30b342de82c88fcb122c2dd44e58aaa13941d647e1a0b60eb205dc0210d6202ea3efcc3b1c02360239ec8090e7a425a272d05b09c2139420c8d128b47168c2b2876b199e202c528850f14991f7628288088fb714d427b90d88fb30c4409b8a5a885710c42158bc08faf13f413c47d58a8206ba3e9c1c11751179e2f385db08a11f4624584e100e2363a3e1c9d709ee27923a4cb370f862e02291c523091e1a9c3a486a88f9f16dc30047cb8a6a14cc4ef47c98086356a3e2d04111591ed62ad87b48f8741044fb41d38a0a074a210cc5718ba10842148c4f007e2e8a268c46f09a11ef647489130a1e243a3ddc48f081a139c67a8f78845708ac16547b9947e40cc59c47b58a221ed2339c67309d51ed6054890d0f5a304a3c8c5550f211eb678188a9112e04dc47e479980421ac40a681ee8f2b04fc23247938a9642623c8c77509d51e3e20c86b08f1b063c0c2878a84fb189c2c290b2832f065c13e41d3881a074a0cac19b032a00823c5c6b119f51e1e18f858f1b511e0e2918dea8eff246c27c88988d2b1a5c34a8d528ef3144476b84e319ea149a3bbcead1c7e438c64a40d7819e035a3b9c523092231ca3b4c52b1f75035e06b820e8ec70aa47cb475d82ce008406781e88eaf11d427547518a4e425a1a3c18f068d1ac606786b08e9318bc3444745932613e45c0472d8a662dd2380c555212e361c27046cf8a6214cc5b2465f89ce1a2c71880e31f1116ee291849103da07ac06b81668b03062c3b5457f87523f1c38345778a6214cc52045258a0a3dba290c18f1c95147e73d823b061912766748e7f1aae0f141b782a91d4633ec1d68141037e072473c80cf0042110620c84e6868f06140104203882a112a0fec185028207420f2c505004215dc74a41d39af6063c7bc419781fa065c10787070a3d005e28581fd0c5a432c00b81d319da40dc1fa8da683a7005c101891e802f11040fe8dd10a82149429085230a1618b429b865f0ab6247c82983d707520b2c16682210446212c06c801703ca06944f5849d073a2d9c1a384ed03a602742f1449d8a1a09ac62d44418a1633621a3c3470afe15820fec5370a16247c0fe8e290de2197c860844087fb152c367880a83fb142c714891f07fa247c29b850b0de212746ac81fc8a171afc5c2891f0a6e1adc28589eb15b23af42bfc5491719142e35f8b850e02142c73f86b70a6e247c68185ba8a17142c70b86b70b021c0429b8d030afd142e38086bd123e340c28547018d7e14dc5c286bd0e5a3754380472d8d7a1adc3808e17093b12744f547018d3a27ac29a8c650b7e2c2c2878b8c8aff1af432f857e8b7727ac29a90c10b7615922c0cb8d0b021db437585ef930a3b7c59445bb868e2d9a220c4410aca1dac667880b1615127629a8b8d093a260c2878956868f1db437587f116510cfe19f8e47068d16461108ceb059e1a847ab4537923e151429b902d1ba2164229bc91f0a6e16ec2f746ff9d4615be1ec8553039215ba2f7ce0d0dfd16ee29b8dd50e0214dc48f86bd0bde3a442dd47219e0e382485985870efd1c0629b8dd50a6e3b7475181410a8a07b406780210d7a247c2f783c5055238b411d81108a6f151429b8dd1205a164448f46ff9c5217ba29bc91f0a6e16ec29b891f1cc61a7463285bf060a2b6229bc5370dfe0f5c1ec83c31f9e0e7a37fc5371dba3a8c365891f03fa0f146ab82a90a16162c369c3ad025608ea29bc6cb123e398c2858e291cde14da2f7c69d0bde319229bc5370205142e35b86bf0a1614dc1e282a90da51bce008800502cd1b4e86086d30ed6333c52b8e11130e145c5a44537a182110429b8ccf0ed61bc43694537901614dc4ab46f197121ae45c646d7802e04ac6fb4441948614cc22046d38b0215942998b688d971514364c3c70d8707ac76e81288c4b3a7478490b284d742945c241298ab204a4135440f8d0206c4144901b0c4a103c6c5806108f607a422e814688cf438423346b381ba05260a48bdc8d63035c01044418882296233ecd2d18d9197e29a853313b5197603c83870371187e31786270101180e299850e8bdf2c2c17f85bf971638cc5a245bb8b7629a41828a9a8b770c1c1808ad687fb403c101cb0b05f62a720fec1fd14e60c1c58441fd85fe0bec54d40fb879a0aa41b783fd03fa))) (q (q (ReplayFast.packedGroup 6 0xf4199cd5705520d7c1ae858b06c23b5c23b8460807b00cc2f88d031aae0f14154855b0fea0eb42ce8ccb1e863d046d68333007a1a8c79582c91ff210222cec3c505520eb40828d130aaa1f8409685110a8211d43ab903b0b3917c61e282a9075a340c6ab8edd0a8a33ec75183311a3a04b42ce84d10f6116762aa83c505521f8429685b5020a11cc11d859d08c116d62aa8d63061a191c7388dab09d5167682584e59a263f54275412d8aaa13943f08677025a1a6c20b84e28813156c28884088b333d04164436d89ce1d441b685e91fb115ae2a08d6889a715243e044a793262574214c50f131d104e29a87ae850f2aa4552850f14ed05a62458cb482a3251427c8a98822f16c4821403b88a2112c2da8d4280671af4019816902a20a1c08b803a8713176c389411780c210342aa8ec3012614146a48d6b1f7a35ec1648e4d1e020e6467884e7074e16743508342807705a414380610066045c04f9071186200ec16782c908260eac6a64287806605a41438151083a10341c484079746099c61e438998ae30f420382ff15490a1e2aa8e8f1d960e220b4c6bd02a2103401980d90a0a05a413080631f8a043a130c40d04c105a60b4810c84c3120423e4169881a1dd42aa80d909fe129a0a8c0330d7a181c2aa8287033a05441c4828102262e8c62e8a8d1ad610a40368c5682a31af40198287033a156c1e38ec30226104c0b480fd1d9605442eb8d351f1a0114288826088270f1c7618ecb073e0f421c4c5eb095a01ac6bd42c58b0e1822143c03302220a0e053810f0072028c007806300ce352c7c486bb20a906767d78ec3014d05a62aa86070ab6311c62e8ba30506429c62d85110916150423a852d18ae11cc2148a7118c1024627f8412806700cc735809100660f441e183c7076a0ea41d38e4902d20a1c67d906f01c610342aa86b70226018404e8d7b033a18cc6ca821109ce27642768eb7150e2992143d06f186202bc6b581e500d20844835884a82d300cc1e883a9074e3924048840d021e04443ba80d90f7e125404e84ff06e10246019809109a639ac1e883c720de30c42aa83c307520e9c2ad8e4901ae01841628fbd1ad615ac35082c919f60a1c2cc81690712311a269c0331cd6134a2d1c0670aaa1cf4331848f0ef1134e01983d101220f0c6238c1f17f211f47a48c3d05aa0d2c57b449584463e7a048c0331cd602421a6ca6507fa2c62048c16d00660f441e183c7076a1adc04880e3186241bc03483ff0bfa008435186a10ef602dc6b484d318c6313c62d89d90b4612543c98a1a812300cc1e883c3078e0ed435b81110be234f47518091068e117477587cb0c661d9c6ca8bf9188e34dc61e8c65069a0b5457c42c580c202841118039059e140c1628d670e6e3b5a162c2c50ff2105c67b8ed68583045436f8ed681af155408a82c100d601a43fd80371eaa035a160c115058235ec2f280368dbf3c3414f85db01ad070e51190d715f1017e27f85010916070c1118039007e00ec02f82ce8db700fc01d84b88cc7018c0338e428387070c32ac0a100ce11f2209c13f082617e422745dd8c2a3f72254c221067d045639b8114894f108c23f87e30f1e176422644818aaa108c23f877509d61a5c3c7447d8aaa11fc3ba8d9509d5108e2068d4a858b088c3fc8765059d0b0668a80d6822b035c2ee829e81b3155423f847d0e26116c16240d7853e1f3c14c4037853e0a642db86da8067045401b80d7079e192c27f839d056a00cc1608c311f5a044c6b5841900d602bc12d82b501b2150c6b484730617315c61e830b18c10b061cb839d021e044414582910072028403380111a961fd40f58655090100ce2aa864b09fe124c1c8825b056a130c184820101fa137426f822318ca315c61985d3006631841858c3d051a0a2c210866302261c146718c4e822b045401b80d709fe122c1cb8391073a096c2aa82c114a63eb483781131ad601ac03684eb1b2a1eac3fe81eb18ae30f45d18c610caa376c2118c4e8583155408781110072070c0508067058213aa08ac03701ae0f3c1c885570402137c63284dd0612038c7e386b709fe122c24984ed04b60ad426180fd0446144c62b8c330ee2174c36f80330f56129c05e8045215e0452253c113059e36dc01f805f8d4212fa019c47305ca129c2548c3d18c6304402f80328bfb1c1c24b443d8a1e2bb206bc6bd087a0e742ad80370a220f3c06b808d012a0a4407e8d6b1a920b2206bc39d0ab600dc288843d01ae044c7e68113073a156c288840d0aaa0f3c12d8201032603f4022844d1a3e17e42fe87d1075a1eec83a47d184b60ab404087bb9b26065e61e880118c1035e1cb839d079e15543dd8201032e035c04a81128f7741bc835443d873a156c01b8511072e043c0888095087a1eec3dfc55508fa117482a47bb8b760dc2240cbf9187a30cc62b8cd7189d0dc62aa847f1a9618540f58d6f09d60b162f08648806f1af401b423f8e12212c11f4037858a122c1e78391073a00dc1b88807081a360c160cd9508fd00de16282c1079e12041ce87fd0926096c15a80fd0446316c61987bb052e00fc62e8037189d1eee0898ba3008a313c216870489030b041ce87f481fb1554100819301f90b161e78391073a0b141b887bb073a0b14087840d1a961f8c3df43718aae0c24100819306e20c2408980af0902) (ReplayFast.packedGroup 6 0x1392000c02300020a440158061016900ae000828b005e0e5c1ce8023007e098404680331a22103420e825b084603640f5805f0f5a00aa01fcd3d0ca900061ce80230066000401f804f00d60a1405a404f881a10742da82931746315c61e90131b3d00fe2aa8a530066130c2ad8c7b18b62e8c60f851100a2122c01f8ed718ae365463084ad1e1a30f201fc06d08ea1a8c7de402591ca22cc31088e680030094130800080572fc4607805b181500a647588b300e6239a012c03304b6008c1ce8397005e0004206841d1ee61dd406c8d9509fe31941b88d6f047e1eb45cb8c0f17aa174c012805480030e7412d8033056a156c63d8c5b17461444249848b007e2e8c23e80290e6e00043c08c3d18ba313c015807e807f2fe402784c309b2137c26e8c6518ae174c62b8bf91a9611fc20586150e821c3402c8fdd187900be011825b006630c41118053051600e401f8c3d17b2313c6198bf905aa00ba029c39d00461c246188261073a008c3848223186200cc15a8c7b18b600a65d18c1f186611f439b841709b60a7461e860118ca17542d0802880473b2c1e383d106120f1c07e83090aae0f1c10081931f8e008c24b83970fc23b0c12d8223092a0b240208045075a1a843519075097e163c6c984091a2a065a011c557078e08040c98ec3006615fc22188a70046025414b8c7b033a137462d40238066110c4538ec30aae0f1c10081930afe008c7e3839704b6014c12c828d0e6e34542e2819d083a015424584b080ab02a43d68b9700aa303a0cec4210f79014e76183090aae0f1c10081930afe088c156825b053a014c2fc8649032d014e01984c30ab631ec62d8ba3187a137c28884dd00a631942b58c570baa11cc205847718c100ce0198e290031044e4c986b9131d04361298e530bbe1982050c39721ba33aa01dc62d21960fd416540198032044c01983d70aaa0f1c01d81d28033006401983d907ae0f0c0508f8d0b4a0f1c01d82b51f620432089c01900660f641eb83c301423e342d2803b033a0f5c1e382b5021b101c18540198066028401d8287021a00cc1ec83d7078602847c680190506101a086c03b1ee612cc050c03307b20e5c1ce85a507ae0f0c1e3803b014241bc52981131ffa0844291906b100e276408684ed0b0e1bd458c4113814200cc1ec839d04b616941eb83c700760ad47d6811320ce0c2e63081130ca635ac036830a814300cc1ec83d7078e00ec0508f73073a1ff2050c03b1ee600cc2ad83d707523e5c1ec839d07860f1c7998ea3022213040508d3d0b4516960198c668b3b18b486582cd059e0ea43db83d28b0f298435c8a6489cb045423f44ad8b9e102c23bc70b0b49101659b87ed13ed0a1e333866508fe16c420684170c09063e27e8afa821f2cdc83089f680bb33046148bef197a322c61985a70b8e0b5c02e410d93b2043a01ec3470fb900ee01e803300763b0c6188e1d021a01846a48d6b016a1fa45e58232821b00cc01e803b1c3a3b0c6188477021a14142ce84511eee1e7c2fd84011f7a063c108410d806600ec70e82870bb21e7c30285b702190a1e01985fd006600f401d8e1d1c1a0b9427241178c1e1764782403b807a00cc202803b00c2027c66c8c30807700cc81e83d90066101408b839f07b600f4256847308ee2b8401d844d09fe170c41a8286822f00cc1ec8033207a17c401e84050066156c316839f0c7e11dc2aa86690c0a36242c381170b6e38bc67a800b1dad17c601e8405095a13962398407050d101601e8033080a17c404a84e50bfe17f63168668816b02d46b582c889cb0f642398291072e15d4324856b1d923ccc6ad84e48be300f4202803319b23eb2202c03307b200f4019905305ca11dc20285b50bb20a4c2ba85ff0c9116d6228844d15160a72202c033080a0a4c2da8657021916d620285d91ae61802202c03d0066414c172825b053a1e0423b84c30eee313c682840518b91676282803a850f0a1c2b58a908a7f2bec37a8a3c807b00f4019853f02220f64141c1c10396405c141453f807a00cc70e431989f22d92087c6b90632129a01ec03d022214fc0874575855a3d7a29fc84b0aaa415401c845d0eb20282294c575059913962ba82c889a70f0c69444b3814e044214dc55b1dae13840b684ed04f100f61fd85551ae600f42ec86490c02116c3ac403d9b2635cc019803d05363a9416387151a7e006214dcd931ae615540198f331d4a15140f4853f1c0e13541d483d31b7a36bc6e68688807b364c6b9803320a633d401e905319b215547998ea50a8a0b1c38a853f05360a741cb86890a521dd427f8d3d09d504362ba82ca807b15540868d9320a633d46b98cd90ece3ccc75281e90a7e134c1108689096600f2269c1e91e660b2414d83a91b7a36bc01e401980320a1a18cc9d9172a2dc44f984d316f900f627384e10e12122c3b9403380660c64674803c863300cc01e8319030b041474885551aae39fc15483c50fc20eb424e822b0d4614b423984611b4a1e1c0c2875686333a446b1830d0bca3e6c08842ef861a0934177423b8a663c62115c2a90f9100f60198d57078a0aa401e83ad1a52162c1b083190476118432383370c3e08aa01ec033007a10346818d57078a0aa41d6835f0a56123c82d8f430c5e0cdc7dc435f8aaa16d40828d1309d619dc67a84e508c100f601985550ab6)) (q (ReplayFast.packedGroup 6 0x10d4207405b80b60df211ac40d0aaa333c3d081f903ee038c0b68f730eea18cc7ce84ea83d3108c0f4422383621a9a100c6b704ee3adc0b680e304c1017e5a8805f16f907be2fa866683d315542068f730eea135427541d382fe11920e0c3f107de15e20dec63f087604fc32c90b2835f1514808847f099a105c3ca41ab85120a520cec40d090103f607182d901f9065e0928002830b120c4b7412d8a9614cc2b2876d0dd61dac66785391e96031c1d0879303ee05bc0014109824231843b38c3c81fb300c23f82d50e6e322206bc2d30e4902de299853112e502d6299891881532df42878b80812b14cc04a409f854a023204ec9491e6a24a204ac0c90f5d024e34286a481230a243d3408d87660c4443b408b81ba2f6203fcf3511a5011e11a8047008607a2039c5550ad638d2019c42f06f5000600080331c5100ee1e282a9088a425c3dc8d3880671af4000803b19d200ec0008d57093a3a4435b818500023b0c1e282a91ac60c340198d390c8e37f42458501088900ce01988a7124a00040198d630c6601cc276909f094a2302039c92304fe230201dc03b00020f1415480731aae33946d685d680e700ec000855b1a0601cc2aa835d04220cca039c54109160f1415483ad0ad604b41af84d108e2358a01dc6b700020f1415480330efe00ec6ba89150ac61dac49280639c22230201dcd03000300ec701800080a3249475888c08077014401d8bcb006600ec7618d7500a200041fd862d07ae0ea46e48ee7123622b448087db122100ee028800107ae0f641d480631ab218b401d82cc80c7014400083d7075200cc1fd862d1b923b9c3da40518d7a0002015c3131aa23d6c383819b0d2a37c2014ca871d0e0efc459400f9922097463f40018002003c0288e0d0fe600cc02c8c451d8600ac031840d0a0a00a46378925118209b4137865f0fa6312a031c0590c0e31bc49185ed122101460078001006601fc28080630a8206bc0158051042200a40c880730fbe09940de8de302d101fe007800100fe141404580638fe60f0c031408b80fe00cc0148001001e233c282840d00e609942e1844880e70f3c1c9839900e501fe00080330c0e00ac48a87bd1dfe3172028c60700a101ce140808b012607042d487dc80c706443f985eb06da3ed42734029801e1414206855500022b843b487dd09c206447d04025804600941e083bd11e9003e01989230052003a02fc4f908d9003e0078c6680bb17ac1b3836509cd016e3f985550bd60d9c1b284ea80b3249435c8922801f000400785eb0aaa1fcc1e18ecb07a20d9c1b2835b09d614ac1d68f5b05be3f7477540558ab642c2029cc3f04ce2e92028cc5d04d230f2007c0010066003c2458541119e01441e78055042213fc6c18369073e4074317832f1b650146245855500a613fc6c180590cc6014202ccc3b1742176c2f940538c0e029c61d400f8d6e0004019855b0efe003c02c851100b6111c029405b8066000435b8407001d016661f87ff04ce09743038ba5186a1034838806101b1003e4648531001d015630380a70501014e69f907100c2018c13040518db6027a015c8cd118a231c30188d0801f233446288d1152e0052000c0011c3a003a012c7930045003e2aa800f0002414c12d8033004a229c1ec802b0916014410889230a821aa435387bd0c4e04fc20b856b0eae390c05b84731e1a176c257877705224154014805c80a33364529402b800200940198d5901521eb44918c1900531ae449240258aaa003c00090530ab6336452980250916150c10890111f5a0b047528f33087611d43ab862f0cfe176c7218f0d1b5e0a7419c81ee804b003c000905319b2294c6ac85550a4609f42a28f330eae3b24055400f80023874014840d0aaa107400090530066356402888a707b200ac1da83c71aea003c24584ff042213840b68709047e36546be85291dd63f0425c86191232230422a83eb03ee1bec231400f9aea096c3bf80a90f5a30645f88c0f0226016c0128c0b05b20a140078c1480a3000466c8029081a1554829802b07523e5c0288d5d0a8608447df81ed20223ccc235809080a300046ac90530b763ccc75190511ade13aa015c00107ad00a601980011c3a31ec1eb83b50612156c62d88c10a22150435486a70c5e189c24582e7087619fc4538555082e0a5426a829a804722fc459850f118500067318000801f15d47ee4001804600a42aa800100d60b9439b8d7a8003008c0148033000201846a48d6b19d6003c04e8a5304221fac206841d021202dc7de906f1862096c7dd8f010eba1eb46328c0f180e1b54605400f8052008c6a480611ad633ac05a8109016e3ef42aa906f01c61adc019800f00a235ec2c78633063e15ac1618915213e0ed45438eb71185003e08480b7082e014a000c00105320a7c110802b0bf2003a029c5551f7a187c351863c801f008c014840d0aaa41bc618800100a2003c0f280230052038c00086b70066294c10889150fd606ac447889311160edc3c940519f7a0d8c6bd402b804600a400080d6805300ac01487670e6e11fa014c00100461adc0198028809f1e0479582ca807f128c300402997f2311c61e82d511ce0d2c014402b805600fc7b985e5005d00fe000802b053e17e4017c40d0aaa3dcc21187750f1d00ae2aa800107a200ac7a48d4b0eea177423f402b806e) (ReplayFast.packedGroup 6 0x6140de86e91dbe3cd459283db040109561df85490ab6158413c876b02da333c0de8ef70a22038c7c48419082e0b54642873720a60952015c5550916150435486a70c4618a433f813f0512105c015866709fe176c14a4227a1ce02542098a2d141e02f431682cf1efa089c2ce415b824e3632011c02316020a5c011815b0a6a14c41608895125625cc221848b12f224e4093829f09da1c0216fcfa716e10b060118b750046056c112844305820a3416c86ce8583008c14b8919053f008c14b800102b6089417b85311592049c2218a090052172a0adc02312ee008c5ba815b0aaa008c14f82c085b33ac452442c180460a5c0ad82c1000242fc13f8a488583008c14b8918853f13e41468b651d62106c524415b852e008c000891916ea0efc56789df0a923b0475784ed051a056c374429780462c040118b751e26008c524802312ee323c0118b710b1218dc3d48d850dfa1d340b681731dee038c28984fd167e06745ab42258a6a277a107c0e3084508064a684f915a5014663d80510efd074e0618c8c8327103401441099e26299207ec79301fa18cc084418f93aa435c499410981c604220c4ca3d09fa24fa0a5c5eb0051042616a810881b3318416b8c3c80ff430c08c402b9ad20a2420b83890ccd008e6478022804b26643f68a12804701fc299802309da06142a0848b01b200ac1df8f0f0aaa009434584e108ea3fa206cc18f094d0096012802ba16e129a012c18509da15242b2876b031600942878a3b09fa24f2012c18f1269008e011802b00022c6401281ad01150096000844304022492011c02b0a261dac0c9802501b200042998443024e00a4510802305ee283206cc5130eda1bac00080dd041e0ab2012c19300560004299850f01b214cc28780010886049c0c48024824f081422e85412022105c20c813f03a5036606e82d317b100ae299802b0a92158c3b6874700fe156c0c985410296064c299802b1e26049c06c8a61036715241128562824f14cc789850f144614cc28785490ac61dac667810b09862624025901f1dee105c02b856b08aa057c0938dce82bf150424985330ac61db43a3845508b6373c09f866f0d56122430c86dd1b6211a206cc0d912b500ae03f85330ab6144c0c9876d0a821d1c015814b83d6081467d8455017a11a430c90b30982316a015c5130eda1bac0c98f130a66052c0d989f51322298c3f68f3521ae2cd45728b53203a1a1c651838b078600aa0a5c53312be070c16f89c307861fb4577901d0d0e328c1c5802b8c5e052c0af802a852b0ef414d429193aa3cd456241b380fe064c2a0856b202206cc63084731fba2fe416a8c3c8367193c32882d718be31747428c3c833325c41f6897e832701fc7d240d98a261dac3d08ccf137e288414b87ed203e3c8c11e8aea8157150424586a91b06188c26a81ef0155027635e854503d606bc76e81b280ff323c20681990a6615242b2876b00520364000807f05ca151404e909d200215aa04ec533081a06642a485650ed600a406c8023000202740c48a2080ff0364000807f09da064c14a829080531e8466785551d66407c0148f22831314cc02583051405012e2a485650ed6333c2aa8eb31312407c014c52b009500962a485650ed61e8401188f100522624319868b00490276299819901b210341df850f1ef634dc3458633004a0ff453040258a9215943b58ccf004a008c0718189203d01fe29981990a9215943b686eb01b2000422180dd053e0b0403f809d05a62f6c27f830505b10a7e06c80010886037429981990a1e0a7a156c8ab1e6a237a14fc0011246083e6878bd8840314cc1fe82ac833303640008533040213b44928745069a064e2458d83042215041e38193033215ac808845d0566083c1d683f9053e41b419a84b684030364000820111ea2c5c1828ab68403036410080010a660ab437a892485cf400477542ad855a230a100c5130eda1bac06c80010a66110c49282ad156e3abc4e140d981b21524299820085cb14cc2a485650eda1bac172850f140609ec4cc42e5941a3cd44d042018aca1dac0de8f13144615242b2876b037a3c4c096c50f14c10366633840d0a6604b42a28e1903d633ec065820109da1d1406c80f302fd0806789820112be2c5c55b81c30606398c53c42018402284417c8a6285bf289455b89c30a9609ea096cf13081a14cc096821109fe05b406c80e318fa2992096cf1302160b7c4af8a25105e270c0968b0485bf3c4c299874514ca08061de820085b326bc29c8aac80ff01fc44f42d385a6030406189ae85a71e2444f41ad835a22bc06488e2858323c44df8ec115650ab617b82ff15c90a7e2a08728815302a458142979442435c57a4185a146061214ac4f916062b4c17c8b7c852325744c782f912990a3627e8b5681771c1c05d42878916148a02ec05d1f0d0a161d887d88087010c312428389de1f9a13fcf1307b909ce1e18d5084df130c1a442618776098200cc10b0031005e000801684db355c15483c50b3109a6163827284c305dc18d42598a6a15820d5c67f0d0606aa11fccc5210900be7b9802f0bc2182a05cc0b90565056e3d0815a846b000446c42258da21daa0dec3c1046906ce20685551e663a9411f8ec90b0a06cc6b783f70ce506be2a29011037a3aa411281ae847f3a9431186290a8a38ec79985550796))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c4d5428780320a1c14a854b04f62b9a14ac01905260a5214bcf6b1e8618bc6728f4f02ca03c442942958a660f8c5aa429381f2196a143c54b078a14cc136876b0eda333c3d08e110dd6145c80f8f230552379479a816d0d162ae41478ac284db152c79642559bca3cd4502423f841e089e35e8d468447152c708876b1e59083e6f28f35157507a63b5876d199e1bac28b8de5163906f61c58d56823f02f41364039803206f41e280f90c863b4408f81210072037a0dec3c505523a620dbc5330e9a1cc473641ab9d460f0c1398d1d20d5067635c89f2812b155403987230a5a088c14484170a4d016e35e90cb0c5a0b3416583f5052619a2011c5490e061aba00cc019160214cc0118019013a1adc02d8001163225744798ab50a9202544e084431e66288c33d83c1033a2bb46bc8b0309f209e40b9830115ee414c53b419d87820ebc1808a7720a62bdc7c7831107061bdc37e83a50e320ada04acf35012a1bb4581871b19b615041808aed0d4e29dc33d9053050a2bda04ecb150d722c6202dc02300321adc2ad904f013a1adc58c895d1382288c02d8ab501923cd41d986e90dde1bb466787110e363e3c57b83c320a6351c1e98a7715da0dfc10c8137064e02d619683a30cf63ffc15f405b878215244ae8e03160613e413c90e702e62bb46a38af680330064299805b00022b3c17b80b480b7008c35b80190d9e14bc35486a70b72067456e80230d6e00643678cdb0056006429980230aba14d44ec805b13c106762998535015739044ef4019803202ac0d582f7033906ae00c80ab124906760008ae6815700640558b7482133c4c4d140ab80320424055802300321adc0d5819d13ee0f9c35b8ea51e6616e431886110a8a01ca0cec1ab02261adc0ce8b371a8e152c02f419d877a152c0898de50dd2333c0fc81f70a2e038c0b68b5521ce067485c41ab835606be72089f683570ef408986b70356336c6a3874508da2d520d5c3bd0a96044c35b8287166e37943748ccf03ee05b487384ed101242e2055d04f0032299400c80230d6e156c1de80ab035e06ac4a78f35013a24ca0d5c3fb035624ca0d7c54b0dd21bac667876d03f207dc071816d03d242e42b041ab8a96380c865862d0e8a19ec0d5818512c506ae4bf9041027a1ba43768ccf0eaa07e40fb835301c605b40f481988157006401186b7015606ac1f389f683571adc1de854b207a06ac0b989f700563a8c1ec874502660dfc2b641ab8ab602744ea40ab8a96006401186b7015606ac6a3805f96aa017c57341ab8a9606ac0d78abb00be2c720d7c54b1bca1ba4667851716a906ae8298aa905ea2b9a055c01900461adc7018dd1219618b405581859fb61a041448664815707642a580ab16aa145c37b86eb0e9102ae76483bd20a62cdc2a58de50dd2333c33481f9041e362202fcc490a2d006602f80010032246417b8ace81430b8c757405f8032008c35c805f16e1016e011904f149225dc1df85490d6e122c6bc8e030a822c8c0158acf0d521a9c1d789df054a188c09b8edf027e18843748b3f199e1c941e190530d2e407c18783d302da016a02fc0230032413c52489770a921adc02f82c116c9017e8278a4912ee35e4591802b13be20fc8738b5709da02aa00cc01900be000401186b900b20bdc571405f80be00641df80230d721adc0898f1320a629845a88f8f02e61bdc37587d716be026c0c28b7d014227cc7528f331c82356473e40a19e6a379429c8ae3166602f405041858916150427f8d830d4e179c82b405f80320efc01185490d721adc0898aa500be2d7c7898a61030a27cc2aa840d1d4a3ccc720823e830b15240de86e50dd237945998cdb1a8e2df45a884f9027205cc1c281b680bf13f42b0876d0e8e1d4c02f89f30a8a3a947998e410c3219ec2dc84fb0c624044054405f89fa439c5998cdb19b2351c02f8a60827703541f4908103cd02e66cd8f8e803300642218019077e008c2a486b70ab60fec04e80b9027606ac17b82010de904ee01186b71d4a18a43118f330a8a0fec44c88c10efe04ec111827902da05cc48583c307161a5c6f8413b923601cc344890108ba04ec159862109a6242a05ccea50c460fec2aa83cb024e081421d863f017206ac17b8185129906ae17b8a0e830b0bdc17d86f514da13f47fe8ac68173122c44c88c1120202e438984ff053502e6345869707c2242a04ecf330a8a15541eb809d035e07ac1e183d91dba144419d81671ade414439f408b877e41f2015cea50c520fec0238f330c4604fc1eb83c307b233ec6ae839f090a17dc12580850539006601580190172042c04540b9818603044db402b877e008c2a486b70ab600ac49888991e2624fc05c81ab129a3cd437481bd030a09520d5c97d1ba2432c31686650cd218fc31d85b303621a244b0867120820a5c37440b99c0615044a686a71e6a06ac15e86e880570efc01185490d6e00ac00088e1115a0a9479a83b30dd21bac36683a5199e1db4187822711820f1c1d680b90efe158205cc5410ad6404405c42279f1e40f4485402b8046152435b8f130056268c14a909d044e293a14ace030a82283c35486a70c4618a433f813f0512199c17a85f713fd00ae35b829500562794160c4f904a907be14481ee853f0ea478b429580560a5412a4297999e06f480f851102da1e0a14ac54909f2) (q (ReplayFast.packedGroup 6 0x38a4731855b1d0e1f34127824d047e1434849864f0ca231ac7698c68808714cc2878e41008606ac51140438a923cb43b687470ed61e8466785330a1e042c50e8821155e3bdc791901f0c3a015c345816d02de0a3c67d804315d202f4234845901d61b642a6821b1865063e2ad8e410a9214cc00c818f1aae398c70b837f20f61e8c2b18ea30ed61dbc0998ccf0f421b9c0dd80770366398c52a8a9b0f9a3034126823f0a19063e2998019031e06ce0d58a60831f295458487a30365006e00d85d083131a1c72b411f94c6062458b40259e260064012824721820954532853309ea158c3b686eb106606240c7822303d20e840e1811f03c1095627a8e170809091e860853313da2964796876b0eda333c37585171bca2d2470b8b2a804b0064860819b048e14cc0d584f50ac61dac3d08e25004a080451a827b0a1e281c14d8a14804b14cc27a85630eda1bac0d582710a1e009407c8e170cb609544d142719342379470b8a2a848f4304138828b14ae14cc1e087a31e5a143c3c98d370ed61db458580e30c66333c3758d630a2e091c4e8428b94ae14cc2b1876b0f420f0486b8eb71d0e2d144e880e30c66143c13d8af11ac62afa138d0c10a660a2c13887a31e5a143c3b5876d0dd62c2c68d824713d50a2e2998a55133e143c13d8a1d0526282a138c5330ac61db4375876b0f42333c80f8f2302da1a2c14784b50a1e09c42e48d1b048e269c18189b284e32ba487389bc804b385c012426d94ca0c9451b8691185509ae07a90071059066e816819b00323c4c299826b032e14cc86084f50ac61dac3d081ab1c4a085451b426ba18209ac3b5826d199e296428b8215169109ae299855b0ac609ac63a823f010f03cc043426d8ed62c2c3688a56833740b40cd42479e6a2b62100c1ab1c4a266a0d5c3c11065066e2998019033600648278533035643040cb8201101a1dac66787a104ea090e7128a368403156c5a38a570a2e435c37b826b0dd635e42f741ab8a66065c0d5880d0ed61db466786eb04ea379470b8a2c8357295c58586bd1a8e17bc36886e883373c4c4e089eb0312268a0cbca6516322e340c4c3bd1065006600c802312ed059e016819681db01e41c281b88033006468180ec828f1ae45b840ed80462dd400c83c500460f5c35b81670a26156c00c80ed00461dac52483c507ae1adc0a340ed81da008c524818916e2277c59f86b90a6a0f8a0c4c3c116e2277c35c853502ce262413b87ed0d1605b41478b2282e32dc454a8303159d059e18c82d90519057e4ce8de5144d056e138851282a3277c6f28b228187030c2998ebd1e6a146c377874b08d218745ca40238032340c0118151127d021e043812082a3054401180ed02250546011899304da1dac00c876d0dd60f1470882a90ab6051c078c94d1e6a24c2011c0190f3a008a028cae70d722b8a025c3c5027e03c432085f7053a0bb417580611b160abc21b4023804600e61368038804701440a88305004600040258a0e82a303b40258a6080a3012c01188c08097012c076802300a200040a88b95060a2b9a0a8c76b0ab6051e3d08f230d163a1c3198ccf1dee038c80f816d0052056c75c405180961dac011800101ba01440d68bd880a3333c77b80e3005210343fa404b8046012c3b58051124901561218e9706ea05b4641836a80a300043d08e870c66333c77b80e30a8a0b9a025c54b0eda1bac3b587a1199e03b401180010a66006416884c3055a249480f8ef71d0e3c8c0b6817102de038c319868b00a2012c2cb8eeb081a057c02a413b8f42333c80f87cd02da3dc2078c6bd1af210ec1278247073d03b68168018814b03b4078802080734324796402380320f1401c83d10522390409d8023072e298404dc9ff0606283a011c13b003200e4148855b004602942a28ea31dba0f141e8839f1ade059c24880f90aaa3674296809b05161444176846f09c502961e283d107960adc1cf4023803239041e283d70d6e14cc7318e1720f63b747518147213a06ac8358d6f0de6124407c8d9d014a10344048f730f22111c31982e10d16008a0a3c019078a0f5c7208e631c2e41ec35b8533047e09340cd80f105da0ba431983ab06fa1a2c27482110312008e69f8023140104ee00c8039052239041e283d106fe0f5c35b813b1d4633ec2a281330196054471583971f06051c3f1849b1da603c410084ed2146021c22942018a9614cc2b1876f0dce06ec03b812082a33a8c0998edd078a0f441bf83d70d6e0e7c15b906b1ade12440a884ed1012428a0a8c54b0a660afa09dc29100320f1401c83d106fe0f5c35b85331cc604ec15e82c109f20544100830316f90b0675181330a9614cc00c82bf8ac61dbc37381bb00ee367215ec54b078a0f441bf83d70d6e122c2a1823f03d609340cd80f10266111420c84ed00ea158c03b8d30856f3a9c11f413b9c2e398c154813a852300641e2803907a203e432187a71ee60484176832303d50a1e4ff8219141d08fe83b8d5d090900e601c879d0031088e3b5876d199e1bac28b8290821f017c573823f1a8e414c1d980c90dde1bb459b8aa90e221c6c09b8219016a043a01cc0190072268c5328549050e088c14dc533146e207c3198e38850f1524149822384f6283a01cc28713ee0a1c2a5803900320f14111826d0ed6333c28b89d3055217244f989b7052b) (ReplayFast.packedGroup 6 0x272087ce190a6d010e00c801f004a015c86080430de214cc08785610eda1bac4fb8f3500a1043e29980b580be161a021c019003e0094021805789ea1bc2021d0c10de2161c29981750ac209e43b5876d07420ef41e083b9199e1bac71b80e316aa27dc04e8f0b0cb60162012c01f0d6e33640218025016a006400f86b700ae043c29b404b9d4a188c799804b206d043e27a853315ce299449281750dea09e458c83b9060240dc5aa83911551015e35b801900ad02d60218025003e006486086b71e6619ec75286290c3214cc02b853709ea043c6bc8681016a15843b5876d199e1d1c3a98275141e40b4527830109f627fc29f82891ff9043e27a801f0032430435b8533016a15843b58ccf0e3e09d45078a2d060209844ff9053146d02d627a85331182017e0ba83c104f1015e79985450ab60f5c71481eb07b233ec76e83c31a5a3f3c06581a10d3a00ac3798eab18ca429468a8c21187e0c943264025a09e006400f8043016a009486089f70d6e14cc532805f021e0f0c68340258032009400f405584322f5a012c4f521821adc2ad80551af2351c2868057064a1a741368c2b04ea1a4401286f680ab13d429980550ac1047e2a086a90d4e18a4311867f03de04fa02ac76b0eda333c375827500a902d65c686b70a662b6452b89eb1e6a032437486ef0dda333c388871b1f1e2d1c8298a9d07860ecc6a383d316520dfc10c8137016a4182021c01f008603b635b8cd881c30ea46e44043803e0064070801f0d6e38ec2a080190ab61434852804314ca007c35b801902ea40f40d08c2080871adc865867b1c7615043168ea50086293c4d18487048206145164043a19619ec71d85410c5a3a9413a86f70dfa1ea433286330d6a03b46a3804281db09d437b87530a6603b44f284f1139903b613a86f7078214cc86881391649038635b862d1c76150486590c10d6e3a9485289eb0cca18ec31f81b121ce2ca2061c6fd0f521ad2054c547102d01e6189815d1e7e35b41c6834480af06840cf83130716414c0704055934637945164043a15a00964e981391681007e012804300f202a413f80ed00ae14cc00c80a90a6e249403c80c30252007c0b78a650a6613d486b83051589007e1cb83131ada007c508830514c5007e1e1853309ea151c2b0876b0eb6333c79e817500aa0c1456a801f156d01560ba83c30a8e047c5bf801f803e0152094caa7060a29ba076c1970151030e1808ae6813715143614079803202a4299892507f6015c03c8e170a8a026c1e381eb02b204a204dc53709ea05bc06183971aae0bfc0e1407980ae00640548537124a0fec299854709ea158c3b786e701362d540de812c80af00640548537124a14cc2a384f50ac601e4299854709ea158c3b786e7166e2aa42a2805680f31dbc37380788187280486b8a84813705dc07640579cc62d540bb838300ad01e603c8b37070e026c0dc817514c902a600c89250152063c4fb80c315cd063e0d681b3031e26e418089ad0d7a35620c7c18f1e6a14e46bc8ad4836727dc299820f031f1bac3b6880d171904b618382fb162d02a60548533124a005c27a85470ac21db4375812d031e27dc554821f1ab20e5c09984a8831f0c1c5ca412d89ea1012054c01709ea00642ad86bd1c060f7a021c025008615143648197015204b400c85370a6606ac5308305141d04b60cb85930ed61e8429980190a6e38940d5812d146e3a8c76e80190a6e06ac1e1818f1445065e00c853709ea156c0d940a9803214dc27a85330356065c13f80190a6602a429b41b38d7a3ccc0cdc67d1d45065e2a280190a6e0fec76e8ea3032e0f1c09441978a9214cc45f855f0ed61e847128589116e22cc1e1818f85521b4c17741898d22133a054c1ab1181026e0dd81b9026605b43714043804a010c054809b031e06240c780dd032e26dc18289f2832f1af486d89b6831314cc2a484f50ac61dac3d08e251d7a2b0c27a85330a92158c75e876d02721bac10f81330d262ae4569838b0311063e299854909ea158c3b587a11c4a1db445686eb09ea15248738f3511aa235c1c583131e7204e446d8d790d0e40741a086131a2d04e63a986eb09ea14cc24381390a723b6422f849e8153026c6818043032e152427a85330abe1dac3d08e2501522d442878af68153026c0218197031e14cc05489f30a1e2702054c54909ea14cc2af876d0dd6030410f86930a7204cc054843d166502a61c58e570d0e02a20c7c54909ea14cc2af876b0f4238940cd82a9031e228c87388f71aae0e5c20f418f8a9213d40de818e8337248c28788f2832f413c04d418f915a439c48040438032010a04dc5490a66006402184f50356158c3b686eb013603746cb81d317b1026e00c80430a66152427a85630ed61e8471281ab146e0064021809b0a6606ac530850f1446355c15484d30b160d8411584610c8e187a04dc5330a9213d42b1876b0f4238943b686eb0356085410088b7018214e47018a308087247c28580170d65009601280431e26006404d416f96a62e2c53184f521ad026e8608533171a13d42af876f0dce026c6ab837f1d4604cc53284f50e4d026e2998196808700940cd8f130085015e66f81ea8087152429980431e5a1dac66787a100ae06ac12140578032295c2a48517168d010e2a480191c82063c796876b199e1e8473180430136))) (q (ReplayFast.packedGroup 6 0x5fc5c9819b1bca1ba43d08ccf0786407c74383c11dee3c8c0b6868b015a0c3c709837d0722052a056c5cd1bca1bb438d86cd026e0ec4830832b074a081c2d6866d015a183416e82a682ff14ec6f286e90f42333c0bf89670d6e06ec13a8b0719ce2e0a0ddcb1310822e1a0dac137076241840ef82170dd240e416541ad8c5e1a0c859406580ee019407680e18d7a023470e80e107ad05de04181758a0a080a0a1c1d1039a026428441218622308a08cc555068e13aa032c0ed00ca0f641cc896680cb03b4032807719e2051c73f81aa81e731dc079808302c903ce0668c77068e1fcc0bb816481371a847b3834106860b1c0a181590042020c079406580ee03b46ea809b05520f1474880f9061a34e403281208137046405e86b701da05d40da8b8f1e2601dc0768dd5172602e45978b1114ba0ec431b8e89035a1e9415186eb0136387c5bd409b8a82026a0dacb8f172603b408c8097073a3c4c05e86b71baa2d3405c8b6d165e2c4452e83b10a760c4431b85511d1206b43d287a90dd61bf470f81e316f604cc0eb81cd0a0205b481581fb05b60d620bac0771baa18bc163817503572e3c58882fd154105d61ce809701e9046603b80ed02322e3c0768b1105fa3a84550405b8d7a0f6414f805a82333a4407c8118817305d403bc07715bd023635e8bca80ef023403b8d79209e1af45e58d4701da0f9c5c98a5d01722d320c5c1cd012e4062009c7a50dee004a05cc0b913dd023656f8b2f011a15040d5856900ee0ebc35e8f171c521aa46ea8e1d076a18644f7818b06222c445b68aa1054a032410c870e83172bcc17a8a80823b14040c5408d835601dc08e86bd1e2e38a46ea83b5165e27bc58882a5169a2dec0468b6c823b06ac03b8ea302661af41ec8bb31e2e38a46ea837f076a2cbc58883af169a0c4408e81c30e2d06ae0da8ade817302e40d541b5836a01dc07686bd209e07840de85410d4e19ec0dd89cb14522c848018b30837703b40dd89ef050a1c5c38e8ccf0d9a3e3c79a8a44837703b44f881bb19fa0a120dec1e1209e2e4c07689ef03561ba466781bc83c31af41eb854503d638a479983d9076a04cc33d837f165e0ebc188832b0e2e2c440e1c2a50e4906d60da8b4c837b3e3c52e41bb93e23cd45b741b99d923cca0dac21500ef01dc5c741b38132141c0eb41ad94ba2d3474383c11ce9067604587a480ef3c4c03b413f827e2e4a03bc07715bd04fe34e902b18c901de03b813f1d2206720cfc2b31ba6331a03bcadf14ba06cc0d6819f16962e4c4c58077169a3e3c37b86eb13de3cd45b64077931615441e28e2b1c523a8c21a83d1103604cc1bf8f8309363b4c5a68173036a15b403b84ed08a63e420d9c19f035a262c5c98b4d03621adc6ac819c83633e3c37e87a91d122c420d6c19f027e2e4c1e281ad03362cbc1d78b4d200a27bc3e38b6c835b2cbc1e28ea30e420eb41518b9313162d2c1d78b4d062240920d5c2b91e6a2d8a0cfc13f172617240cec3031541066e35b896682ff15442a7411d9fda0c9a023c5451cce011a079c0f3023903de0bf808f01ed065e04c8f68831f08240e7418984322a0206dc2a901b5061e079802082330aa467682c9208a04620c2c0cd02ca0d1c04181d4830303e412b417f9e2a1df41d48181030e0cf40b2862a82e31a847f740f78efa03dc0c0818702ca046209dc4390275003600681d481eb0a840b8829881b720b406d83cd01ea06040c3826b02ca07fa0b8c5df02e234520bbc0f30f3505d672089ee82e3021c300416f8286054c010415f8a8a33742b48ea51cfa3cca0aec54107623f5c0f08133017a12ec3508cec82b30aac315414787520e9c1cd8e48827f0be4588413984160834392412d8d2225a2095c53d0ae104a61f68be2821f355c15483c5075a33ec76e8ea302560cc428f86b08187030c79b40ed9cee262a05acda103c102a627184e7091e33d4805409b8d56407481a405f993632c42168bcc80970aa41e4904680573c940bf848d0041007e09c8019003e00ac0968b66805700ac00f8147016a012c1e3802b0136007c112801f16e202a43b587a10b1204a400f81bd1601012e015801f0032012c5b38147003e13d42a480ed0a2a057409f8a2e809700ac00f810f016a051c00f8b7109ea057c02585890f521d34289404b80be13d400f86cf160201e402585c902b1057e7208e6302e1043e015801f016a051c0878225035602a43b5876d0f421bac2c4815f037a2862087ca4713ba14d40d5405f8356012e00f8a488057007c5ba904f021e017c297801f00322d9c27a816f0d6e1b3c52486a71c76336c0158b23159e24640ba82750d060bdc37c804716021b9c025865d152905be00c801f16ce13d4297855b0d7a066c353415d9f522cfa0acc17504ea1be45918a9512321b9c32e41518d7a00aa09fce2502ee062202fc139209e02d427a801f00be292209cc01f16e904b61378b3e821f413c087412981521db43758150821f02d400f87cb14922dd427a805e81db06ac52440b580322d9c00fc01f01da009202bc19d13ed010e79a8ae2804b009402180b50032007c37886b71d4a3ccc2dc863100ae430429985610ed6333c00f85871e3638dc1da83bd01c616ac04e40b5804a010c2a28019003e015c8608533021e02d42b0876b199e161c78d8e370a2e0ef40718b5505de) (q (ReplayFast.packedGroup 6 0x9861de84c3044e42fc13b817d11ad096676088c084ab14d44db41cd83ae07342768de6849f3cb45674247a00a274a001d01f00063bda0ccc19913d508f62a58ebc844f089c56c42358a261db43758eaf1345089e2778ad284471e5c6d485df08a1086e788909b09de3ea45a0420f9cfe062a101ca6d13563b1c46741df930a156c28690a5127e1a740d080ef041e25a2021c01f0032010c11b41dd8a8e086a0c5ce17003e0064079c0f31309058e29a8ebf03b9014e61f87ff00a609747058c34828f080c12c412da07e1db2079c4c30d3a3194077c12d132502e6078897681630ecc29a81de810b17a46dc406f804a05ac053801f00de1adc26181131af2429449f83bd1a8e25f44b480ef132501e6277897280df007c012816b014e062c113838b0626130c03c8687203a328c1a085bd00de0214318849b0b2a1a62042c38b06260f0c05c407989860f0c1c58079016224fc1de8547214a090407180850ed60a0c78e892c810b0e2c18983c30986333c3ad8e1303ee25fc0b6848706e60a3c2f4868b0e9e36e434c84cb1946409c2ca84032052058c7e08d990dae021435340b187160c4c7208e630a8a09cc67d8ea30b8202c4079806e80f30c4c49f82230ed60a0c0a3823500f224c211ac97b112e3e9c4bf4223999e384c79e889a84373cb44bb418b814e009400f893f12d23ea44c941478a8e14d42b240f38b1a36e204dc23d14c1010e4b28fa912f100be0be8968804b0094046800d044500960b580a7001a00946ea869d18ca16fc5b386031719009611b80251309008e1d985350a9618dc2c482311b0a1e94187816d0dd60aec0c5400d801a00bc0468022805f0034021802f004501de17b89b6808705ac00680a700460e6402180011baa33c41ec83a70752051c04d807701e60b32021c0231d36086c4f980430a661bac3b6859e8437180c17c8ae6829f265c17c89a0801b0064006802f8d6e2f2a006c019011a00640b5823516e21f541cc814f13b2091c1cc84ed0456086c04c800d005d091e00a8b74847f2df427b8b5e829f31dc0a78e810196034424283470106073211ac019047e05ac74d82350faa276211ac3fd122e0be411a4241877a152c0fc8eb70dfa14d429887a913ce3a244f1423f814e2922005c00b03a908f600a8a64846f007c4ba422b96ca13dc5ab42258a6a14c44f14223803e26120e9c1d3149105ae0f28aec82a7160479640ef8d2205aa006c15301de003210dc505196d07960e180a71446086c04681e51616078427784991605079604e8b151d36270458c822309da0e6463b87d5160613dc0f28afa844714d42a588f31312159475e876b156a333c00b84c5203d079665b8153081a079407788228437023404e821b1d362c2c4e08b191f5214d41e08eb515ee08f413b421f9b723f04355421b813a3a6c3ea821b0a960e642b1876b199e2c641e08eb5203e1a2c0b68029051e1cdc57b834f1f55086e29a85311375085e0be9032841f05f461540a7814e083c7618fe303c1083e05381c2840f27047638ab484071d8476340a79e26029c59b80a7040e005c10180011fc6082634e820918c9083659b82098d222c6a103c207014e2402103c0a7040e413c100420784063b0c13f8207073a3f7c28580a704122732105c679063d081e05382031d8609fc1e383d70a16081c104c5471d7a2ae2103c2fb1349080e05381bc84032cdc35c8b3283df1db414140a783de029a0f9c26f121507be1e38cf0833313bc4f240a7814e007c3658930814f3c4c0f9801f1132007c35b81fb0332152466d80190a6a07642ad90a50a1a25dc4be85610eda1bac07883db1ab225bc0d480a7128a01ec848419999b6007c00c85350ab625e44c3854703de15843b686eb1e6a253c1ed8d590a1a25c40d48199014e251c03d8bc283f7007c08941f3803e07cc44c8549003207ec00b81ff9d7a252a0fdc1fb003207fc35e8cdb214907fe0fd85351ef61a4435e8d4712d107ee29a842883e7007c44d81f30d7a356417d894683e7007c44d82ff132107be27a84ef12fd07a62778b2483c32c2c57b826f163107462c48b511c4a27a20e1c01f12b906f600f89608377007c44c41b595a613dc56341b1803e24c20d5c6911c4a1d7c178419b937238944d84187923a3894482418383060dda0bfc31104723cdc0be8e548237061c08d414b801200140d2405f8856017a056cbcd175a10945e240659e26019203bc0d31e890196056807700ca0aa46ab83c5052d0196056806500ee356402d81aa80cb052c03286bd0d6e2d3452e8b9303622e3a042ce4104420e5c2c8833f01a605fc18a808482ff0e5c72483a9199502160b1901d0d0e16447228165062e021430f824b1cb1052e70b80ac81731a1c80e82c3068102b67898b2f015a40b44b3806500ee390405c89ef209202b41e282a90d6e2e4c0a5831114ba0d5411b8ccc82972cec519853b1c2241fa05cc0ad052601da056c0ad02962cbc03b80651ba214bc316904916223f9405c8b4d062206d20a5cb2f015a01940a58f13169a2e3c52e819b0361052e03280ad209201dc7208b1313e22dbc5a7853b1e260c444f883b114be37940b981f30dd102b61e18f171e262cbc1e180771c820194056837f07a62db45888a5d171e2e4c4f786b70a763a247d18de4815b2db452e80771c8227bc032853b056a) (ReplayFast.packedGroup 6 0x28f40908a650a92088a090c3af06fe0e4c1ce8a37050e0482111c3af1aae065c511819104620c4451b420f841e152c044819904462ddc13d82728447152c277827b16cd083e04480a1213505de01180a1145a152c4e6814384f62c8a068c0990a0a095c09180af01a20d1c0e785af02ee105420085fb08a104b60358222813f152c0968562811302840118089205a1af478b8dd507b238741da837f0286083c04f81b70192092e4d582f51381027e04f8a48841f2c8c51680c9139906de1d78b3f13be2a545b283110432308a01fccfb1d4616bc041839d05320a84125803e8113008c0db820f1d4604cc67d80bd011205d413b854b0d9e09e41e0828305162df40188b5e851709e4367801506060a2c0188a991d222c0a145ca8d1d222bea141c3af1d46008c5b88dd5002a2cfc390855f16020c443b583c51eb109e65c08b7500622d8213bc2791645083e0db810b0046083c13b828f13e509de0db820f0216008c14782f913823a4414a420f836e042c011828a836f022405081b71d4633ec09980bd02ea09dc52441b78142008c516826114ca1524107416394ca298400a8a2282af1e8407aca650486295a044c2910142022481686bd1e2e37541ec83b501ea050e75181c918d903d601180f5013e03240ab409f9346293c511809f146d03d651680c90505022601180a10522058c0238089218203d45c48b9516fa050c6ea8b5081eb3a8c67d85af010602f409985450a66187417c81b70abe1ea43b683030e8e1d4c234851d1baa03d454e8e91161503d607a8b411c4a2e0207ac4a117220a341ce8e910a0603d2146caa902862a0a044ca6114ae3a8c67d85af017a18740db87a90606299471280888193152c29980c910cd058e011829105260a342a5829713e6058c5be4297852232640ab839305f2355c4e041638192058a149c2910142008c5168a570a8e083e29989a3041e293a148c0a1149237545b38b6516ea050c59f428f8a9627642b1876d0dd61d24820813916f9055e4f2815713d50a36085828b9666273409c8b36850b08e463c403398aa2ea4637803318890a0e4e789c71392050c4e2405f9a5e3774707805e84ff119c7964279964a00c458f4277949e00c451e41759d4633ec2d780830ad210d40ba40318a660fb427b82770eda157c28d8519006109de3a38753107501ce059807284eb13bc5be427389de2d92044c9ff011228da138c18717b909b629983fc82c704f40b141398a9614d42b18015018904962b280c58ed6333c80f876d0dd614d41d980b1218e03140928003999e0f0409c800284d73cb44ef42618142292212cc5350a662672120c6e9043f333c3d0873b203d086e0118ab883a302844d1404d809a383c3bb41879a463bd2050cf130142061c2b48ec301ba247c2858148830f061c2b480a0830f061c0e885471e26008c10d8ab911c21a4c567421b8a6a008c4718ad115760796335856483a3151c0c38ebd0a6a3c4c31c8918830f061c4fb84c30d7a38340d5869d1985061e0508569030e15642a38d030d8a029c0e8821b0d26087c5668aff03ca2cf210fc5351d7a143c555421b8a6a3af42b2866b15a1074668180a70ab21b1426189f7043626d44df8b51075e0edc0e882a51ce9086e68189b703370be44e041878ab23c4c68186c5014e24940c388df11e2079448441879a063c4c47982f911c105c601189cc814309fc761817101423c4c68180a7030e066c10d8fe3043e09bc55e421f9d8e1ba43d08e251681066e5bc8ad50a8e3c4476041879a06029c0508f1311da247c0c388da82e32794050cf13033602840b890410dd61db41418ec30437247c3498b668143008c10d86eb0eda0a0c68180a11d86142c70640a18046086c375876d0506087c2988ec307622b6c586891f16920a9418883b70141087e7618b2a843741044818f211575066e7f18ec31a06029c29889f70a9206642b1876b0eda1e840cd821b137a022c4e8421b9c4a274a107cebf1c4106760d589f6830f3f8c48e8905033a061a0f2c08b1f65066e0cd89b283571a444e941719a06029a0abc9f713a6050e0be81aa810b0dcc147808510e1008e0c580230732055c1d383d080470c8410780a70286008c0c58e9b1345050e190820f03ca0ef4011802503163a6c046809b1cc62764190802503ca0ef404d84c303320904071827702da0a3c1b9874f1fcd026e261819913b209dc0be89d280470c8410780250986029c011909b0a6a07940c5808d0135008e190820f004a050c277818b04360e3c0b88259098607940468b7d00463c4210dc321041e009426180a70436050e0b88321041e07941de82590a6a0094261818b0ab63c7413b876d02da1bac85a81330732050a0b8c18b011a0c840c5820f004a130c113826103ca0ef429a827702da3adc071838f0626383414783731cc61d3c2f485eb02e2087a130c321041e00940f283bd0a6a09dc0be8ac284b30c8410780250a8e130c053826121360964507426184d60c8410781e5031609841c78313004a0f0c261855b04da0bdc6ec426d8a6a3c7485f876b1c262492135c321041e079429a80250986089c85f88e084c30764190820f004a151c26180a703ca098484d8f1d0eda1bac1358ec11b2d09ae190820f014e283a130c535077a0984135823d121509ae29a84c30ab605f413b823d1bb1)))) (q (q (ReplayFast.packedGroup 6 0x12430389f3010626aa009c00f0a9600fc29a8013073a025c75080272111004e00a802300be003c0d380231cd60e4c816804d04321b845418a770116004a02fca7d205a0bd40b5403f802a2ecc01f404d8d7a35da024c00b0ad205c201fc0150063002c2b4902d0495009e05e80e3218e1ba43758ccf0eda07d42b1816d020100166bf8e151a5e08b41178ddd004e013400285830e71005600a8097073a003c005856907a2355c1da80290a6a0ecc05881cd09da04cc04f4029833627ca00ac00f0016008c2a08e69002a00a429a810b0a96433455281d1155100a600a854b028500562b489ab0ad20c0c4f9400f801e028435e902d1c3a27fc17a8a22801f003c0058569014229942a488c11d7a268a007c031001615a4011803f073a0054283856702aa0f442a083c3078a003c0144015807e025c1ce825b001615a4050802307a20f0c1e28115005234bc12c812107ca13b4280801503c232640a7403f801615a40508303132a431413d89fa806302845304029812e0a8414c85df1a2a01ac03f400f9a9e3fac355400b80162b4c0078031005214c400586bd1c5223841fe8ab4801f00c400580a10d7a383400784ed036a089c0ba8040801f00c400580230d7a38745b583d91c1a40b455a8ac314da08e47c2800f18f2072c03e403180162b8c01880290a62002c47083fd156a3a441838a6c8063002c5718023001600fc01884ed00e206d2018c049007e33ec05e8ea3026600a42a585310016008c56780310abe2b1c3b580710f4207246738d57156901260058ae6807f002c014821b0a9600fc82086eb0eda093a01fc00b136d00ce1d8807480530284507800b807e002c0198023008e00a417b8b031d2202a201fc02900462c92019c0290142293c005854b1d7a2792005c00b123600a600580a100521af4019854519f62ecc71490bd1d4a3ccc706869f2046094405986290c4600fc0248bfd01d202540f040498046011c516828713fe288c1428a36807f1af47148bb311e60bd4467403380521af400580dd04e100a6014800b014200cc024803f14c2152c2988b9500be13bc29b81931a31017e29890bf162a3a441808aa4809300cc050803f14c2152c75e89f2807f0c14019c00b1246002c01982f911e500ce0058e910606233a014c0a100be00fc014800b034e008c76e8cfb0092022435e8bb3205a3a947998e0d204618a476482510146181401940898a6228f45af83fd15f63a440bb4083843217b461b405f807e00a402f8ea3026633ec05e80310a6213dc37a80831d222c02041c301152901ee58c8e911551017e0148ea3026633ec05e803104c100565238a4b13f600547488a18807f002c01f8910808b106408c403f8052002c751813319f602f401889188053002c05080291dca13dc3e1823d147900a600580290046028401f853102b6275a01fc531114a22e447c83b300bd00a6298800b00521af403d803f02b603740c3812913bd00fe0508023008a0ebc01f8075115901ee35e81a880eb14c402fc13d013d00fe44e8263117604f4018402980be14c40ad800b0142008c03a807b0112020c4f985310a96157c3b583af0eda1dc43a186eb0dea056c10383c50052100c01f82030b92091a044c5310a96157c3b887430eda1bac3b587a1199e1bd40ad8083203e27ac79183c1013613244f982070b9200fc4d540838a62056c4fb407b82b6273203ac5310469017e00580a10046017a022c0451141017e2988d751182158c3b686eb0f8a240c47f81391141011645a80c911f500fe03d85ed0865002e011808909da01d46ea803f0016026412b812301060e7483d812d00bd002e044800b007f00fc03a8dd5011213b401184ef008a026412b80d102462ca4041839d20f604b40528a9c808b022401f8bb3205a011202fcb25014a2a62005c4ed0046017c1ce80971d42422400581d680bf2d6459284ed00be02a68668a98814b08645ce8267185d020e04c800b196d01d601f808909da0284011902d0d7a375470e8b6b008201145928dff1531011627b80748083026412b8123015e037c0208045039e3ddc0a5407595f60bd4546403f811213b401180b5007e01c604c8ea31dba33ec21a815f0282032c242807107260e740df83cf0e420eb40cf80a50822113c03a85df097901c6751814119f6121421a809903aa01c4225403f811208fc05a8023008e3a8c76e8cfb007e05042428607010604ec1c981bf09da0be40c881970bc62c0c0528555083202a20cbc4f316b1064627b817786062a3209dc0cb09da355c0ea843f1ce60d1c12f8a88824328e451f8603142d02d60db8121041e05dc04484ed044606441c9839d032e08ac5be80990a960ebc13d80b505f22bf205ac53502761ba405a422b836e2e020cbc54b045506461118121041e022427682310132065c058819107822132118c1210446152c044822b84f608aa058c5350a9607340ea813302da434c0584223836e27920e8c565018b143c06241b7811213dc090820f02ee088c11881d10a9609ec0db41d183a2065a0dbc37f07260e740db41d1a0821ba4667816d0322074480f884c846305dc1078121011213dc11189f313ee152c118839d052908c61d78d57032e27040c882310622274a111c54b13ae09ec5ab41d18a96434c82041218142293c0e8820f02ee022405084f714c2) (q (ReplayFast.packedGroup 6 0xbc02980410402010435b803d1c3a07ea020c6b700b63874017800f0081016e01e802f0d6e014c53e86b7005e014c01e8e2900b605ac17a8ab880a738a400f403d807a1adc1ec40418032261201ec04103f6010410986b7008200f41c980531d8638a419083d707520ed42c38057013a01bc02e90731c02023c0698281176a181a02ec05d06220ec429a854b013a0b2405e857d0dd2333c06b81f880df0bd4028405d96aa1ae45a84053805e1bc2020c06f003201bc19086b71c1a40b402d8f17076a014c0208a7700fe26ac1d88a95150621b4536405380ba094c03e85010371010635b8321205a016c5b58041219a2ad2020c6b70642016c5b58d3f00de3b0c70682f500f6152c03a80830082014c0da85410d521e7c06c40838a0a14044db8ad30fb62b1a03ac05b0ad205d40da807480ff38342b48f3319f63a8c82885af037e0724220407d9e8e3a3c03f825080f70bd45074075a05a016c5b58e0d0ad23ccc75281751d463b2431481c50392094c3028bae80df00bc0078985005e1adc706902d00b6078456c82f5153901261a381310041010e18882a504320e04194402f8d6e38a4024802f0086008c02b8113040214d403a86b900de2c6203ac049005e015c02181130046080429a8b1500df2104789858680871adc70686b70092010c5e58200808701bc35c8b190d6e3874554804916aa3c4c021858680e326ac4d1804313a501be35b8e0d00922d441378b9480bf13bc401404f871e0c4c04986851fe9010e1c08042809340b402d8048809b130c8528931100625f2024c6b7009a003c024404d9796008a024c6b70092383482980308093413c017804912d224fc84680b88093413c26186b707b238741bf869d03c23194106804909861a74632804d15522a0c35680c2809b0bd40218ac28093283c17a89fe80870ef40bf402f805e07ec01786b7007b39040af402f8d6e1514261904f07ae0f9c0f681eb07b2003c1e1802f02a2077a017c5af038a3552009c0090032003c4c28013001e002401780430a66085c4b4402f801e00244c9803d00261724004802f001e07743b5898f128a346c181894c807b00f4004803f801e25da01ec02f001e00244ae89930c06263a014c00f12ee264c498894d005203c2017c0090032003c4c282150d7a004c0048019001e07c40d080ef0d3a00bc616403192ba251417a894c8053090406440138012002c004800f0032421c079400b801e24fa004c03f030200c429a800900160ef46ea80fc801700fc004854b006214d40b58b011e5a1db4375857d017a2ed2004c03f000a004c07b8a230052021c004808d0092298417e89fe801300fc00280130052002401e8bb5017a03dc0438dd5006214d40058a3706220ec452b809914ca03d43d286eb1c3e078c5278133036601341bf83568017002c516403f80620014037803f009e036c5b0853516be3c6451e404f807e2d8401f806f15f62d7c3018b56807f01bc01f82d1009e3a443038b9500f617b462e404f800a00fc06d82a9006237546ab8e7f078a3a44027805f146e01c427684f309ee295c52787e102d206fc01d4071877600c400285490a6a157c3b580f90f42396c6b1405f8a9214d410e403f806214d46ea803f16322d541db8f1301fa299201fc03100de3754789805f0a6a00fc28780310a6a0efc2a48b511f52007c69b8f0f0aca1e4c8198b3305ba0d443b583b10e4900fe018806f000a3754789805f077e14d45308163146e162427684f309ee00fc18887a514ae293c1d886c70916150415182fd009e27fc25c84b7073a38740aa81450d4206146f0405f8a9214d40b58a230aca1f6c02f406f80b6001202fc76b160604740f0403f89e6007c5164031800a00c401f404d8a0e063a024c39b02de398201fc03f1766001401f8049138226ac6ea8f8513a608e435e8c8a80930aa432180f91d3242241e48e8a807f001472089f3000a390401f804d0092180c4e0403f800a390415483c5007e152c0248e110ed609aa026c0ab000900f6248803c809306bc002403f9c820422018c0d503ce05041b7872f0026046a014cbb5010e0592013c019046d009605b80ec80470c84037401f8642009200ac12f0415004e0668158801f069c00f400b81b6029a002c005001e002c2b480a1002609542a585650eda1bac0118acf11c226dc3f88ab88027008c50289971412284434988b0801f002c00280230026003c04c8d9d15ce2b3c57186031569004e2a086bd205a37543538e1d0cfe1a0c0268f8505123114638825d05ae299a007c00f000a002c2b482550026152c005800515b22b9c567850102a5004e563854b0216008c27985630ed61db466787a10dd62b8c4db8ab910222b9c7eb857d1dee407c6738166801f028450780058016003c0098005002a152c75e85350a9615943b686eb1e6a2dd40628b7080270014009800b002b1af408f4013801615a44f98305001615a4456800b000a15a404c8d9d005100160138bb3004e003c2a580051d7a004c005856900461af42a08e6901ba24044678cc90029009e0078013000a152c75e853512462494287854b1d7a14d40928924800b00145d980310009005610c8bde800b0014009800f001601241d7856913e627dc2b488ad1f4e27041e285c913a640143b5859313bd0016005856913ae002c2b48023000a) (ReplayFast.packedGroup 6 0x340148fa9000e14cc59f40298e5a001e005902d000d0096012800a800f0024014800d1f52001400580071e322d42003c00b001a001401483c10f26038c15483c90012151c2b2876b05e609347878ccf203e131c39584550a8a012c3cc8007017500a6004800b005e1dac6678f3716aa0096006800501fe15140258799020a0bba00dc00d0026006c2b4889880370034009800b124a340c012800d122a00bc3b5803100160f1400682a900c5002600680050012005a005c00f009e010400d80290016029c006805192621a4c4bb404f801a00140058ec30082006c01480a71fc6042c00b800d04de1a7463281ab008f1a4c59f403f84de1a7463281ab007e2d02020c00b1e2622640058f13005200340028fe303e6005a01fc00d007d00a60078028807f011c82040298016029c00d8029006700cc0068013003224cc4bc889b00aa0792014c00d002600cc00589251fc600a2019c5350a662782014c00b001a004c00280170032029c34e802f18ca1db40ce86eb004f0ec4011cf0b16e9006e365800b803e00a4011800b0036009c0198039001e249a01cc00d001e24e434989368067003c44540298082006c0068005004e005c52480390ed61e8435e8e0d0485002e00d804f0015009e532801b804e010400d8029001a1af400c80dd0292247a014c027001a006c00280288037006c7018040804f006c01385690385009e0068027003609b42b4803e804f006c2b481ba804b006448f401b801a003c00c80570036008c028803300b209b4012802680b30034007816b12a61a4c4944033912e247c44880331111006e02b800d000a005c00d805902d627040198b0280b30034002801713b209b413990be80370034002801700ae006c0b588ed0066227a00dc00d000a005c4ec8925077a00346eb801a80af00640078537009e06ec4ae8025801a003c012826d00f242fa028c00d001e25e44af826d1135013e020800d07f60012020c04114c20144027804114ca0bfc006800f02d624d450c86930ad22662028c0410aee0064860800d0aca1dac3d0800d14ca339c511404f80822302026c2050a6d0106020804d16322c040b58019001a1a4c02785371379013e00685930ed6333c80f83c10a661e4c69b8f0f0b9a003c34684c712ba0394073800d02d61a4c02785691381013e00685330a96164c3b5821f1b9e115c667901f02f21db43a9816b0d2627044148b030a8a070439a404d801a09b416f800d04da0bfc5b940418032247c006800f0a96013447a888f0f6623c447583c11e5a14cc3c98f0f1a6e1dac3b6868d0d1e18d4667821f0ea6407c0bd8179098e373c22c80eb0db215342bd861b07e609fc05e80c7005a227c24f804111d9013649289230c062462019c00d09de00ca023c6eb03dd00f61ca81830d6206341244019801a006400080048063001444c402f8a8e00342b2401f80260036017801f001a1adc2c3859b031500be00f86b719b60034018802f00b2062c74d8399008e014481b801702d60bfc01e4047801a00bc02c86b7003e00c40c58e9b00ae3b1c3748ccf101605ac1cc9036807b089413a86f4803f00340188200801b00f40238d7900621e74053802307323a6c00f854702d6003402e909b1346051c5078ce104420bec4ff4047807a00c4516902d014d00f602d8d790f3a008c74d8399006205ac006802f0d6e00f40238fdb219618b471d868107a60ea47b18090808f276417b82270de900f602d879d00460e6474d803102d6003400f8d79005e1adc2ad8dd7007a3f6c1ed90cb0c5a338428486811a8e0f4c1108289075204347b18c00807b016c3ce80231d36011c01e803102d60ef4006801f0a9600bc35b804d1e6a1ba46678f3703ee05b44858399009e0c4c829808480b7017c018802f0d6e01bc15a902d1c76005c02d816b0a5e1bd2037c05f006201bc81682f702d501be0188ab880bf00c4017890080b707a47018ab88063016c01881fa80b7016c01886b71c52387404e82fb0425016e018802f00b101562a38549130d00c68168030809b00bc4704047805e22b201ec02f123100c601786b7006200f470183fb2196005c33d89c100be2c0a01ec031001e25740188ab5064200f40238bb3219a29da01ec031001e25745d98031156a00bc58082d301ba0c8435b8b6b00aa29da018c03d0d6e00c470183fb219619ec01780170a8e276400086b700b6336403787f103321bd44d14031806200f4007804d05ee2532026c6b71c3900c6007803d005e1adc0188e031ba20fec86580170a5e19ec026802f002e151c00086b719b2383402d806f0fe201c2037c6e90dd6333c3b6880b2136158202dc9df00be2d92029c2fb05ee27e2018c00f007a00c400c904f007e24fc29982f7180a1bd2018c6b7006200f40178ea30d3e0f640e281108063003c018803d0d6e0c845b58053005e037402d806f1d861a746328073033a27aa039cdc70a6a2b3c1d882a51d5e02fc3748bd71c46086453f406f805e03740e9828717ad016e03b880b0dee1bac0178535030e15f201ec02f06421adc037891f007a15147998ea50c5242f403981ec807b00bc453805b00de005c007803d00a622b4485818711c20ec42be82a520c501be007803d005e1adc70681f31249017601788c080b700bc47940538d6e3832020c543130100f644c802f8d6e))) (q (q (ReplayFast.packedGroup 6 0xcc07f8d6300b20c34010831d066d001e35f86b70062002c1e280ff1ac60c341548633066e3614825800700431d8c122802080631afc177800a802b1afc35e8014805f042c002804300963e9c024400782e600da000ce630002001c10a802d060e0bfc038401180621e140084025803e04dc01f4017802e0054003401780163a9485986450552015c1e2805900c619d401a83371e5e0202001c017005e000c0268617004a0112017c6e90fe2011a012cccf1f1e017a00cc019005a0c14017401980260194012800b003217240014025804a0032032c2f7005d005601683050029018e35090348033042c00c4025908e00946818064803300640038301005d016e0348e9e8027192c009405985520f141d6405183b20162026c6b700a2015201fc04f001d0046228805b002100c62268777002100ae0d68f250a8614dc026848b024e40442aa845d032a13ac34a802a802339dc008402f802a009603780011baa00bc02b800700ce00941e28074804b0004012800705f6002a017cec31baa006a012c073004a00cc02b806f0062000400380670d6e00e40178fa700c500be01f803d078a0aa470886e90fe200ba03ac6b70006005c007800d003e011c1d890210fe100960008025000d01ce807801880e3340c01e406f80023a6c002406780aa01443258e0d0027004c0208055005a019c070801506020062033c39d1cd600b2032c00b05ee0052009c0130036017e02f800c802700b40008007000640b40098551002e145c37b86eb0016011c007808b0fe200541fd801e80c71af4016405fa09e0c2408380550012002a02ec031018200ba02dc0ad175a10c42138ca880b30034365801e80af013c02ac007000300040324053800203b2028c0010205013e00082288097000449d404980022562023c00116d901160008b84808700044c640418002262a01fc00114f500f60008a74807700045354039800227f201bc001150100ce0008aa2806300044d4402f80022a4a016c001171d00a60008b12804f0b1467b40258002387435b8e91201e2ecc5c780011622008e0008f310005007e00089ee803b0004841401180022d72002c36f000a14dc00882a9078a3a446ea87e10fee033c1a3803b0022355c0e48ea28023001429b801d0002008c008801f06de001429b856907f61e347518cfb04fa13a40a080cf0042009c8288f87058a39e48598f330466374c1d683cf0049009e1c9869703aa3e5432480670ea1008e00880050a6e0e7429081fd0f1500461fd8001000a14dc28280110c0e007c7518cfb0392008c8598dd51e123a4c012c2651541008e2b4801f1baa4142008c0050a6e007c26d84d706de3b0c679839d1c3a0e9c0088049019e37847808d7a8023007c2b48e6320a20e7400285370a0a00445d98cfb216618bc67b8268803f001429b878d1d4633ec0a086b108820004002853719f63a8c0a086b10a4a0fec0e481c70f1a007c0118607019e0dbc2aa84190fe60114295892108f635cc1198265153e0bfc53a402387f6001429b8cfb1d46050435880cf0f1a0dbc70e8525022a155423e804500d614ac01b847a803f001429b83c306f200f42f5806b0f21001600f80051c4e05040a683c50d7e2a3c1ea87330ae5007e6ea84c30037000409f401980022a8200bc001169900560008ade801b000452e4005801a00140078013800208a4490400f80022cba002c6cb0009002e0008b10800b00140058bb307f6003c360800114ea2ac4477400f9d461af47068f331e0e33ec7528dd3075a0ed436080011d46050435e8e0d098633ec1fd9023034a2ecc00780531179003e35e8f330cf60fec2a28f5106423b745d9822d1c1a003c0748001098640ac34e8bf517fe05f40c48ac0801f000446e890711960ebc021400b8016003635f86fe8017000415880068013000482c400780022482002cea300061afc2b7400397260006000818b1cfe002a000c01f0002000c0de40018006002400680050002001c6ea8208800f2cdc001c00d0026005400d85490006005c003800d001e00640ff891e800f001c00a8003001e00644974003803600540018007001a130c27a80510955006e01880158006002400d800d000a000434e800b0a8e008c012853505520f142768007005e1db41d686eb002a38a40ae803e804b0024003819d18c9008e003800d13ee249429a83b10aca1db4375802280070034009800d004a1524001802d004e14d42b1876b0eda1e843758edf11323b0434980291299009e013802d801a00240168f1d0ed61e847128047121500b6006800500021a74004800703563192014c00d002e38944b24003804a1524006801b006614d41d885630eda1bac76f857d1fae00b409a80030a92003476085350ac61dac4a6800b079200341548e111a0600e2001c549001a158c3b5800b05a2000c014888a8067006c013c007036100960128031001a002478e876d0dd6009c4924031801e001c0194025800e27da00dcce90015001e0078007205a002a003c007003600944c7401b8036042c00c800701e500960058d03000e0094018893f001625342e48303128900c60128007127e002c11d89768053340c00540259326001e00d80070016003400280fb0062042c0008025005100c62b48576805300242a3800b001a001407d856502ae1daa003cdd50012) (ReplayFast.packedGroup 3 0x1e2a2800502160f5c1e181a300260072002c10b000e002435f8057000a043a003c6bf0d7a00b408586cb000e1a8400b86b70045001e3658007021641bc61886bf0d7a00b402b86b70a8a1aac0048005005e3a8c67d81611e1201840358011053a11e400540118d7e1af4365810b000e1514355800900ae41bc751800518620584835801100d6018467d8f09022e20d400d80d91cc600f2008c06100da0ffc67d8ea300ae001426185550fca0844015805b004e0042005c03900663e9c01e400982161a7c003c10b0d7e1af40038009002d001e35f8019002a18bc02986bf0d7a00b418382ff0016001c028400b8052)) (q (ReplayFast.packedGroup 1 0x32002c003000e00fc00f83b1004a0f0c00f802d009a0c1c18282ff1cc6017401e80330076076c1548e110dd1000e027810b003a003c0028003003d) (ReplayFast.packedGroup 0 0xc09580008007154c000c0550002085400980018032010400180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24034 : (runProg 6 (evenMask 217) (s24034,get4 s24034 0) p24034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h16 h40 h60 h80 h88 h96 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u96 (R u93 Z1530 93) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u61 := (R (R (R (R Z6319 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have good : Claims4 f s24034 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4298,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z773 u77 77) u80 80),(R Z5207 u127 127),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1763 u102 102),Z7100,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2675 u124 124)⟩,⟨⟨Z165,(R (R Z4712 u60 60) u124 124),Z165,Z165⟩,⟨(R u24 Z1008 24),Z5358,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z7582,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u126 Z2979 126)⟩,⟨⟨Z343,(R (R Z4835 u60 60) u124 124),Z343,Z343⟩,⟨(R u24 Z1213 24),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z2272,Z3488⟩,⟨⟨Z539,Z5042,Z539,Z539⟩,⟨Z1415,(R (R (R Z5851 u60 60) u124 124) u127 127),Z1415,Z1415⟩,(R u49 Z2505 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4397,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z920,Z5231,Z920,Z920⟩,⟨Z1821,(R (R Z7300 u16 16) u80 80),Z1821,Z1821⟩,Z2757⟩,⟨⟨Z189,Z4755,Z189,Z189⟩,⟨(R Z1041 u88 88),(R (R Z5409 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2159,Z7748,Z2159,Z2159⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4895 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1307,(R Z5620 u102 102),Z1307,Z1307⟩,(R u109 Z2313 109),Z3575⟩,⟨⟨Z561,Z5069,Z561,Z561⟩,⟨(R u29 Z1468 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2522,Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4476,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,(R Z5278 u102 102),Z960,Z960⟩,⟨Z1858,(R (R Z7417 u16 16) u80 80),Z1858,Z1858⟩,Z2820⟩,⟨⟨Z262,(R (R Z4781 u60 60) u124 124),Z262,Z262⟩,⟨Z1127,Z5449,Z1127,Z1127⟩,⟨Z2188,(R (R Z7814 u40 40) u104 104),Z2188,Z2188⟩,(R u96 Z3310 96)⟩,⟨⟨Z486,Z4942,Z486,Z486⟩,⟨(R Z1355 u94 94),(R (R Z5690 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u126 (R u109 Z2361 109) 126),Z3651⟩,⟨⟨Z599,(R (R Z5112 u60 60) u124 124),Z599,Z599⟩,⟨(R u29 Z1569 29),(R (R Z6840 u40 40) u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2557 113),(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4620 u102 102) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,(R (R Z5307 u60 60) u124 124),Z992,Z992⟩,⟨Z1943,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z1943,Z1943⟩,(R Z2888 u88 88)⟩,⟨⟨(R Z299 u102 102),(R (R Z4810 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1187,(R Z5502 u127 127),Z1187,Z1187⟩,Z2236,Z3417⟩,⟨⟨Z506,(R (R Z4988 u60 60) u124 124),Z506,Z506⟩,⟨Z1391,(R (R (R Z5787 u60 60) u124 124) u127 127),Z1391,Z1391⟩,(R (R Z2457 u16 16) u40 40),Z3722⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5164 u102 102) u127 127),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6963 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2612 113),(R (R Z4179 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4316,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5213 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,(R (R Z7180 u40 40) u104 104),Z1789,Z1789⟩,(R Z2680 u124 124)⟩,⟨⟨Z175,Z4733,Z175,Z175⟩,⟨Z1019,Z5376,Z1019,Z1019⟩,⟨Z2107,(R (R Z7608 u40 40) u104 104),Z2107,Z2107⟩,(R Z2996 u124 124)⟩,⟨⟨Z347,Z4845,Z347,Z347⟩,⟨(R (R u24 Z1222 24) u32 32),Z5573,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,(R Z2289 u124 124),Z3503⟩,⟨⟨Z544,Z5047,Z544,Z544⟩,⟨(R Z1437 u60 60),(R (R Z5857 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u113 Z2509 113),Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4409 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,Z5242,Z927,Z927⟩,⟨Z1828,(R (R Z7376 u40 40) u104 104),Z1828,Z1828⟩,(R u126 Z2771 126)⟩,⟨⟨Z193,Z4761,Z193,Z193⟩,⟨(R u93 Z1070 93),(R (R (R Z5416 u60 60) u124 124) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2166,(R (R Z7770 u40 40) u104 104),Z2166,Z2166⟩,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨⟨(R u65 Z434 65),Z4907,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R (R Z5640 u60 60) u124 124),Z1329,Z1329⟩,(R u109 Z2319 109),Z3593⟩,⟨⟨Z567,Z5083,Z567,Z567⟩,⟨(R u93 Z1490 93),(R (R Z6792 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2528 49),Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4510 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,(R (R (R Z5282 u60 60) u102 102) u124 124),Z970,Z970⟩,⟨(R Z1865 u104 104),(R (R Z7438 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R Z2835 u127 127)⟩,⟨⟨Z267,Z4792,Z267,Z267⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5474 u102 102),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z2209,Z3325⟩,⟨⟨Z492,Z4952,Z492,Z492⟩,⟨Z1360,(R Z5697 u127 127),Z1360,Z1360⟩,(R u45 Z2385 45),Z3674⟩,⟨⟨Z607,Z5121,Z607,Z607⟩,⟨(R u93 Z1590 93),Z6850,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2578 49),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4683 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z996 24),Z5321,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1948 u40 40),(R (R Z7468 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z308,Z4816,Z308,Z308⟩,⟨(R Z1195 u88 88),Z5515,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2240,Z3451⟩,⟨⟨Z510,(R (R Z4999 u60 60) u124 124),Z510,Z510⟩,⟨Z1396,(R (R Z5806 u102 102) u127 127),Z1396,Z1396⟩,(R (R Z2461 u16 16) u40 40),Z3756⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5179,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7010 u40 40) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2616 113),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4357 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5221 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1798 103),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2713 113)⟩,⟨⟨Z181,Z4738,Z181,Z181⟩,⟨Z1029,(R Z5383 u102 102),Z1029,Z1029⟩,⟨(R u109 Z2122 109),Z7617,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3018⟩,⟨⟨(R u24 Z359 24),(R (R Z4865 u60 60) u124 124),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1255 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2294 u124 124),Z3531⟩,⟨⟨Z548,(R Z5053 u127 127),Z548,Z548⟩,⟨(R u96 Z1444 96),(R Z5865 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2513 113),Z3843⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4418 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,Z5251,Z932,Z932⟩,⟨Z1838,(R (R Z7400 u16 16) u80 80),Z1838,Z1838⟩,(R Z2783 u102 102)⟩,⟨⟨(R u65 Z226 65),Z4769,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z5426,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2177,(R (R Z7797 u40 40) u104 104),Z2177,Z2177⟩,(R Z3234 u61 61)⟩,⟨⟨(R Z455 u77 77),(R (R Z4918 u60 60) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1336,(R Z5646 u127 127),Z1336,Z1336⟩,(R u45 Z2330 45),Z3613⟩,⟨⟨Z580,Z5090,Z580,Z580⟩,⟨(R u29 Z1506 29),Z6800,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2549 113),Z3992⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4579 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z983,(R Z5297 u127 127),Z983,Z983⟩,⟨(R Z1869 u104 104),(R (R Z7446 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u24 Z2847 24)⟩,⟨⟨Z284,(R Z4798 u127 127),Z284,Z284⟩,⟨Z1148,(R (R Z5480 u102 102) u127 127),Z1148,Z1148⟩,Z2217,Z3351⟩,⟨⟨Z498,Z4969,Z498,Z498⟩,⟨Z1376,(R (R Z5702 u60 60) u124 124),Z1376,Z1376⟩,(R u45 Z2398 45),Z3707⟩,⟨⟨(R Z614 u80 80),Z5132,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96),Z6864,(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96)⟩,(R u49 Z2588 49),Z4123⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4696,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1000 24),Z5330,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u103 Z2016 103),(R (R Z7485 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z332,Z4822,Z332,Z332⟩,⟨(R Z1199 u88 88),Z5526,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2246,Z3456⟩,⟨⟨Z517,(R Z5020 u127 127),Z517,Z517⟩,⟨Z1406,(R (R (R Z5811 u60 60) u102 102) u124 124),Z1406,Z1406⟩,(R (R Z2485 u80 80) u104 104),Z3761⟩,⟨⟨Z724,(R Z5186 u127 127),Z724,Z724⟩,⟨Z1730,(R (R Z7038 u16 16) u80 80),Z1730,Z1730⟩,Z2651,(R (R Z4242 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4366 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,(R Z5226 u102 102),Z894,Z894⟩,⟨(R u103 Z1809 103),(R (R Z7201 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2734⟩,⟨⟨Z185,(R (R Z4748 u60 60) u124 124),Z185,Z185⟩,⟨(R Z1036 u88 88),(R (R Z5400 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2152,(R (R Z7741 u40 40) u104 104),Z2152,Z2152⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z4873 u60 60) u102 102) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2302 45),Z3564⟩,⟨⟨Z557,Z5059,Z557,Z557⟩,⟨(R u96 Z1451 96),(R (R Z6756 u40 40) u104 104),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2517 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4459 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,(R Z5268 u102 102),Z941,Z941⟩,⟨Z1848,(R (R Z7410 u16 16) u80 80),Z1848,Z1848⟩,(R Z2810 u39 39)⟩,⟨⟨(R u65 Z239 65),Z4774,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1107 24),(R (R Z5440 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2184,(R (R Z7803 u40 40) u104 104),Z2184,Z2184⟩,Z3272⟩,⟨⟨Z472,(R Z4928 u102 102),Z472,Z472⟩,⟨Z1348,(R Z5671 u127 127),Z1348,Z1348⟩,(R u45 Z2336 45),Z3639⟩,⟨⟨(R Z590 u16 16),(R Z5101 u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1565 29),Z6812,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2553 113),Z4036⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4608 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z988,(R Z5302 u127 127),Z988,Z988⟩,⟨(R u45 Z1880 45),(R (R Z7454 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2868⟩,⟨⟨(R Z295 u102 102),(R Z4804 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1158 24),(R (R Z5496 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2222,Z3384⟩,⟨⟨Z502,Z4974,Z502,Z502⟩,⟨Z1386,(R (R Z5771 u60 60) u124 124),Z1386,Z1386⟩,(R u109 (R u103 Z2423 103) 109),Z3715⟩,⟨⟨Z671,(R Z5158 u102 102),Z671,Z671⟩,⟨(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96)⟩,(R u113 Z2602 113),Z4139⟩⟩,⟨⟨⟨Z158,(R Z4706 u127 127),Z158,Z158⟩,⟨Z1004,(R Z5339 u127 127),Z1004,Z1004⟩,⟨(R u103 Z2023 103),Z7500,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u103 Z336 103),Z4828,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1205 24),(R Z5531 u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z2255,Z3463⟩,⟨⟨Z525,(R (R Z5028 u102 102) u127 127),Z525,Z525⟩,⟨Z1410,(R Z5842 u127 127),Z1410,Z1410⟩,(R u49 Z2493 49),Z3767⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5193,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1753,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),Z1753,Z1753⟩,Z2664,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4302 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z774 u77 77) u80 80),Z5208,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1765,(R (R Z7148 u40 40) u104 104),Z1765,Z1765⟩,(R Z2676 u124 124)⟩,⟨⟨Z172,(R (R (R Z4726 u60 60) u124 124) u127 127),Z172,Z172⟩,⟨Z1009,(R (R Z5360 u60 60) u124 124),Z1009,Z1009⟩,⟨(R (R u103 Z2028 103) u104 104),Z7590,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u126 Z2989 126)⟩,⟨⟨(R u103 Z344 103),(R Z4837 u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1214 24),(R (R Z5569 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,Z2275,Z3489⟩,⟨⟨Z541,Z5043,Z541,Z541⟩,⟨Z1416,Z5853,Z1416,Z1416⟩,(R u113 Z2506 113),Z3794⟩⟩,⟨⟨⟨Z35,Z4400,Z35,Z35⟩,⟨Z921,(R (R Z5232 u60 60) u124 124),Z921,Z921⟩,⟨Z1822,(R (R Z7303 u16 16) u80 80),Z1822,Z1822⟩,(R u126 Z2762 126)⟩,⟨⟨Z190,Z4756,Z190,Z190⟩,⟨Z1042,(R Z5411 u127 127),Z1042,Z1042⟩,⟨Z2160,Z7749,Z2160,Z2160⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4898 u60 60) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1323,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1323,Z1323⟩,(R u109 Z2314 109),Z3581⟩,⟨⟨Z563,(R (R Z5070 u60 60) u124 124),Z563,Z563⟩,⟨(R u29 Z1477 29),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2523 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4502 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z967,(R Z5279 u102 102),Z967,Z967⟩,⟨Z1859,(R (R Z7419 u16 16) u80 80),Z1859,Z1859⟩,(R u103 Z2823 103)⟩,⟨⟨Z263,(R Z4783 u127 127),Z263,Z263⟩,⟨Z1128,(R (R Z5451 u60 60) u124 124),Z1128,Z1128⟩,⟨Z2189,(R (R Z7817 u40 40) u104 104),Z2189,Z2189⟩,Z3319⟩,⟨⟨Z488,Z4945,Z488,Z488⟩,⟨(R Z1356 u94 94),Z5693,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u109 Z2362 109),Z3656⟩,⟨⟨Z600,(R Z5114 u127 127),Z600,Z600⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6841,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R u113 Z2558 113),Z4066⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4655,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z993,(R Z5309 u127 127),Z993,Z993⟩,⟨(R Z1945 u40 40),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z300,(R Z4812 u127 127),Z300,Z300⟩,⟨Z1192,(R (R Z5503 u60 60) u124 124),Z1192,Z1192⟩,Z2237,Z3427⟩,⟨⟨Z507,(R Z4990 u127 127),Z507,Z507⟩,⟨Z1393,(R Z5797 u102 102),Z1393,Z1393⟩,(R Z2458 u16 16),Z3733⟩,⟨⟨(R Z696 u13 13),Z5174,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7000,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2613 113),(R (R Z4180 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4332,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5216,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1791 u39 39),(R (R Z7189 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u49 Z2682 49)⟩,⟨⟨Z176,Z4734,Z176,Z176⟩,⟨Z1023,Z5378,Z1023,Z1023⟩,⟨(R u109 Z2110 109),(R (R Z7611 u40 40) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2999⟩,⟨⟨Z353,(R (R Z4846 u60 60) u124 124),Z353,Z353⟩,⟨(R (R u24 Z1223 24) u32 32),(R (R Z5574 u60 60) u124 124),(R (R u24 Z1223 24) u32 32),(R (R u24 Z1223 24) u32 32)⟩,Z2290,Z3505⟩,⟨⟨Z545,(R (R Z5048 u60 60) u124 124),Z545,Z545⟩,⟨(R u96 Z1440 96),(R Z5859 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2510 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4410 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,Z5243,Z928,Z928⟩,⟨Z1832,Z7381,Z1832,Z1832⟩,Z2773⟩,⟨⟨(R u1 Z195 1),Z4764,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R Z5422 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2174,(R (R Z7771 u40 40) u104 104),Z2174,Z2174⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨(R u65 Z440 65),(R Z4912 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,(R Z5642 u127 127),Z1330,Z1330⟩,(R u109 Z2322 109),Z3594⟩,⟨⟨Z568,(R (R Z5085 u60 60) u124 124),Z568,Z568⟩,⟨(R u93 Z1493 93),Z6793,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2530 49),Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4512 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z972,(R (R Z5284 u102 102) u127 127),Z972,Z972⟩,⟨(R Z1866 u104 104),(R (R Z7443 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2840⟩,⟨⟨Z275,Z4794,Z275,Z275⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5475 u102 102),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,Z2210,Z3333⟩,⟨⟨Z495,Z4960,Z495,Z495⟩,⟨Z1368,Z5698,Z1368,Z1368⟩,(R u45 Z2386 45),Z3675⟩,⟨⟨Z611,Z5122,Z611,Z611⟩,⟨(R u93 Z1591 93),(R (R Z6856 u40 40) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2579 49),(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4684 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z997,Z5322,Z997,Z997⟩,⟨Z1949,(R (R Z7469 u16 16) u80 80),Z1949,Z1949⟩,Z2893⟩,⟨⟨(R Z323 u39 39),(R Z4817 u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1196 u88 88),Z5517,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2241,Z3452⟩,⟨⟨Z511,Z5014,Z511,Z511⟩,⟨Z1400,(R Z5807 u102 102),Z1400,Z1400⟩,(R Z2482 u104 104),Z3758⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R (R Z5180 u60 60) u124 124),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨Z1712,(R (R Z7011 u40 40) u104 104),Z1712,Z1712⟩,(R u113 Z2617 113),Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4358 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5222,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1799,(R (R Z7195 u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2714 113)⟩,⟨⟨Z182,Z4739,Z182,Z182⟩,⟨Z1030,(R Z5385 u102 102),Z1030,Z1030⟩,⟨Z2136,(R (R Z7705 u40 40) u104 104),Z2136,Z2136⟩,(R Z3023 u60 60)⟩,⟨⟨(R u24 Z365 24),(R Z4867 u127 127),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1281 93),(R Z5580 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2297 45),Z3545⟩,⟨⟨Z551,(R (R (R Z5055 u60 60) u124 124) u127 127),Z551,Z551⟩,⟨(R u96 Z1445 96),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2514 113),Z3845⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4420 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z933,Z5253,Z933,Z933⟩,⟨(R Z1843 u40 40),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z2787⟩,⟨⟨(R u65 Z227 65),Z4770,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1091,Z5427,Z1091,Z1091⟩,⟨Z2178,(R (R Z7798 u40 40) u104 104),Z2178,Z2178⟩,(R Z3235 u61 61)⟩,⟨⟨Z459,(R Z4920 u127 127),Z459,Z459⟩,⟨Z1337,(R (R Z5647 u60 60) u124 124),Z1337,Z1337⟩,(R u45 Z2331 45),Z3620⟩,⟨⟨Z585,Z5096,Z585,Z585⟩,⟨(R u29 Z1508 29),Z6807,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2550 113),Z3993⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4580 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z984,Z5298,Z984,Z984⟩,⟨(R Z1870 u104 104),(R (R Z7450 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u24 Z2849 24)⟩,⟨⟨Z285,Z4799,Z285,Z285⟩,⟨(R u24 Z1151 24),(R (R Z5491 u60 60) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,Z2219,Z3352⟩,⟨⟨Z499,(R Z4970 u102 102),Z499,Z499⟩,⟨Z1380,(R Z5704 u127 127),Z1380,Z1380⟩,(R u109 (R u103 Z2410 103) 109),Z3708⟩,⟨⟨Z615,(R (R Z5135 u60 60) u124 124),Z615,Z615⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z6865,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,(R u49 Z2589 49),Z4124⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4698 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1001 24),Z5334,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 Z2019 103),Z7490,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u103 Z333 103),(R (R Z4823 u60 60) u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1200,Z5527,Z1200,Z1200⟩,Z2247,Z3458⟩,⟨⟨Z518,(R Z5022 u102 102),Z518,Z518⟩,⟨Z1407,(R (R Z5813 u102 102) u127 127),Z1407,Z1407⟩,(R (R Z2486 u80 80) u104 104),Z3762⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5187 u60 60) u124 124),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1731,(R (R Z7053 u16 16) u80 80),Z1731,Z1731⟩,(R Z2652 u60 60),(R (R Z4243 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4368 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z900,Z5228,Z900,Z900⟩,⟨Z1815,(R (R Z7240 u40 40) u104 104),Z1815,Z1815⟩,Z2746⟩,⟨⟨Z186,(R Z4750 u127 127),Z186,Z186⟩,⟨(R Z1037 u88 88),Z5404,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2156,(R (R Z7742 u40 40) u104 104),Z2156,Z2156⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4886 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1293 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2303 45),Z3566⟩,⟨⟨Z558,Z5061,Z558,Z558⟩,⟨Z1453,(R (R Z6771 u40 40) u104 104),Z1453,Z1453⟩,(R u113 Z2518 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4460 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z957,Z5273,Z957,Z957⟩,⟨Z1852,(R (R Z7412 u16 16) u80 80),Z1852,Z1852⟩,(R u103 Z2816 103)⟩,⟨⟨(R Z244 u77 77),(R Z4775 u102 102),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 Z1108 24),(R Z5442 u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2185,(R (R Z7804 u40 40) u104 104),Z2185,Z2185⟩,(R u126 Z3304 126)⟩,⟨⟨Z475,Z4932,Z475,Z475⟩,⟨Z1349,(R Z5675 u102 102),Z1349,Z1349⟩,(R u45 Z2338 45),Z3641⟩,⟨⟨(R Z591 u16 16),Z5108,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1566 29),Z6817,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2554 113),(R (R Z4038 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,Z5303,Z989,Z989⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2871⟩,⟨⟨(R Z296 u102 102),Z4806,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1160,(R Z5498 u127 127),Z1160,Z1160⟩,Z2223,Z3385⟩,⟨⟨Z503,Z4975,Z503,Z503⟩,⟨Z1388,(R (R Z5776 u60 60) u124 124),Z1388,Z1388⟩,Z2435,Z3716⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5159 u102 102),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6939 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2603 113),Z4143⟩⟩,⟨⟨⟨Z160,(R Z4707 u127 127),Z160,Z160⟩,⟨Z1005,Z5347,Z1005,Z1005⟩,⟨(R (R u103 Z2024 103) u104 104),Z7516,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2946⟩,⟨⟨Z340,(R Z4829 u102 102),Z340,Z340⟩,⟨(R u24 Z1207 24),(R (R Z5548 u60 60) u124 124),(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z2257,Z3464⟩,⟨⟨Z530,Z5038,Z530,Z530⟩,⟨Z1411,(R (R Z5844 u60 60) u124 124),Z1411,Z1411⟩,(R u49 Z2497 49),Z3769⟩,⟨⟨(R Z750 u13 13),(R Z5199 u102 102),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1759 u102 102),(R (R Z7078 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2666,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4304 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z776 u77 77),Z5209,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1786 u39 39),Z7154,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R Z2678 u124 124)⟩,⟨⟨Z173,(R (R (R Z4727 u60 60) u124 124) u127 127),Z173,Z173⟩,⟨Z1017,(R Z5362 u127 127),Z1017,Z1017⟩,⟨(R u103 Z2029 103),(R (R Z7605 u40 40) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u126 Z2990 126)⟩,⟨⟨(R u103 Z345 103),Z4842,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1217 24),(R Z5571 u127 127),(R u24 Z1217 24),(R u24 Z1217 24)⟩,Z2277,Z3495⟩,⟨⟨Z542,(R (R Z5044 u60 60) u124 124),Z542,Z542⟩,⟨Z1421,(R (R Z5854 u60 60) u124 124),Z1421,Z1421⟩,(R u113 Z2507 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4402,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,(R Z5234 u127 127),Z922,Z922⟩,⟨Z1826,(R (R Z7306 u16 16) u80 80),Z1826,Z1826⟩,Z2764⟩,⟨⟨Z191,Z4758,Z191,Z191⟩,⟨(R u29 Z1044 29),(R (R Z5412 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2162,Z7750,Z2162,Z2162⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4902 u60 60) u124 124) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R (R Z5635 u60 60) u124 124),Z1327,Z1327⟩,(R u109 Z2315 109),Z3589⟩,⟨⟨Z564,Z5075,Z564,Z564⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6786 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2525 49),Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4503 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z968,(R Z5280 u102 102),Z968,Z968⟩,⟨Z1860,(R (R Z7422 u16 16) u80 80),Z1860,Z1860⟩,(R u103 Z2829 103)⟩,⟨⟨Z264,Z4785,Z264,Z264⟩,⟨Z1131,(R Z5453 u127 127),Z1131,Z1131⟩,Z2199,Z3320⟩,⟨⟨Z489,(R (R Z4949 u60 60) u124 124),Z489,Z489⟩,⟨(R Z1358 u94 94),Z5694,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u126 (R u109 Z2365 109) 126),Z3671⟩,⟨⟨Z605,Z5115,Z605,Z605⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z6848 u40 40) u104 104),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,Z2575,Z4068⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4663 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z994 24),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1946 u40 40),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z302,Z4813,Z302,Z302⟩,⟨Z1193,(R Z5505 u127 127),Z1193,Z1193⟩,Z2238,Z3432⟩,⟨⟨Z508,(R Z4993 u102 102),Z508,Z508⟩,⟨Z1394,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1394,Z1394⟩,(R (R Z2459 u16 16) u40 40),Z3735⟩,⟨⟨Z715,(R (R Z5175 u60 60) u124 124),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7001 u40 40) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2614 113),(R Z4187 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4336 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5218,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1796 103),(R (R Z7192 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2694 49)⟩,⟨⟨Z177,Z4735,Z177,Z177⟩,⟨Z1024,(R (R Z5379 u60 60) u124 124),Z1024,Z1024⟩,⟨(R u109 Z2116 109),Z7612,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3011⟩,⟨⟨Z354,Z4861,Z354,Z354⟩,⟨(R (R u24 Z1226 24) u32 32),(R Z5576 u127 127),(R (R u24 Z1226 24) u32 32),(R (R u24 Z1226 24) u32 32)⟩,(R Z2291 u124 124),Z3506⟩,⟨⟨Z546,(R Z5050 u127 127),Z546,Z546⟩,⟨Z1441,(R (R (R Z5861 u60 60) u124 124) u127 127),Z1441,Z1441⟩,(R u113 Z2511 113),Z3825⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4412 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,(R (R Z5244 u60 60) u124 124),Z930,Z930⟩,⟨Z1833,Z7397,Z1833,Z1833⟩,(R u126 Z2775 126)⟩,⟨⟨(R u1 Z206 1),(R (R Z4765 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1077 93),Z5424,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2175,Z7776,Z2175,Z2175⟩,Z3216⟩,⟨⟨(R u65 Z446 65),Z4914,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1333,Z5643,Z1333,Z1333⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3595⟩,⟨⟨Z573,(R Z5087 u127 127),Z573,Z573⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z6795,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,(R u49 Z2531 49),Z3980⟩⟩,⟨⟨⟨Z87,(R Z4556 u102 102),Z87,Z87⟩,⟨Z979,Z5294,Z979,Z979⟩,⟨(R Z1867 u104 104),(R (R Z7444 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2841⟩,⟨⟨Z276,Z4795,Z276,Z276⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5477 u102 102),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,Z2211,Z3337⟩,⟨⟨Z496,(R (R Z4963 u60 60) u124 124),Z496,Z496⟩,⟨Z1369,(R (R Z5699 u60 60) u124 124),Z1369,Z1369⟩,(R u45 Z2394 45),Z3677⟩,⟨⟨(R Z612 u80 80),(R (R Z5124 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z6857 u40 40) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2586 49),(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4692 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z998,(R (R Z5324 u60 60) u124 124),Z998,Z998⟩,⟨(R Z1950 u40 40),(R (R Z7473 u16 16) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u49 Z2895 49)⟩,⟨⟨Z329,Z4819,Z329,Z329⟩,⟨(R Z1197 u88 88),(R (R Z5518 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2242,Z3454⟩,⟨⟨Z512,Z5017,Z512,Z512⟩,⟨Z1401,(R (R (R Z5808 u60 60) u102 102) u124 124),Z1401,Z1401⟩,(R (R Z2483 u80 80) u104 104),Z3759⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R Z5182 u127 127),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,⟨Z1723,(R (R Z7012 u40 40) u104 104),Z1723,Z1723⟩,Z2647,(R Z4220 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4359 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5223,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1800,(R (R Z7198 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2719 113)⟩,⟨⟨Z183,(R Z4742 u102 102),Z183,Z183⟩,⟨Z1031,(R (R (R Z5387 u60 60) u102 102) u124 124),Z1031,Z1031⟩,⟨Z2150,(R (R Z7733 u40 40) u104 104),Z2150,Z2150⟩,Z3041⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4869 u102 102),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u93 Z1286 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2298 45),Z3546⟩,⟨⟨Z554,Z5057,Z554,Z554⟩,⟨Z1447,(R (R (R Z5870 u60 60) u124 124) u127 127),Z1447,Z1447⟩,(R u113 Z2515 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,Z5254,Z934,Z934⟩,⟨Z1846,(R (R Z7404 u16 16) u80 80),Z1846,Z1846⟩,Z2789⟩,⟨⟨(R u65 Z232 65),Z4771,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,(R (R Z5428 u60 60) u124 124),Z1095,Z1095⟩,⟨Z2182,(R (R Z7799 u40 40) u104 104),Z2182,Z2182⟩,(R Z3237 u61 61)⟩,⟨⟨Z465,Z4923,Z465,Z465⟩,⟨Z1343,(R Z5649 u127 127),Z1343,Z1343⟩,(R u45 Z2333 45),Z3633⟩,⟨⟨(R Z586 u16 16),Z5098,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1553,(R (R Z6810 u40 40) u104 104),Z1553,Z1553⟩,(R u113 Z2551 113),(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4595 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,Z5299,Z985,Z985⟩,⟨Z1871,(R (R Z7452 u16 16) u80 80),Z1871,Z1871⟩,(R u24 Z2853 24)⟩,⟨⟨Z287,Z4800,Z287,Z287⟩,⟨(R u24 Z1154 24),(R Z5493 u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2220,Z3357⟩,⟨⟨Z500,Z4972,Z500,Z500⟩,⟨Z1381,(R (R (R Z5706 u60 60) u124 124) u127 127),Z1381,Z1381⟩,(R u109 (R u103 Z2419 103) 109),Z3710⟩,⟨⟨(R Z616 u80 80),(R Z5137 u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R (R Z6902 u16 16) u80 80),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,(R u49 Z2590 49),Z4126⟩⟩,⟨⟨⟨Z139,(R (R Z4699 u60 60) u124 124),Z139,Z139⟩,⟨(R u24 Z1002 24),Z5335,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 Z2021 103),Z7494,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z334,(R Z4825 u127 127),Z334,Z334⟩,⟨(R u24 Z1202 24),Z5528,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2249,Z3460⟩,⟨⟨Z519,(R Z5023 u102 102),Z519,Z519⟩,⟨Z1408,(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127),Z1408,Z1408⟩,(R (R Z2487 u80 80) u104 104),Z3763⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5189 u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1735,Z7066,Z1735,Z1735⟩,Z2660,(R (R Z4244 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4374,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,Z5229,Z906,Z906⟩,⟨Z1818,(R (R Z7294 u16 16) u80 80),Z1818,Z1818⟩,Z2750⟩,⟨⟨Z187,Z4751,Z187,Z187⟩,⟨(R Z1038 u88 88),(R (R Z5405 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2157,(R (R Z7743 u40 40) u104 104),Z2157,Z2157⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4888 u127 127),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1299 93),(R Z5597 u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2306 45),Z3569⟩,⟨⟨Z559,(R Z5064 u102 102),Z559,Z559⟩,⟨(R u96 Z1456 96),(R (R Z6779 u16 16) u80 80),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2519 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4466 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R (R Z5274 u60 60) u124 124),Z958,Z958⟩,⟨Z1853,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),Z1853,Z1853⟩,Z2817⟩,⟨⟨Z247,Z4779,Z247,Z247⟩,⟨(R u24 Z1111 24),Z5447,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2186,(R (R Z7807 u40 40) u104 104),Z2186,Z2186⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z478,Z4933,Z478,Z478⟩,⟨Z1353,(R Z5676 u102 102),Z1353,Z1353⟩,(R u126 (R u109 Z2358 109) 126),Z3642⟩,⟨⟨Z593,Z5109,Z593,Z593⟩,⟨(R u29 Z1567 29),(R (R Z6831 u40 40) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2555 113),(R (R Z4040 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z990 24),(R (R Z5304 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2877⟩,⟨⟨(R Z297 u102 102),Z4808,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1164,Z5499,Z1164,Z1164⟩,Z2224,Z3390⟩,⟨⟨Z504,(R (R Z4976 u60 60) u124 124),Z504,Z504⟩,⟨Z1389,(R (R Z5780 u60 60) u124 124),Z1389,Z1389⟩,Z2447,Z3718⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z5161 u102 102),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6945 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2604 113),(R Z4156 u102 102)⟩⟩,⟨⟨⟨Z162,(R (R Z4710 u60 60) u124 124),Z162,Z162⟩,⟨(R u24 Z1006 24),(R (R Z5349 u60 60) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u103 Z2025 103) u104 104),Z7546,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R u103 Z341 103),Z4831,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1208 24),(R Z5552 u102 102),(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z2260,Z3465⟩,⟨⟨Z531,(R (R Z5039 u60 60) u124 124),Z531,Z531⟩,⟨Z1412,(R (R Z5847 u60 60) u124 124),Z1412,Z1412⟩,(R u49 Z2500 49),Z3773⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5203,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R Z1761 u102 102),(R (R Z7081 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2670,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4310 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5210,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1788 u39 39),(R (R Z7173 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2679 u124 124)⟩,⟨⟨Z174,(R (R (R Z4728 u60 60) u124 124) u127 127),Z174,Z174⟩,⟨Z1018,Z5375,Z1018,Z1018⟩,⟨(R u45 Z2084 45),(R (R Z7607 u40 40) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u126 Z2991 126)⟩,⟨⟨(R u103 Z346 103),Z4844,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1220 24),Z5572,(R u24 Z1220 24),(R u24 Z1220 24)⟩,Z2283,Z3498⟩,⟨⟨Z543,(R Z5046 u127 127),Z543,Z543⟩,⟨Z1427,(R Z5856 u127 127),Z1427,Z1427⟩,(R u113 Z2508 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4406,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R Z5238 u102 102),Z926,Z926⟩,⟨Z1827,(R (R Z7345 u40 40) u104 104),Z1827,Z1827⟩,(R u126 Z2769 126)⟩,⟨⟨Z192,(R Z4759 u102 102),Z192,Z192⟩,⟨Z1065,(R Z5414 u127 127),Z1065,Z1065⟩,⟨Z2165,(R (R Z7769 u40 40) u104 104),Z2165,Z2165⟩,(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩,⟨⟨(R u1 Z421 1),Z4904,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1328,Z5639,Z1328,Z1328⟩,(R u109 Z2318 109),Z3591⟩,⟨⟨Z565,Z5082,Z565,Z565⟩,⟨(R u93 Z1489 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2526 49),Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4504 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R Z5281 u102 102),Z969,Z969⟩,⟨Z1864,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z1864,Z1864⟩,(R u103 Z2832 103)⟩,⟨⟨Z265,(R Z4790 u102 102),Z265,Z265⟩,⟨Z1140,(R (R Z5470 u60 60) u124 124),Z1140,Z1140⟩,Z2205,Z3321⟩,⟨⟨Z491,(R Z4951 u127 127),Z491,Z491⟩,⟨(R Z1359 u94 94),(R (R Z5695 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u45 Z2383 45),Z3672⟩,⟨⟨Z606,Z5120,Z606,Z606⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6849,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,(R u49 Z2576 49),(R (R Z4110 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4664 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z995 24),Z5313,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1947 u40 40),(R (R (R (R Z7467 u16 16) u40 40) u80 80) u104 104),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z305,Z4814,Z305,Z305⟩,⟨Z1194,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1194,Z1194⟩,Z2239,Z3434⟩,⟨⟨Z509,Z4997,Z509,Z509⟩,⟨Z1395,(R (R (R Z5804 u60 60) u102 102) u124 124),Z1395,Z1395⟩,(R (R Z2460 u16 16) u40 40),Z3741⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R Z5177 u127 127),(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7009 u40 40) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2615 113),(R Z4188 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4356,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5219 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1797 103),(R (R Z7193 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2708 113)⟩,⟨⟨Z178,Z4737,Z178,Z178⟩,⟨Z1025,(R Z5381 u127 127),Z1025,Z1025⟩,⟨(R u109 Z2121 109),Z7614,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3016⟩,⟨⟨(R u24 Z356 24),Z4864,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1254,Z5577,Z1254,Z1254⟩,(R Z2293 u124 124),Z3521⟩,⟨⟨Z547,(R (R Z5051 u60 60) u124 124),Z547,Z547⟩,⟨Z1442,(R (R Z5863 u60 60) u124 124),Z1442,Z1442⟩,(R u113 Z2512 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4417 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z931,(R Z5249 u102 102),Z931,Z931⟩,⟨Z1834,(R (R Z7398 u16 16) u80 80),Z1834,Z1834⟩,(R u126 Z2778 126)⟩,⟨⟨(R u65 Z221 65),(R Z4767 u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z5425,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2176,Z7777,Z2176,Z2176⟩,(R Z3232 u61 61)⟩,⟨⟨(R u65 Z452 65),Z4915,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1335,(R (R Z5644 u60 60) u124 124),Z1335,Z1335⟩,Z2329,Z3596⟩,⟨⟨Z579,Z5088,Z579,Z579⟩,⟨(R u29 Z1505 29),Z6799,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2532 49),Z3984⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4576,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,(R (R Z5295 u60 60) u124 124),Z980,Z980⟩,⟨Z1868,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z1868,Z1868⟩,(R u24 Z2844 24)⟩,⟨⟨Z281,(R (R Z4796 u60 60) u124 124),Z281,Z281⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R (R Z5478 u60 60) u102 102) u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,Z2212,Z3339⟩,⟨⟨Z497,(R Z4965 u127 127),Z497,Z497⟩,⟨Z1370,(R Z5701 u127 127),Z1370,Z1370⟩,(R u45 Z2395 45),Z3706⟩,⟨⟨(R Z613 u80 80),(R Z5126 u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 Z1639 96),Z6863,(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R u49 Z2587 49),(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4694,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,(R Z5326 u127 127),Z999,Z999⟩,⟨(R u103 Z2015 103),(R (R Z7478 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u49 Z2907 49)⟩,⟨⟨(R u103 Z330 103),Z4821,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1198 u88 88),(R Z5520 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2243,Z3455⟩,⟨⟨Z513,(R (R Z5018 u60 60) u124 124),Z513,Z513⟩,⟨Z1402,(R (R Z5810 u102 102) u127 127),Z1402,Z1402⟩,(R Z2484 u80 80),Z3760⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R (R Z5184 u60 60) u124 124),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨Z1729,(R (R Z7015 u40 40) u104 104),Z1729,Z1729⟩,(R Z2649 u60 60),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4360 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z5225,Z883,Z883⟩,⟨(R u103 Z1808 103),(R (R Z7199 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2731 u125 125)⟩,⟨⟨Z184,Z4744,Z184,Z184⟩,⟨Z1035,Z5397,Z1035,Z1035⟩,⟨Z2151,Z7734,Z2151,Z2151⟩,Z3045⟩,⟨⟨Z380,(R Z4872 u102 102),Z380,Z380⟩,⟨(R u93 Z1287 93),(R Z5583 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2299 45),Z3563⟩,⟨⟨Z556,Z5058,Z556,Z556⟩,⟨(R u96 Z1450 96),(R (R Z6749 u16 16) u80 80),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2516 113),Z3857⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4458 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,(R (R Z5255 u60 60) u124 124),Z936,Z936⟩,⟨Z1847,(R (R Z7405 u16 16) u80 80),Z1847,Z1847⟩,Z2796⟩,⟨⟨(R u65 Z233 65),Z4772,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1096 24),(R Z5430 u127 127),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2183,(R (R Z7801 u40 40) u104 104),Z2183,Z2183⟩,Z3264⟩,⟨⟨Z471,Z4924,Z471,Z471⟩,⟨Z1347,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1347,Z1347⟩,(R u45 Z2334 45),Z3637⟩,⟨⟨(R Z588 u16 16),(R (R Z5099 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1564 29),Z6811,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2552 113),Z4030⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4603 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z986,(R (R Z5300 u60 60) u124 124),Z986,Z986⟩,⟨(R u45 Z1879 45),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2867⟩,⟨⟨Z290,Z4801,Z290,Z290⟩,⟨(R u24 Z1155 24),Z5495,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2221,Z3359⟩,⟨⟨Z501,Z4973,Z501,Z501⟩,⟨Z1383,(R (R (R Z5758 u60 60) u102 102) u124 124),Z1383,Z1383⟩,(R u109 Z2421 109),Z3712⟩,⟨⟨(R Z617 u80 80),(R (R Z5154 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96),(R (R Z6932 u16 16) u80 80),(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96)⟩,(R u49 Z2591 49),Z4136⟩⟩,⟨⟨⟨Z141,(R (R Z4700 u60 60) u124 124),Z141,Z141⟩,⟨Z1003,(R (R Z5337 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u103 Z2022 103),Z7495,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u103 Z335 103),Z4826,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1204 24),(R (R Z5529 u60 60) u124 124),(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2253,Z3462⟩,⟨⟨Z522,(R (R (R Z5026 u60 60) u102 102) u124 124),Z522,Z522⟩,⟨Z1409,(R (R Z5840 u60 60) u124 124),Z1409,Z1409⟩,(R u49 Z2490 49),Z3764⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R Z5191 u60 60) u124 124) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1736,(R (R Z7069 u16 16) u80 80),Z1736,Z1736⟩,Z2661,(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z5230,Z907,Z907⟩,⟨Z1820,(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),Z1820,Z1820⟩,(R Z2755 u62 62)⟩,⟨⟨Z188,Z4754,Z188,Z188⟩,⟨(R Z1040 u88 88),Z5408,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2158,(R (R Z7744 u40 40) u104 104),Z2158,Z2158⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4891 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1304,(R (R Z5614 u60 60) u124 124),Z1304,Z1304⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3572⟩,⟨⟨Z560,Z5067,Z560,Z560⟩,⟨(R Z1463 u124 124),(R (R Z6780 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u113 Z2521 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4468 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z959,(R Z5276 u127 127),Z959,Z959⟩,⟨Z1854,(R (R Z7416 u16 16) u80 80),Z1854,Z1854⟩,(R u103 Z2819 103)⟩,⟨⟨Z261,Z4780,Z261,Z261⟩,⟨Z1120,Z5448,Z1120,Z1120⟩,⟨Z2187,(R (R Z7808 u40 40) u104 104),Z2187,Z2187⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z483,(R (R Z4934 u60 60) u124 124),Z483,Z483⟩,⟨(R Z1354 u94 94),(R (R (R Z5677 u60 60) u102 102) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u109 Z2359 109),Z3649⟩,⟨⟨Z594,Z5111,Z594,Z594⟩,⟨(R u29 Z1568 29),Z6833,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2556 113),(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4619 u102 102) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z991,(R Z5306 u127 127),Z991,Z991⟩,⟨Z1931,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z1931,Z1931⟩,(R Z2887 u104 104)⟩,⟨⟨(R Z298 u102 102),Z4809,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1186,(R (R Z5500 u60 60) u124 124),Z1186,Z1186⟩,Z2225,Z3395⟩,⟨⟨Z505,(R Z4978 u127 127),Z505,Z505⟩,⟨Z1390,(R (R Z5783 u60 60) u124 124),Z1390,Z1390⟩,(R Z2456 u40 40),Z3719⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R (R Z5162 u60 60) u102 102) u124 124),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6958,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2605 113),Z4171⟩⟩,⟨⟨⟨Z164,(R (R Z4711 u60 60) u124 124),Z164,Z164⟩,⟨(R u24 Z1007 24),(R Z5354 u102 102),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u103 Z2026 103) u104 104),Z7551,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u126 Z2978 126)⟩,⟨⟨(R u103 Z342 103),Z4834,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1211 24),(R Z5555 u102 102),(R u24 Z1211 24),(R u24 Z1211 24)⟩,Z2270,Z3467⟩,⟨⟨Z536,(R Z5041 u127 127),Z536,Z536⟩,⟨Z1413,(R Z5849 u127 127),Z1413,Z1413⟩,(R u49 Z2502 49),Z3774⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5205 u60 60) u124 124),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1762,Z7093,Z1762,Z1762⟩,Z2673,Z4294⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24034 ok24034)
