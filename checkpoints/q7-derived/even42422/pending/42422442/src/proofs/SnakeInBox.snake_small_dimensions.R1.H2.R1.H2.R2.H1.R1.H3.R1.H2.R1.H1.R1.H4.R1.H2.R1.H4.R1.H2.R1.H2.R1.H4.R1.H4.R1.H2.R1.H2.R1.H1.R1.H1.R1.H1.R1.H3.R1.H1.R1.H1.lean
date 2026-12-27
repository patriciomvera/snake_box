import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37216 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 3547567) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 972861642219094152) (lf 6346436651858344083484) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719513) (lf 138551887888456) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509769) (lf 129754720993336) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 92919001325703) (lf 3293509) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005875298439) (lf 7084333437505344225310) (lf 127005875298439) (lf 127005875298439)) (node (lf 8657575993) (lf 129751499767816) (lf 8657575993) (lf 8657575993)) (lf 12987084341976450695256)) (node (node (lf 25840603750411) (lf 5756068777307456864272) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915460010125) (lf 9298077839840896450600) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502109321) (lf 9002893894868871446548) (lf 119310502109321) (lf 119310502109321)) (lf 1621353597059760168)) (node (node (lf 117108525670533) (lf 6346382606463792283672) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025331) (lf 1425454) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 1605700) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134706483601589))) (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (node (lf 120958896808076) (lf 7084333436405832597532) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564861) (lf 138552827412566) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 129755660517446) (lf 778315) (lf 778315))) (node (node (lf 7379454317793297612932) (lf 3539285) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112241161) (lf 7822284265248361283614) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 7231862344203410636812) (lf 117111747322053) (lf 117111747322053)) (lf 1990885)) (node (node (lf 783713206178758790) (lf 7084261372214724771856) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7449468943) (lf 98967589650476) (lf 7449468943) (lf 7449468943)) (node (lf 15772246155) (lf 1228822) (lf 15772246155) (lf 15772246155)) (lf 15906726059)) (node (node (lf 87421443301523) (lf 92369177608216) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 112162266251316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 1998964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577880247))) (node (node (node (lf 1543577607) (lf 3309861) (lf 1543577607) (lf 1543577607)) (node (lf 10773348927599370633253) (lf 7822284264148849655836) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 8389107757) (lf 90169080578056) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 135255903092846) (lf 8389369941) (lf 8389369941))) (node (node (lf 24740957921293) (lf 3514795) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104447402121) (lf 117658348077086) (lf 128104447402121) (lf 128104447402121)) (node (lf 6912925767) (lf 140747018862606) (lf 6912925767) (lf 6912925767)) (lf 16443580645)) (node (node (lf 10134659219) (lf 94567664025616) (lf 10134659219) (lf 10134659219)) (node (lf 4362461225) (lf 9298077842039919706156) (lf 4362461225) (lf 4362461225)) (node (lf 130305886822541) (lf 130851950936086) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590605)) (node (node (lf 6715326495144419672198) (lf 7822239225953552613400) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 112162400469046) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 9002758795676143108132) (lf 119311441748119) (lf 119311441748119)) (lf 1153060609204256988))) (node (node (node (lf 11208417415) (lf 3408183) (lf 11208417415) (lf 11208417415)) (node (lf 1026919682362613892) (lf 117658213859356) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4362592287) (lf 9002749773083725561864) (lf 4362592287) (lf 4362592287)) (lf 1826911)) (node (node (lf 112710479126669) (lf 3162487) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452171) (lf 95668786282536) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 101165002326036) (lf 40136939708425) (lf 40136939708425)) (lf 7986798663)) (node (node (lf 46732801187861) (lf 7822284257551779889168) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 9297978763947629002798) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 1359910) (lf 14430150867) (lf 14430150867)) (lf 131407344877742)) (node (node (lf 48932092846089) (lf 117657945423896) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515577) (lf 7896161332227578953792) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 118758396592166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889394241)))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 1138823) (lf 1138823)) (node (lf 972878684850651272) (lf 7822176177757792567324) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101716973658265) (lf 117661435084876) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709622493337) (lf 9076770962947600744504) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 92918464454789) (lf 3457353) (lf 92918464454789) (lf 92918464454789)) (node (lf 1035927981128999046) (lf 7084360459103108497438) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 106115624304824) (lf 140746616209416) (lf 106115624304824) (lf 106115624304824)) (lf 141302345490649)) (node (node (lf 87420906365067) (lf 6715299469142098378768) (lf 87420906365067) (lf 87420906365067)) (node (lf 846771849111306380) (lf 1376296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 972888033719779464) (lf 127553281785876) (lf 972888033719779464) (lf 972888033719779464)) (lf 1621353596925313064)) (node (node (lf 7822122132367603810436) (lf 7379400274593406222360) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 7896026217641687826484) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 134153572876356) (lf 134704470319301) (lf 134704470319301)) (lf 134705544077493))) (node (node (node (lf 10000343173) (lf 3473693) (lf 10000343173) (lf 10000343173)) (node (lf 1288081172555022350) (lf 9297942725255005323292) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1564843) (lf 2064508) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 140750776959046) (lf 1810643) (lf 1810643))) (node (node (lf 9814001136676590682123) (lf 3211609) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 31338833158153) (lf 9298023791147809767454) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111478853765) (lf 108861046964236) (lf 117111478853765) (lf 117111478853765)) (lf 133056612319460)) (node (node (lf 1140973577) (lf 6420223621556246741008) (lf 1140973577) (lf 1140973577)) (node (lf 131403384971407) (lf 7822239236948668891180) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710733) (lf 135249997512726) (lf 59928551710733) (lf 59928551710733)) (lf 1071986469458493610)) (node (node (lf 100615985504407) (lf 94568200896536) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772698647) (lf 117659824472116) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 129756868477016) (lf 65426915254343) (lf 65426915254343)) (lf 135805189939383))) (node (node (node (lf 2617368583) (lf 3309863) (lf 2617368583) (lf 2617368583)) (node (lf 99517413531813) (lf 9298023790048298139676) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559197) (lf 108860778528776) (lf 12953559197) (lf 12953559197)) (lf 8389369885)) (node (node (lf 42333143932933) (lf 3309923) (lf 42333143932933) (lf 42333143932933)) (node (lf 128105521160329) (lf 138549069316126) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023060679) (lf 101164599672846) (lf 127008023060679) (lf 127008023060679)) (lf 15906676933)) (node (node (lf 14161207443) (lf 95667175669776) (lf 14161207443) (lf 14161207443)) (node (lf 3020234769) (lf 117659287601196) (lf 3020234769) (lf 3020234769)) (node (lf 1062970472097464460) (lf 9445795897723312766998) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1135037413930598604)) (node (node (lf 7896026205551489900678) (lf 7822284261949826400280) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 116560447045686) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 8707745998485074772004) (lf 119311441649815) (lf 119311441649815)) (lf 1139544861982818492))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 56628003266567) (lf 138548935098396) (lf 56628003266567) (lf 56628003266567)) (node (lf 12953575607) (lf 91268592222216) (lf 12953575607) (lf 12953575607)) (lf 778327)) (node (node (lf 112711552835717) (lf 3309943) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 98967321215016) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 118757188632596) (lf 57730333745221) (lf 57730333745221)) (lf 16577798375)) (node (node (lf 99516071190675) (lf 7527172381168909221904) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 105564793733166) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 130853024677926) (lf 14430134419) (lf 14430134419)) (lf 16443662547)) (node (node (lf 10330573028832560971784) (lf 138548666662936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953558569) (lf 117660629778496) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348809) (lf 135251071254566) (lf 53332287348809) (lf 53332287348809)) (lf 141304224555201)))) (node (node (node (node (lf 1089541) (lf 3457297) (lf 1089541) (lf 1089541)) (node (lf 1279072875734867988) (lf 6420241642551826022428) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 864792845495992472) (lf 138552156323916) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008925627905638552) (lf 129755526299716) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 110512261111941) (lf 3457357) (lf 110512261111941) (lf 110512261111941)) (node (lf 31338833174565) (lf 98966650126366) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922744) (lf 9002677717688710758412) (lf 140750441922744) (lf 140750441922744)) (lf 1153045214564942040)) (node (node (lf 96217938927759) (lf 6198808649475800924176) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709974640019669132) (lf 7084333445201925619756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874296242312) (lf 140747421515796) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 128108541542568)) (node (node (lf 7822230220957885309060) (lf 7084261376612771282968) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025317) (lf 7896071253637961613364) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 127556637229126) (lf 134704738771141) (lf 134704738771141)) (lf 1103514964915290292))) (node (node (node (lf 11074117765) (lf 3408159) (lf 11074117765) (lf 11074117765)) (node (lf 122606218043535) (lf 98966515908636) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362575925) (lf 8559928836122088685576) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 129756868477016) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 7046897705) (lf 109961766567966) (lf 7046897705) (lf 7046897705)) (node (lf 125908377182341) (lf 140746884644876) (lf 125908377182341) (lf 125908377182341)) (lf 7047258149)) (node (node (lf 79724123619464) (lf 92368640737296) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071961176664260774) (lf 9297978762848117375020) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12249124496039062568972) (lf 7969741119849947774998) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 68726792429645)) (node (node (lf 118209782161559) (lf 95667712540696) (lf 118209782161559) (lf 118209782161559)) (node (lf 93694038668630720082395158) (lf 7527136373262611120182) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232641372183) (lf 140751984918616) (lf 52232641372183) (lf 52232641372183)) (lf 14020102025498824769596))) (node (node (node (lf 79187223900077411688054791) (lf 3211569) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 125906229469349) (lf 7822338307344378200092) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091061) (lf 129751499767816) (lf 16980091061) (lf 16980091061)) (lf 15101304989)) (node (node (lf 112709673787531) (lf 3309929) (lf 112709673787531) (lf 112709673787531)) (node (lf 8560118005452542083208) (lf 8264916056523206393896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 126458200129735) (lf 127552879132686) (lf 126458200129735) (lf 126458200129735)) (lf 15369543845)) (node (node (lf 15944596496403) (lf 98965710602256) (lf 15944596496403) (lf 15944596496403)) (node (lf 1369129474180055056) (lf 138550008840236) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1504262754990112838) (lf 108862657576996) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 9298226494919463764140)) (node (node (lf 31337759301653) (lf 7822320290746845429784) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802505322663) (lf 1490998) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 9003074047650059616292) (lf 135804116164759) (lf 135804116164759)) (lf 17248936127))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 40134926016521) (lf 40134926016521)) (node (lf 10847144912193109417990) (lf 7822176178857304195102) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12819292335) (lf 7305739390291907379208) (lf 12819292335) (lf 12819292335)) (lf 1843423)) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020201997) (lf 100066832859176) (lf 3020201997) (lf 3020201997)) (node (lf 12101460469257547055112) (lf 140747421515796) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16040911047)) (node (node (lf 117110136283283) (lf 116557896908816) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864357) (lf 109962840309806) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 108863999754296) (lf 46734814781461) (lf 46734814781461)) (lf 16309182643)) (node (node (lf 101715094462601) (lf 6641539521041959993372) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953542169) (lf 1572928) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 107764488110136) (lf 53332287332377) (lf 53332287332377)) (lf 3195139)))) (node (node (node (node (lf 4630585349) (lf 3211543) (lf 4630585349) (lf 4630585349)) (node (lf 121506572181645) (lf 94568469331996) (lf 121506572181645) (lf 121506572181645)) (node (lf 516157) (lf 138552693194836) (lf 516157) (lf 516157)) (node (lf 778333) (lf 140750642741316) (lf 778333) (lf 778333))) (node (node (lf 110512261243017) (lf 3457359) (lf 110512261243017) (lf 110512261243017)) (node (lf 2751782921) (lf 7379517371482252951582) (lf 2751782921) (lf 2751782921)) (node (lf 42336097181701) (lf 118756651761676) (lf 42336097181701) (lf 42336097181701)) (lf 843877)) (node (node (lf 711647915559436422) (lf 85771570872336) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3154468879) (lf 9297942734051098345516) (lf 3154468879) (lf 3154468879)) (node (lf 876619) (lf 91269531746326) (lf 876619) (lf 876619)) (lf 1925227)) (node (node (lf 47832447000599) (lf 6641584554839210524696) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322458773) (lf 8265042163909842763828) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1769560) (lf 134704470204565) (lf 134704470204565)) (lf 1684411689229664310))) (node (node (node (lf 13221798021) (lf 3178789) (lf 13221798021) (lf 13221798021)) (node (lf 122058542669966) (lf 7527091322972686172188) (lf 122058542669966) (lf 122058542669966)) (node (lf 4094074925) (lf 82472499068936) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 134155988795496) (lf 6510321741) (lf 6510321741))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 92919941079177) (lf 112160789856286) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276696404100) (lf 1163278) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7852564549)) (node (node (lf 9731948680) (lf 6715389541134645952528) (lf 9731948680) (lf 9731948680)) (node (lf 8781505959233624260750) (lf 105564659515436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 9076626829067826954262) (lf 112713566560397) (lf 112713566560397)) (lf 110016824868412175078228012)) (node (node (lf 100615985488007) (lf 7379508360984463310872) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407757334) (lf 9298023804341949300790) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511405016791359471638) (lf 140753327095916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 141304224719037))) (node (node (node (lf 13355786375) (lf 3375413) (lf 13355786375) (lf 13355786375)) (node (lf 125906229436549) (lf 116558702215196) (lf 125906229436549) (lf 125906229436549)) (node (lf 9298023808193998979228) (lf 6125057697579801018376) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16980353229)) (node (node (lf 86321394720901) (lf 3309935) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154468875) (lf 6715398561528040243240) (lf 3154468875) (lf 3154468875)) (node (lf 126458200121478) (lf 82473304375316) (lf 126458200121478) (lf 126458200121478)) (lf 7047274567)) (node (node (lf 29139004497941) (lf 7822239221555506102288) (lf 29139004497941) (lf 29139004497941)) (node (lf 11289920813158069854226) (lf 7084369475098456277038) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1728595) (lf 129753378816036) (lf 1728595) (lf 1728595)) (lf 7449927727)) (node (node (lf 48932092846103) (lf 112160387203096) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925142) (lf 109964048269376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 9445561719338782097446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140753998954686))) (node (node (node (lf 79791760605869319544422404) (lf 3522881) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 100616656707719) (lf 7084324430306089467934) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564847) (lf 108860778528776) (lf 1564847) (lf 1564847)) (lf 1826975)) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 105564391079976) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906183) (lf 9002758786880050085908) (lf 128107668906183) (lf 128107668906183)) (lf 15503777959)) (node (node (lf 99516071190661) (lf 123154966773776) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 116559910174766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 129754720993336) (lf 64327403610133) (lf 64327403610133)) (lf 68727329169461)) (node (node (lf 119307280490633) (lf 7895918118056491204636) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719541) (lf 117661166649416) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691792317210438467608) (lf 9002902921859335503928) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326211))))) (node (node (node (node (node (lf 1106053) (lf 3358983) (lf 1106053) (lf 1106053)) (node (lf 972878684850667668) (lf 6641584557038233780252) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107875993) (lf 116561923440716) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709622509721) (lf 130854232637496) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110511187370119) (lf 3162439) (lf 110511187370119) (lf 110511187370119)) (node (lf 819750800968704134) (lf 7527055295275178770462) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11806492703664705601592) (lf 130851011411976) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1585337444088922204)) (node (node (lf 2080497675) (lf 5829855753602429288464) (lf 2080497675) (lf 2080497675)) (node (lf 130304812884133) (lf 116559507521576) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 108861583835156) (lf 128106595131529) (lf 128106595131529)) (lf 13282128667113555558440)) (node (node (lf 117110136348821) (lf 6420169582758764707864) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 138550143057966) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 118760409858116) (lf 119311307530437) (lf 119311307530437)) (lf 139104664461525))) (node (node (node (lf 4630683653) (lf 3375389) (lf 4630683653) (lf 4630683653)) (node (lf 990895282651824268) (lf 7822203199355556839452) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548467) (lf 138552827412566) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 130855172161606) (lf 680011) (lf 680011))) (node (node (lf 7379454317793767399558) (lf 3359063) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825541157) (lf 7896071241543333707806) (lf 3825541157) (lf 3825541157)) (node (lf 125907840344261) (lf 101164465455116) (lf 125907840344261) (lf 125907840344261)) (lf 1925351)) (node (node (lf 1187857) (lf 86871082516496) (lf 1187857) (lf 1187857)) (node (lf 61026049777679) (lf 98967589650476) (lf 61026049777679) (lf 61026049777679)) (node (lf 128656552321162) (lf 118757322850326) (lf 128656552321162) (lf 128656552321162)) (lf 16040943819)) (node (node (lf 100615582834835) (lf 6420241640352802766872) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 116560312827956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 2015350) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577781975))) (node (node (node (lf 2617319431) (lf 3162407) (lf 2617319431) (lf 2617319431)) (node (lf 10773348923201055662084) (lf 7896071240443822080028) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8389107741) (lf 91268592222216) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 140753461313646) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143965709) (lf 3539297) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716168319113) (lf 117658348077086) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839052807) (lf 7305658328797149446158) (lf 5839052807) (lf 5839052807)) (lf 15638241477)) (node (node (lf 12013707411) (lf 9297933711458680799248) (lf 12013707411) (lf 12013707411)) (node (lf 3154452497) (lf 116559775957036) (lf 3154452497) (lf 3154452497)) (node (lf 1062970472097464516) (lf 134150485868566) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104127590573)) (node (node (lf 7895918115861830975622) (lf 100065759117336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 112162400469046) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881991) (lf 9445480653445977653284) (lf 122610110881991) (lf 122610110881991)) (lf 1153060609204256956))) (node (node (node (lf 13355901063) (lf 3424567) (lf 13355901063) (lf 13355901063)) (node (lf 1026919682631049348) (lf 9298122869240100470812) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4228309039) (lf 9445471630853560107016) (lf 4228309039) (lf 4228309039)) (lf 6510338135)) (node (node (lf 112711552868493) (lf 3211639) (lf 112711552868493) (lf 112711552868493)) (node (lf 15772016811) (lf 6715425583125804515368) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745223) (lf 107762072190996) (lf 57730333745223) (lf 57730333745223)) (lf 7986798631)) (node (node (lf 83418980840614172431630340) (lf 105562780467216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 7527136368864564609070) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 118758396592166) (lf 16309199059) (lf 16309199059)) (lf 1990771)) (node (node (lf 10330573011789929414664) (lf 123155503644696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558581) (lf 116561118134336) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 129753513033766) (lf 1777753) (lf 1777753)) (lf 17249050849)))) (node (node (node (node (lf 1204359) (lf 3522827) (lf 1204359) (lf 1204359)) (node (lf 1286173) (lf 7895963154052764991516) (lf 1286173) (lf 1286173)) (node (lf 106115288604825) (lf 117661435084876) (lf 106115288604825) (lf 106115288604825)) (node (lf 119311307448473) (lf 108864805060676) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 110510650499205) (lf 3375437) (lf 110510650499205) (lf 110510650499205)) (node (lf 1035927981531652230) (lf 7379508364282998194206) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1153027620231151800) (lf 9445777875628221857800) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 141302345474265)) (node (node (lf 96216999387275) (lf 7895891089861657165840) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062952877763674276) (lf 138549740404776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 129752305074196) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 128108608430249)) (node (node (lf 7822230220957885309074) (lf 85772107743256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 100067638165556) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 140750642741316) (lf 117112149942421) (lf 117112149942421)) (lf 1135041812513980628))) (node (node (node (lf 11074084997) (lf 3490077) (lf 11074084997) (lf 11074084997)) (node (lf 1288081174635470870) (lf 6715425576528734748700) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1466539) (lf 76974940848136) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 8560262136579375169606) (lf 1810635) (lf 1810635))) (node (node (lf 9597722763) (lf 3293529) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999397) (lf 7527172388865490616350) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907571875973) (lf 118756651761676) (lf 125907571875973) (lf 125907571875973)) (lf 1876069)) (node (node (lf 1140957193) (lf 6715371526736136437776) (lf 1140957193) (lf 1140957193)) (node (lf 131404458746023) (lf 7896026213243641315372) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 140747555733526) (lf 59928551661581) (lf 59928551661581)) (lf 1941613)) (node (node (lf 118208171548823) (lf 94568200896536) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508519) (lf 1474612) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 130856380121176) (lf 48934106488855) (lf 48934106488855)) (lf 1112522164304265398))) (node (node (node (lf 2617434119) (lf 3326247) (lf 2617434119) (lf 2617434119)) (node (lf 95119098552453) (lf 7822320292945868685340) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980123837) (lf 1114120) (lf 16980123837) (lf 16980123837)) (lf 15101305045)) (node (node (lf 42334217805837) (lf 3342691) (lf 42334217805837) (lf 42334217805837)) (node (lf 828755251310133384) (lf 138549069316126) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118210990497927) (lf 107761669537806) (lf 118210990497927) (lf 118210990497927)) (lf 15906676901)) (node (node (lf 14161436819) (lf 9297942718657935556624) (lf 14161436819) (lf 14161436819)) (node (lf 4362444817) (lf 117659287601196) (lf 4362444817) (lf 4362444817)) (node (lf 8707854107422429315212) (lf 91270471270436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1135037413930598572)) (node (node (lf 7896026205551422750854) (lf 7896071238244798824472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 9298113876334496874550) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 8707755005684329529380) (lf 135804250415255) (lf 135804250415255)) (lf 17249001711))) (node (node (node (lf 13745036271623) (lf 3391803) (lf 13745036271623) (lf 13745036271623)) (node (lf 10847144912193109426215) (lf 6346436652957855711262) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12953575599) (lf 8560036922513145774088) (lf 12953575599) (lf 12953575599)) (lf 6376054815)) (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (node (lf 3020251173) (lf 98967321215016) (lf 3020251173) (lf 3020251173)) (node (lf 48933166948361) (lf 127553281785876) (lf 48933166948361) (lf 48933166948361)) (lf 15638257863)) (node (node (lf 117108257235091) (lf 109960827043856) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638579221) (lf 105564793733166) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309182611) (lf 134151559610406) (lf 16309182611) (lf 16309182611)) (lf 16443662515)) (node (node (lf 84122774184073) (lf 138548666662936) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 117660629778496) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348761) (lf 140748629475366) (lf 53332287348761) (lf 53332287348761)) (lf 141304157438144)))) (node (node (node (node (lf 872488965) (lf 3522833) (lf 872488965) (lf 872488965)) (node (lf 1279072875734867980) (lf 6715389547731715719196) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 833265998702641304) (lf 117661971955796) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 977398781112287384) (lf 130855037943876) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 92919001391241) (lf 3490125) (lf 92919001391241) (lf 92919001391241)) (node (lf 22542605918217) (lf 98966650126366) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441906360) (lf 90169349013516) (lf 140750441906360) (lf 140750441906360)) (lf 140752589668572)) (node (node (lf 96217938911371) (lf 6346382602065745772560) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877763625100) (lf 8264925065921484406828) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 9003074038853966594068) (lf 1663051) (lf 1663051)) (lf 1049465172316979368)) (node (node (lf 1237015) (lf 86871619387416) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 105565196386356) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 129755660517446) (lf 119311307415701) (lf 119311307415701)) (lf 1135041811574325428))) (node (node (node (lf 13221601413) (lf 3440927) (lf 13221601413) (lf 13221601413)) (node (lf 104464276177038) (lf 98966515908636) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362575917) (lf 81372987424776) (lf 4362575917) (lf 4362575917)) (node (lf 122060556353738) (lf 130856380121176) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 7046766601) (lf 9298059819944828796958) (lf 7046766601) (lf 7046766601)) (node (lf 1026937276964864197) (lf 81373390077966) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7852630117)) (node (node (lf 79724123619464) (lf 92368640737296) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071952929991475342) (lf 7822284272944942678060) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12249124504285601153036) (lf 7305739397988488773654) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 68726792233005)) (node (node (lf 100615985488019) (lf 9297942723055982067736) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 7896071254737473241142) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 140753058660456) (lf 65426780905495) (lf 65426780905495)) (lf 14020102025498287898684))) (node (node (node (lf 9597689991) (lf 3244337) (lf 9597689991) (lf 9597689991)) (node (lf 99517413499013) (lf 112160655638556) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 130851011411976) (lf 12684992669) (lf 12684992669)) (lf 14832804045)) (node (node (lf 95118293049483) (lf 3178861) (lf 95118293049483) (lf 95118293049483)) (node (lf 1044936279962468488) (lf 94569274638376) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 117661167575174) (lf 129751902421006) (lf 117661167575174) (lf 117661167575174)) (lf 9003074085041038983332)) (node (node (lf 29138736029715) (lf 98965710602256) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369129474045837328) (lf 6715425586424339398702) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1504253957554880526) (lf 1343524) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 1135037413527748780)) (node (node (lf 48929945346069) (lf 109961363914776) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968320663) (lf 138550679928886) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 7305739406784581795878) (lf 135804653068487) (lf 135804653068487)) (lf 16577847519))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059377319) (lf 92369580261406) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 101164197019656) (lf 12819292319) (lf 12819292319)) (lf 15101321375)) (node (node (lf 7527046286980976582794) (lf 3391869) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7315234853) (lf 9297978760649094119464) (lf 7315234853) (lf 7315234853)) (node (lf 119310502125765) (lf 9002749779680795328532) (lf 119310502125765) (lf 119310502125765)) (lf 16040911015)) (node (node (lf 86321931657349) (lf 116557896908816) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 112161863598126) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 1507384) (lf 64327135158293) (lf 64327135158293)) (lf 1108019665060905138)) (node (node (lf 119307280507017) (lf 7084261378811794538524) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638497305) (lf 138551351017536) (lf 31339638497305) (lf 31339638497305)) (node (lf 48933972287513) (lf 108863999754296) (lf 48933972287513) (lf 48933972287513)) (lf 3219847)))) (node (node (node (node (lf 1409392645) (lf 3375385) (lf 1409392645) (lf 1409392645)) (node (lf 103364630315148) (lf 9297933718055750565916) (lf 103364630315148) (lf 103364630315148)) (node (lf 499755) (lf 138552693194836) (lf 499755) (lf 499755)) (node (lf 761939) (lf 9003074065242245660740) (lf 761939) (lf 761939))) (node (node (lf 6198790635083801870468) (lf 3539279) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7046766631) (lf 100066161770526) (lf 7046766631) (lf 7046766631)) (node (lf 11953940561512800755716) (lf 129751768203276) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1594336947366314084)) (node (node (lf 783705509597364358) (lf 6198817656675055681552) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4228243495) (lf 6715425585324827770924) (lf 4228243495) (lf 4228243495)) (node (lf 614411) (lf 101165136543766) (lf 614411) (lf 614411)) (lf 7449976939)) (node (node (lf 47830836371475) (lf 6715371531134182948888) (lf 47830836371475) (lf 47830836371475)) (node (lf 6936804533563976614036) (lf 109963242962996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 1900648) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13798700558169410289718))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 999903581552427150) (lf 7896026204447548293148) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4094074909) (lf 6124994647185017716744) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 130857722298476) (lf 8389402717) (lf 8389402717))) (node (node (lf 15944059559947) (lf 3440993) (lf 15944059559947) (lf 15944059559947)) (node (lf 128104447402149) (lf 112160789856286) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026937276964839556) (lf 118756785979406) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7852564517)) (node (node (lf 9731932296) (lf 7084324422609508073488) (lf 9731932296) (lf 9731932296)) (node (lf 3154485289) (lf 9298023798844391161900) (lf 3154485289) (lf 3154485289)) (node (lf 130305886871693) (lf 107762206408726) (lf 130305886871693) (lf 130305886871693)) (lf 139104127639757)) (node (node (lf 118208171532423) (lf 98966247473176) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 7896107283534492270646) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 6789149506826970382372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141304224653533))) (node (node (node (lf 10134610055) (lf 3391797) (lf 10134610055) (lf 10134610055)) (node (lf 810742502202318980) (lf 116558702215196) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564735) (lf 6789140484234552836104) (lf 1564735) (lf 1564735)) (lf 14832738461)) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745468587) (lf 7084333443002902364200) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 82473304375316) (lf 1646665) (lf 1646665)) (lf 7047274535)) (node (node (lf 46731190542357) (lf 100065222246416) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 7896026214343152943150) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 134151425392676) (lf 5839167571) (lf 5839167571)) (lf 1648378493627318318)) (node (node (lf 31337759285257) (lf 116558433779736) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 112163071557696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 107763280150566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140753462083774))) (node (node (node (lf 84122371432583) (lf 3547567) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005875314855) (lf 7895981169550786134046) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564831) (lf 9002902895471056437256) (lf 1564831) (lf 1564831)) (lf 1843297)) (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (node (lf 95119232770189) (lf 109962437656616) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125705) (lf 9002839851673342902292) (lf 119310502125705) (lf 119310502125705)) (lf 9076870068535266164902)) (node (node (lf 117108257235077) (lf 1179664) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593337364) (lf 116559910174766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 134152767569976) (lf 64327135043605) (lf 64327135043605)) (lf 13724904574675183108148)) (node (node (lf 119309428007061) (lf 86871887822876) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974313) (lf 123158724870216) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509781) (lf 9076689898154307928120) (lf 123709622509781) (lf 123709622509781)) (lf 3449251))))) (node (node (node (node (node (lf 1138821) (lf 3178761) (lf 1138821) (lf 1138821)) (node (lf 7969822186296669536392) (lf 7084306414808068325404) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703145) (lf 116561923440716) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441666201) (lf 134152767569976) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110512261111943) (lf 3211591) (lf 110512261111943) (lf 110512261111943)) (node (lf 1035927981531660455) (lf 95668115193886) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 141300197744825) (lf 134149546344456) (lf 141300197744825) (lf 141300197744825)) (lf 1585337444088922200)) (node (node (lf 2080497671) (lf 6198790635077291409424) (lf 2080497671) (lf 2080497671)) (node (lf 130303739076749) (lf 116559507521576) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 7969885233938512265236) (lf 128107668906121) (lf 128107668906121)) (lf 13282128667113555558440)) (node (node (lf 117110136283269) (lf 6715317487938654404632) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573477) (lf 138550143057966) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 127556503011396) (lf 134704738771155) (lf 134704738771155)) (lf 139104664461493))) (node (node (node (lf 4630814725) (lf 3391773) (lf 4630814725) (lf 4630814725)) (node (lf 1302559) (lf 95667980976156) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 1835104) (lf 1548459) (lf 1548459)) (node (lf 1558297154291384394) (lf 134153707094086) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 7379454317793767399556) (lf 3408215) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 2751766537) (lf 105563719991326) (lf 2751766537) (lf 2751766537)) (node (lf 112713432342661) (lf 8707745985290935238668) (lf 112713432342661) (lf 112713432342661)) (lf 1990887)) (node (node (lf 9346855575561) (lf 86871082516496) (lf 9346855575561) (lf 9346855575561)) (node (lf 96218744414351) (lf 9297969755648862617644) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 127553416003606) (lf 1679437) (lf 1679437)) (lf 16040943787)) (node (node (lf 118207768879251) (lf 6641602569237720039448) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 9298113875234985246772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 2097280) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577781943))) (node (node (node (lf 4764803079) (lf 3211559) (lf 4764803079) (lf 4764803079)) (node (lf 10773348927599102173188) (lf 105563585773596) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953559221) (lf 101164197019656) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 140753863966836) (lf 8389369933) (lf 8389369933))) (node (node (lf 42334217707533) (lf 3162467) (lf 42334217707533) (lf 42334217707533)) (node (lf 128105521160357) (lf 9298122870339612098590) (lf 128105521160357) (lf 128105521160357)) (node (lf 56630687883271) (lf 91268994875406) (lf 56630687883271) (lf 56630687883271)) (lf 15638241445)) (node (node (lf 14161191059) (lf 7084333429808762830864) (lf 14161191059) (lf 14161191059)) (node (lf 4362461201) (lf 116559775957036) (lf 4362461201) (lf 4362461201)) (node (lf 990904631520952460) (lf 140747555733526) (lf 990904631520952460) (lf 990904631520952460)) (lf 130307497500845)) (node (node (lf 7896026205551489900690) (lf 100065759117336) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802505339063) (lf 9298077847537477845046) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 7305739405685070168100) (lf 122610110881943) (lf 122610110881943)) (lf 1153060609204125884))) (node (node (node (lf 13356032135) (lf 3211577) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 1277980) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 6789149491433807593480) (lf 4228309023) (lf 4228309023)) (lf 794719)) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 15771984011) (lf 7084360464600666636328) (lf 15771984011) (lf 15771984011)) (node (lf 48933166964745) (lf 108861583835156) (lf 48933166964745) (lf 48933166964745)) (lf 6912794663)) (node (node (lf 83418980840616371454885892) (lf 105562780467216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16308920467) (lf 7822284274044454305838) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 127554489745446) (lf 14295916691) (lf 14295916691)) (lf 7986913395)) (node (node (lf 10330573028832560988180) (lf 123155503644696) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772813353) (lf 116561118134336) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 130853024677926) (lf 53332287348821) (lf 53332287348821)) (lf 17249050817)))) (node (node (node (node (lf 1204363) (lf 3375377) (lf 1204363) (lf 1204363)) (node (lf 1279055281468375052) (lf 92369446043676) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 7084382990303170461848) (lf 1671244) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 123709622395033) (lf 118760409858116) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 92919001325701) (lf 3391821) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 7527082316872943042590) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 9003074032256896827400) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1153045214564942040)) (node (node (lf 87420906365063) (lf 83572547584016) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062944631225090188) (lf 138549740404776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262138234951729288) (lf 134150351650836) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108474212521)) (node (node (lf 7822230218758660702340) (lf 85772107743256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859493557) (lf 100067638165556) (lf 134702859493557) (lf 134702859493557)) (node (lf 134705007239381) (lf 1622086) (lf 134705007239381) (lf 134705007239381)) (lf 1135041812513980596))) (node (node (node (lf 13221568645) (lf 3522845) (lf 13221568645) (lf 13221568645)) (node (lf 1288081174635470862) (lf 7084360458003596869660) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 104466222563498) (lf 6124958618387998687240) (lf 104466222563498) (lf 104466222563498)) (node (lf 1827027) (lf 9003074066341757288518) (lf 1827027) (lf 1827027))) (node (node (lf 11476770955) (lf 3342681) (lf 11476770955) (lf 11476770955)) (node (lf 57727112224777) (lf 7822320294045380313118) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 129751768203276) (lf 125908377247941) (lf 125908377247941)) (lf 7315726437)) (node (node (lf 1224988445433233416) (lf 7084306408210998558736) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403384938639) (lf 100067101294636) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153092) (lf 7305658333195195957270) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 68726792478797)) (node (node (lf 100615582834823) (lf 7084333434206809341976) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508503) (lf 138550545711156) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 134154915053656) (lf 65426915254295) (lf 65426915254295)) (lf 2072701))) (node (node (node (lf 4764917767) (lf 3457325) (lf 4764917767) (lf 4764917767)) (node (lf 125905692598437) (lf 109961632350236) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058221) (lf 118756383326216) (lf 12685058221) (lf 12685058221)) (lf 15101305037)) (node (node (lf 86321394720907) (lf 3178857) (lf 86321394720907) (lf 86321394720907)) (node (lf 1044936279962468516) (lf 6420241649148895789096) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127007083520135) (lf 108861181181966) (lf 127007083520135) (lf 127007083520135)) (lf 16443547845)) (node (node (lf 945853788350218387) (lf 7084360451406527102992) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362412049) (lf 1409068) (lf 4362412049) (lf 4362412049)) (node (lf 1062970472097415308) (lf 101166076067876) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1067481769849749676)) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (node (lf 135801968418983) (lf 117659958689846) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 9002902910864219226148) (lf 135804116164807) (lf 135804116164807)) (lf 17249001663))) (node (node (node (lf 22541666230281) (lf 3506491) (lf 22541666230281) (lf 22541666230281)) (node (lf 10847144907794660253702) (lf 6420223629252828135454) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12953575583) (lf 9002758780282980319240) (lf 12953575583) (lf 12953575583)) (lf 778271)) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3020251149) (lf 7084369471799921393704) (lf 3020251149) (lf 3020251149)) (node (lf 57729259970569) (lf 129752305074196) (lf 57729259970569) (lf 57729259970569)) (lf 15638257831)) (node (node (lf 99516339626131) (lf 112159850332176) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140480991253) (lf 9298023799943902789678) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089988771796639890) (lf 140748629475366) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16577880275)) (node (node (lf 101715094462613) (lf 6198817663272125448220) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772715033) (lf 9298122889031309770816) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106505241) (lf 9445777892120896274470) (lf 48934106505241) (lf 48934106505241)) (lf 3162371)))) (node (node (node (node (lf 1409359877) (lf 3195157) (lf 1409359877) (lf 1409359877)) (node (lf 10478164998020038557708) (lf 7084324429206577840156) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 864792845495894168) (lf 123159530176596) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1008925627905540248) (lf 134153572876356) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 110511187435657) (lf 3539277) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241189) (lf 9297969747952281223198) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 101164465455116) (lf 1613893) (lf 1613893)) (lf 140752589668568)) (node (node (lf 96217938911367) (lf 7084252365015470014480) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 95669054717996) (lf 1433647) (lf 1433647)) (node (lf 630859) (lf 9076897043945958047764) (lf 630859) (lf 630859)) (lf 128108541313192)) (node (node (lf 30238650343447) (lf 86871619387416) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 105565196386356) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 134153707094086) (lf 134704738771093) (lf 134704738771093)) (lf 2023543))) (node (node (node (lf 11074183301) (lf 3473695) (lf 11074183301) (lf 11074183301)) (node (lf 122056462221454) (lf 9297969746852769595420) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362575901) (lf 81372987424776) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 134154915053656) (lf 1810525) (lf 1810525))) (node (node (lf 13624500363) (lf 3318163) (lf 13624500363) (lf 13624500363)) (node (lf 57728185999369) (lf 7822338308443889827870) (lf 57728185999369) (lf 57728185999369)) (node (lf 954875284611965060) (lf 82472901722126) (lf 954875284611965060) (lf 954875284611965060)) (lf 7315693637)) (node (node (lf 79724123619464) (lf 9297915697060171284496) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071961176664260750) (lf 7896071249239915102252) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12249124504285601103884) (lf 101165136543766) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 13429788191944845590572)) (node (node (lf 118208171532435) (lf 6715425574329711493144) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 105565330604086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 134156257230956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14020088509751603462204))) (node (node (node (lf 10134560903) (lf 3162419) (lf 10134560903) (lf 10134560903)) (node (lf 125906229502117) (lf 112160655638556) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 134149546344456) (lf 16980091053) (lf 16980091053)) (lf 16980353237)) (node (node (lf 112710479093899) (lf 3244397) (lf 112710479093899) (lf 112710479093899)) (node (lf 1044936279962452104) (lf 94569274638376) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 126457260597382) (lf 130851414065166) (lf 126457260597382) (lf 126457260597382)) (lf 7449944167)) (node (node (lf 46731190509587) (lf 9297969740255699828752) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 98967723868206) (lf 1466419) (lf 1466419)) (node (lf 1504262754990112782) (lf 118758262374436) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 1957999)) (node (node (lf 31337759301641) (lf 109961363914776) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 8265042170506912530496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 101166210285606) (lf 135804116066455) (lf 135804116066455)) (lf 140753999085790))) (node (node (node (lf 79790579942186610048679940) (lf 3440961) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196615) (lf 92369580261406) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564855) (lf 8560117987306438590472) (lf 1564855) (lf 1564855)) (lf 1827031)) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7315234829) (lf 8265006128515753967656) (lf 7315234829) (lf 7315234829)) (node (lf 128106595147973) (lf 7305658332095684329492) (lf 128106595147973) (lf 128106595147973)) (lf 16577781959)) (node (node (lf 99516339658901) (lf 9298113855443775946768) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 112161863598126) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 118759604551736) (lf 64327403610181) (lf 64327403610181)) (lf 2007157)) (node (node (lf 119309428007063) (lf 7379409283991684235292) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953443865) (lf 138551351017536) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287234073) (lf 7969885253729721565240) (lf 53332287234073) (lf 53332287234073)) (lf 3260675)))) (node (node (node (node (lf 2483134469) (lf 3408153) (lf 2483134469) (lf 2483134469)) (node (lf 120956816359564) (lf 6641611578635998052380) (lf 120956816359564) (lf 120956816359564)) (node (lf 516147) (lf 123159664394326) (lf 516147) (lf 516147)) (node (lf 761931) (lf 118760544075846) (lf 761931) (lf 761931))) (node (node (lf 7379382255801213173892) (lf 3391829) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833174537) (lf 100066161770526) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953940565910847266820) (lf 134149814779916) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1892581)) (node (node (lf 783713206245908618) (lf 6346391609265000529936) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3154436111) (lf 7084360466799689891884) (lf 3154436111) (lf 3154436111)) (node (lf 15772262603) (lf 107762206408726) (lf 15772262603) (lf 15772262603)) (lf 16040960235)) (node (node (lf 47832447049751) (lf 7084306412609045069848) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 7822338320538517733428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 1933420) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13798700558169410289718))) (node (node (node (lf 1105927) (lf 3227941) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 100066027552796) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107765) (lf 7305586267904576503816) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 134156257230956) (lf 6510321693) (lf 6510321693))) (node (node (lf 24740957888523) (lf 3473761) (lf 24740957888523) (lf 24740957888523)) (node (lf 101716168335497) (lf 116558836432926) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 127552879132686) (lf 1630279) (lf 1630279)) (lf 6778560549)) (node (node (lf 1204243) (lf 7822194185559232315408) (lf 1204243) (lf 1204243)) (node (lf 4362461229) (lf 112161729380396) (lf 4362461229) (lf 4362461229)) (node (lf 130306960629957) (lf 118757322850326) (lf 130306960629957) (lf 130306960629957)) (lf 139104127639725)) (node (node (lf 118209782210711) (lf 98966247473176) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 8265042165009354391606) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 7305658340891777351716) (lf 119311441748167) (lf 119311441748167)) (lf 141304224653501))) (node (node (node (lf 11208351879) (lf 3424565) (lf 11208351879) (lf 11208351879)) (node (lf 1026919682631073957) (lf 9298113862040845713436) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4362592311) (lf 8560027915313891016712) (lf 4362592311) (lf 4362592311)) (lf 16980353181)) (node (node (lf 112709673787525) (lf 3178869) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234443) (lf 8264925063722461151272) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964805) (lf 90169885884436) (lf 48933166964805) (lf 48933166964805)) (lf 7449927751)) (node (node (lf 46732801155093) (lf 100065222246416) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 100067235512366) (lf 12148170899) (lf 12148170899)) (node (lf 7718232147) (lf 140748495257636) (lf 7718232147) (lf 7718232147)) (lf 16040943791)) (node (node (lf 48929945329673) (lf 116558433779736) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 112163071557696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 108862791794726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135255903944894))) (node (node (node (lf 92918464454791) (lf 3195205) (lf 92918464454791) (lf 92918464454791)) (node (lf 100617059360903) (lf 94568603549726) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 118756383326216) (lf 1581121) (lf 1581121)) (lf 12987084341976450695256)) (node (node (lf 2080514063) (lf 3539325) (lf 2080514063) (lf 2080514063)) (node (lf 130303739125925) (lf 109962437656616) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 107762072190996) (lf 128106595147913) (lf 128106595147913)) (lf 1908841)) (node (node (lf 117110136316053) (lf 138548129792016) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 117659421818926) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 140749837434936) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664576213)) (node (node (lf 119309428007049) (lf 86871887822876) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974297) (lf 1638472) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441764553) (lf 118759604551736) (lf 119311441764553) (lf 119311441764553)) (lf 3482023))))) (node (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 972878684850667656) (lf 7527028272577902870556) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288703129) (lf 9298113888429124780108) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622493385) (lf 140749837434936) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 84122371432581) (lf 3293511) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035923583082487942) (lf 95668115193886) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 141300197728441) (lf 135249057988616) (lf 141300197728441) (lf 141300197728441)) (lf 1585337444088905816)) (node (node (lf 3154370575) (lf 6346364587667236257808) (lf 3154370575) (lf 3154370575)) (node (lf 130304812884109) (lf 117659019165736) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044953874296258756) (lf 118757188632596) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1621353597059530792)) (node (node (lf 6641530511650192507012) (lf 7084252369413516525592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322573461) (lf 7084369478396991160372) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 129755526299716) (lf 119311307530389) (lf 119311307530389)) (lf 139104664330421))) (node (node (node (lf 9463472261) (lf 3440925) (lf 9463472261) (lf 9463472261)) (node (lf 1288063580368977934) (lf 95667980976156) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564851) (lf 138553498501216) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 135253218738246) (lf 1827037) (lf 1827037))) (node (node (lf 1006739467) (lf 3424599) (lf 1006739467) (lf 1006739467)) (node (lf 7046766629) (lf 105563719991326) (lf 7046766629) (lf 7046766629)) (node (lf 125908377215173) (lf 9002893890470824935436) (lf 125908377215173) (lf 125908377215173)) (lf 1990891)) (node (node (lf 1140973581) (lf 6346436645261274316816) (lf 1140973581) (lf 1140973581)) (node (lf 131403384971431) (lf 7084369473998944649260) (lf 131403384971431) (lf 131403384971431)) (node (lf 42336231399437) (lf 129752439291926) (lf 42336231399437) (lf 42336231399437)) (lf 15772246187)) (node (node (lf 87421443301511) (lf 6715389545532692463640) (lf 87421443301511) (lf 87421443301511)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 127557845188696) (lf 1761367) (lf 1761367)) (lf 16577650871))) (node (node (node (lf 1543626759) (lf 3260711) (lf 1543626759) (lf 1543626759)) (node (lf 10773348927599370608644) (lf 105563585773596) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953559213) (lf 107761266884616) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 9003074076237361938520) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957888517) (lf 3195235) (lf 24740957888517) (lf 24740957888517)) (node (lf 128104447385737) (lf 1294366) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736550504451858438) (lf 8560036925811680657422) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16443613413)) (node (node (lf 12013723795) (lf 95667175669776) (lf 12013723795) (lf 12013723795)) (node (lf 4362444841) (lf 9298113870836938735660) (lf 4362444841) (lf 4362444841)) (node (lf 1062962225558880396) (lf 9445705825730765193238) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139104127393965)) (node (node (lf 7896026202252887867526) (lf 7527136356769936703512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 116560447045686) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 8560118002699601379364) (lf 135804250415303) (lf 135804250415303)) (lf 1153060608667254972))) (node (node (node (lf 7305658333200028598407) (lf 3277113) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 138548935098396) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 7305658325498614562824) (lf 4228243487) (lf 4228243487)) (lf 6510338079)) (node (node (lf 112710479093893) (lf 3277175) (lf 112710479093893) (lf 112710479093893)) (node (lf 1053937981860438154) (lf 7822230227550390878248) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729259986953) (lf 1212436) (lf 57729259986953) (lf 57729259986953)) (lf 16040927463)) (node (node (lf 86321931657363) (lf 9298023783451228373008) (lf 86321931657363) (lf 86321931657363)) (node (lf 1089971177462849682) (lf 7896071250339426730030) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16309215443) (lf 129753513033766) (lf 16309215443) (lf 16309215443)) (lf 16577896691)) (node (node (lf 10330573028832560988168) (lf 1245208) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813337) (lf 9298113881832055013440) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 134151559610406) (lf 48934106603545) (lf 48934106603545)) (lf 17248821441)))) (node (node (node (node (lf 80273610948740) (lf 3408145) (lf 80273610948740) (lf 80273610948740)) (node (lf 1279072873654419468) (lf 92369446043676) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 864792845495992488) (lf 138552156323916) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1008925627905638600) (lf 127556503011396) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 110511187370117) (lf 3440973) (lf 110511187370117) (lf 110511187370117)) (node (lf 2751782949) (lf 7896017198347805163550) (lf 2751782949) (lf 2751782949)) (node (lf 140750441922748) (lf 81373255860236) (lf 140750441922748) (lf 140750441922748)) (lf 123709958095064)) (node (node (lf 96216999387271) (lf 83572547584016) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062952877763674252) (lf 6715398563727063498796) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296258696) (lf 135249863294996) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 128108541542600)) (node (node (lf 7822230220957683957892) (lf 9297861658262689251352) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 7822284277342989189172) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 118760544075846) (lf 121510599237781) (lf 121510599237781)) (lf 1135041812513849524))) (node (node (node (lf 10000375941) (lf 3359007) (lf 10000375941) (lf 10000375941)) (node (lf 105014031999119) (lf 7379508363183486566428) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 78074452492296) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 127557845188696) (lf 1827019) (lf 1827019))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 3825541129) (lf 7896107270340352737310) (lf 3825541129) (lf 3825541129)) (node (lf 117111747289221) (lf 134149814779916) (lf 117111747289221) (lf 117111747289221)) (lf 7047258181)) (node (node (lf 79724190736521) (lf 7822176171160722800656) (lf 79724190736521) (lf 79724190736521)) (node (lf 855780147877691534) (lf 100067101294636) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249052438445024641036) (lf 91269531746326) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 59930564993069)) (node (node (lf 118207768879239) (lf 95667712540696) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633159703) (lf 138550545711156) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 135254426697816) (lf 47834326425623) (lf 47834326425623)) (lf 70926889558125))) (node (node (node (lf 4765048839) (lf 3178801) (lf 4765048839) (lf 4765048839)) (node (lf 99517145063557) (lf 9298059818845317169180) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058205) (lf 127552476479496) (lf 12685058205) (lf 12685058205)) (lf 16980386013)) (node (node (lf 95117487743115) (lf 3211625) (lf 95117487743115) (lf 95117487743115)) (node (lf 1044928033423917192) (lf 7084324435803647606824) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 127008023044231) (lf 118756785979406) (lf 127008023044231) (lf 127008023044231)) (lf 16443547813)) (node (node (lf 1220629) (lf 7822230214356251344912) (lf 1220629) (lf 1220629)) (node (lf 1369119578441187344) (lf 138550008840236) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 7449665551) (lf 107763145932836) (lf 7449665551) (lf 7449665551)) (lf 1135037413930401964)) (node (node (lf 13745439023113) (lf 105563317338136) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418967) (lf 117659958689846) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 9445705833427346587684) (lf 118211661586583) (lf 118211661586583)) (lf 17248936159))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144912192706764806) (lf 7084306415907579953182) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1581247) (lf 9445480638052814864392) (lf 1581247) (lf 1581247)) (lf 15101321431)) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7315234859) (lf 100066832859176) (lf 7315234859) (lf 7315234859)) (node (lf 57730333745161) (lf 134150351650836) (lf 57730333745161) (lf 57730333745161)) (lf 16577847527)) (node (node (lf 117108525670547) (lf 112159850332176) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638464533) (lf 109962840309806) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 107764488110136) (lf 1744981) (lf 1744981)) (lf 16577880243)) (node (node (lf 119307280507029) (lf 6346391615862070296604) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953542185) (lf 123158187999296) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287332425) (lf 9003074048749571244070) (lf 53332287332425) (lf 53332287332425)) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 3277077) (lf 2483101701) (lf 2483101701)) (node (lf 103914386137229) (lf 94568469331996) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845361676440) (lf 1736788) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1008925627771322520) (lf 135253084520516) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 110512261177481) (lf 3359055) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825541159) (lf 7084369466302363254814) (lf 3825541159) (lf 3825541159)) (node (lf 46734412161093) (lf 1146892) (lf 46734412161093) (lf 46734412161093)) (lf 140752589652184)) (node (node (lf 6420178585566483398790) (lf 85771570872336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3154468903) (lf 95669054717996) (lf 3154468903) (lf 3154468903)) (node (lf 5167996939) (lf 90170020102166) (lf 5167996939) (lf 5167996939)) (lf 128108407095464)) (node (node (lf 47830836387863) (lf 9297870665461944008728) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702859460757) (lf 7822320306140008218676) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206597) (lf 135253218738246) (lf 134705007206597) (lf 134705007206597)) (lf 1684411689229664342))) (node (node (node (lf 13221666949) (lf 3522847) (lf 13221666949) (lf 13221666949)) (node (lf 122058542669974) (lf 7084369465202851627036) (lf 122058542669974) (lf 122058542669974)) (node (lf 8389140541) (lf 9002677715489687502856) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 140751984918616) (lf 6510321749) (lf 6510321749))) (node (node (lf 909820592747806859) (lf 3375457) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716168335525) (lf 7896125284738862252062) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026932878649892996) (lf 7969669057857863204878) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7315693605)) (node (node (lf 9731948684) (lf 6420241635954756255760) (lf 9731948684) (lf 9731948684)) (node (lf 1071961176664227982) (lf 105564659515436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871749) (lf 7969822184643240591382) (lf 130305886871749) (lf 130305886871749)) (lf 13429720636300764741676)) (node (node (lf 118209782145171) (lf 7084360455804573614104) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104703966975552176150) (lf 105565330604086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 135255768875116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224719085))) (node (node (node (lf 11208302727) (lf 3195187) (lf 11208302727) (lf 11208302727)) (node (lf 125905692565637) (lf 9298077833243826683932) (lf 125905692565637) (lf 125905692565637)) (node (lf 16980091037) (lf 140746616209416) (lf 16980091037) (lf 16980091037)) (lf 14832803997)) (node (node (lf 112711552835723) (lf 3285391) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154485291) (lf 9297933724652820332584) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789254) (lf 140747018862606) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7986815079)) (node (node (lf 15944596496389) (lf 7084369458605781860368) (lf 15944596496389) (lf 15944596496389)) (node (lf 3691421747) (lf 98967723868206) (lf 3691421747) (lf 3691421747)) (node (lf 1504262754990080014) (lf 127554355527716) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 7449960495)) (node (node (lf 48929945346057) (lf 112160387203096) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 109964048269376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 8560118003799113007142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140753999085758))) (node (node (node (lf 79791760605864921497911300) (lf 3506497) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 6641602572536254922782) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819226783) (lf 107761266884616) (lf 12819226783) (lf 12819226783)) (lf 14967038111)) (node (node (lf 7527046286980976582788) (lf 3441021) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 59926403915789) (lf 105564391079976) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 91269397528596) (lf 110514274869385) (lf 110514274869385)) (lf 16577781927)) (node (node (lf 117108525703317) (lf 117657408552976) (lf 117108525703317) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 9298077843139431333934) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 127555697705016) (lf 48933972254741) (lf 48933972254741)) (lf 68727329415253)) (node (node (lf 101715094446217) (lf 7822131141761518780444) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511025036863824265240) (lf 116561655005256) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691760790363645214744) (lf 8560181064089500958776) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293443)))) (node (node (node (node (lf 4630618117) (lf 3424537) (lf 4630618117) (lf 4630618117)) (node (lf 120958896808084) (lf 6715398554930970476572) (lf 120958896808084) (lf 120958896808084)) (node (lf 1414164371881738282) (lf 1753174) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 778323) (lf 127556637229126) (lf 778323) (lf 778323))) (node (node (lf 7379454313395251101828) (lf 3424597) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999399) (lf 7527136360068471586846) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940565911115702276) (lf 140746884644876) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1925349)) (node (node (lf 783713206245908614) (lf 6641539514444890226704) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7449468967) (lf 7822230229749414133804) (lf 7449468967) (lf 7449468967)) (node (lf 13758980235) (lf 108861718052886) (lf 13758980235) (lf 13758980235)) (lf 15906726091)) (node (node (lf 84023517546404981246148614) (lf 92369177608216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 112162266251316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 1949806) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880279))) (node (node (node (lf 1006706695) (lf 3260709) (lf 1006706695) (lf 1006706695)) (node (lf 10773132750418941878276) (lf 9297978754052024352796) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4094009373) (lf 82472499068936) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 140753327095916) (lf 6241820749) (lf 6241820749))) (node (node (lf 42333143932939) (lf 3490145) (lf 42333143932939) (lf 42333143932939)) (node (lf 128105521160359) (lf 116558836432926) (lf 128105521160359) (lf 128105521160359)) (node (lf 5839069255) (lf 134149948997646) (lf 5839069255) (lf 5839069255)) (lf 15906709733)) (node (node (lf 1543675923) (lf 94567664025616) (lf 1543675923) (lf 1543675923)) (node (lf 3154485265) (lf 112161729380396) (lf 3154485265) (lf 3154485265)) (node (lf 121509793800333) (lf 129752439291926) (lf 121509793800333) (lf 121509793800333)) (lf 130307900154029)) (node (node (lf 118209782145159) (lf 7084369463003828371480) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669491) (lf 109963377180726) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 8560036937906308562980) (lf 135804250415315) (lf 135804250415315)) (lf 139104664527037))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 1026915284316102788) (lf 117658213859356) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4362592303) (lf 8707601867903835865096) (lf 4362592303) (lf 4362592303)) (lf 9298167940976408625308)) (node (node (lf 95118293082253) (lf 3277173) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772000427) (lf 95668786282536) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 91269397528596) (lf 57729259987013) (lf 57729259987013)) (lf 7449927719)) (node (node (lf 46731190509573) (lf 9297978747454954586128) (lf 46731190509573) (lf 46731190509573)) (node (lf 16308936883) (lf 100067235512366) (lf 16308936883) (lf 16308936883)) (node (lf 5839151123) (lf 101166210285606) (lf 5839151123) (lf 5839151123)) (lf 16040911023)) (node (node (lf 48932092846101) (lf 117657945423896) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 9298077853035035983936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 8560181054193896308774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105473))) (node (node (node (lf 110510650499207) (lf 3227973) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875364007) (lf 94568603549726) (lf 127005875364007) (lf 127005875364007)) (node (lf 8657575997) (lf 127552476479496) (lf 8657575997) (lf 8657575997)) (lf 1585320401457348696)) (node (node (lf 3154255887) (lf 3383707) (lf 3154255887) (lf 3154255887)) (node (lf 130303739125901) (lf 112161460944936) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 8707745989688981749780) (lf 128107668906181) (lf 128107668906181)) (lf 1621353597059760200)) (node (node (lf 99516339626117) (lf 138548129792016) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 123156980039726) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 108864805060676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576181)) (node (node (lf 828746454143238280) (lf 9297870667660967264284) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719529) (lf 138551887888456) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311441764505) (lf 127555697705016) (lf 119311441764505) (lf 119311441764505)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p37216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f7e00181c29fbb017c26a43a5849e06141d0c3a508460e827edc64b1fb319bc3474ecb80ca3b2a7ebc1ab0cee176a7eac1770cae167a471c5c709a1231e34d8797118e23bc4714fd3886e10c42198b249fa311d43ec41c9839233840ee8d748393076c0f08ce8838b072400581c49f9f0fbc7e34fcd9f9a3f3c6ab82a91aed3f3e15682b51a993f366278c45055631027e5cc3318aa0dd46204fc98062096a4dfc3f307ca0fbc4df4fc7937a0fd45ca4fc59f8a33a46ba81d11a453f167e28ce103b233627e2c1df03a6346a7e1c141030d39e63bc8a5a8f27192c303868e8f1f1e4c350878e8ea7003406a8e788e9f1d4c34f874e909b23e446d884c9f8319c43474fbf8da2098a7dec0ab01d93eee3b3878c9f7310847dbc67304713ed60d98147074610421e2c3c5077e10b27d9c47308ee0a2a7d8c47107a93ebe0a081c285ef007417b82429f5b05040c64fab815603c27d4c76f06cd3a4674886329f4305bc7d04fa78dee0a2a7d2c46b1dcd3e8e08d82dd01560c4234bc64b0c9a12ea34ac6970c4e1a52431c8eb10c53e8632b821e9f3f0c2c18982dd01dd3e76339868e9f3702ac0774f998ac61dca7cbc0ab02313e5616e800e9f270eac1374f9188d612227c7c6f30ec1237e41f88d711bd3e361ad842c9f17047c4024f89829217042b64f87857a1bcc7c2c057050d3e0e16183089f0301dc41dc83b11cb23bc403485391ca214a381c70304da233608f88cc909f23b44274f7f80ee220e44188ed10093df6005800d02313dee16d832e9ef323dc44fc8eb113d3dde2808f75805a12e27b9c6e70e213dc675f82469edf23b44414f6d9eda35941478d569edb0a9c14d8d4a9217015404e4903921624240ce89029ed71b9c3874f698de61aa27b3c76105b610b27b2c7690c653d8e1b786b1004209127b0c6af09d21c127afcc97024e32e27aec7870f893d6e0a081889eb3145431c852e9eaf06ac7aac677047503de33c847b0fb503ce079800501ed39be2398e6e9ea7194c25085449ea319d43d387d89e9f1f5c1e483369e9b11940ca822a9e97119c083822c9e931e0c3be86a89e8f110439987b29e8b22fc46088769e871f1c38e81908a6b19c47a145318a62187429a4f438fce3d0623787da9e7f16dc3fd88329e7b1a042bc8210892719643e341918f8a1f1c3b386c70d51062e0c580070321124601586cf07220b0c13040a58926108424840a3814a000c0514f3b806e12d23f9c8070fe300043f987f09e731c8c2914f3780c63cda40fc8eb103d3cde2ea8ee09e6b11e43ee4f33878e0afc1444f3188ea1f5a2cbc5950c2116262c485970c653cbe36087109e5b0d8c2164f2b8ca61522794c35b07ad3c9e01b818c9e4b3c5c4324f23801a070a784ce531e122952790c141038d219e46b88669e3f15843194f1d8d9214f425d481591de205278dcf17119d3c663688039096d220645a8880915322a478bc8ef10753c563b387aa9e270da42084f1187c62662787c6eb09a93c360a1842c9e17030c784c0c5142d3b1e0598118905f3b1c4174f078de21be419848378496003a400c8370d0620044614f05801a072a778cef1105d3c0e3fe88349e031b2c3a64eff85161bcc37b87dc9dfb1be426a4efb8dee0a2277cc14703813bde0a081c09deb19444154ef388a6393a44bc8971de323fc45b4eef830205bc0074eed82d605ec0074eeb8ede1eaa774c6a70f193b9e16d83349c9f195c7274ee58ca61672771c3e109153b8637a84d89dbf1be426c4edd8df20a2a76dc449091d3b662b085a29daf112c2474ed591fe225a40bc8d7102d235647288d49da71d9c3c54ed18c9a1512767c64f08a21f1a766c8ef10f93b2e37c828890ff126c46a88e510fd228e47f88a29133209445c47fd8ffa2262764c8f311713b1e47f88f0914f1f9461447fb8ff6229a762c65b1d8711241104ec1848a3afe44088b510813af62238e9e8bef17dc43e88ef1151395632d8e549d77217447588269d6f197475b4eb990fa23bc4674eb788ae088275ac71d0e953ace42e88eb11ed3ac616d83309d5f1ba43874ead85b61d14126830a8e2f1b043c686a50e1d1c5638a869d0e2d3aae3ff88fa9d5302e43958e9e9d4f111c2444ea588161222751c4071cb53a8607382209d3f0b6c1874e9d8a3e18ca74dc4550e8e1f2274cc05b023139de22e8e769d033a042414e9790e6209647a88249d2b092422683089d27045411c4e91829208da42dc8f510b53a3e2ad85b69d1b03a412983109d17053c3ba859e9d130d6c7434a4f886e10d45274e8785b611342164e858c920842741c14f03c93a0647988729cff15643194e7d889e05d410f4e7b889a0c3a73cc221043a113c0c64e7786ae0ed273ac403040d39ce32487b09ce305f41044e6f835208da736c6c10e1d39ae36684b8918b20e408fc8ed1085047608e8009023d21e640088788fdf1fbc462869a977f2efc1f18b9a9cd305040074e678ac2167a168c24f05a123ce47a88f29ccb014c08c4e6390e2398647f882e9cbf02e41874e5d880a396e22284889cb30b6c72bc44d06153956075882b88a608823ffc7ff1055394e7298b3f01862502729c0c1019625ba728c6650d05393e0bb821e9c9b1a9c3518237035606a43d54e4b8c7a10d41084e498cce1184115468781320822342c51d0a85186634386190d09) (ReplayFast.packedGroup 6 0x43de1ad83d8a1eb1bac7ee4f259e4a0fda40bc81702c543ce26d8ebea19b018486650f187861052877c4f5096d43b637c8286a19f0e2486750eb80ae0282485c1f3121543a600e82f10485439e3678260a1cb189c2ed50e38d3a097a870c44d1d3d437e0718546a1bb05f473350db834a053286cc05503e2028286bc2c70056015c86650d58d8a097a7b0c46b1cb9233614d9009119a3d82869c62d0d1d434602786e51ff1433e180825a9d7f1af41218ebf0939433637686c521970a2414382611d12097a864c6d104c1431e368825e8dff1abc37f50c58056096a821c0592085205e40b883ea18705d4227865b043d430636d82a104d942fe02182a100f115363f584850fb9151e2a3862b0a9942f64bb89790bca25ca85dc32d0de60a2a85cc14106263eba465c32d119542de2b5876f0299161e2c78586a16b10042444eb985fe1c8475c50b388d2122a858c681101622e2857c35b073542b637b8286a1570d8c7cc50a985c61aa23dcc7b90f1d16662cc84baa14f1a8c3a44487871a121c20b4eb9815a0b9a37fc0231d721bfa852c46f091d428e236848ea143279c2f58c1ea13f1b9c84ec6bf0e21426e23a842ca133193c3e05097904a392a84ac4250441424e1de81c68753012c1d450918de21362847c64b0b39423623d908b8cf208e2844c64d0a852eee0b8814c955f1ae424e4a9995322abc0ca8bba953306640cb8a98a10f10841ef5085805a420e36184b69ffb18bc3494fe98892087a7e7c35d02993ed61b98a9291af235c6e3829b1b753d3e32d821c9e7b194c750c59d0e1318c42a247078c5e1a3a34cc7090d321c1a749c673046939de02c84d291ff147c05b48f58fee2122477cffd201923b636484b691d7033400748e788e63eda46dc6510439235e15882971b7d232e37982868003205c00048c98df2135a460c1411f6922fe31e8f3c916b11d47a747038db61c0a459c04f1fd122c623e8fce915f196c75048ab87c639da43dc4771d25008e2748022815321ec054482d90f620b2409c87b1025224e46088be90df23044494821918220823fcc86f0ff11fde45a87f6912322d44554887916a221a446c8db1121222646d88889023236c408485d91d62172405c8f51015200e47a880290db23d4446485591fe2152028c8ff00a1217e47f885e90d7235c473435991de0d623fac8ed0fe91fb647687ec8d37232c34d485791921a6a312c8b30c4921564578624901722c4312441f90da107a401c86b083d0d6642b83588feb21541ac40a9901602a2028c80300a100063fa80008fdb1fb400047f78fee00023fcc7f900013fde3db86c71fed4206353874aa0ff19447ce4fdb8bf63f6a806c04f2019407e272901e85ef1adc17b4f4b8cda3d2a7b1c2ab1ec541f62358ea69ce7110c7394efb80c23bea82cc6f520b13cce0308f329ea311d47a84edd80ca3b7274dc6591d3541ee215842907ad41e60d0800e86270424007430d861a1094189507780b21362831c3070859008e0119062a0eb0034076470385361c0a839c6f109a90f7627d85c707b941be38e8748a0471b2481148e991d2221a744c4711d110cae15e80571f0e1bcc193832b20dd0e2e243838aa033015c15e9018909721bc42543a9853e0ea2838c51f0a9141be144906d877610b2381c31f0e053f9e01685011fcd41ae04d800502353bee1e98efaa0d30f2420a50678792419637b82848ea7196c3a948e38dea238a44ec8f51139418e3578fec9dbf019476f43a98db60ea2830c06107a63e9a809c6c7202501e600a81dd00f1417e0578632a0bb017c26c50198dee406282dc7af1851174e43e80788b9b174c2e64fe380c63f8a2c3c5870c65416603185d509ad415e329859ea0ab016426a505385ea1ad42959028a0a3210c1a7503183ea40c2827c1f900520282805c6c3201541363388692a017164c805486991fe21a420f504b81d60622824c6bf2039411e3538760a08b11bc72e50438dd613f426a45a58052026a2d0c5a10c521692820c6c11ee540fe32b821ca07b1c4481dc69f0ec140e63748710a06f18c431785d6a06b10ac197484f84da0d44421c84f108540ce212832e87530ea413750238066408a1c5c38b082d40c62e5902f87960712816c38b06fe10b2815c7650f3140a638d8736a04f1dbc2164fe38dd613e47f15025877a10b27f4c3af1fd240347fecffd110d408e2a084b6a04314fc29c86328b9b1734319501f808a401a1e8c76b08590f361e683d1085923a645a88e891c323b44704f9380861b8c7c9501d8e3a1d3280dc479085940661e48288a02f1c743b04f2183da3c8280ac6e70ec13fd67fa8748a0271d9c3db878aa023209441848e585c610b243ec8e510f9403e37183af04dd402e01b900aa01b1b941374f338dda3cca805c4ff0971402618e826ca00f1b842d484c6a00b11ec801c679046d1e6e2d987650f35400600186cd0b2212e2442cecd11093ffe3d586ef0a693ff645a88489ff718bc2a145c58b8a17043194ff9863e09b27fbc74b1feb1a9c3c54ff38d7215d424e45df8f7a10b22eec5dd0c5a177a77ec0651df93fc62ff8fef8ac2176a7f6c57709393fae36685911eed3fa637085b3098d202645a88089fcf07cc02a80a087bb1bd402c84d687b70f6c21383dc8e271b043894fe588de3a8a7f1c5c909ad3f8600380030381)) (q (ReplayFast.packedGroup 6 0xb2a959c6bf25631bb4388501f8dd21f724a3c94712c60cf449f4ee99dd21d2a1ccc03507313dfe0228f7f203d4abe15d8710a55b048409852ab8bfe135a888c2a722214aa601b8fc2a54f01142634f698e3a3da2952c25306111a6626d869890a33c5c42848d9910e2362951c66724b54a86376828690870c7c36f8043069e210c136529f886a4a762308482a53713dc27a82cea533065c1144f5d8caa11447ae529784ea09dc26c52958196084a949c27308060b4a948c17d08120812947c5ef12d54a3631c80cb0426458493d528b8d921b1c2cd4e818fc218ec74087b2a51311741d88483250f218c43a52858e4618ca941c657016618ca940c63d230549fe75b802f245906ee0da81bb001d492e2ee85e10ac2185a1ccc399249549f61708334a4f718e48bc52798efe1e14354527788e619dc0de8236a4eb1a9434e8790a4e7144428486eb09b149c631e9256a4df19dc0d58234a4db19dc0d58236a4d711cc0dc8232a4d318f492b926791321a02932c66524c718f492b926191321a0a92fc0fd045a497677886189027204c461525b845a49667788680a48317fc9205257887e030410952559c1e31fc2708e1ea4a71c7c291525188ae1f12927c55b0bce16028f9c65d23e548b632e922ca49b05d41d051b7884a108413a91b6a4971b3c13152338cba48ca924c2750595491e201827905950cde33a87d886670cdc2148332a48b05dc81f520b889e482a7a3c639231a3d1a921c27307b5484e3d39212a48305dc2ce523f88e209cc91ed07b066148ee0d78206a4731b14131523788f21f6a91ac6511cf948ce0ba922ca463038475b522f8c9e19c43f18692a45b115c10f522b81c20872914c66f0c061a3a903c64f240d489e85d8138a44b1de41bd52238fbe0292910c46f0911487e2b4814ca43b11ac752521b889242d290cc029013d485e22587e9091d485622284070919479e02e828291ef479c47b521383620f62908c6710d21483e23787e50919483633a8f40a35711bc8d5520b82ea086a8cec14f233948262358ea2a24f1b1c893874ca40f1fa43e3520584ea09f420952038eda15b2900c76f226147fe2229172a3fb1f9c82648618d9609721b6c80310c20ec210ac36d042945963259164a3f71b3c36587c8a3f3038476251f78bc61a5242cc37b10d221628fac7330c8a1ed28f9c4570f8d47c63228f46a3df115c72751ed8ef23aca8f5c66f0d254076363901ca3d319c43ee51e7913e160242bc27d1f611fde3fb8856a3cb021c09d50b588d242d28f1c43d0ef21ec28f0c3ff0911477e124835d07354776326868ea3af036c8eb51db85b611e419a51d98dda1c3a8ebc0cf001d475612482caa3a70d6c1cf51d18a3e15242a291cf8d9212e28e6c27907a9472e3188548a393038c09d452d8a2a14b28e2c6512389471e33887e30d21471677a821f005e034c0b3800e9d6710f475987b0a387218c41951c18d9a12da8dfc6f3050946f6328821ea36b114c8da51bb8dde06428dcc565029946de087832e914320b445051b58ca2455a8d9c0df04360c3c1848173235d46c618491af8d9609828d6c46f088e46ae3f2848ea353110c324872b0f65469e3db830aa34b09241ce51a3888e45ca8d0c5610bb1467e06f8eb6a33b1dd41cf519b81be086a8ccc66f0c061a428cbc5150aa946563838548a32705f41cf519180ba003a8a5c6a12295463e0298120a31b23ec449867ca317038c1874f039e0615528c4c6731cdd461e2259172a2df11dc8b75185888e45ea8c1c15904213ace759837aa3032e0405c8e9ea2ff0e8c8bec42b061545ee23787e7091d45e628a8532a08f3ffc3779046a2ef060c10f4b6f96f2125c5b751758e66299a852c445214945ce235848e8b0b161431951718ca23fa28b2c66f22c945be0888fb6a2db192c348516b881602928b4c7e722cf11bc76d51658bf61a428b1c6ed050945864468828a2bf1bd482a486f90de23ea8aec6cf04b9456e2918632a2b323e44468532a2af037c1105155904a20728a9c30922a30b7c3a4514f806e23b28a6c6c70f1a452e35387489cb711a41fc8e5aa2931ccc6145147806a096a8a2c7e70149450e139832ea2831b1412e513f8ca23b0a89ec25d04b61a7400182869a5b19441104c6780c6134a61ec4690802123261dcd2d187a013c0268c3a987b34b4633804b187934b60208043008a34b2874c6bd21d144ee0f58faea27300ac12f4f25a1f60dc4792403f807e04a403a5137805e063c10c8632a26b1d8434f870e9cd3016c73451338dca09b2898c14306cd44be884842ca177017485d512d8ce21f627f9c05f20e5174e2e98ff2a2571b143885129806204ea557c57b155d232e02e88caa24f1a9c3c8512588921222891c6a5208d3fb600a84eb1fd9440e3689102a243212426d880900ed447e15286bb06ea01d441d8244a1ff00d487f511d8cee08e288dc6c51ee544663b58366a1971b4401c90caa22f01841e38288a22b00d4367839904c1444e01984b4a2231ac4874510f8da200e425d510d88d23a8a885c0af1e71442639282e6a20f1a9c34f8790a20b05041c7818ca20700e425c45c38b8616f43194817902e0912880c5931e751896299888d0c4943be36190ee9ff31b7c7fc50ff858a1b1487ec38f04c143ee1b890fa89371af424d50fb8d76091287cc51d0e51) (q (ReplayFast.packedGroup 6 0x4ba2a1ac44d04a605fc1cd5433a82650c602a81c6a85f009c184517d84aa45f2a16d1bf20ca1f5aa15c057215950a619a832f0de6509e02b8288a84b0024077470589b61c12a11c0290741508613d83d6a39b06e48e6540188f25002a0fc4771d0d507607283089d1f179c747541b837a0f62a0cc195076930565fd85f318294d1632b9344a82f419476e828300c21772a0ac45d07d6120a9c5ce851ce6053c9c548df91be1dea9d2c67908f64e92a09c35d02820e6aa08c42b0745503e21b87b0a81b1e9c3ee540b885a19e49d9540982fa0e82991c44d26460e6aa03c249061950161fe92d2a8071d7c79a54018ebe1d749c953ff88e206a4977842d064a14f29fed01125c14fee3c383a2a7f3093c1d053f788f21d7c19893f58dee4d1a9f9c35f27e31cf43a186a8a7df1e1c9a653ed84e64bba9f5c43525c14fa63aa8795268d4f9e029805b04014f960fa8236a7c711849a953e1835e132c2ee53df8c5218c42a553dd82fa0d749e553db81f20cd29ecc52b1be14f5e75592e8a7ab23cc412864925d21ecc05c872b21c14f4e31a8e7ca7a30b7c2165079834e41e29e7c053013d4e36075938ca79b11ec845c0f921154f2e0d091b8a79312fc2a953c78412080c02a809e9fab17fc2b08fd4a78b19243d953c388ce08b29e0c35d1d0d4eee3248443277608429dfc5e3040d4e8608a93a090df1fac9784645a3e221bc32253bd8c0a081299bc0fb08ce4cda9ddceab1ce54ee611c80ab26c14ede0308286a76b19e473753b3847202c49b053b18f160e7a9d7c16d02fe003a9d6c42b06614cfe1d090c70b4119163228733267d4eae0dd8236a7531c7418553a78a3e4d829d2ceff00ba422a81dc69d2075412e017904aa74710ac212839ca743044c007539f84a2026416a539d82d2003a9cdc2371d22071a9ccc35f0ee54e5e1ce839f006a097a410c82110ed4e561ae800ea7273a1c1af86a8a723194c250932d0b354e3e75587b2a71b196c111538b8eea0e8a9a0c7a526814e2613a811506654e1e0b6800ea70b41dc001802d09b2143a9c1c33126f20cd29c0c51d0a3e0b9a9bfc0330a214df6854842ca6f700c486a537980ba0a229bbc221043e00bc7d5537581fa32e29b9c41526e30924167536f885a0df4184536d86be10b29b5c19d044d4da6350869d0f554d9e99183a2a69711349a5536580c23bfa9b1d2b91e994d8611b823900b6046a9afc03309754d7600681c68edb1db4354535ba5964bc29acc0530a7941de28890770a0d4d5e02b8282a6ab02c4173535381fa19b41165351a5e24b2c07b534f84a60c329a6c4a10c1616829a5c30b26930df421653478cf211ec3ee53458306088a9a1c75f0d514d063d086a8a623195c988533f818a45e299ec5630b354cee16f90f8a67321e424153378cd608b299ac75d21f14cce239842ca663064c1015177889e45da997c19d0cd608aa996c6310a854cae12882d4a6530b848a153278c92495a992c4a30da54c8e2158310a643113c10f531f85b60c2a88fc021223d233636d88cca6334c5c98c4e81886e3a0292fc66524bd4a3621f928c9eff13947bf50cd857643323a9c0050ea54bce33192f2a5b7019496d521388ea484a923c081248d49062b09240a53319ac94c51838876460a8d2c44d234942fe27790be9d7f009475f5093828e424a804c04920114a5621f9294a5d3110c974449b804a126a899c04f2265478e32091e2a41f112c907513b80aa44ea8fac44123e9455e2299156a2ef195c8bb51c78c9e471a867c031219d4c762368fb6a637112472745378d9614da2ccc6cd0b31431e01c90c6a40f112c90352518cba4942842c5032109232603288c89f7f00e47df53198cf203dc9788e6f0dde1eaa98bc46d24d94c5623c875f04ee3ac294ac64725294c4e32384831d2e4a52988c21f044202ac777530f84f2014c167530d8302088a8cec4430c9220944798211233a39ca985c64102b6110c108530988a205f43c3839e9f6309cc7d84fd18ce23f42970c64725c1471622991c4a60f037c905530581c24912981c1951c914c063f580f6a5ff198c31e86809e7f3cfc11552fd88524bee210830aa5f3113c72752f7814e006c00052f58cd6065c11552f38bca3a3a8a1c47122854bc633c847b0fb14bbe0d4847307a94bb6215842304920c2a975c331066a02ac8c8517d889a45f41ce52e98c92084a973c51325bd3e9e02e8fa6a5cb196c11052e38e8e124a970c0c304254b7e33687d90faa116c3aa8f0304594b7612482d48a7b11ec119453780620c1413143b98a6e14f431943b7877210741db52db8df2136433b8fb39f6608da860c0432181166601b8598998f009435e849c986301540a081eb038d30b661682b30532331a616cc2d053630c254ec19703322a727fac6c71fe94b6602d81208d5f1abc2748702955f1af40128aaf06ea3b0296bc0250d7a090a96ac2bf21394b3e01892cea5a706c410152d183d6026a967c6cb060a097a966c5050e294b2e377876080f321f403c48178d760dd440b52c9918a090a7c0c6bd004a3e0412152c78dd61c42962c60d0c061342961c12302394b060018120a57f017409052bd80be048295dc64908861eca95cce63090543b603290eca56f394c48c505190a20d3a0b1c31f20a23fe2000c00102c5149e2938854a02b1c7480a52b58812) (ReplayFast.packedGroup 6 0x56763658262a903560c2164117822e5202897c00d06c244baacdc6bf05995076125941ca917115ca45559981ca05cc10d559787961042ac1c3cf2b05323e6158cab03ba323aa4dc005293556560f88236ab2700140018118ab23098400586a106cd563ea779430ab1b00ac04d558b8cea1f6a08bc00d0016045a3b6c76d0c6556269d092caab0f0b3416580990e1d561633a9236ab07051c7d455818812093c04682caa3870d5c23291c2aadf196c0b9956eaa33068ca8c557f880202929d5c67727554e36229938caafb51bc04d557b8eea1f02986c65708a6039498655798446445418455778cee3fbaabad15d10c21f0aab9cc951f923532a78c35729e155c628e874aaadf039c10e556d886e1eca18bc31707614e9e31793a6aad720cc4319418aad30b5c21c8802a8330d5c1f39418aacf10f43da54878d3a1b2ca43437b87ce0deaab2c005001a0632ab1d22d24fe0632ab0c4492a3d557e22490a2a5c71154971476b8ed64d0a943c35708ba53f494383b2aa97092caa553fda7fa4d4aaaec45508594bbe139840325dd556e184871d0d961d22a78c43b29e25402aacce9b0e8e1f2c3d1933b1e91555e39e8743268146ee8dd87c6aaab0034005811aaa4f11bca9351bb8e7a46eaaa9c6530c6614e42d155518e560c3275dcebb2305553e21d815906ee460aaa6c7a71fe1552e074830890b710eca808ebb10b555263b8856906cd551ea7687c2aa8b0d8c1eb554384e655062388eb0aa7f15ac3b9528986ae4a22a9eccb102563222944c3e3251154ee1b2842caa73003400380eeaa6f003407751e188d24782a9ad5011d56478aa99c3f11d2e460aa98ce85267153c60b094f0aa5f092c074830caa5b062c0ad8ce0aa57009c0774ea588da3a92a94c46d2a4f111c2475525832e0792a91c0fd253154863239178a81b11d4a06551f88d20ffc2454c6588e63192a56c27322860ccc21594ac91eb013c47a9132aa37546c8a153ad8452064c9218fb10f964eb2a8ec0f9065d546e2158fb0a91f523c4134e8588863a12a8cc3611f6144261949108aa2f0ffc0525515805e3ef2a89c0f725e239349654ee98d8e3ba2a84c6cb2a1154461b0842caa1f0b6c74f830b2a1b00c4a85c6c504c154260158260aa0f1b0438886a50f195416362830ca44b52f43188f529d0b20944798e8506e639ca42dc16124490de642d8378aa071bb49bc55018876190c0b08210a9ff19240b091eca9fb11742414ea98886192441288f31d514cbe232932e9d534ba475487b2a9f706841b354f9904a0842a7bc03921910dde413885d06ed470e0ce866b076a470c11554f580120b9aa79c46b091553c675d837aa9df001c005809aa9db0c3c185803121cd53ae3178544a8f300c4017839a891b1144a3c848ca9d3404494a54e7880e483a9a1c75d26854fb620493eca9cb3e5c02f80530a15538e0018188a72f11449cb87c8a9c300dc1cd54df9eb62132a6ec39f006a0e72a6dc029059553662b18632a9af0cd4198805d1f2d5356004800301e1534e22887870caa1f22a68c477091d533e25781851dc9152e329854b0c62168a60ac84d00560e6a24dc4db0935279660a89e4a99b120c41081e6a9971a9438854c9888a3e42a63c4c90a1d531617080d511fd530e36286c107413996198833305c23992a60c6a70d461eaaa5fc5fd0ac252f62508ee4a9771b1c3a554b984b20e82a5bd2370fae19d4a5ac6f70f5552b63e594aca96719d43ee54b1a3860ec2426c39b2912097a17cc84d05f152be13b8332a95b0c9c1eb54ab8ac217f432984a10b3552a6351874a837306e40d9800ea94f018419753ed86b64fb2a52c46526a5528e01780310741528619a832f293f1bcc1444f1f8ca63c7aa4ecc4f18860a54620549b8006046aa3cd47924a144260589108a9335134013800901d9522e32e948b23e5525e32c84930e7646eaa4ad3590139495e4129256a92715a431954919066523e40f81e4a91b45dc227865b218622bc3a993872641522e07b871d237552261cd86cf073d473623991cca6670d6c999545d8cd6179ca2e5397873a1b2c9cb5487859a0b5402b828aa90b4e042165483805206229fcc17927f1520602d81c0a8ff014c04d541b86b6506aa3ec46d047131ae329854298cb19dc0de823a98b3319462c82ab18d551ee313859ca87b50f46228d5f054235da80fc6e7203d51e61c9922ca8430d6c3c292792682508274bce97090551de2ad8f3f8cd63cfaa3acd991b4215d46c05155a2aa07a2a38c64328e15096a268027284951ce321843528e3056c108546f80a6015c1974857835a215aa36c42b070a0c2a8ddd2f1237603daa2bc44d06fa515aa35c15b249d51a622682532839519e2268253285d519622687850e861f0aa31c0c3041d518622192e0a8bf110c742545d8ab63cfa88bd11726f208caa2dc4df18f1322e637829b19154f5622193d4a8b30d6c1ea535980aa4d629c5c443271550de05c9436a8af0bf42165455851e3102a29c23700b608e2a28c44d02fe039410d544f81365134014821aa89b009c04d544b80aa0702a24cf73203e1c42a23c42b06115116013809ca88717fc10154418ada18caa1fd43f05520a746a5543f98860a44620543da87a0a7c14e8c4ea87b359415a8c42a8771ba43d586a10e2150e61c1842ca0d7014c83554378ffe)))) (q (q (ReplayFast.packedGroup 6 0x51c2b50c4711b755a7e07e95d2ad3b21cc43b882511e6224c45fc8bf1ce55a6e339846d046d5a660ca8f4d07ce52427b8c6bd1ee15a5e2268e8727a21d82b4acc891c6e1394714568f9c5238dc25e968ead2703842a3569180a6027243fc043053201da00fc52b003e21fc829568f9c321374714568d86e238526afcd4d1abe0a4c622568ba2de1d82b44c4492b415a1e318862b0b35278e5a187331805275e4eb89a90196262a4e9c9db13c617bc4e956858ca6166a7b8cf71093d39166a98e4506e2381aa71c00b29c55a06b408afaad07038c1865681933e01bc498567f913219fa675ccdd19d233ac15287150a0a30cab3ec19508ca36fab3dc7e90f89399e32585fb1ccd59e6a2f9011045559de8c1901125e9464e1ad83fd232559d622390b4ace711dc33c908d2ce308dc0d093a0acdf18f448c566d88f21f5ab35c6eb09a143e639d90f8acd31d043c187c8accf1f947a848f7a3c61de447b566588760842b31c05d2541518e3239462a7df05f49f7561d886a58729b5c46526d554662019518a7f310249fc53cb82d64f2a99ac2e326694a0621d9280aa7f0d94a9f5661802e354a8d9c453236542e602d90b891830684460565f89522eec0075653886a594a8bec6c122f959162e49644acb3596407a565d935617ac5a5565b88821ec2b2cc00d0311595e21f8212ac3b10fcb0e56558012000c07a56539d2e084a86dc16921b557d636195f4aca32094985564f8d9a12eab26c0fb1259592e75591f0ac93118497a5647904a4ba405c844d061e10ac8ce4e5fa33a4ba42158e5e8f030d7c3c08772a78703ec9e1564580c6135ab21c009000603b2b20cdc70d054d7e33392608a8315049af563f9df6175aafbd5f7197158f61728728ac77277425a4acd959a333ab00d6010b4558e6318862b0b3d58de21f8210ac6b11443e4563395ae0d2c49a5631884e10841ce562f801a001c078562d86be3e62b15c52b192d58a60a28188ac4f0a3c1528c68ac4b19743e456238a16128c3545621816210b2b0fc42b06b64e0ab0ec4431675586e003835d02e221329a2c44f26892eee2b28bbaac3301bc0f349d586be2752b0bc4ed1c194c4e21f9312ac2b4ebc10f46df863e1b7aafac033097129e621a8212924f29e4493834d2be9249e493891a9f57528c7d550db8ad2436a508d615142a0d14508561586960cfc510545983625162b09c2f305e232b215acd731b360ad462556119e3212cc79d86cd0741213e36086c507391b7e36f884eac0f581c25a560f8d8612e25f3c63b0c6e2f9ab06c435086628624e5c9cb139217ac5f049cb8be217944e54a518c7a18e431b8a5093bb00e44ee560b957e1794561546d889a51b2b04c45124f21f22b03c44f02fe00cc10d56058cb2150ab01ca1b2539580678c83a093df030c4f755ff8cce20041144ab7849e00ea53dca7b158a1ccc55b55fd81ba003a5ddc35d177557ee3659138a1b70d7486d55f9838a0532afbc1291895295e31d863d0c72295aafac91d068e29e24eac7811f3116364ea85eb0bea2fe22c2c58d0b0957ce9a3847b20b208daaf8c3a1073e113412f4a5d8c7618f431b8a5ca7b34f6470055ef97ba2ce494a8a46abdb025c09c55eb886a10dc534539d805e4e72af4c3fb05a9579e70e8e2f09ce31f2af2c4750fb945fe226917eabc71b24259535f8d924d7aaa2c42708420e8a9a4c0290745496623a87a12a89286e21a8433086e286a84dc4210735049665c8c97024a312a6e3cef1045536fe3339259045536ee9a087dc98eb00ac9e74c5d87124d2262dc35b213531669b48ed2853f2c9c4ab9269146d0a56100838f040d0a46148829f18b60a541568c58853f0a4415a829f18b1316e62d82a11b750a4662e8c7505220aa462c4c759bae0a4c63a4c5d9b8e36fc14e8c5ca6cf172c11b49dd889a00cc01b9366926f24dc4f085e513b9578664b812b1895577e215842507455726ae48beaa8231b143608f9f061a0c2c0179410abb70d74aed55dd8be217d45fb55db82d20532535c1ab0c0a1762493c34b14d50cee493833aab77113c947d395085935a602c813896230c8418e8d6895b74a3c4b94acf8cf642f2566c12918f90cee56695bb06762b3a566cb1115b60d244a24927959a249aaecc6a50d3a1e2aaebc9950be22afaaeac24925694b9607092e4aba7199c23095d18d063bc41164a7994de29e41a48920ab9f113c353935526d957365f285ef17b10ece22e83b2ab97273c2f88be4925b119c951433b86760cfc4964c078c7618e431b8c06ab9317945f2525b8cce118492d55c79a4631340e78ce8ab8b0fd41f5892a93ab27842f489d4ab870e7c3b393b1a9124ec249bc5eb125317c46094927924e24dc1a38928959b0d2c1a2834d159957062198437128556fe33185b4ab7b17ac5f5535d80124d72493c33d0682249aaddc343067624eaadcc65722ad56dea809011265d56d60058003031d56ce0498138ab63520411d501da4a240748f955af861e00d48d755ad80c21762430d0c710c23f242a355518caa3d243e2437782c20ddca8053c58886209447992e9278a02e4aa855ab835a09f41ed55a99f92451c10d55a7885a0eec19755a58d8e4d0aab5c65d03214306232956aa17f1d7c3d54f8ba1823e2c85f55a38f1a1a7478a52418cae4902ad0c6570441567e1ff840506cd) (ReplayFast.packedGroup 6 0x87abf1c23928a64c42bf0c6632f555f7e2b481b50bb55f763d1879f0d515f6e2f592feafb350c4003890aafaf5a6cbdd931caf0b0b6cbc257d585b63b9cbc2c32f1d3e5e1418457d38ce21f9c23787d8afa31caca6952a98b3e4aa42cd482183d2208424157cf8ce621eabe6ce611c915f2e33a87d4af9319cc7db8e69046d5f1e2309491a92208aa745c82511e6517c74587b0af8b39847a557c38ce2193c3ec8f430fb5484632892108b03190c0b08580a8bb065ca2e52c9878e4d5a137c0170526010c964826eaf830bf4181842c91071ba43b786a890ff1b94953888310fd5efe0478083001d5ef614c8ff8af7702ac0178e68af7308e4bdbc42104415ed686395fb0a8d5ece1d090c70a955ec6327867308ae087c696927f1f6e08dc0558e689e871bbc7a152fb85b64bec758404980923fe2bd7c05f09a55eb638e86f10d515eae31b8680a5ef517c97b92e8af5311ec74857a78c9a1a4a6e3c6671b8e19fabd2cc5b0f555e8e019854109761b343e457a18e3e5e7e05785229fdb1354351852280f301e47f64c47af3e312426e8c46af3f13ac2728d7ea15b164c7934f1ba4ee184a47bc64111ed1c0601684b4850742b41ec82828dab1b5478d8700af3b0f8ca7e579ba2be17625d6cbad16421ccc5cf4ab3805201540a081c71fb60632556c6bf0e952a2e55989f5151654d455657998dda0b04a1356bf857a5afabcbcef707f63f0abcac2f302c55e4e014805503d60272bc8c1451d22108410f535f886a18f49af82129cc70fc4731578f8ac217ec2cd420f82b6083a41bc30f061602ac41b578d88de52cabc5c42b084a0e6a864c039218e438486455fd81a257f2475c0d911d55e264d08aeb07e22be24ccca0313315e1e1a38b3caf0b1b2c7b44fdf800e3f7a92cd2592685313ebc28c4f05323592bc2c2b30536310abc1c3471611227e2d98d8e86b30d64434488f913e223a92fc46124bd5e063ca92f2aeff21e4b805097a12e22e2bbec43107e2120abbdc6772dc15de633887d4aeef3d74308577598965dce6b981db19cd5dc623a87daaedf0acc6d9576d8cea175abb5c7df2a4d5da633c975caeaf11a4bab576787f23ca2bb2c46b1d615d8e223921caec3037c184575f832a5902baec7e51e815d6e3f28f5caeb310fca38575787f243da92bc46b2249375e849842c91af495c45c42a391ae0a8c153828f1bad5d56205920eaea711bc3eb5751854631ca00fc6b5003d5d3e0228f80ae9b038c2a25627ac4e354aba5c6410ab6057447b574988e608daba3c09d02490cae223832aae8b100483e50a3888a428aba1c44521655d06b7f92809d4b111c752573f854e354ab70c1112dc15cf62059124ae771f94971562b9b0258ac6ce5739829e02e4107432b9ef60cac83e573782b6518ab9ac43f05ea084ab99c46f1daf1f9476b573182224232b97c63d2e39398eb248e63253934ae0cb8d2a9e7f10d4b51461b8c363cfab96c4e718ed4556a38815b22a95cae44688bcae5317acb8d9648a81f1f84a07572790da49ea7a2cf4509055c9622a87c6ae471d542aa5721ae363d2ab8fc0ff232d5c7633f889925015c6e778867eae3311d433c823725e20f2c052567788ce59da781cf4b0a2a041c7814581aa0222842c04eb39d6623f420e9338ae2f03849a257158af233a2b89c40501495c4632d80e104455c3e22b8222a1670fe48595703888a5c0ab86c47b24d948ae32d922aae1711441cf4dc19b820a646304a6b8cee29aab84c09504115c1e32a859cae0b4bb48d24cb19c3214ac658570386b60fe41cf5701886e5052b7fc8990c315bf615e8288a87f465c76a88229abf50fc6af56fb917223cc8f156f983263922b7bc193039e08ec07c812cadeb37942a78cc4ade734a469156f18cde1762b77c6750bb14476236911c9ef711ac7bd56ed8ce6194434842438d6e090ab75c2f32d5d5ba623b926cadcf189c10f54ad88ea52b2b72c6750c653dc60128f70adc7360c6c784e11899590633384652c8136de3e58db6adc311dc11c56df8d1618cab6ec15b19d1516e276945aadaf5b5ca2f564bac964a52a2cc3fd28b115c62b88854a33b11141ad83f923395b6e413889f0afd5b66222848eadaf3aac95d56d58eea053c9dd56d381724f5e9eb92baa6ff18c463546ff804e4dfa36bc6d709d21bfa836c3c120d92b9e38e87210669282634e86a30e99280e0ae8159141126665738a0302b62662a3dc56128f64682b68c1f128615b3e2249172ad9b19cc34851938f0e464ab63c6c70f6e3eea6cbd6c71b3134a66948d1f0b5a365a694c5ab0b5234a22bcc57919c615d467745798af215dc6c456cb8b3a47042cf4d759b4e0ac46ba56c99e32038c86356c79b36138c6c656c58c961a3ab61c2a7054637fab3dc64f2cf55b06021829902c55afe0fe80a0a5a3015496850fd806a43f27c9c29d1f25441601a9104ad7b14dc09d56bba77257825dfcbbf17b15ae637582d28e031ab438048cd80922332b5bcbd107d62fc2b5ac5c918cd5ace5a68b812d630cf45f856af8dca0a3c80488c525ad59ee225967a84870bcc12156ad8012148a428c2a705e64b5c4288352ad571b347334fb3878e3eca4b6c97d0e6625b2b54c44904355a9e37386f3059d0e0e1c191308e13194c38485a2ad4b24fc498834712c50a86a4e82ad0542352ab51c15b291e)) (q (ReplayFast.packedGroup 6 0x41e2189c10d0625636e23b93a10465636693584730cae08cc11c81b30c5e23ac80398caa4d7043493558d78fbe557ac6ad8bf2119634e31d87e10d01634632a97e8b19f19e469b58cd87c24492c65ceef207d63263179006b17f0434c5f58c7889211b4bf1459988ae1974bd193c3006e166425d86c92c4963168028eb7245a5eec846488f8a5e223c2bf58c38a3a1aa2c60d01f0e1d57ce8468ff32be562fe0848eef245562f69f48550b04723cc412945f304639cac33c66f30cd62ee776800f095e1672c5cc7871d3562de2ec86f51fb962d62298ef501a6087c07297f08b6b1e542da58b3843e08848858586b16311e4be158af87d6609ac56c1bd0f4e55dac55c64302b65b6ca3958a9865a0f7ab69c35b07fa484aa1bc4a1286e1dd49c896870e565b4c7a958a78eea1ecc395939091432284a3858a58ce6194434958a390622094a3958a1886e4a72c4fc6510d1d6276326868cb1371e9c2ee5899812a0812c4bc7e70d21625622b989388ea5f0ac48c6772341623e2228f8cb11b03fc07e8a84b1170ebc137433988f2108c21283df0f960ce2c44c2fb18b9621e37686a8b10b4e8411d588385f603c2c40c6571dde168a458c8b12f115c2e1ad970a9d2f2264c1c420d9d2e0832a1bc653277639cc0a788fb286e3a8247bc5f123c623dc47d861f11265eaabc8c45301be3a7a4dec9bd07ce0fac5ca49bd937a0f8c4e750958c9e1f22803c8eb212a02da663c16711d5221602784dd200e22146635537805e54dc0c4575d8ce65bfe0dc8236ab432b1c07e897a9d83009476051edaf2218ca86cd30b0be25bfa69cc7eb1b4934de237844b0cb25d72699d84f21b116b62d685a91a652e5e0078187031a034cad04a4b86ae47b2517c4791d6127468cf9231141247ca4dccd331a7216a469b4989937228bc4c4816113a128be0ac815d149526e651789b902b62e5a46fc8df048961fe097944ca1d70ae4875587d8d8e1c7c354587b854e0912c3cd7c104bd3b0666386bd1d81403e025900e87a30f443e247bf88461efc3b958778072439a637c2a518dd318e14c8c62b0eb179c0f2585180426142c39c651245161c63258612b0df113c972583bb0763572c36c63b1ca1463631d918d23c561ae2268c5ab0d33e24319583588f260d2c33c5610bf6176ac32c24d263d618e86380350b412bd657a8a6f2c822bb2b1fcecb2c7d618632c87c89fb318047ec585f84a64e52c2ec2d300560b32c2dc13f008e1fb2b73d6e7046d61663db8ff4afb30d8490f562183e65f6208bc05b2c42045ac2bc69d096d61561588b08ac43046c1179620a0a3090c1799050b0a713fc38a5851827e205ab12c4572c495ede11a82330c4e5eda873c39121cd174e00c84eb0ba5613e0038003038d43ae01590eab09b4a0444c97dab0970c34a7b8546afab5b0c6a9551188e20b6c197827d08aa5f54a8891d6afab115423882db1e5a5f52aa6c6752a99612621a887110e639844128e4903a60842943c431250d46ce98391b2af5319e4bd450dd8bfe4372731c4311cc5083e321820eaa9b06c4aa6539f8e1a4e7abdec0432f794b4601492d0afbf19dcbef57a1888e53cabb3c4692ecd5e3e325978ea32711448c9510583da4412b34c6592cd158ee29d97a0a6771cfc99d539ba8a64e6aad3c4712b4d5566aac92e2a50f0f8c943557988a655e2a5bc479296d578eaf1963aac2b113cb0a561f884e587a944c4312511521e35f9486a79319a49e4539f88124e7aaf9c6792be5581e8bb9606a2fb1afc8be541988ca50628ddc4552375611e33a8f3521f25f72c22c6752fba1f62c21c6752fd3112c237975d8fca5fa4bae5115a22a0c32c20c17727195f9631d8b0ca007400cbf2908cb07f4ee49224f459e8a1a02be1c7e32f85462e22a874723154f5e06193d6b07b0f8499c576188a65d82c1dc28f054e37b2c1cc43b25c160de1c98410b06b19c43ed4b11962232e2c19c4350c8e0842c18c4430fc20fa4241582f8bd24bfac11c775304560b62ad8580b0230fecc084d598ce608da64dc6010d29324e6ac8c9b05eb0bd41798c92b0570dd45d658298cce3d32a07c63b281d609e21a8e9728e56096333863d0906594c43880b91cc208b407c8134b047053c73357ab8be25eaab87c5090592141ab71c6650cfd5b762e58614a7871974b8751958cce4f0a6e0c583204131b66368dc09acb17c4b6e4c6d854a0a3c6364c47988e5b8a150c64d23290a4e150949d1aca0a4c6ab582180da30dac0fc66b032e5f1ac0ecc351a06138467e4daf9b5e16cc6915533887654ca6acc2f505e235628e1c3e32385606e9a08f30af971e8cbe554f187c653c2c0cc47105b60cd4229842d06c20d8cbc2981781a603940075815811a092c16550dd8f0e4372c09c6eb20b960461398f2892db25b449f580f8c7a603631d8a66b0170cd47b4832eb0131aa4bd686e70a0d601e004800301dd60162369216a5734ae4115571d8cce18f42fa971cb0070ae4a1357ef8012000cbf758018c82202abffc52f0c4615fabfec6732f4d5fee23b8fb6a87f50fc97057f98cd212fc2ab50f985c643e2bfbc45f2e622d72bfac1970bd636fabf9c477022208cabf8c4772f915fbe3399079021a08d2bf6c6c11da507a603781e8afd717ac34057e99e861f62bf3c7550a695f960848e68afaf11243288d2d2fae) (q (ReplayFast.packedGroup 6 0x178c3d387a32fba3ea42e6819131da141c3e695cd2aba0b6cce055ab835e0694cd34f8fb36e558ccea99d31d6e03ac32e84532f4619d4a34981701a6148c319922d0cea36646c0860503f616fc2de81f91ae6363462584e1177e5034ad58f8f07b56756ab19233336d558ecdb865d0cea558c2b081830c66395475b867522165034ce5c9bd082235caab1d9b70cba19d4ce599d31caa51a4ab159d38e7a441cb1257c7832a5f1ace5d9b7339648b40b6927f1d6e0b6c23c8e87070e5894ce8c743339f500497559cbb396673608e988d1971672ec6299b6b3931c8ccdcc0b30a4566c67a899b9137b66c44de59c7a7a2148a4dec9bd176d67161a68b08b3874b2c3ed59c1868a2e02cd8c9bd336166fe0df81b7001d66f633d99bb8fd666e67a884111af966de33d8d38b36b19eccd9c7eb1ea166c64e283f1171966be5af8b852e0226c2cd6cbd307d627aacd5c8cb333d66a65ca8bf50ef22f92cd3d8171d6d3f567ea9240a1cb18a487251c192a6478c4b94fd5a3823f52cd2d5d31235516ea2d8972b33f0d6c1ef473f8e8a1cfc354572db33e003aa2dc5f1121d25d631d863712e9495692a945b2e5a382ac42c477310923de0ae88f6b3474a1499d59a1895a5a12ccfcf9511fd667626486a8b33718ac05b541d85b65072cc9cefd1fe63ac23b9c5670ee551a6006856922b55076229941ca4930b6c74a924928d2664a924c40904920204924579d88625e72cc5c1af33151e463a18790b33306bc2ec80590401665e1b0955cb32b18dc31c8c04b327034c007482b88a618a42b4882b043e03940c659918852514c7ca51bf8cee11dc11c8237036a4e82832d1bf20ca5e32a87d50f331f407c84e598d957e1de4549598b834a003a91dc605247566267ca842ca477003cbdf923aa2a319948c64dc386120c3435f915098df31bc6e148018cce20048ca4eeb878a3baa4f0c9e125022ea28d3d78b234e0e82cc3c2491d2a0c343db93a2b30b002c001818cb3074d0ca6b59818f2a4302abcc65d32061f94235844b05b65e84aae83d1028655e2494c92913bd55e632e955d2b3e55e2cbfc937183965f649b8d98b2f712843038508af6311dcbd8591fb23e0cbacbcc937324965de44c8e50b2eb0d841ef597382ba0792a1ac06d07e6079a9c3c3fb04920d6c62d978b239a50d416e9386a96b047465f4e85886e3a1494e43cd879a1dbca5a56e78342059cb735971ab3259cacb7d4c1259565b621d8212a1031a84840596b805a0822cb4d64b1691659e16d84471d7a0c2436590fd29ee1682cb2d8071f2d45368a694eca9ff0d5ca7f59638c1a4772cb0c4af0b41657e30496c4b2b7656c5d4595d894a151aaccc4532b31656e3bc8c129de3394477894a4b2b3182ca1b4e5f904a397acabc46d224920be4178f4ab2ab404493859539abe50f43629448b2a31a94353994f8ec24d1aca6c17301ca5aa2ca5c44d174d2f3e5e78195158565261248e56b28f053400758b58ca262d2c93d9270971651625485a0b287114cc97502588d6111c16d902520f965063959178b27f19b407e943eaacf19043bc9566b27b1194c9dc1953273056cb3c4f3ba2263cec46d5937a74253129b8d2dd26e20fec9d2452f817212542975935a7823a240e359338f1e36b2c98cb4b2c96302ab1cc4a10c2a58e2c53c40525b92e9e9b697a497132e245d354ad864204b29b1c3eb26c54d7ec5387b0824f4d7c09395d297134a045304a3b9476460c5c453ad84e652b407c93ac9bb3099c6ec5319832a371a813c47b08965da43f293192212409c978567188ee59c4bfd592f8ca234b410f802f325b11ccbae80ab1f6d64ae23483ff22490c5e41888331006218c18b592988aa5f0a860d0c11e99649e003856cb24b18446d8591f828e647ac91c7e52915648620b83da9d9318ec764591f80c2071ac31c6ef25965a5c1ad94c09d9347c47648682a2bb096c8ae9862b23b192441188f12e6a4aea750c6532bfa12bc750590b8dea642ac8dd7dd2aed646645b8682b22f63ec35459158cea158432a87c10f8e1e0c2109845250a1f6ac89c0930409644636684b2b133182cc4c590f8fbe123ac86c6551e921f02c85c4d91e6e642602f853cb20f0fe4a64557baaf653c2c82c31304713e6632a87c50f82108c3a0873b2682606c7cc9342b207112c3f287c4b20310d40ce866b257163fe23a87a10fb963f62309652b1f7159c9cc58f98fb610840c8863331ef1c7c3e358e5a68e158433c853d31ca176ac70c46d0cee638488e58f5811a5464040800e847719dc0dd823ab1e763b438858f181aa039c00758ef8f963d0ac76c6c10d7e5892c75c4a12d0e1512c74ce4f084249b2759c7e1086e18ec759940ea00711ec80151f59c9e4914211842101b203348fa58c9a456038432d956f02ce6322c73c17521b6482c47581af00f6080282fc6770ac2195c11a97b920be06eac6fcec52f763fa28cdc4532335060e2b0865731be1e1ca698183268a408c2d155778cea158423d81bb268e08ecabb98e58bc217f47f958e38cee44742368eb7245a6386bdd8236b1bf19742b08787030617f42cf58dd8cca3d1aa0dc47b0f4e506abdbd3b91d893f3e2b481b502da3f3a9e5c6650aa506b60d181ad11d547d69e5831320f208ca7bcc3132f6d15f62be8f7923e963261108421062608ccbdc81a73192) (ReplayFast.packedGroup 6 0x44642598964899f19dc0d59884896719d408b82db2232270422684cf0cf61fac95484b31f1e63e42ab8c5b0c0a26b4a008f352fba1ca4315946d2c6926b622682550f0a619418684152a6e0e822abca51135a5b4cb748e51154e155c45c80fd185e209420c846525c22ec24d6d5cb1b3112ce33d91192b9a1fac33a8117138212cc6cc8d8131f226b4a008f351d5e171c6cd8d8d09be2f5a4d6c44d04aa1e14c3287150da52646bd588992615045e88c811712c9170632a90dc822f045cb8691191321045e33d86750fd6270408b85610f0e534c32a8e9b0e7a453c2fe86330a4658ec002800901665d1a08bc67b0fd644644e085c10e8e3a6c08b8991823a2a0465c45c1a232572c33d89c1099e186445b88b91cc220942e08991232a2d945108b632e6e26b24c8caa113e62644b9b8a9e8b8317046cc4a8181fa03fc54059d38a0e00b42874e8d889a3a32ccec39f29ba3d6ac7cc6750e7a1d0ca0097dd1e694cb6314932cb1ef674c97845c18cea1fac23d908d200a4ee4a2993612aaa526c2e08f95016618cc3dd8e7ab15b362c75f8d5c822f19d493b81172119453e2b087eb0f0e534c32a86750e7a1d0c2cd859f2fba453c2eb98fb3339446688c897aabc71bd4374850e896712cc36695e293eb1f2c4fa571d8f1266827f7c5610bae018c7f75695a11a4bc407b955529365622b04c345069a2b7aaffd2910132457a88cd5ff2232049e31e8127158d57fe88c863d1ca222e44128a79017267044e082db089a42347c7811502263e8ec2f8308822f11ec226900528a63e8c08b55598376401280dc44d0fd64bc407b87a320353e8e1c28fa2a5533a6c3c2877f147144662678a649557185c6cc4a6b8cb258224fad33b2fb9154e33285150aa527064bd89f5155629ac4e084cf223218f421d8e5111722094b328213029e52fccea45578cca29044f9863701fa394461795ff116e11940c986751daa155c51b4aab94d6270488c863d1ca222e44128aaaa233133c4e08a4694d727045ca45718c7a1994061851528c615c47ac49c193ea133c4e08a650c7a049c53591191ca222e441293eb1c96053ca5f8abaa23318f40938e5111722094a808abe94d718f40938a9294734d0cc2349c1947218f472888c310f222e441293eb138227d42fe8e4b029e52fc5d0979d315a2f0a4e0ca390c7a394445c8825118621e44fa8bab2a024a04bce89c10c0a18f472888c310f25e7445c88252a024a044e081ab116e3b543328677211a03e45e485578f4e50342ab85dc832363dc0c84a3993ea5c742fe85612d2a199433b84cf211a62b407c98f908aa19543198513223229ac7eb84bd2ab2154c44d87fd10f222f4bce8e510c7228e288cd08d0cee158431980b3315a11ec8029361036a4aa488c8f8eb1f319ec26789f52e3a17f4c5685612d2a1994cec87eb211a03e4c7c80f70aae29aacecc89b0ffa21e445e979d30da28fab8ed695099e296c31b8e51118621e4bce927717a15a562678a3295b752acb6a94be938349dc4e045578eaa12f42ab49f593ea259426789f52cde2b6c33395d30d0603e445b88c31cc221e4724819312a610c4bce929d12ba0f841f781071266546c4a44adb93ea2494b8e84cf13ea2464b4a8adb0ac2677256dcadb0c3222e4412950112e55c764a989f593ea133cced99d9148e199c31e8683116e39845ec8b95294a5c745db954d139d6766ced99d9154d676e26799db33d32ad453259db899e6764cdb89fd13ea19542b086750c66676c6cc85ff15265d044ca59db886a18f432a85610bc62a4c72888b9104a4b847259183029e167433a89951576556428f84af33163fba55ac63d024d27d626799d9336e27d4ae68619117220945238b95155754045f249f593ea2a3631e863714b127d6b4f89f50c3222e441289fd27d629e405c8a8d0e8e676a546cab52a022a324fac9f515561d1c72888b9104a29e405c99dbb3b6151a555ce51117220949f58ab50bde2aaa4fac9f70bde27d2cf3c8931ca16636cc68acab3cb18ec31e8a48b3c718f431b8a40b3c303a492059df8bb6175c0d79072b3bb17fcc5b908cac0b18c4b0259dba2060c323c8c4550c52159c3e287910f8d62de0d58677316e3f5acecd70d2d29675e362870e8b9b171c2e65695a4ee672ab47d695005a5a3a52ac63d0c722952ceacbdd0186291ace9c5cb2009669e0188f9ab1f349dc20889bd1af963b61a291e316ad612e45c88c310f23a12b96c5f52e8157465448aa1132223dc55455ab81d254bcc2555639b1a366c26f84e71b0200b462553e189521432920d72d01ae003a267c4cf12f543be28785090d8612ea80dd2cb202e3f5616f830e9f1f0b6c80d4f8b8d3a12ea7b3c97f12e6254c47b890e9dcf1e7c659836727a25f7266ac30f061a00d47ca4cd1b18a1faa659c69d0d421a7c1b38f66985f199cae845cda68e3fcc29e44cf8cea114ccdb865d2ac65c34ad584cf1fe2158498698410bfe49040bb954d0f4663bc2ec8fd509ee43bc9e198f90996034c3e681191dce3b742e6988d19aa32cc6628c2f19a20c7c7c545cdb11a333a267d9b733aa674cab195ab0cba19d47c785e31d6e034c07594690a46605c31985670b9a17749f08059099e0194ae693f10d525894c7686cf040e5e8c20199c4af470b3c20745cd8cea1974ce980d301d6148ca3484532f46))))) (q (q (q (ReplayFast.packedGroup 6 0xa5e96583368097045c14b804b0ec60d8c98b82db088e211cbb2805d1f2e2d8c4fa978c908f0a5c08b804b0ec60d8c1969209262e11ac16d84470cea1f2cac9886b2362035ccc58847153e10041ed486b822e0a5cbb1804a908f17842ed860533250d8e7bd8fa508d6111c423840104fa484c1b1836133c25e12423c44708d63e947bd87bb0de60b6c423873f0ace528476581af0f391eee16d954b0f75211e7d28f7b241211ac16d84471d7a0c2c07487bb294209840058cb28f770b6c7568275268654ec9204763852e1d8c08b974500951d8e08b82970096482498b846b05b6111c54f921d0ec6564c8d88f9b01a6535c7cb998b00be1e7633a87cb0bc11d8e223921d1f4a3dec37994272bed0ebe7bd827d30310d9616d84472b410cae3dd873d22b5012e08b8297065619ec0258675281a396c235844720fa0ffca87927705b63cb4cd395a72686128ca728b628657012c08b8297088e11ac83e832b05b60d949a58c5d26da1d14cc1830886cb111c7c7846b20fa0cac33a82db153e104c756954b13ea5e349a18365075e48842f085db3326017c27d8f972bc10ebe7bd920524810cae16d91bf2a9603a49b784128097045c33a829708d60b6c223867b009650343d3988f1e5a4d0c5b1907d065649dccd390251b460ffc8368f9700be136c690950f1ac251bc6c68c4f1165012e08b8447052e3e3c16d83150b4e41f443d832b1efa4884690959f1b465e341968d6100960ebc3718271108e21ac3ce87630eca0d9c1c08da0ab3f11ac3cf87cb0f46567c9c1522180b63be2195cfa5065657da43dd07d088e3e3c3f2867508d60b6c43d823727ee46fc0da92211cba519c88b97371611671e5578d80a443447416d844724420d9c8a58836b34f41f416d8447078a4094ad3906d24963fccbb2589bab1a3db2bb3c7a72ecd5c1e0d8989aab87570cbab56bb86862e0256cc5f1179129b6536982915b154162b09706905726842f88b04852f20ac08b8297023a19dc236931720d65aea69ec1d51a7942d635f9504852f045ccd3882b052d3fee3138ffa852f111c7af95f7004e42d46b082971ae61214ce350b580ae4d5c85a809ab38f0a3c14d8d531b361b14c448260b34f20ac5845991a87a43b428759418c52189c2ec4fd5a02e3f5288ac747222a3a6abecc67528195d1e28785090d863dcab9bcc4b05323582910c46d262e49dc20984889057045c223882b24411abe6908d611b02366c6cf8d9900961aba409c619102604b2b8dc7a907b5566ebc58e94a3431584acd91a10139566e01680290b393f567ea8760a343015402c91a09dff009c001824b1dfe0c34acd9152add318f453453658cea4d94169901f1f05418683085d8a34f09248d355cd9dfa5732b5cc30f16c61d22b57cefd22be0f6ab4ac5090a1e00cc38684baabbb06dcbec55cdad723e0a88cd4870e3a1f943a44f8385a6675c16549d385a60b2c3628f6a9057673441589d30bfa045c2428677223a08dc9dc949b1216578275fccbf025231524e9c117090a111c4e9949b023a555433b945327723e547c195e093a7045c205867b1056185c17495f7057a0b0c27d8501197235846a98d8d2d5e3602415c117090a20ac4e999cc9057045c242840b1056526c08e867728a64ee404e95e0918f13ac75f482b918e15844158117081644647af95f701d2027402a80592ddd274e223867713a5231e08b840b118e121433a95cd023a045c2058d9926ea575aae6c44713a7447411b81b52d7602441619991037602ac18448c78cf63664aee89d29057045c3f2811708160ffc20284852b9a111c33a882b0ac2195c9868fa12b5a087c1108b97010a3fbc7d493d1085a5f7417d870d059d20ae08b83ff090a1014205882b2b5a1e3c46387cb1b3e5a546b055ad8cea3bfc76e95acad2b0c7c5c048c78cea169cbc68da30bae3b743788da11ac2405c3b087650dc6367438c86b3118d573672a8117088e36648ca8657261a3e8410f8221172e034c32b8561088e19d43198fef1f52671a8cad5dd2329568675e99a7061555264c585f114b154de34f8260a9e3369c14d8d62a93b00b4b2751b185b6111c8d88ebca8db2b2495d89fa839307246198c4503be3132853c69d214d50be16d946f013e00aca1748bf9062398441288f3116e22fa14ecd7318960a746b042a98552354a973d7151b5a15ec6c14ae788d60b6c2238ebd16c62b9c3a45153a2a60c32954c24927463a528cac67b13a523364668d60a23357dc7af980728894376036949c9cf7199cb8d919497af0c2487e8b63861e1b2c1844a9faa9210b2540c00f302e02da4e0c63b0c722dda1bdc35702b20dea3c8c4ef09d231da08bc11712f5064628a810725bd045e08b87df03221ca6971855797e21f84614419197e206442b081170fbe1f8461486750caa64548dd873d0e862b1cc2297dd08f218ccc4692e683232fc408b87df0fc2305c6068c290a2a18dc7a88bd108ba0644a32872914ca10d49fe8ac701ee50042ab47299852519433a872923e65684563873d2fba4b7a0c8cf5117a2115433a8515182e2eac3c8819114ca4fac06194f110521dd44d6c88d32821f0a0c8d48b0cba4944ad08ac70c6649d40c892de8e53522c614455781ee4234b4a949b1f360b7c38e8e7a8967041c61741179b4a12cc08b89c10cf61facc7c94d28967) (ReplayFast.packedGroup 6 0x1aa23b1c4670ec5418683085d6955719ec555574f94fa4a544fd574ba4f24e62393c72708595d163329416950b2a14b3e8b5c932b26547a589b0a6cf4d9c6d853cda79a21eab9fd733022d425e0e8909681d7114c0754a819f2a2a02abcd57927854e1e2269386ae531194c8057218ca663aa699c1f11a655afe3659878a87318f4c2454178c721a0a833d067282d17362e485cc86f710ec1bd4395872a50e28efc44d23bd5a762f297e0ac8f1ac4c3d48b188fa22c2ab5c469311d53f6239975ca81b179cba5536f80ae5afa964c55718494ae60258c1ea2b3014cc3f514385b6450a8a7c2bd2591406e2389810a02b10143c74fd3a0fa0b6c235844726dd33ae1468cea9e4b1c74c044bb988c24ae2559c1eb15652d86221969c96bf1174c1848178042205a4ccc1cd13312d4e1558f2480f313ac03c4b3f8cd65ca258ec63d0cfd2c6622b956a9507117c2308a82961f1174bfb4a898c7610dc7a24a298c7a10d47a2437f87d60dfa4a1c1592cf1064622892790f89045e5c08943022e2fc451487e113d62b2c3ef8f510cea1f846088bd3335a199c7a6883310c620d43fe8195020e064443d87952e8928a63ef8ac713ce28a47ae86671ea219d46068bd1175643043ca819094532b1c4f38f510cea66543fb85f1180a2f247a5810703220fac0ca883510661e543fe88632e7e0eda3fbc6672e411cc6be288b681934ba495d80c9017e1cb439887f6943f10d472581d1253928767a88bd0928730345c08943143a18e408395d2943b045c5634a0785ba0b7c29149d9977247c459349b384aa395a4a1c94316d526963e594652fb9250e5ee81170c7219944a18682934727cc8c18a88928722dc7308f4b154d12ce23384b287073b248f887330c424562195c45f067a2872188d29523062c7208bcbf1022e1f841888c28822f0cac5ba832b17e2045c19e8b3e822f0cac1888bf1022e27645af866514ae556422f86831172230c479887906825df460784372ada120c39583e11742501cb238a0686570cac5f883110706250c31c86650d0622dc4618ed510f250344d18ec9161d268e58c8b61086650524a1c9a32b4226ca1c1c32b17e20c441c189a5143e10dc2198fd30daa0d144a149a58c72199434188b711863b5443c940d067a269cbce8345134a1b54483432b97e20c441954983889a397a1c1c32b1452260c31c86650d0622dc45c88c31daa209443c940d07064a5458c8b0fae022c3a4c1c9a31306592c4d94a2994360e1450fc45f0c72199434188b711860cf476a8879281a287624183eb165d0e1619e89aa865718e43328683116e3b54a0688c310f20caccd7438394525c0450f432b8c72199434188b71daa50344618879022e556433d845f13ce5df480d8baf2e022e32188cc0d318a0cac3ef831100960302188d6b325e21e7c3d180f708f61154aac91bb27e21f0c14b86550e4a441c9e8838506210caebc286390cca1a0c45c8825318a0cac1c18a27252a2c5a1c1c32b13ce18e43328683118621e445c882517e2117cbbe98c5331219541c194d317550e0e2b096e514121c7c29187610e9a04249a3928b0b9614f2195c6390cca1a0c45b8ed5281a230c43c88b9104a63145f889e707060cac4de8a1d086a460ca7e8b52943b287cbce8a1c8657048c31c86650d0622dc76a940d1176207c45c886d104a19ec1958a2728e62dea1c1cbf1318a199431c8683118621e445b8ed5281a279c09188bb103e22e443688250cf6117cbbe9989065626f45198b8d06ff10d4a7e432b8ac21954b7291bb05d24e9428a847b0cee534c3c3914f0e561c7c3a1832b0bc614b4bee82dd092a4d1cc7298fb2aba168c3aa901503260dfc1c1814f0aa2078c6a982a309c25d3acc4ca65330751cc60b4b5f8cf62d7c08b588b91722094af7555981b6033caac540d8cee503463287553031417e22887850f852e3e0ad8b8e96bf40140da867708f61b5493b84530fd62d7a7e7c6570cee417c06c97b88dab19dc7e786d501b2033418981bb046921663bc83e706ae057442c46d58cee3f3c0bf8f7903760c4c36a581981f221ea0bfc44f02fe086abc2c97b009658f6b1e8b69067e2cdaba2c31f076d5cfe18f887aac7b0d2c1a28b1685ef325c6ce8d9f1b360bdc6a955a18cca3b2236ac2390852666cbdc42f78daa0bdaacfc5212c79173e33b84c90b9e175431993470e461d8259ed4c30e2128460958c44806b098c01a8031278503060798c97128e284406080c31679564616682d300560272aa5d591294154ee0de87a731c954de4ba92409cbf23cc72f5319a6322492a72c6eb0bad4ea6c4d8c4ea633041c4a4524b8be24c62833d0ed20ce0f1c2ee5241921a256cb3e8922a44300b425d5213ae7e366a8dfc18b19dd46a66b18299189944ae6cd829b1ac140966b194f1051e407c8958d549cbf46a472f4287888e19d4832940d0f4e1bcc9db8287204a1d84bab80032a6d447e7d49988a0db01040e7911ea04b211c3b04eff8dc6622a025c04b12f53b9e12593a51dfe0b2a6f6c6ed27e12f5e15982991bd903ae9c680eb17ad22ce8f9865d11653ab632984ad0b392d7e3ec8ee70fb51296252850a953f17d45b848b387a24fc243dc665232d21ae223934b0915211e16f93a88ec719ec92585d70326178c6e343638be2306a025c04b2a4e045a19bcf4d16bd)) (q (ReplayFast.packedGroup 6 0x954ce74db38cce22dc7308f4d118621e44de8bb708c24a74bbe84351455362e23c867505b60ba409199b1246e11349e0940116c609548eb830b1aba00f4a3786bf0d92315c6d98d8b054a13b47c04fa1822e21ac33d847105b63d44bec87eb0ebe1154a88810f1f1e3cb41b082569e734a045234a9f8cce22dc54f8e61148e4c0c51e4e73804e02825cbd78907e63f1a435c86b129621ac4cb8117172e575c2358edb02861f7c7394b97a2ee2e5a739ca7d31ba2b22536ca91159223dc55e4143a33e050a4cbc99710d6252c6144997822e21ac2358edb0fbe29b44cb4b9788d644942b086572d1239ccb7280cd240a043c79c8332932f199c66a94168287112416d80df164a3e3cbb0899715ce5aa40a1824b021e2e5a536c46b1db61f7c72d97d914da3e845d54fa9a3e22c827d0c8f7182d3c0e72d992b05b6265a739c4492d123e844754b2581be3f4a58dc8b7117239844128f4d23064a5458d4a77a3064a5459249ef904a29da435cac710d627bc08b4cd59e0622da54fc8b7117239844128f4d252a2cba4f7c7df08d619d47a887d90f2a27bc3ef91fe90d72b1c5328a9f10d6335461486391f5219d4c689295132a59f4597486b99aa39cc31c8fa923065d7c5c687e510d53ea63338fa790463c0e7308f4d17a139ce66a86392ebe2f4a66ad6671851327e333941694ef460c94a8a7696df22e44128b55a3062c5e94a8b22955718e4c8c4943832a11944a14a9f822e11ac54f87df22e6111456386751ea21f643ca89ee953f045c54f86651d922d3254fc4470c7219943418a8591723aa45324a6d8ac2195cb44910b2dc92896a49800e822f045c5c049a591322c7208bd73f022d21ae33a846f0fb21e8c3cf8f41134a4fc416f886a822f045c60641bf832659e208bc1bf0fbe045c33a846f0fb23d043d18a25158e54a480b8b4d18521ccc6ce4a25822e06fc33a87df08de1f643ca8f5113ce27bc22286670fbe2f447a681951066122c43183e1080a0edc1338b0893df199c5e890c1175526c604482ce935f199c78149978892037cbb095af2d51252e32e984290ff1cac82f41bf837e30323cec8b90cca1a020dfd73f0f3a265c0df80c5170a0e0e31c8382837f265c3ce81bf00965cfc08b887f1295265e3ce81bf00962c5a3cec1172e7e06fc3ce833f00962d324cac9ab0be22d123cec04b0f3a25fc43fd1f11d9223ec330866711261864a2d8925318e17123cec04b12811d8e4be91f1127d173e2e78c9e8cbf3eb410d45cf818a27ba2e2c94112fe592c48c4551916e0c863aa865e83c70c8456541bf83c6045c0df855108da19dc88e8109046e06ec04580d9027506fe0df81e32e7e045c2e28ac713ce178c2f88c29182e11b433b8237223a04240dd86390952173ccf388fa8cbf3b5443d45cfa3e211b433b8237036a514c5a68a65088e556495d8e730e561dd466a85a08b8b1d8c0df81e309b6048cb9f81170b4e19ec33a846f158e447408493a5046e06ec008808b0f3a197c2e785c51ac6313443f8d8e8b8b172c2e28f392f191e762fe8d988ec749dc2a8c1bf158d0cde5aa9281144906fe39886390cce1a0c45b8e61037e26c419b85e30c72199c34188b70cea5f643d387551daa14542a884bd0bae156442a41bf8e6206fc392c639044a2a144d741bf822e1cc4bec87550c72199c34188b71daa078c28a887b0aa203e425e8763037e06dc39288eb026d1c963d397d9022e5d743928fa68ec73d443d397d92eae17743ce975d0bfa18a42b4844904423fa4cc288ea8e63199c31c87310d050cde33383368e4f265c190d1f114fd078e6d281e30cea178c8ca8117153e0c843e58fef0ac241cc2eb43218ac211bcbec95ad3011078e08b867b0cea078c22483210e4e11bcbec90650892122420991772c0e185c6c197c516dd0c8608b84490cf619d419087279b32185c32b98b28643045cc95846f1cba112433a867b0fba366430b85bf0cae3e84b7282211f5202bc18dc7270a45078e30c88b71daa045c237867503c6366488e823701f2172c143c321268d078e4ca81e30e2a2aac2b08619022e0a1c832863922563584539876306360c746174763916e398453689ae850f1f2c38a86391f4e5d74143912b1ac229cc18d831d25450a1e33a8639050e43b43b1974e9f4f11bc1fc976721ee1bcc9db4995932a045c0f197d920ca60224f8c789030a52e24cac11703c65f6483287150c3222dc73089af225629b20f1caab0c3222dc76a811708de078ca9d911d1cba4e9407c975d30120c863aa887a83c7045c55585610c3222dc76a973f2fc20c843aa90451f4e078c4ca82bd1ac20c7443d4995827604e40558ff30242016c3ce41e38f96186445d881f117223cc45b8e6108de19d431c98110f3a1d8c0c99365132e01a44f8899503ce3ed40f14fa7822e5cfc55583210f965f842b086750c720ffcc08879d0ec606fc0db974f088e475c7ea869d0d461bcc3a4907b061d0c86bf0811708de19d4bec87dd1b3e60241908fa719715f86bf081168e4b1114bb3827b0ec21c9462d5811ab9a01f48af90732f1927c673987b1087a27c2c04cd9f152b0c7c6b04997932e2a54ba089feae9f186445c88252e9d5fde4d491f113d15f862378e5d2eb95f166b1831f1b555d764d78a272e822d5254fca9f1361095e8eb93f1061e0c3416f8f9504ae) (q (ReplayFast.packedGroup 6 0x44494c89a2945b20941748f39212e28b2536c8251f19255614381170ef62554b98941c92ab18e42f586630d0222e42238a6d2e662552536d7330c7217ac3318681116e398416d844708ea2b1c94c80f9065e2b9c13e87eda3ae0d847c742878c72045c1438a6d0fda3a9c2f5867b297256bc4b24ea788ea63323f6c7ed17d529b61438a6d1d4e4f52a53c1b920093a9e1f084751d4d29b608b877a850f045c1438a6d294e25942f5867b2b5a56bec6295b933521844c9955ad8c7252e2aa3c14f2a4b4a2c55354b9954e23645b554a792ee2d9c5c8873115466314adc8bed139645445f0492d820e24b2536c1170fda25ec31c85eb0cc61a0445d881f01be467cb4496a9029e4a2c0f28193200a29b23f6c67b12ee037c8cf968932fe18443c78dad077b656c6104287822e1fb414383bca87324548c1894ca83b18e433185eb0d0222e4412895125022462143c7ed0bd618e43318681116e3b5414393d48a4f156c107815b0a4d1fce3f98076a7ab18e433185eb0d0222e44128f3917290a1e23a8447211a401424480f907960a1a1dec977077a27865218b912b7a5d021dec67908ea54a422387e5211a40149358489021206cc1de83c707960ffc0dc91d727a24d1c3b0869d203e454c0158c4f160d1fb63bd87ed11bb18e433185eb0d0222e441287f593fa460c54947ed8c72198c2f586811176207c46c87ed25151fbe3ba99028fdb2d5c0ac8b548ef75d1445c882513c22982297c2e1143d088e32b82230a5e168a262c0df08a6514410d926b02da3e549994279a83a4e848a1426981be0fec1248e952f160b749d7807d04f24752028c6630bd61a0445c88f3281e230c43c8893116e117c24181db03a21dec46e87ef0fea1fb420f84c504d20c6402853879d122a1c9c38ae0a79710ac212839e925324a45e6967d15814ede7ae99249e8f2ce47a38bf4a6cb17acc458680a6c73c340c653398f2a406a409c6111b3115fe0cc88128a4f149c2bf53038f0e5c2a4aac9192e5e3aa44aa528b8bd654925d9caa32ebe2eca8cec46d01be455cb548627224a514c7908236a293092495497390741425e5c98b37089a54447548bf29f43529cc9a4aab979a3d347308aaa951f3084cb48a5e93f327e48c18a8e963722e44798c2323e22d2a4f7c8b9163627ba785ca1931ba29a2729ca3f1d92284a5aaca2714c223644fe49978c72265cbed88b9104a4a545aa95ef233a2d424cbd9311845236623397f491af11849b1486b886a18f433384611f421a047a290971b7d061e7868186902701b41f681e6822f045c606432191ae186208bd3390cf621ac19081172592012c3ef948b01e6325c78592b68eb719549459914822f045c43586772dc2012c19087df0eb6112ca68475b8fbe2d344bd80c52abe1d3c079914919591cbe1f3997286434ce4190872f0eb60d2c486475b8e5e4ce4025832110d61994a0b88b911e6204c3ad89cc90271994a0b88b9104a4a540798901018a325a3add8e32fed1cbe99c804b13560c86190872f318a21aa190c86b2672012c190927726062362397c67b064211f469c436389560244386850c864321ac4cb832132462fc2190c9972672012c4358677022e0c542d3908d01f20c841b18965018a0e0c5f943638e9e631c6ce896d0e5e1ccc0628363102601bc3ad432180962cdc025867708ee631c4ca82371b3218642e588b706423cd24cbc86b2672012c079936501f224fc64b89970aa318e47298a151ca21544bb4493fa54e286433294171172209449f8b50a6cb4234435493fa8c224fa981c665282e22e4412929514c94a9e3328ec91851236650c8b2f0cca505c21a93028eb714543328619116e3b549e5919710261b7495388d90eb54ce643586772dc2045a981c8c308ba0fac99c4f8d91725d126d9d77f165d2c663aa97d8932f031495b486b93ce2b1c7c687df10d6012c08b867b0cea11e4ac287d90eba1d7c4cb92c9163236ca91bc40529e548160798c969f1b3e3456351af94fa1ccc5644f8d9f1a18e43338683116e3b5466a97d90eaa03f443d4f8d90d625ea64fc34b14fd287e2388f8c90d7045c33d886b143e327c3ef867508f256143ec92c90eba1d7c58c4c9f993e2b1a870c10b20cb043c0074c9f8cce505c64f866719a9417e08782750665411633388b71cc23d345db4c9fa08a327a574c34715d1411608b8a1f208a22dc7308e49032611c443599b508ae417c1ad842d0f4e5f64193999ea0bf411423088c310f25df45d5504590d62fc27e3c65d23e628240c84fb588a60b6c06f930d2ec23a7c5b191af0e921c74aa14fad88e2114c16d80df2f223cb45b1980a9f533ea45d74fa1886a3e84a1c929d10460764be64fa7904a2aa44f993d513453e8672584352872077c94e4a1f90d6045c33d8a1f0fbe4b2454f8db3958e199c3ef8f511f4e29946c5d29516992a7e23c8675246e1d74c2287d90f3e1d7c16d84551cae4fc4c329546943f21ac6c58a1f158e199c54f9416943f2b1c08b84711b1621ac33d86671ea21e9cbec87eb282e22dc45c83111cc220941ad84512bde39240c9999f064e10b2188c8b91186209443c83112bde1184bbe8a308623230c43c88b9104a22dc73086390622287c7244d8b90d6045c7d08ac70cf6199c6c587eb1cae36cca0b4e5788f24f0423c82db31f2438472b80db1f03) (ReplayFast.packedGroup 6 0x18e408b8143075e198c2f5868111722094479824714c9050e33c847b28a64014846844b2ed2483c8848dd68207007431c811702062fa433185eb0d0222e441283111345040e00e81170206050a082c67b3249040e3bd86390bd6198c34082810fca22e4412920f07c213140e28413051a1fd42f586630d0222ec40f88b71cc219ec0cb967d25324a2c0f38d471456041408180150c2a054c26d87f2898b1dec33186390bd61a0422587e50502131490788bb103e22e441288b71cc2547caba87f507c217ac33d819725324a2c0f380f9116a1d743af95510c2226641528dce898b18e45aa42818c7217ac3318b6f0d01091e53b9183175a4aea0a1c1170ef617ac3318143132e3c2a0a1c6390d0227bc45c88f30e4e59f4729401d8502050c00e824712ca113408b80df098a197e802908d309e42e410d44c5822e037c9a289cb0e4a18e43318681208a2a9a123c2810286007431c8117048e307c4ab85eb2cfa248423d8679200a514c142d35d326a4d82123c24708f6045c142828785b604447d0853c850b045cade82470cf211ec2268639274a0a1c5f586630d0222ec40f865f04921cbc802828507c2079c0f28069029e4dc480f8883108e49e4262917e910711ec33c901f268e3c54a60936911060e8a397c1991769197e31c86630d0222ec40f8415176e066457c83ed03ce0794034814f11b913169f983a2850f091c08b867b0fd64bc4cb780f6850b50cc1654247889a18e408b867b038a0a1416d847927821c942f5861911720a1c12382491d2a4c7c06d99d0848f17ac5db81992cfa091a143c7eb1a563e9a142c6390e4a17ac4fc8944848f29bc1f684151a35007622681170cf611bc143801d12ee17ac2628679211a45dca28900528a618449ae8e69326a56ec10d93a505f6358c6aa8e5d051e24ca00ec46f089a0da417481170cf62c948ce80df233e45dc89281c51cba086c49b8611071e0e4c64c8d551b5a348c8a98dc3003a1aec34e93691b4e091c1428da3054e20e46b1811f201d0a1e237844d022e0a1c262865f05b653249fb941f18ba4d2c18484052c3e427cc03893105123db232fc117050e1314237865f0fca5da4c3192f08cbf045c14384c50c7225dc2f586630d0222dc42f895b03321cbcb8992f112621e541f6865f076d1cbe9d2867908de1134397840504923b9c7cf94870e924464510d4c1268d1cbe397893091bb50f480f8b3c8e5f19e4237872f28a64ea2397c44d203e4274a0887108cbf099c4a444c58c7225dc2f59240850f11bc2268639022e0a1c33185eb0d0222ec40f84c50cf25cc49d28e5d200a1224a29819307c2424c0f393d100d2197c6278b088cbf19e480f943b329d13161438117038a2f440cc8d20850f045c2629731050d1316237844d022e131472e848921425d141f0900503264e9445b88bb1daa207c0f38069211a03e443d8755268e2c1ca1d8c4e898b045c143c2871585050e1408639022e050c262845311ba198c2f586811176207c32f8957129a0664b3e872f1242258423d86792fc5197e31c85eb0cbe2ed44fcd67d154925165ac88d9152d237626289770e4a197e06f8453200a56e4c27865e8e4b18e45d944c5a7aa27820a1c2810e4a131446e8143128a27e433c8ae693f317ac31c9240928b0b6c223846f0fca483c209931511652376262941d2e6218e42f588dd0e7b59f45e844c5822e25dcb988665028618e426288b7117239844128a3b1e9a27e2392c281022e1c9439e897b0c7217ac33186811176207c223846f224a467406f83e10436053c9458ac68e4b0a0408b873d0c7217ac33186811172209439288dd274a423419b80f90c7217ac3318681116e3b5428a8929952a1552392c6390bd62364392473d8c7225dc1d7919d22ae195c49444c58c72428434043af9f1a20945c442878cce2aaa140c2871d120a1c31c8117075e0a0439e86630bd61a0445c88bb103e259444e835b089a11d431c80df098a4d145b289452786053c92787752c4a5f041ce83e12a49251631c84c501be4d145b28aa90ab6198c28a98008e7b18e44bb8b6701be13149a28aa3139624b2140c3af050e0d6c2268639022e2fac33185eb0d0222dc45c8825113a0a0448a89450a4e23644b0892126662db480282dd1d4e06e44b3818527f50a0631c85eb0cc61a0445c889d104a22dc2268f0305024ccc5b682dd0e7a2f942938a4692ab0d6c23a83fb12a91cf61ad878717c20e8a140cf030c7217ac33186811176207c45c889d104a22dc2268475022e28842938b650f0e534c3a1873d2aae42ac3548f3923a63ca487b82811f5d3ce63c3835b089a0f8479c954707452d9655088d916c93ce6be094d29e070d6c22684750cf656b49e893010fd64d6a753c8f3104a4e2a5f6c8d915492db61248b6c97c306140b881b917230c4c29e4b6d889a4ccc16e847506b64f4412a8253268206e49a399ab0a79288651088d913e52aa65b688d915512556a1091a4875f396c143c639022e0a1c4aa83af1722198c2f58681116e39844b2919f1f5a3ed407c8111253257425c8c11712ee2e448cf8bed1f6a23dc5f043af9e060ebc4bb80f90cc617ac34088b71cc24a64492867932462b9ec638f66945b1d7ca6b4955850e18e408b895513c2198c2f5868111722094a1c86390bd6198c34088b9104a22dc7308a2d01f2)))) (q (q (ReplayFast.packedGroup 6 0x3ea41a2940f07f6113c1ad89410eea474ca6e9002866f18e45a586630d0222dc730964914fd088e028801d08fa18e408b867b08a6173c33185eb0d0222dc76a81e308f619e43f580f725e21bbc19b83bd1c6e1844260930d08fa19ec3f580f725e2114c8bb82230cf211ec16d8f8f0eba56c41b09588877b56e4c9243378dde1d5418a91230ec21eac16f9333303256c2111c6390bd6198c34088b71cc2592445d881f117223cc4368ed508a62e144a48515281e0d343ba938716ae63b41f88b7b101615641de8e8304450c4622980df0cbd078e2e781e300390a1e49b861103a31fac6d8405194ca014408b81d12fb622e44128d8a83a30c445a540c993f6149c55e406b88f6647c29e4051822e00740288c1f03a218e42f586630d02230c43c88b9113a209445b828700d6299421a93eb0a4e60cca0a814f066e0324744895a866f11545bc8b5d0f0e0d6c5b683a280d718e42f586630d0222e4412833714ca230c43c88b9104a10d49f59183282a25440358b8a850f307c0f1c6390bd6198c34088b71cc2592456341d18c7217ac3318681118621e422f977d1756299422f86390bd6198c34088c310f222e441284353066120ca0a814f33060f849818bd0819311ec143406b82225442028c117003a307c31c86630bd61a0445b8e612c920144565847d0cf61fac07b8755116e3b549e6405188fa19ec3f58c1f0c72198c2f58681116e3984b2488c310f222e44129701158e11ec07b92f10dde014403582db329618e433185eb0d0222e405fc82514ca460c5d5406ba5960cdc5ae82df089a4cca028c6390cc617ac34088b911e655b4395940f0eea10dc461887908be0d04bbe848307c201445199705141d014631c86630bd61a044618879086e117cbbe88b911e655b4396940f0d665c0444e8825116e149c7258a790a2a055c0a880bf21621574028401d803a074403581e3022e307cade98c50cc63d1a00ec11703c600740918c1f00d60744079908d01f2032464b80c50aa1078e0e88679022e19ec2e785eb03c6074433c85cf0bd6045c33d83cf0fca6344c9243cf80d60074091893e850b19e423d93b280d718e400e81232572198c2f5867f116e01ac29481d11daa19e423d8123022e19ec80294531b32184432a83cf050a672a1e7d08d01f20f3c8024531820a4d821e7c1232572198c33c847b0c7214548cb90b10eaa15649a38633079e281caae452980d666da260d4c10f564b2c3b78f8e8837118c1da410585ba61ac9ae406b803a048c0e8806b0fca19e4c6892b90bd6045c082406b803a048c95c85eb03a219e408b867b03c60744035801d024618e495c85eb0cc619fc45d881f117a204445c889d10da209445b867908f6299416d80c328c65184c1c85272dee2ebca6483e126963174b0c81e70e56354c0368ec10a6101ae00e8123257217ac0e88679022e19ec03581e3b18e204a035c01d14ca048c95c81e30bd6198c28a86392162157c2ae841b0cfe22e44129461170a18e42f586630cfe22e443680c31eb249ec35a882528c6055c28a88bd102222dc76a88c32e3e03fc3ab8759295a02a434d806b0ff1078e31c8123257217ac331867f117220949708a6483a300740e885cf0b8a2a920e8c6390b9e17ac331867f116e398408b867b0982078c3f2844b08de14a43928e3724a247cc363874d0e421c7421697530b2e530468883bf03a2381a392c7e5089611bc2948d4524a247cc0e286c70e9a1c8438e842d079e5d4a2e7c117183d078e2608639022e307c2f586630cfe22e447981e30b8b18e42f586630cfe22dc2a9ce612a4514a609180f32a46173a261c41925c113060918639257217ac331867f116e3984a918ac6819318e433185eb0d0222e4479882501924a548f88a48819318e433185eb0d0222e44798825116e228c76a8a1516764aeca2f92e90a520544858855d077a0324c5e85ba8193130c26080c8877b064c2d7853d01f2154a188ca6d2529007600e8bf083cb4cbc59341038cc618e45f1855b0a2a215200ec103003a045c0f28143077a17ac08b867b0b8a45dc3a78611062236a22e2c1170b8a19e4222846f2e62423480294530212396cc27928f26aa13168848a20877b19e423781170cf625dcb988e5d211a514c0a18109151e45dc9d789370c225aa406c8b07294e4e9481241e58206007408b81e5077a19ec2f587e5276d0f1623793ad29e50ef69538b4c83cb040c00e81e50fca3d7408b83af8cf665e20f2c639022e07948bb8ac3126e199c58d868083cb1994a0b88b9104a23cc5a5929523e2298a0a9c14f030205bc0f281933109040e00e810317e2045c33d81530cf2648cc63874f0f1e24dc3088da91b5a0ef4188c6390cc61454858855b0503278c60c4153889211bc08b867b02a625dc2f582810cba1f948f999030d8e00d4504874d1c6e354c35387210e3a10b4ba995830f5635142cb83c5032e3444703836f123d0a0631c86630bd61a0445c88f30ec5054e224824702a60a047c883e10c72198c2f586811176207c45c88f303c64a2c28a814f21623fa4b54855b0cae02e460c838316850a0612386390cc617ac34088b911e6078c46c8b831d922c52123c44908de1f948f9922d1d6e461c90789d1202e3ae4ba9842d078a48020a9c1170cca2c6ca0b4103803a045c081815313c218e4331936482a7) (q (ReplayFast.packedGroup 6 0xdae418836b2ad105ae1b0816b23712d56a4995fc95bb0d1c19e8adc954757f45514b3f812a182c1044a978f9658b49a14a91a04e423251cc5ff0ac22a4433a984714721e7c3be8a96967b025c0994b3b8cb2406c1fd8a77150258d2592d12f29ea070a58dc7952cd92aae5558f990e761d043be934330352c5e3ef89c8962b1964b1a8a6b0f0a1d7cb504ae78bda2fea560c4511e861f1c7b48f28957b19641fe835b150258d49cb8a7720352a0622884790f0a2a02555d3351f3264343c1875f30350b9e39d82e69553448cc7f4aa38a8e1524257851f001d2a5ea5599de952b2a5439d874114725f743bf98fa952b1964b1a933514d61e143af984695231e0ccd04a818efe2a049a18f2921f209fc93c4a8facd219643ae875f268655447a485630f9e61841dc85a295031964c7790f9268129de39d874126810f7e216832707bd29be3a08a6a94db179cb514a63a06a0f7a01ac4570cba47ec01a4a5f884e2926215835f301528ee0ff85cb0411265e16d8997236528c630782049457037c1898f79034e2a024cbc4532b32037c10d899702ce438210ec173043928560d681fe93f3033c8eb998b00f6081a4f7c24d05a9278622a82db06163a7c23c93c11f011a1e2048686936b09cca8c9143080626d24e8c7eb1391272e03d800e939319e423d9512936b043c0859815001d095e23c82db08aa544408787571e5a095c13f875f145d268ea748f4a932f024c098498782d205e400749818cba39f48f791f3224e49423dbc65508761154b328213029e02e42cf87b71d3d1d6e2ff85610eb5256e201951a92a35f74c7d494784921024acd484788aa102442349458c9e1fa4349493f81560482498c253001d2486ce49346870b0e144e6491f8fb61f6489186ef25961eac2df9284920f241c1f48f10920f266c1f789b49203192c2cf48dd8ef2160245ac4431d1522c61f489c48a4f600429348a584923a5495496d52f151d8e3b184d082db113c990816d11d60882441cfa529ae564c8d84847b30e5ce48d3481186b60e8a405c3e32e511fe622a98b08feb11543a186c10f911fce7078e2f09d631fa3f7c4d51fba35a23bdc417143e10523b1d7af0e591d663db933d27e11d5e16d8471332d1cbe4c389c902c226da396c6f11dfa0cca393c5110dd61422392c8b1139d031639280c501862602392c9010196241a34dc13f25ed19861f098a08cbf114c7c745c5aa7619a460f4597b02e3bd22afd7771a4513061f984c08abb0f9c260c4c12305131626282e68aa34e6cce48a210a4505fe802926b211a06cc475817f062509e67c7836104f1129e31d956c87ff0ffc1e2401d803a3032246d4d30f0e1c841ce97c11e010e1e32a8787272d091e1238822817f0b84007401d8cf600743ef80bf08fa0e1c246948b2591123608b80bf183e18e459f8ac6870f007405f86390b9e0e1c2f586630fbe11f433d92c914ca3d7460b967f28e50e1e2f5866314ca5cbc5d5433787d65f1a0a1c02f2cb102fe05f8bf08207208c45192f2817f045c00e8103028602fa123c8a31d1d050e3ef95290285040e05f801d31ae045c08182470cc617ac31c8b4d0a522992123cc2114be2d24399928c82070cdc05f40c9974e10acb4b40bf817e03240818aa7022e02fc064810317d217ac333801d0fbe47cc39586390cfe3adc45c80b92e4d040e08b801d0fbe091c0818c1f0bd618e432e97e90cc219fc45c886d23e61cac928867b124645e405c80c5278629f4abc8597311a04746674247822e00743ef8c1f0bd618e432e97e90cc219fc45c886d116e228c730846f23e64944363872b08ae065c94c82470e9a1c8438e842d2ea61e542db85bb0c4614cc05c93c3070e560c1bcc54f1a81091e0818c1f0bd61974bf486610cfe22dc730929901f2065c6e3846723e649443638457094e3e3c3b58fa4820711bc2468246819302fc00e867b25922b1c08b801d183e065c2f586391b8e119c3ef96cf170102fe05f80c9154e00743ef8117148a2fa42f586670c7219fcb9788b717263d7408140c9803a1f7c08b837901922b021bcc01d235a15740cb85eb0cce112c3ef86390cfe371c45b8cd50832154450b851510aa156ca8f8a59241e5d0c506865507c228c411e83788aa318e433f88b9104a1f7c2a89471252a3d745a2455d822e46b4333863914be2d248508529acfe4a52064c9fb0bd6198c31c867f2e5e22dc45c8a91104a22747ae80c8817f00742ab8529022e007405f8c1e8aa318e433f88b9104a5cbc58b40bf969a2b1c0cb85eb0cc61f7c31c867f1b8e22e42328825252a28f4ba180be8a535dac00e4527914a16da260c159291d129ea918948883b26f42088d1a879f06640cb8a9686f31fbc1bc43bda4d66364084931131963bbc21180d911d606e48dc43798cfe371c45c841d06f10ede80895ee866f00743ef952886570fac1db41e383726212028c6632fd50076028801d318a078a111d63d128d007631c8117003a307c33185eb0d0222e447991f1185100761118051003a11f431c81170cf6597419b86791696198c34088b9118621e419583bd0e9e1fac58a80f725e21d749a08e371c7e184430a8657094e1454658880b221639fa1decb512e022cba195c6390cc61a044618879077a2d4421b832a877b18e43318681118621e422f977d068222e44798b5115aa) (ReplayFast.packedGroup 6 0x4d548848e4d268d0326082847b1d4603245f8431191725a72129c4bf2ff24f243aa86230b6a4d1a11dc54b097e1254278410588f60324082823b089a094c5f88e5d1cb6122418889e6870319e423d943b1f6a4d1a188d00508f619e4a2981c702923c841f0984f06224e94a9487df032619ec00e80e30702194c319897121ce5a0c1dc8f3d0276178c0348a650c7a079c332881f11761a021c0c67b126e18445328d651ac60c7c6d58fb529e22c12129c44d211a0424802867908f61b5408b81bd1e72556463293ab1a6e4e9472e848917c20f843a289f528924d1c89189e717c2045c3a297ad04a61134184842b0fbe064c1c08f1f030a12bc81b803b0bc601a45328f6d03ce2c349e2881c87031e2c1d182e7805204ea11dc9e708f608ec17384451cba396c846810908f619e4a299005309e1314801939510990b9e11d801d211a0424802867908f619ec1c089c50a6211444a394d305ce316a298c01d200a423433d87eb01ee3de475a81b31ece225a1c0c23b070200748468109200a19e423d867b138a14c42288659128e0d6c55481b3290a51024a3c65908a2514cc27939b27024a3a1c0d8c5211a042423d867928a6251a11dd08d021211ec33c8117275608ec22289910ca63c7c2b08185095e52142d183810911264608b86791a6e11ec22286d5321e29943328c17132230a211dc1bd022e1b5433d8fd704761fac7bc4fd78cf62714ae599e31fae2912632c67b022e31943f58f389ef319e423d80f725e23de4cb749c58fbe27149644fd79672199434088b9104a5d645f24531948a14c45f949718c623f5a298d0d917c50416082867908f625c402585309faf194cb1c85a292e325c433c847b211a401414293612ad602cc9ae81171e3e428c7e7945b121a1f7cb378941123210fc332868111722094a3889729f9f0cfc5a64fb5a03e40f24b8c4450cf211ec8468f8d200a514c14295552ad6071a48bc97d122e4c2c4b84fad931649a44d441058cf211ec80293610446012c0824fa991265b8a7d3d0d51abd3e865f585e917b13e7e25f93c90c4656fa5d8c5e514b527664ec8bb09f33110450c4f9188a23c2a7c6c1170cb63fa4c7082209f0323cc412844325d2517c3d980b9029e1cacbd94f47895e12b4c8d4ea18bca2e8a515d19b22ae56640b3862b145503260648baa8ec31d8437885d6938b1144a4b40c981922e0211dc4510cf211ec3c394d32cd23c7c4e294ab1d421cec28f81850b9a5f7411d4f438682267a4e2c65913893ce6071844d25e203dc3778fd4928f05fc9d7867908f6514c802984f272a423422791772b9e13149d843e9811204ea064cf3908f619e406493b5211a4014a2993a5021206844c390791e8e475c4a38dd881933c4406483e901c61d1ca038dd986822c22632ce9b01c61d1ca038dd90f0a1144a4b867908f606f44fa841518ca4d1a6ecc0e322293196071874708a24c8c129918b1faa0b74378823a938b1e1ca69856107723b621f4c47d2d65032623e867b13a23c44632844d08f611f433d87eb259203dc97886ef01924bc407b86ef01c6395433c847b08fa06f43cf8f79274a1cfca03841507d23d0c51e8a0f07d637621f4c47d082a27144d083e91bb13d0e22f8c17315e2f42632cf4308fa19ec9648c649ef33c7c28e82968fc31f844f44b4f867a2d3a596c33d16593d9e08683132bfa65727a3c33d0682560456a4c6598ca61bc6d9c33d1431319631e8c650cca36cc49b8681067a22e45a889ab2ca22d126d9cf470ca610d431e845f1e8a1a046d9833d06820f8445c835b16a22b5447984a7239a1cac55181b317753d1e19e965c98cb3d1c0de86651ecd06f623d8c652fb2506c3d381bd333e0fec4654f679b660cf44ca4f598be227aa7a3d53b1d42178c3328db3886a18f422f8f450d020cf4cd688c31b6626aa750c6791e3e147c28e85612e3a5f74abb8fef2fbe06147504f4388fa00741c2423b847606ec2f0856906253ce67418b809e5318ec31e8a34949b17a431e8a4c9e2300744f34f0b8fbe525a741c34512f535a62b085ff03566244aff8fd6912f19ec2c688698c2a36c2298c5312009200e72f88b886db5b8c44b97f88633430c7d5920a862f17d430c4227832a0c5c113831d06320db2262d093098a10b221cd56f24564b940b3842310ae3a0a176c465265e20c4412880305da4ba217cc47b01ee4bc48468d6920090856324843901960be48f888f111f621a43ff8214942b49140bb8a149e0742a41984f018ca662ea17cc73301960be48f84eef889256a2773c08703ee651a75ad0170d3a3ad2133c35704ce4cbc0ce94b09d1712847a9851d0a8e52ecb904e83801e042ca624e7fb17e3f3a729c4732dfd383e2a38f2b095a630a703c79118f9375e21190869b9f108c0a64dc3800e000c0e54d8b88b210b26b4d10929011e463c887f29a8f36a462881dd19d9336602d8f2325b130ce6748cd903ae30ca63fcc7f2bce138c63c4d4580c6070a695c7230b1133560028003255932c600292c0983b022c03f800e95cf2b9c60e4be181b64d3a5d9c43522a92e2ea32824908aa1f1c3e192ed25fa189c3bf93d10fb61f645c4c6ef0d51281e503863296df080c0ff80950c1d08d683c86290c4e08dc11a8427021a0c4c9ce814c96cf037409d4b6583fe024c60a4b5da75e48b25acc10b24f9))) (q (ReplayFast.packedGroup 6 0x4994aa44761888a48da390c2db089a4a9235bc063098917464f3836904d2307c33d81170d6e1fac96485d08dab1584a6745d18cee11dc11b958b25e21d749b385cb0ba261142f8971d182d1ade1b48269152a045a10dd3af043509a613489e68abf18ec31e898e870b198c341863b13d509a61c287df04d2111485981831702032413483850abe169c0e28ac708ce4bd4419881f1062065c2f584450d6e1b548bb846f003a20943ef84450cf629943b0872109160f8420281e7161250b414c8d308e431c8430a47618c7a28fa390c6531ea618bc48f46d592f61f7c1a1971316111ade237801d0b4e07140cb84670bd619ec3088c170d6e47e43b0455f8192060c2d381c5070a2b1c0cb87df0bd619ec2af46b7823a041c65b438583062e0406485eb17962b1a1acc9fb264e248a134c1830cc6169c5c080c9070a1adc36a87e1139a117c134898b13d242841ac4269939a117c3f09177132620644ed83450bca24346df8f43033a09a45e846d58cf64b2439086d50fae2364435980c8faf117c4ff805113f6319456447218daa67945f646b793ce0e140c185a71702032433d85eb0daa0074c5c92e31d361adc3ef87750e422a3446c472193be014445c8825113a1c841a089ed28e629c2390c9f328d62a821c2c1831702032439083850fae19ec9648ac10c762d3ccf24ac191b227d23ebc7d707091f863f089cc8faf27d433d91772592119c97a8e61116e2364b4e863b17ce0cf45a3472181921c840c18b811582119c1c292f51cc222dc3eb8f5d0fbe5f6c6f647d788ce3ce41c292f51cc222dc00e865908ea11442d38d3718b63cf43ef87c714ee1cec59287d69e7b2364bed8db39b66678a79cc5a7038a34dc7ae87df070a2364771c63d1bdb36cc5234d378b4e19ec49b86111a46065c1c24ac1819227d45c0472188a2060c5c080c90cba27d469b87df24a247cc3c2877f1bda11d462d8eb90e424f0cc0d8393158137b62d3867b0fbe3d743088937038a37b46914e5f9b7e37b60ce8bd09a6f03245c089f503062e042d39177126e0e145e5c46724ba4bd20c1c183183d2d9631e892c852f04e409b807b2bf9060e0c18fe5052d22fe2f78bfc852f060c4aa82971bd91d86333876114ca64ec5e847618fbe29a45e9815b0cce06547719490852f2e043b084450fbe045c8fc846f0cea48344f387d9052e1e8c28e871d1e9620c44128a650c7a22fc60b8f2b147f02e40719657169922febac820f169a02e47ea473d8e7a279a45ac66714ba1a0445c88252cfa2f2c5989759147d1d8608b91f9116a041c5b2863b0cea045c23392a30bc622fc2b0865333461d8245fc66708ce08b431d92a32a9222fc60b4b65822e19d469b846716ca158432999a30ec2178c0838e5e8ec3158433a971d2fba1d84bc64e5fadd24a8a5b2c1170cea34dc72f48b59e72045c33a8d3716ca194c2b081070c76119c333822d254620c42f188b514c93ce608b86751a6e30a25b2c46714ba397c79c899516c93ce652e810708ce199c11692a31cc26474aa44e5f94ba119c08386f18de24a8a6f6cb8100963f3c4bd49cb810e272a6d7d7bb040d359676e90609133110c33392a31b7e1a0444c869a98cb113421b88b9118660f472f435994520f841ac48bf888622fa5f0c63724952e2e0be85ff280927fe31d863d13fd29ae09d813700a602824fbc137231e04ea4efc63d0c6e27da452d3311c91206631d863718311bc67ac8c1883072e040648183183e19ec96487df1eba3d4456384672f0a2fc460b8bd1103229944528117181a19ec96487df1eba305c31b8f4b13461bc2452c67b25921f7c432d2e32d65206633384512466045c4f397110be206541f5814f2921060e5c08955019221940c1881917e2299431e8f4b10623984412887114f24a7c05c83e118525acc4528dd8903325540648b8110ca060c5f88a6510d618f44f38f4b067a1bc64188b4d104a1bc46ec419f839a067c3f888188307060c535986f260e277a0c1cac70306307a4efc01d13bd060e333818317162f8486d817525f2482c86198e7180e036406688eb0bc6662c03d868103fe230c1f0887931422d3a5f0cb8b0cce045cb8b8f4b1cc222dc19e83852f562d0a5c5c67b03061fac5c590db02ea482cc7380d9019a23ac302998b00f607fc62b840915f21c54bb74b8b8306119c08b971717ce572c5b2c1072545060e919818317e20cf44ca8b43020e18dc92d4a6ba60e61bc08b49f5954a0cf453e495581922b1a432d785183d200e2f2819d1b8d1dde38a8fcc894f025409d41bfae1202540a781bf040d0d66226880331a50bbe1ad844f02ea482c0d68b648337118421b86670c761794b4e8a891b7e22dc45c8347033a066c47983f7281e129c432877705de0d62423c22d0d37011c34d82108e73261c104471987fa0d6c22881752786316c1cd9479015a620a378c4090126211c8a491d525ba2e2c3bf8dec8d6f1eb4124828d05d21494c5c87470c2236a46aa86b7048220f446a87390e321c6c53589551b561bc40e287cb1b5e363a17ec2fd05f6151a4e2c4472a3d03260648b8093234e9c78f4947913249c244bd453103b57f409d47718cf211ec329897127351d163b88366819303245d546d59caa0072311d49b2d2116d615190c5287914c6166985d2b391316c859091268d0416846867908f6) (q (ReplayFast.packedGroup 6 0xda41348333059e564c7de838f0e110aee51f867b0c2a0da413483590fd6114440996690f0e534c54b8c1f070a01ac0e28bbb0e76198c23c9177074a021436a83870d520d7c9b6839d05c20aec07683332bc203e4b378681116e3984486929912490216042800f05c2147ca6b8f52870f0b4c36a82750d52003c170936c870b1e1ca69836904d211e40358415070e292424480f900ba4ac436e959304be3f344cf8619116e398494c8a7486b3204cbad836904d23d8451f8c1f22ee01ac72d81c50a9a348c4828385032e0d622bfd3690e9515360358a3f1cb607141b482692992204cbad8f61183e45dc482838506b2065c2a6838f1a2e0a9c152828f1a4a30e4bcc8d188a9b01ac4099177147e307cbad8e5b070a19ec30a84a106d209a4a648f6108f2194c2a694990e1215142a387892ae10e161c288b71cc2264c997870a8a9b307c482867b0c2a12840e2854d14fa43541ac819718720a9468b43598cc627fc34088bb103e22e44128ac915360d642bf891c8a9b307c482867b0c2a128432980032b2652841718a7d28762ab47fd85430a9a41044b84a7d989e29c6765850a947f0da4134867b13e32a543f5836904d23d8440994c913e227cea558393297d27c638a80a31b36312c159968092574d0cbc6481390263692154c2a91ae5204e1b482690cf6204c49b8a950fd63d84415945b06922652409c06b06d209a433d88131ec21fac54a8b3b0c22307c0e28d2317a206740cc8992879f307c481892b079e065c64f492b8cc63eb2409c06b0cf6204c3f58e5b13e254dc1a48bd1168629f44d4846517c1204e1b482690cf62a544094903924a065c48149058cc65f9434088b71cc22414563932f1256065c4cd49f180d6186445b8e61158e199c48280fd045a27b62328bd09257199c07e82289237196c3a99614920b24144958f4d1235251e4a38b1c93d353e445c49dfa6fe168a4edd8030269262e48689a924ca262a4ebcf0720b9271e31491ca934f0abc1598d76923f42a49c1490988ee044c08a8329251d230616d80ea902b2c3cc13478180564d223b8cbd719151d861538ad28e1724244c29265134d1b7604d958d28451ab61279422817f02fca5043cd88ee10ac1e684888b9f015c04d448d854e366a062c43f0c7a0842035c06b06d209a406287611b4a19ec4f392c91f2200721d7c70b0e1a1aa205dc477017603da062c06b0b9e169c1b4826908ee19ec06280f725e21d743af908d0222044c1948ba7200a114496483af091a4d040dc83cb13e1123620a958f309e35f462b8e69055e33c40ed899e818b01ac1b489db04d102ee97883290ebe2e9a035c0c50cf60da4134847700d63974668406b818a02ec00e867b0b9e169c1b4826908ee1ab43f5806b02220454802993501e6275c64b406b88a211dc29e806b283e239421689e9091a0fec36e88c10746071ca1894e300c24e24167904929a51b764f48251056e1d3419996350f961d7c9a186292e951236228848d33391ab606283691ec209a2136d3430ac61e02062c67b018a1fac05d836904d24234088801d0b9e169c13683f9126a4014ac79737133d09b61b48269018a19eca6487ea818b02ec1b48269211a044400e81150226173c2d387e516ba0da41348477200a64d44cf80f3192e0314bc389c680d710ac1ad806a846319ec308997c82cb613c80240bb8cf608c43f585cf0b4e0da413489df16761ab4846811501761e1c8028f210ee102ee1b482690cf608c42e785a7211a1ab43f589df16760a3422887df0c2224dc802836904d2169c08a84c5022211dc18a81932126613c0e399351e4210b4a468d8f19d204f419483251f7a1c0c9a38dab1ac6326445b87950dba013c136801b11464bcc42288f5102a059405d80bd12791c0eb4e92ff14b11ab6802836904d219ec11887eb13be2cec33c84510b9e169c23b86b7309e4d748468111022a4e847349935272a4a3c48f839f0fae0ca41928611126e3fdc80f8dab1ac6363c6d495911b4e013c35684db0e0527a63c2877f24f24d0ca5749df8cf608c433c87eb08a2173c2d3836904d242344ef84150ef60b8c1948b150e825a824efd005022a044c2288477326a52344f4984f038e586c4ef49e98cb20d6c540939693bf4e54a6f47e1849e536cbc5448988560d7c9a18330846340141b48269211a04447b0836904d2423408a948d046211142e785a708ee19ec2448e5b1e42424cc27958f038e23943f0891f126a1dc47c78789072252ec7de94491926313c56a491f8ca61e1c4b88e908fc3173c2d38e5b309e0da413481150226111423e84770cf6184449b8c4d251e64d419483251f7a36ac6b191a91932010c09586de8f031f2c3c093428faf11dc4729279073d1b5613b870b05a5174662597371b0236346a984e11d81173e1b482692e62173c60f92b90ba20da413487e1123e1f5c08981150daa06f449795f31ec2028c38a893524aa44ac57d492f8ac2194cb72851d1e8d1f5e1b482690fae1d844bd8917969a0d2458447d786d209a42228f8d0fbe1f5c30c88b9104a279c48b898f1ec224ba4c7c34916991b562fe94bf0daa263a49ac32d27ea4de2497c7d70c3222e441289a1125e2c0c507927126162b5a497c935125e436448849db888a53424c7c171001d247e88e85d085a309dc16847e1b19e17423ebd45b132a) (ReplayFast.packedGroup 6 0x4f9412c83a12f161d9c148870ba7ee1eaa148d08d126a19ec437867908ee4f9430285ff0f46171c3898ed305221b341e642598cf606141cd886f0cf211dc12c93692892096460f866300d6423449a839b0cf211dc9f285e3287a5f9434086fb8df622e212cc06b211a24d433d8185073621bc23b84cf0f3e1e8c12c86f1a6863c0a1e6d25515f90e6e035908d022a044c4c3867908ee4f9422886f10e160e6c1d0835f0f0a4d0c1e693468e1701ac33c847727ca1144394870b049e59ca394c35b27fd1c2e03586f1183e114484681150226261c33c847727ca178c49a870b0f0e1e143819449117250f437dc8250df62b52385c47727960e7c947825909111bee507927112651bc6228908d022a044c4c3867908ee4f940de8a950b82181426780f30b9a584401d86f104b224d438a84890fae1e8c3af86fa8de310246b48605099e584455b46dd85c2261a267d0db099d1b569ee9079001e020494846d382f208143088c7507411846302808f040915361a4834d167109b61a38940830b11dc751806b80d6279a042cda31a4216cc6c6406b830a01ac042801d0fbe1ca20c2c54d00d702141b482691d1201aa075c479278211340758f8e80d719ec369806b1a7103ae22682db01c60e44390830f16c60614007406b810a0da413484792782007416d806b0cf653248d1840501d63f4c07180e901ae4bac95c804b001e1f2c3af85eb038a51bc30889d504da1cfc4d9461183121844ae346d3810a0da4134801d0d9f0b6c3a38e8d13c118564af8b3106922bca2a6c7df06d247fc134449388662d42245c63d148d0f3e238827d333d0e7613f999e870f064cbc04385904a1e720c8ca37018a2c9a042cf11010a1f7c035836904d219ec1c291ff13ce4b2456384511eba124c32c82bb0e76064454a875f0c22606c0e28d23032e06545e643858fbe19ec1c292c913ce1114235848b0bd617c42fa8c1717fa27cc60f43858fbe3d7454a8936810b02146d24171855e2c2206ec7270a221c4436086bf27210216042806b06d209a433d80dd02e211c41ad8e5b0fd61144a6987872cd22a5459d873b14ee2a5c4ea86a904fe667c7ef825f074642e4199417181ba0da413480850cf605c43f5847908a21e1cb348a95152e01ac0e28bbb06d209a41c8867b06b20e142c686150e2a10546ba8b0882e303741b48269010a0e44035867b1ec205c40e28bbb06b2163430a8715070e348c6d39369095a1d8c6d18d831b1e137c2d98bf887230b84085851f01a202da1c3cf6108f207145dd826d16b20d6430a87151a460e445838aef033a29ca1accc1d027204ec08795fc830b043c524417186d209a433d81711ec20e720b8c0dd0ac2194c042836904d219ec54a87eb29920d644f98789095a1c5476c818502e20e3c36996e50a3e14ec007810f026d0e165ac905f2bfa003c257818501122ada1acc359070a275449540dd86d209a433d8387126e037472d839d952a1faa06ec085070e465449b85e306d209a433d8a950fd63d841ac882b073a128c06e8ecb284e142206ec387232a0da41348085126e19ec54a87eb1ec220ac1ce84a300d6575c4ca854d08ca0d64a6484450cea11e42f180dd00fe0f3c36286bf2086324c09795fd066615a43e585d6879f3db4367838f0af2305a06ec82b010a61bc52e806b2bae199c1b48269189e04e406e86c501f2587c378822d2a923a9c418439d86b219d423c9449070a0e741e7978c8a9b2b644e144199d96509c37b85dc870f0e1c11843919b4e0a9c1598d55227231321c3c08500d60da4134867b30de2a543f58f611cb60d641c3808506d209a454a867b0fd6396c1c884a308321b1435f8547017215342829799208604bc6c18d631aaa36a46c796eb197515361b48269010a396cc378a9514ba01ac09c80f90f3a15342e8c9ed2545153641286d488330e44251806b010a61bc1b48269152a19ec3f58f612992396c1ac869f0d420f8452e84790ba25e349c1854d01f20c9436e8069025e5ed47b68b03141a29cc951841908ca45544cd46ddac46171c28845d180d60214c37836904d22a5433d87eb1ec2532472d83e1088a19d423c87cb01ba022c03f85d10216442494745d180fe022c0348a5d026e366405f80b909f615a42f081930ba2199c6df86810832119445c88bb104a207c10981e7130917462e886d593f64ba456445d1904e207c0f3899281bb04e409d810b021e442406e928e870f1c5430b83871b4e53c4159942718990e461b482690cf62a543f58359010a396ca648f61088a61bc52e867508f201aca2483852f1a1d749a1835f12a20e441e7839d141a29cc333868111723a9c45a89a08a9b04e4a138332879f0cb4193942902710e767b69139189d0e1e52e873d14e50e1623c87cb0f3e247a1acc75f0f465e3215dc69d0d3e29ba042cda506d209a433d808513e24282042c67b06b21fac40994d30e761144b34878706d209a423c806b010a29dc62d89d5152e0b84354827f333e3a641994085902628fc1ac806b038a45dc04283cf1a4502161b482690cf60d643f58451102659a43c38a97147e307c1c2806b038a2eec23c856f0c2a128415d8085070e0b1415f84f90ba102160488084870f0aec4098a3f0cf61854250836904d20d643f584512cd21e1c54b8c1f070a0e1c25092970a150e1e409917700d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c05f8ac6833f11c40d740bf94ca305c241863d056a199c05f85e5183e2a540aacc0d24c24a5205fcab508c210fc31e866700d61a0492d8f451b7e22dc45c834701f2011c1f08e6111462094b2b9637252a02e406380bd029e05544bd80bf265e307c54a8c0c817f064c33d819f070e30245e080bf15fd0e1e55e8aef01262cf4518419f8b4e067a0f2c1e516690ad615a8b4c82bf118422186670d02496c6df88b9104a23cc10882130d361ec43d9815f014e1acc2b9985b3002234c28c85150e6d0ad600f8ac718520ad452e8a650882199c34088b9104a23ccb9a87b2856b122415a8a6485a3026410342b5856a305c2f28c1e856b11e4035867b2da619d490487eb2b0a1f643ae97dd18522f44333806b17e2305c5b088bf16be4e7c58441af84e6516205fc35b20360e1c7d840bb80d602ec05f8451035e0ad40be8f5d29a61e1cafd83a12bbe0e8c0fe84270b4250a401686c9279e4fbc54b8a092c3d0ad64bd806b017e48cc03580bb017e11440d78489151a0b4415a454d97622982249d2711046398460f848ba65e2f4214fc29f1695122600f8ac6835f0d6c1fe81ae817f02fc241c1cb17e10b46267926508ca28f215acef1165d0a7e2f28b4483a3307c0c994428397482403541af8552305205fc1cb017e45dc0d788192d3d02fe05f81cb84da24ca05fc1af156a02fa0d7c47d03a105c63ba933e817f0d341a58a00817701ac05f8407017625940e5806b017e101c1fe8171035e170405d8bb708ca48cccf184ce8177072c333806b035e48cc05f83e108c20a7c2f182b5128210cc2418bb910e6064c4128201029e02ea15ac06b02e206bc2e09233151a5a7c0e5429f88c2199c514925f12260d1c48841af80d602fc1fe840707c2007c0d785e3053e05d473e82010c6a064c2a682b52c822eda15ac667177210dc249429f835e178c03580bf07fa101c1f081cb0cce0a7c0be820103260ad44b299e505a23bc41cfd265146d0b467788b26856b286c5dc429f839606bc03580bf07fa101c1f08a5d0c22297433385e31436580c5dc887303262094100814f1c965a7c48c41d1803e15320d7c06b017e101c1f081cb035e39f48bb863503a20e7c57c41d18cce1a04461887909126284b1941af82e201ac05f84070cf606bc2ff81d0835f072c333806b017e0ff420383e114ba1a0446188792c0606bc57c41cb80d60b4405f417180d602fc1fe840707c2007c60f817108a248cc14f85e30a9a0ad40be94d30f0e195410085a10b3e431c36485650746072c21393e714910ad62f28bb12b925ca45e4429f80d648cc2038c1f0cc60ff41f082b50c2a0a7c232819d091636fa30ac66308c228a451e8663033a58345dc42b5880e249a0c2c583077105c603580bf080e0ff41f0801f183e05c40c29177301e153415a8611976e3bc44b2454d924a327c553426d869a09b2267c0fd185d0e7e035840707fa0f841cf81af835e199c34088b71cc212244b294a5176d122633384611e8a0d34ae0439f80d60b46203801f124d0ad6331969f12ba570412cc19d1771061660f867b030a153485e4185924e06140d7cbe724be25d20c2c663124e1a0445b8e61265e2edc2308a890c2905c6bf2893314ea5a7c57c40bf82e2007c0358479040e0824738816902f205d412c8451241e0aa415a81850cea06bcca980bf1df60cb479a42b5832611e400f806b0cf60ad454a81af01e6294405f8af52bc203e4cd242b58396590c02d812512650aa61ad88570a5e261a12cd4c904b106160e5818500c23e9a12cc06b02e208240ba867b0fd6315c6be82af141a1994499926315a905c6035801f04b205c422882d1073e0aa438a82b4855301ac0bc848921aa0aa462544899f9a50f48638a70873f11e40ff839f091219d40d78f3532a61d7c144448988f2370c0c2884d29864ac4244439f88f207fc51d8efb1b864da4244884c85a305c403592330bc61bec30c417180d648240b8425980d60d6c42b825908a214bc4c3970b0efe0d6c03588570a5e261ca448471143e4df413f87a520f5096603584711d4605c633d87eb18ae05c46be41859f9a50f403081cb0512001c87140bb9c96246200fd73100d6096400f920b004e59ca00fc06b04b20e6c9ac867908ee56548468113030a261c22887290c22026404684cf20f24e847de86d5272a242460f84c501760534a44839f268e404c7578769324e007c2f482d0803f38c47068e2f1c66387465584df003d1846228811326b211dc49a8c15272a122401587850741061633d818510de01ac12c839b26b219e423b95950226261c38581ab037a133c30887a3011a00b4015915f284e1b4ca3d97ed05461facb478afc8e1709649ac806b0226261c33d818510de0e6c33c84772b2a1c2c9f6808d26d241e49d086d5216e3b4c3d593cb27ed1c2e0c2825926b201ac08989870cf621bc33c84772b2a1c4c9b4913907425e2c3b3870a8e274ed4035439b83e6401212cc06b04b210240c2831996121534b5242d18bca2fda12cc06b04b24234148c113022a1ce212cc679030a11dc035867b211a4f9412c9233089e393cb868e6f06323164437425980d64ed433d8185073621bc33c847700d64f9412c82912ce64fe43b387ab203e0b42148cd69099e4fe476997ed2655096633d8185073621bc035908d022a044c4c3867908ee) (ReplayFast.packedGroup 6 0x5402102c34b00022c8a0dfc1ab040a540441288732f3a257413681bf12650a7e0be9317053e291a0dfc7a7037d0a7e0b88297853e24620bec001052e05f460f86630bca5a7493488b9104a5404591417d856a291c548854d02f90ad614b8001183e198c2f2969d1172209415a950124d22c8a15ac297053f0d2c50c429782e225dcb4e88b9104a000448c950112a508160008952837f100c9214171840a0a5c14f847d2e1a5cc40b881be853f08145f8973116f20cf45a1429794b60816b9880c92e1a2994a80882511725a7410281712e8a302a102d731019254044128873276a5c3445c969d17d25e745ad833d165507961f18a3c83a3000451941bf819230149da8be31522306c0df829f16f62f2416b8463042906fec6e8b448323179428a867d116e3b54451855527d24bca0becc1f0cc60004519918d14d105c6802908d021241e404381a108da19e444b41019b86595478280f4818f05e40478208808f0e441ac401f87220a5c08795fd23ca003a000c00106d2007c4aa40018002011cc0780c6808f011c97c806a818f007c05fc4b3170100061b4801f1702011c0c1806b017e4be40638001169a0cf403591930b4e3e845db93ef076e4cba063c06b008e4be405f801f1dc62e02000c36900d6011c97c80bf2326007c5c084670ade060c33181cd25461a046df8101116e22e40ce8e61104a05c419e8a370322595c063800082e301ac02392f9232605c450940bfaeb6011e1b4801f01922e0402389f51fca01aa023c0bf06d2007c0c185a7170201ac0be81e5008e081414f4047837e05f41b4801f1702119c05f80470306198c03581cd0d0236fc45c819d11e6074452d8a691432066c52341d182ea48ac15a8b2d13b105f60238369003e060c2d3806b080e06fc0be85e30a9a17a42f281752e122fda0bec1bf06d201ac05f81e5003e2e0423380470306169c33d8dbf032606740be8175221a28f20dfc36900d602fc0f2801f03062e040df81d083cb4f4c52e41bf8b4e067e14f833f159d02fe1b4801f019202fc023806b246627f205fc047003e2e0403581e5246636cc1b4801f0306169c023806b246615340cf404786d2007c0648ac7008e0da400f81830cc6169c5c0806b08ce0bbc05f81710bc617a42f28c1b17ee0cf4ae48407037d0bbe1b4801f1702060c2d380bf02e20794102c33d2b910796a73806a83a3007c0cfc92d170105f62038b6e817f0da400f81830b4e0a7c05f4171803e02fe5b28b80808f0da400f81830cc6169c064804702e218f41b4801f0306169c5c0806b08ce02fc1ad83fd02fa067c56792ff1b7e22e40c988252c6e0cf40a78965088a570a0cfd955266d05f631e819e82e3007c111806b02fa05c20cfc5a7053e59344a0417d87fa483a0b8c369003e060c33185a701922e0405f8047ac16011c1b4801f019229fa05fc63d0b4e119c05f8171092625720b8c63d0b4e19ec0ce8dbf092642f205fc4670b4e0a7cb268dbf033a24e200fc01f0911011e9348924803f011c00f9783169902ee31e8a64808f01ac05f92f92412199c023919333ca1a0c05f806b24124be400f804723260ff459c99e5117223cc5fa965b0eea47c45228f8117b5011e03580bf25f24824523863d00d6482405f817116724be43338683116e39840238a37265e290a023c8b9104a22dc73086670ade0da403581cd087e084c10880c7017a02ec000c22d0456011c09f800082e3007c1b4806b017e4be42b781cd0bfe17045c5819f14362d34614817114ca18ec2308667323a0744be6417180d605f4412882d10e623f4b01940f07c205c20cfc36900d602fc97c92090b8267942b085ff0cce05f42b781cd16722fd4220819f11e223ec73087ff176a2914232822b03a33984423419facb647c43ba905717b5007e03580bf003e4be4904866702fa1024049819f03ca0d7c0e88b4d073e30a4c6985e3040a064c7248e6105dd0e7e45c882511e630a431d956d2e6a29921afc40906b609cca8c88572b02003c085932883a367943338b3906be1a042f18fa1040a064c5fa839f11e239840e8439f888247c49af8bda86bf22dc7308bb5265e2fa20f2c40902fa1e1ca699309074a50249e5842706be0d74128934330162d64832419f80d6007c0498409017e4be40be85ff0b82067c102819303ca39247308b4d18520bbec8e8a6483cb01ac90480bf25f217040f2866733ca1a0a0f2c667116e398472481d1845602ee2328bb4803f007c05f81e501760bbc5a681d10c760d2c4be42ef80d64c6c5f841e58176007cc0781d18cce1a0a05dc8b71cc201ac05d8409003e199c33d81d103ca34e20e8c8b71cc201ac05d84090cce02fc0be8bd108ca4cbc0e8822a83cb11141e2401f80d602fc05d840926121e1c0be93cb03ca0bbc9a284271eba007c54b94d683cb02fc7ae87870cce01ac0be80bb08124c24a0493cb084e09441cf88b703ca3984230822d152e4f6a1cfc06b0b82307c30893ef0d06293430c41e583ca02fc03585c1183e464c45b8e61265e5d6c1cf895683cb199c0f288b70d0618f450c461194aa1a0a0f2c06b017e17048c98e612eb607922cfc461033a36fc2b9c34b159d14662308e5e8907179460b4387869625ea177c40904a2493205fc06b0cf602fc9048d38856b0ff417740bf80d648cc05f41af9666179459a40bf969a)) (q (ReplayFast.packedGroup 6 0x209443c8e4904224a740c9814f07c2644c5748b20820b021c56340c1810e27f2047c95b17a100ee01d914124a9021e0608087011e041498d80f181e605ec64b40c188f619e4043810501e260fc078808f010e03020bdcf09256d03c60788679020a000433d817b23de63a432b81771cde59cc92280330b4216742b195a310dd05ee17c810502f6067c2549672833f0414078908d033e1584c5b419f820a023c32a817b010e42340cf9347022a044c77680011f7e069c01693cf274212dca8c9368834f021c04780f1000208249a380f308f619e49da8e4d081e4da41468eaf0e9a0bda0cfc679339218cc2b28563274212c49a1417b820a1954078817b211a044c08a8eed2a0a16740d3927282f7041404380f1011e19540798001211a044c08a8eed2a0a16842ce84c50f061df42b29343274203dc9a396c702f600ac6a99613169905ee9a3835917f903c6043808f020a19e423d93e502f60e6c846867b0cf200043a787eb044638fc07b811312da2eb4ce4953d0b0a03c40188e4482f70ad40828087011e0e6c846860b0cf211ec9f298c50bfe05ec08980f30caa00040cf8fbf0b0616446a986330a461a7ca60871f1d5e1f2421192ef2faa584c569419f820a17fc8468115098a00042ff93b526d20d7a0bdd347065a274c14e8b08811f023c80281a10cf211eca29908d276a2a4498b8105010e0e7c000819f05de18c40bd96731f7a3cac75a93471c9a15fa0bdc63102f612bc2d08ee918d5067e80281050ca611ec33c808703de067c9d393b90c6616142c18708833f023c80281ef0cf211ec9f281050c160e6c98b86b7211a4ed45488653000259cc257819f1c9a4da47dd874b13bd067e9a3832d13a60a7438a83cc811f0414043867908f60e7c000808f033e42321cfd245037e4ee2047c08f056b021c111408f8002023c082867b056a21bc22c847b0cf20e7a15ac001011e307c33181050cf6178c8468113022a21bc7768619074a22da047c087011e088a0d3c5652f7d023e80283b7056a642c082865308f619e40d481a7034253049b482ef0c621db480f808f0942143484681132f7d023e1db808f1b3208747d043b7856a04140009005211a044cc8581a920f24da4257835e835f4f7c772408f876e06bc000808f08b2021c802847b2b06502a1dbc1af0002023c22c810508f60edc1e29004888312bcc4243c58352069cac19369085a3eec1708eed32c241e21dbc001010e307c04781af2cde198c08285e3211a19f40898115116e3bb41d2c8a3200a1e543298193035241e42db9369095e15647dd85a2873f401432981a70342560c17788e5085a18c41708eed20f212bc2d094bb0a850be600084590cf61fac17c41af811e06ba1b3c1a929f506be978867b0fd5023e8028087183e0ad4c858105000206a4ac194c126d2023c329847b0cf24e9c9b0876d0dde06bc07b408f8342069c0d481932cde198c34188b711461e54331847b0cf259cc0bd84af06be0bbc2d085591e9216dc80f8215011e4f821afc47b0cf20e6c30593e51ae63abc92a8bbe86b33abc92a42b5820a021c00082b485df194c319851f1e010ad6978934708f619e480293b503420ad49b0912306ce06ba15ad2f1268e194cb39875f0eba05ec2578f49151e168c3de9604833f067c15a85ff0ac219dc0d585d9316e017c08d94ab0a3e02ac7748f2a833f17fc2b086770356176423b8f57316e017c089819e856b17fc2b08677035617647f886f51e3e14747a494ab2d0a62dc1dc8f550842618214fce970d0508e637a905c843b0d2c5a642158bd225aa0d7c51f04724ee405885df1e55067e77694bc83230bcc700417d85e6342a043d3b517a25cc408291f5010e2724064817d032229945a6846305ae229c10a8c0c83235ac45a6417dae622e02043c47b0cf2514c8468109200a41e404381a1103905c62f48bfc820b05c4b86817d183e198cc62867b056a301c0828191043a2dec60281af11f6224c0cf867c843b631460d4191843a05c4b86817d318a19ec15a8105200a064c9da80011836301414f819108924874ad48d53168a08f45824191835e23c442f867b10de1e544558190835f47c45a2419192c206bc0c8429f853e256210ec17d020a19ec0b882b5318a000410e417d82e240140d0908d062605cc23d867928a623acb54817d0cf663144e84191b1ba2cca082c67b02e20ad49da970d05de04141ac8c1f200a064c84680f908f6631433c80012772064422496a9085a44c4ac1995086b30bbc33d8171200a068423d867928a64234c62831311d605ccb5489d0832303241af85e50cc618dc0c8835886bf179433180c90c6e06448c68b7686b346345a0833d17bd0bbe33d8171056a40140c9970d318a0004b398c1f02e617943c782ef089248743a795a91aa6655c0fa8d071c6260ac71a42ef8cf621bc3ca92f30ff622ecb4e42b5a00a068423d867928a65c34c6298c90cb606fc9d398f10c663b0c901886e853f191459441af8c8a06ba10ec94f163e2e743228ba4837f55bc0df81a1326e41e20dfc47731b608dc0b396e70c5a373a0bed6e12fe60444313862f034e06844759007043a003a0b8c17d02e225cc0df9265168906fe52d817d82e205f414f81bf262e09b64b28205a4ca2ce20dfc29f0c6e06fc13680c8837f0a7c0be81710c6e06fc102826db2ee) (q (ReplayFast.packedGroup 6 0xa34cc841af8d76237a0cdc1ed2f2d0556930946081bb182c250966532da053c05c80dd269a1b1c0d74105806a2d3206ec60b269a52f4060c5630f19021e932897e806b00d419c926512f500d601a8105018208a419c8001010e0374333863d02a903760cd80950c160374745840b070657b206ec4a101b9066e225931b0336102c90e81d123c209b2114c105067208a4333926312f508a601a81050cce096c2058093067218f409d8139017203e4b2b8823104a398445c82290d02064c9df425b97fa1c540608001033e00ec584823d1aae3db477e82b1056635446a68c4109c607f46aa403b9f92451c7df825b04ba43148ae803b00061a749554339806a030498d8a6486433bf47b642f99f92431409d426d81260b5416586ed0516002c001806100ba07bc098870f2cd259520e8c093089659a41318005000600c4956419b812a182cb3484a10e4e1c4428840c181822d320b0c43b02c1030660b80c10c6e00d400081d108920414333819b1d9230345d5865b2ade3b1414b821f01aa307c0a7816724760f842008a4b17a1066e0cd8c2883a3066c1af819e8337000401a80c103365d540e8419b8336499453241d19d6e48b432e87e5241e640c8f981fb03ee49d42a098f30a21066e136897a81832ff4060819b0cce17bc0008bab231a30a20cdc001018217bc0438acb22a22a4a060c035018217bc33d894b0c1e0e7a060c8bf06720be431b83210182199c0e8918d03350ce613680870002246421f892512a6058631b816106710e7e3f28e36873736bc1044383812a36bcb84435f94ca54d4614426d86be0be400080350f1e11bc13691f92e7a1d3c777819f181a305c5848733047a1de46e8426d80020d7c1368baa86bf0be4614435982725eec09d43398cce27a434042f9ae6600d2136c0bb14c9066e3338a5d14d2306c9339500817754d460b4035806a2fc2047c73317e500d65a68035070d019e0d88e74806b023c03380bb000200d40cd866708c20be41ac91f1067223c4730822d01f209b409c43598c7210cc230866706b20d7c1c1929d10e2398411680f92b650e0e04983e107c6081c5e985e324b603e419e895b17090d7e0c981b117720f8c5e94359868e2c3217cc6671d922eba136c13700f6331a0cdc035011e021cad08aca806b02ec047863900ce10cc1368001006a47bc9168eb7029e02e4663835905f20d7c0cd86670d060d1c46188792f3a2f249238b048337066c1c1929d10ee224cba2438387de2efc9238afc86bf2e8c0cd8b9a86b302ec9168eb700ce02e40a791ef011e09b404382f9157e066c55842f9a45a3adc663807b23de166430284cb0a11066e31c84970bde066c45c867d0c42187c447419b90da2274bff408f84da3032033c26d0176021c047817700ce066c1ac903f01720be4333833918450be65628a7b05f247c21acc19b00ce023c05d83590cc605dc614833988c247c419c88fb0bc6224cc694359810e019c0cd80bb011e05dc81f80b907062b2a033c26d1816066c047843304da02ec04380010cc6019c5418abb174208445e1835912de0d145ba435982d605dc219903f035a23ac03d8a1504020f842f18f45067a2702033c26d00ce0d2c4b740678176023c0bb903f01b2393c000808704da066c55d8663086619ec3a787eb1b722eb41088bc102d606b447590e100f609f41008dd700ce182c471419b817647bc047cc1f04da023c6038105039a066cb59866706b217947648c1a86b3496c07c83588337301c0cd8c04811f307cb59808f0c72041405d835f0b3e2f442b9863908661184333925b1b7e3d1407c834b2d4a064c1f0951a86bf48b493f816721c20d66241863908c236fc28c83470326256c584408f820a09b4605826d011e09b419e8b72811f0d64cca846124b636fc07c8347032606740478afe86b31794602419b88c2199c21985e50336496c6df8f4501f20d1c19e8193033a0f845808b772a362f1219cd1f10e6623c47408e6107c2229217cc8f9111a49ea136cbf1169a0d2c136897a8337066c14bd6fb2d3909b605d92e5084a48ac0b3956f01c24c1432d808704da4384253813b00f64744090426d91fe003c03d813084b32fd4a9a8be4817702ec5f841ff8c7220020f7c20703fe182c0c740bb94ca02ec08280f90c7a574a0b5c1a302d5069ec25974482f765644b540bb817605ec1368a4702f702ec14b817b156a25ea0bdc08704b2499449240bb97e22d3405d833d170102ee08280bb03de069c5328b4d0bc60be40bd833917a2553460f433988c20f8c9898c0c82f700045cf817b2e890be60008bab181a0ce494a834710462c2473096f912b5069e53281050176178c0f7819f05f2069c1ac84790ca619ec2b086750fd656143ec875d2fba12b4756859b029e1dd49dd8c2886b318f433382ef1841069e2f181a702e10be62f18a3905ee025425087270a1214449398edf00c60be460f833990162f4217ccaab12b60ce4b34871085ef05c460f42efb0961a0a0d3d437185102eeb5981050176118433386811b7e230c0c98879033e10c4bce8f4507c20fbc0d342b58c16489212cc08714fd07be0f78bf084230f8c12c41ef969a0414532819f182e10d4a808823104a398443983471c924a74bce819307c25acc0d3cb092a362f420cfc001175505ee21a863d000222dc45c88c31cc2) (ReplayFast.packedGroup 6 0x2d3432c8675067a2e0423c8a390fb2305c0f7957a818b00ec60f86750cf64b243ef8c0d1e22041c53280c51756060c72b958508f21d745a687d92fba21fc94640c597e21f7c33d92c91e22041c532803b183e5c345638c0d1ea22f4433a835707c603145c0958508f22a7c3ae87d9169a5f74946875b05e60ddc60b422b952a060a0f7c7410e765f72083d19f130103167a58515135e041c41992df10c61e5418f83b2807703140f7803b00d62eaa01dc0c5007648245d541ef818a1f7c33d92c9175601ac7ae8c17090600ec33d92c9018a2eac2578b4d08a2153453287df0cc65cc4563822b181a0aec32c8abd0f8a2f443bf8465033a4d0c58d9476818b00ec062973108f2169c0f7822d214218f401d854d0fbe279c0818ac7032e4a04260882316123984a8f827325321094a8e422d887600ec3ef957f2346461c5e88b4d158e0d5c1768c2883df153453240c5807615340f787df0cf64b2478892e313ce29945a680c517a22aac13341ef80765cc4563867b25921f7c2a6866314ca07bc5e88257169a099c5558c0d252a208c7308bf11c9211841a38193045a2c2407c895a84cf1f7c33d92c908f2198c241822b181a196460b982d0eea1f043e2874114ee3cc43ec93430c5a1efa115c63d0a5107be2a68a65087618f433d92c9007611e43ef8bf1265e470c0f788310f2a1954412966d0fb20f44109875d0ebe18b45a680cb2aa2643460687410f7e4d0a0f7d5b7182d00ee0f782b5007609a42a687df13ce29945c08bab0c7a59dcb8c8ac683df00ec1348bab00761534081c9e717a22994062c63d05ed00ee15a87df08de48545d582b50fbe099c61e844b1702272456384672cea2d348b58b090a9a2994211840108de4854331823d007644f46a68c2906d6064c141800b000601ec0f78776807759d43ef8c3d169a45ac584854d14ca108c20092150cc60f5c1ea87950326040c1158c1710622094062814f167e2ff438a803b0545099e3ef82b513922e043ef846f242a45ac5d58b09158e099c5e842b5856a155c3ef88651e210bde2f5855c856b2fc41d88bd1162e2b1c2a68a650c7a2e042ab85a70fbe3d2c4188e61104a22dc7258a79029e02e41f28c170caa0bdc15a8c0d134626bc5a6875508aa3cc4aab87c685ef0bdc3fb43e58c7a198c2f2867e87632fc42a68a6517022c5c563932f1066218c41a87fd033a117c2ab87df020e0f9460b8f5d17560f8c1ab96b307624b8c18f887b18190f960ce863d0bca371a081c1032a01099e1f282668b473db457e436b88ce08ac1b5967884cf119c13345998e5e16645c7423389a6319c02f82328b3f1a7482e459982b20574520455d833215722bec55b11b915362a692311e2215348cf92310fbe26022a6c7df22ce155a296c7790af912c61f8845f15110fbe0d380c905df6134532425baf5215b212cc9fd11b2289a0d3c03513cd02fe01a8f108177118431e85e9305e612c44c40358a5a153433384b1020a02fc16d80350c7a02ec223907d24125d8c177914d0d0622e44128ea9175e65b4a8080b91836182ccb340bb8a5a041405f80350962069c29280eb0175069e296854d0cce12c408280bf0c7a1a0c45c81a7089a3aa461441a78a9a09642b9852d096200d404a8bf1034e2eaa12cc0bf020a26d47448bf10962153431e86670d0622e441288b71cc214b401a809508c2096c7248e4b07c2064c0a78bab1612626412c40bb81762eaa0d3c25b07c62f0c0d38bd284b3096423083ef04b514b6b998105017e0b6c8c5854d0cce12c401a80950c7a16642b98479095e1a0c61788b71172230c07c8e61104a21b443c91db04561d743af81930a5a167c5ca8b8d04b6392c99783e1029e4ef45d4459faa022f24bce8be48a5b115416d860b0caa55447a487c90e561d0c3ac980b092a158c3db852d174116660828257017d150e006854287a3095c23c845505b61f1c3e28f8f07a21d0c3b594b7145d15feac2875d308902ee6068c2932b202ea28cc43b117254c446142ef81c6129a0afc1ab040100d65fe84b10c7a041405f84790cca00d422396752e664824bb187150a3202e434188b9104a3aa4cb68bae806b12c42a68665006a15cc0af8bf105de041433284b10c7a2eac6148c650d050bbe31e82ef1851057e2a680350ae612c408280bf0cca11e416d863d08aa12bc3418c2f117203e441291db065e1d7c0af80b914f265b45ca415f85b6276c18440358962153408280bf0cca00d40e6867b04ae1fac7a8857f0c7a2fc461482f702bd15fe5f88c2905ee612cc69457388ca11845db4519888e0b6c75e83090a325424a7b999324a902fe258854d0c7a02fa2a6c105158e4234802810d0212068483c91d723c9150e204898723bd1466a148130896329940828e551de6467c4cb9307096214642a1873117062de4b7d97448a872dcc6078c03105e478a28ccb810e622e7a258ca65020a28ac56344af88f20e0c9e089e121c21d0c52f8e8685530ff415444a1851a16d2249c65315450dde21d8376891311c491e427988a609e2231c641149510ae22988b2879b24d48f343c5a2ee246a1dbc64328d50e962f18790873f46544f2438381b61c8201ac2e9006909a61b4826883070da40c1435f82961d1200ec1cd00390ce623c950e84db10acaa5425d865a1eea12dc435304908a621e885883a3)))) (q (q (ReplayFast.packedGroup 6 0x41e08389e7019200ec082844702e3295c95c81ef117200ec4bd817114c907be331803b0d0505c64128ea93072303a083c0c90076041c2af8171088e4ae4331898d0d0622e475489ea82e3041c01d898a820f2b1c064846f020d058616d8882820f00ec08292b906d2041c0b88483301e2994cbb80dc820f00ec08292b912f6198c22381ef0eaa041c31d8a850d01041e1b4803b14ce03f431e816125fe041c60c88b917fe209406e41ef85b60da401d8fa529ae03e4ac991b12a86603c2e840c9ae6607bc0e68269175608f40f7801d019247e4532423d83de30a411e801d007654d41768c1e847b032411e803b03de00748fc83ee847b07bc12c801d019247e411e425983de032401d801d23f20a12064c1ef003a11bc12c867901925edc15a82e3062f307c17bca65007623dc176d281104a22e418b8c1715b62ff2171c03b03de0964064846f003a19e4bdb82ee856b11bc0f7801d04b219e4bdb80c914d200ec31e997725010a16c268a6884b330a431d803b12f62e044008ac6847b18ec01d984d04b107be4f381ef01920da40ce844708de00ec01a93b503ff40140d0867928a64234142949b085a447cca8836683df279c0ce81ef17024c6c72a8c0708de00ec01a804b183e07fc11e803b09065934563423da6363954603803b006a012c60f8663159e1a0445c88f31d4600ec8e041ff9caa08f401d8ac903fe303a11ec03b006a25fa0f7cb8103de08f4563863b0076200211ec63b007600d4259892283df2e0401d803514ce2b244be863d1001067601d8175820a279a081d88d263100ee0ce803b02ea0ad408187df0cf607bc9648bab158e299422880c901ee3c2c31e84350eba1d7c60692e124f2030c4d68828807700ec0cec175056a1f7c33d92c929162b1a01dc175056a040c01d87df0cf607bc9648bab158e29942288f5d019203dca4b875d0ebe303493c80c30f861cac946823d05da012cae441758cf60ad496487df02062eac7ae803b00d60674606863902ea118460b82f714ca1c641718bd1169a200c95c42f788c207bc112c43527f905d615a819d181a18e433d92c90fbe040c5d58f5d007607bc035822505ee49448f981750f0a4f0c17182ed00960bfcae48e7b170211e4a0094d685c719ec15a92c902062eac3ef92510efe47cc22881ef05d20cfc7e3901d14122e0417195852f4a59b217bc2b50cf64b243ef810317563d745f2819d181a18e40f786670076299406182f705da012cae4867f116e22e4412886d0ae10bde01d82e92409067615a81ef0cf64b243ef92e3043a19ec15a92c902062eac22887df0cb21f143bf82bb25c63d740f7806b05da0cfc5c08a95157a4d0c60f95c92cda1e540ce8bb685db2ce415ac46f056a1f7c90a806a85d722dc730848a856b040c5d54257934a540211ec63924f65cacb71419d88ca067430d8dc6845b01540e141038076040c11681ef257208aa116c2570cc6040c33d92c90fbe08f4a458a65087607bc07b875508f64bc433c8369045a4b8c22a82db181a56c407c943e845b040c11642578cc6040c33d92c90fbe08f4a458a650c7a07bc12b92e32376303432a9839090659fa141ca2d085508f61418479047a040c0f7867b25921f7c5f8834d16120ad45a682db262a10aa15ac10303de0d2c5f84283820607bc133d9c117e1095e081803b044508f60818a65007619ec56381ef25921f7c11692e3181a030c64b996526e908b60f7822b843a2fc20f7c03b12f5040eb9987df03de040ca948b4c820700ec4bd87df045a08ac5e8835703de03dc3ae955f14ca4bc49388827104a217445c8103183e4c5cbee89e7022e0f9c1bd87750c7a30a442d96e3182e178c2b099a0820700ec4bd87df04560da40f7955f14ca4bc433c846f0b4e198c0819369128e59cc7dd85e30bca17a4a298005182e2ff47769944845b1f7c01d897b17020cfca938b4c84571f7c0f7955f14ca4ed47a889e7183e17ac331972e83df5ccc56381ef0456279c01d897b257217ac00e86670fbe5cbc532938d029e5a645e8956116120d0c5c088c12f4108ae0f7846f00762b1c95c86670fbe08b4bd084011db62f44532822b265d08b601d99cd12f508ae73088b71062209401d897b06d218f458e98392a0217a460b8bfd01ba30320f7c03b12f62b1c333846f0fbe2d3411589e703de299411e8c1f032e17ac1168b092ac22f4423290c13052371c3ca88350c3a5d4c3fe80fd2e4508f633387df1ea219d45e899810fb108b601d897b00da0fcc0cb85eb03ce154c40d41ef807625ec33387df24e2208c7308f4d17a23d440f78c1e84572d343ef822b22d62c22115c03b069225ea0f7c5eb128d060e20980a4820f17a41b640c5892e14b201dc7df007603140c18bab018a07bc3ef846f1db645ac083822b13ce299433a8bd125021f641ab83e710461e5442f9419158e5dec8028b810326106a0c1d1ff030507be0f79223018907be1b481ef082608ae3ef8f51020d07be062840107c20da43ef8b0917a211bc1ab95271db62d34532823d020e0ddc60b85ff22ba354a083c03b183d031601d867b2592307c062810704562eaa083cbf10fbe19ec96480c525c62d34219803b183e3d445e8845d06ae0f8c2a68a650c7a041c4f392812a9e1ffc175841e820f2fc42a68a650076307c06287df1ea22f4433d92c925c6) (q (ReplayFast.packedGroup 6 0x25944de851f30da24bc45c88bb11e6207c3d8877529563b642cd8bd9029e178c0f44051820e19e401d80bb185223dc21e863b019200740e680870cf6058460f86630bd6014445b88b91176228c479881f0f661ec4395877501ba0fc4258815510de1e5460b865b039a054c4b886330ab215942db8193310a039c2a44155b3822522083c0bb185210f401d88f7020e05ec1f8815482f718ec01d801d010e19ec5f28aa733662edcc14967d1062178c2fa88f326be2f62083c03b017630a447b843d01ba0fc433281070c7600ec00e81cd00a2634c56185e30b1a4a7443988f326be304a083c03b118621e408341718ac224bcc404161810e00ec33d98d5050d03fe33a8f1f125e5a1c07f8ee482ab07341b48087337903fe0a787751d65032607f80bb039a021c33d8c2901920fc401d8369337503fe05d803b04b1032601d88f7003a021c5238be5309a2fac56d972d17b102ee4f3803b006a06740258c1f01fe0a5c60b819d01fe10f401d8087006a012c60f80c901760374cb8863b0cf605dc3f581ef1172230c47988791a221ec41b98107b1422b1a06ec08717e102ee07f803b006a06740258c1f0cc602ec4bd8a650c7600ec0aa8c0c8177037401d80ff0c7602ec083986d2d3e230c4fe88792f3a4ed451e41078176037401d80ff006a06740258c1f052e305c06480ff0076021c21e863b0cf6041c43781611172146441288f308ba599410987b30f62053c05c872b0eea4cd42a584ad26822f420b0c03b30d9041e01d812681770374064803b01fe00d40ce804b183e0a5c21e863b123225cc05d89250cf2041c45c8519104a23cc22e966504261ecc3d8895d029e02e43958775035205ac220854a820f198c31d803b0d02656410a40bb80760a5c05d40dd807603fc0438035033a012c60f82970cc610f431d836917ca2594523815517ba61b445c88bd104a23cc4449665042603743d987b1029e02e45ec8fa10e561dd425f854b092a04ac27840c9807600d40ce8369020e19e423d8161019203fc01d8035033a012c60f86630c7605c40bd8345144e05545ba417b81fe00ec4b789191292117c28c974482e3032401d80ff006a06740258c1f02e20d14513803b052e2dec21e863b06d261b445c88bd104a23cc4449665042603743d987b1029e02e40958b710e561dd42f4823a82e300ec14b86630c7624644a4897308be146434085e3286e0852083c0c9007603fc01a819d0096307c14b81071de605965bd834512e5041e06480ff007600d40ce804b183e041c0b2803b124a25bc3988948820f041c0b2c34500762a1c55a8a26820f00ec14b8925123202ee4b980bb02f5032601d80ff010e00d40ce804b183e0a5c5f28b6b01923bcc52340c9807600d407f819d0096021c01d8035183e0a5c5f289650cc618ec0aa8bdd020e2a9c1b4986d116e22e476a88a3104a03745ec8fa10191041e31d803b2c9a178ca1b8fa081ff06744f5803b010e00d40258c1f06d219ec07f810712fe0d145c2997110de603c53487951ca222dc45c8ed511462094a8098391836304406e908d180203e42f48f9e82c339bc22981fe820f03fc01d803512fe2b2c55a8a69020e18e431b8c113082306a083c03b2d3d03fe0438bf4819303fc12940878076032404380bf020e03ac5d58161010e00ec05f91f914ca041c0648087007602fc07182db088e0c3c395973b0c7a10ec940938f1851041eb9981070076021c05f91f9006a279c6148219062d058601d81a7010f032423781710096058433c8187010e641c90493c128fa05949d041878fca072a043c1710096021c06481610cf2111c237819f030e5f8c11841cb888e3e3c16d93f725e23bacbd0419f888e0b6c9fb867908de4ed4752900520fa445c0f88339189e2baa0b0c0c903965ccc043803b02e2012c60f81610bd6186445c801d01922ebc72a819e82c3021c0b8804b183e254c0c389bb010e03240b8804b08de4c6cb9e91251db63a840b08d990ebe1f2c0fa81fd1b463484afb85b320ba36320c3c0c9010e05c40258c1f0cc600ec79486831172061c0cfc4471d5228ca0c3c087175d05c604381078076067a043d733020e00ec0b8801d047a03240e6867906d211bc043844725720b6c7c7984d0bd6186445c88f304da18ec21e88f70f621ecc52d87750e563af407480d703c60d7c0c3955283c70d840f1426d80760074142823da11a196cc6f9004810f05c400e8219183e0bdc01d8a69010e2d4210cc03b05dd05c60838679019211bc0ce8447009605c4bf19971046105c60ce92b9020e032422381710cc6032422383690076603c34188b911e6086421e8ea90f6626343958ebd01d259ca10cc2db27ee111c33c89eb276a3a94802908d20fa4de458681f10672313a083c23d0432041c4bd826d183e2b1c33a803b003a199c614863b11ee1a0c60b88b701fa133c78f8ed508ca144c2aa8b1917a109b601d85eb0c322b1c0cb85eb0cc6112406488b711760bac730881f07fe50d4584425994ca613460f4219820e007410c8c1f05ee30a210cc03b05de041e064846f020e08643f2819d05b60a0cabc4219833a09640838f110192197c16d844906d211bcca6973d1db6486c8a691b106be535c88587cf1b4218cc10c8ce706ea354c130826d1efa32ca12cc1071caa0672083c107047b1f9422591730191) (ReplayFast.packedGroup 6 0x315c67881dd1b610a162b784db24e616143e798ac82f7108c38787170d860a14cdf817a850b3fcc14287eb0f961f3c6eb90b9029218cc325868b1b46311c4c48cdd19c63394b8a8ce9110a337a142c00105062b9c43442838ce21a54c38869284df1f7c9648f5103fe1a54338875d0f421a4c1d79870847b09cc1348301228609b41658403089a111c11e87df259207fcacb900532c908f617491432a8609a4223844d060e0c04139826d059e0b2c11e83e1085e02e45328c290c92594c230897b181a550c3aa914301f22eac5639535182e1714a1f423d948e021c7cd802f0066100c13699c904e60a0c1d386710eba4d0c9a0823d0c96536211ec59933521e3c11e8cf91a2630dc6798d150d6a1b8c13742839f3600bc019840313ce09b43868ff317260564c0e8bd884db02ac097952a84d3550c8a1827305b609a408787ec84d302acc0395391f3654ac41b824b04b341bc35f82ce84af0b6caad8e9e84a700140018383024108f60c599a90f1e340200ec7a7003908ee3d194028463180433791dc8373042435b847b155206cc0dc856d183a3d9c25286330d7e407c388871f075d08668548334842b19cc7db92832f91084e35f906e842345bc9a842058cda64f20ffc479225907be36292ae83d33e0c38a41e3942232520e5c651264106fe3f38694835319347ce41a780be42420d0cc1f000230945d580bb14ca30a4338995f182e1de4a9a982d0fbe47da0cfcd29113e368a0cec64d2e9903760258c1f24de037493641878f96567cbee417b88f25f643d398a882eb19b45dc41719c0e0e94b0b87f282cb00045fd41618c06021a0aad5f700d5054e898865e824f012c60f8117b0e6021a025c04b022b48d4043404b80962eaa062c6410189032633996708097012c3ef80c9010d041692a8bfc8097021c8b480870ca203ec0438671245e0414328804b1852045408b897b158e65c410e4117887a19ac08b82111791045e335843d0ab619048f188f110aa144c319835f0cbe25ec1a58211165d04560438105245e30a4025896517ca478c4788115154e65c40df8b390c8a2f7208ace61176e03f49b54105810e04543048104822b2fc44bd8087043a19c40258471231219442d3845305b6471477a8e551e5a002c2b686332216535a082c671313d012e0258087246a2d5c0439169010e012c0828345246a2e52082c087246a012c4a940dd88424dda025c5a70096021c80281a108f64234328867327724d8492280b30c66480cca8856c80972b1c06e8651009603ee3048fc0809725ec02587ad06d21e3c5c08c1701f61de4a5a40dd817e01ac000834516fd02fe043916917e1012e02580bb1709012e05f834500950326328904c817f25fc05dd22f010d01ae0008978809701ac22491ab0095021e0008c24809745a4025406b97ea48bc028c00117dd012e0008c268077108411b403585b611347d1941e803b66fc2ed4001810e00ec33d80bb08f2007400093c100d6113416d8035009602fc06480dd0076021c05d801d000211e49e0806b006a4ae406480bf17a204145f880511caa25ec08a986d1591045601d99e8820b113445b88b9022a3984479824924924c7c997872b28d9032605d801d0076000423c806b010e00d495c82db089a0414cb886cf26da045c06488b7117220944368127338a25ea093c963148a2f6c31e80c30ae245e4be88be2820b00ec00e800100d602ec23c93c1017e021c01a92b9020a2f4408a80511caa62e4241870280a301440f7411794aa07ba08ac8b71cc24cbc5528923069a29ca06ed36d01b9041616d844d08f24db406440dd8fd621bc85f80f681931134124931527e24c7a05fc44d07fa14bc154835b215e215c49840bb807602ec01a8269003b00745d540bb97023a0c06e40518c72303200ec03b0176007402880dd017e299431e886b309a54cc5638117183d02fe028803b01762a345328c17250217c41c24051803a00ec028401d8176021c00e80c9017e007401d80bb05de4ae2064c03b148e2594c2692b90409007605d801d01ba395405fc387169902ee01d81a70175014605f923100a102ee01d817501ba014405d80c9007611543a3897b14ca18f472888b9104a65b41a29180817703240a98127007602ec60f8663022a04144d5890f24c6263208ac08702aa02ec60f8a5500a219541b4803b03de230c43c979d12f6670408a8bd082ab02ec60f866314aa00ec5238965053e2f720a9c087007603240a9816102aa014495c8e9b0eea305c53284833059058606480bb183e198c60b8a650906095a0a9c03b139e291c5f281052a024ae4412831081930324093c15301ba00ec532812712f5054e01d80dd02a639540aac10501fd054e06e803b181a25ec56386392d3d045ea9d8b0e822b0b6c9fb845508f642343ab8f2d022a4fc43e4883729d9041e0a2818c81ff24341a589a88193631402840bb8076045c025810480a300ec05d801d019230a447b810700a2635460b405186d202ec0648c29087a00ec47b810700a2054c043867b009621bc07f897306962d1207fc03b003a05541b4843d11ee054c1f886790c76073433d85611e3e147c07f85e30bfa5b7429e811502e21dd43d88fa911f505561b4843d007623dc0a9816508f619e44c8801c82a719e431d803b003a196c0e6808717ca39fc2b0953b1e3e))) (q (ReplayFast.packedGroup 6 0x11ac247869508460294309921f20625f4a2a9c32f057a04e22a8c46b091e0efc0c191b70a5a108c8d18edb0aa245bc04b8c9b027204ec0e2810b0066003c07a814d0c5a5e9a2a8c46b091e0efc0c191b70a5a108c8b785510aa60e4432697a7001e47ac31695f88aa715441df84b7096a1a8434e91650f565f4a2a8c3bf08d6060c2a6c0890a9700cc09d452f9a3e073c672452d88d63b6cb6c818b0a53192c8fe4521a4aa168a278ce7914d1122e4c4848a877f11ac04384f10fbe123c21284cf014a0f24197810b06620efc1e5951723463b6cabf8521242e396c3d386712f4e6724294852d0fbe19c4bd389e70e9e47f417c82830c52192c0a6878f183a31b482d83d48a5b1f7c33897a713ce1d3c25991fd0c96280c67645298316161c8b644f18a42021c235921722de133c72d91690fce1e9c8c286712afe545c05297a707920f2c3a789e709e229cc25985291a92065c50544f1a30a1f9c27890c5307606fc28282828a531d3c0ac8db91ada33c4259828f228e3572290ce5b17550ce630684a7012a0ce409c4519ad863532289c64f010d13c63b8914118de0a3c63144ef960a1de457544cfafa6021a260c0a5097f1f9c04344b3981a2b4c3998b0a896311c453141b982b206e2245ccf119da416c677422997560564114448383be35c2237cdf11be6138463940238aee008a233c7110e4e1c5222fc3f517e1115669a8c7303ae37f2220c7230a9110f69a083d6887731fcaf384ef09ca387a21cc4fb1ced10ce31490d287670ecc57c442b88ea4d04ccf99208853113440843a387460d6c20a441f9fb63f6425c441d882a61ac20b441b920e26fc4db43ff8b5a37ea1f7c4751b750f9632787f482f7062c0bd43d59a4e0f5462843e38b22593a1eac1cf19d90f461e88d5b0d72353a1e8c6bd0d7636221dec3f507da2eda11ec23d1e310ece1fa83eb15e10ec661983b1039e077469143b1989a074c61c4279948e09e45f543a5a1da598c287439da20653841c3d1cf096a39acc3043858c563ff21bbc62b0e0d0b7e872922885af1934a7591dc82d70b7406780b70a425ae2099d8a32c9103ee338842905b60b7cce1912c818b30a40438a6513ce194416b8bab02d603ec5d591b5169a19442d38c170f1e156c3bc8fc10bc618345fe80c5181a038491581f903f612fc09997af1bf105ae53291b5169a194423e83e107c62f440b58c170ab63f042f1860d17fa031460684392d650b5e91a89e682ff021c0bf82d717a20fac54e81cd0b4e071423e8a65158e5924419841d103e072c8bb814f30ea305a16bc17f12f6299432891b5158e2d34c4a8c290ce20b5c3ef869286e712fc5fe42d7ac9220c44798e6323e22eacc378c0c84532eac0dcc15d14b105fe4bd808702fe07342d38a65182e0ef4802984f20064234084847b0ce61944915855082ff021c2b781cd0b4e45bc339822908e635647db81b3155215b49178a650ca205fc0dc86331756672407b87df281a30a2114cbd1161e19cc8b78a65170211ec32891b5318a514c5a68c2902da0b5c1148baa85230324bfd808d05210db6338989686d715842b4818c86bf113c69681cb211a5eec8024173afde19cc3288cc702e60c4cbdc4183adb2060a1a4c535208e5f4a19fc6730f2506e62398fb70ce608dc93b916f035206e43094339825e0e6a19ac66d21810c5e4f18b46862341dc187c69d29510c0e8d78ab88603285c8ba8a5285ef17ec04341db9af231440ed8cec85df5f5c04342e58fc20b9400742ed84a2645a175c44d085a4a3cc2f80db0846511a171c1f11dcd0b0e071854722065a0a15ac5031ee9008e27485f700450a7e33886970d1d0a5e23887a907390a1e0e6820b2a5909e63358197327100060008adc84df0004589426b800217e212cc001177909360008bd4835b0004568417780022e620b5d24502ee05ac30480cd035a272c100419babb239b20bdc4172f122664670411180c60154285410f9b5a35546c18aaf19d10246aa1810f04e60444048914302f6044ca53417b821e09cc1468315074e066c0bd82c90586366c64b8d531ac2444436d88c504d505ee0cd840304e6550c0878257088e0b6c74a914304b2093409d817a84db143c11e850a82f7108c3ae93431efa4d046eb805b038666cc7ed817a8123092c0488258833709cc0879543033642d492c419b84e6550c166824d24b10446087954304da043caa1825704de450c7f98453088e0b6c74a99c904e609e4181930f059e0b34201809d022243840cd82690aca0a1c6d287cf2dbe1faa143c7df25923d44141419b9b2e066c6d286952591066e16684030f961f3c3f58dd72d8a066c142c98919cd09e6087954304e60c3412682790806496213cc10f061a3c64aa1826f05b6450c13c813b2a86043c186824d04e60b0c92c427988e209e4a37809c84f33fcc92a962b2bc225a2137d1432a86043c125830d04e641bc35f86c90d8e3fcc1678029051a339cab18d53338e368212cc259061909b637390b50e1d09a60c595dd0c2508f6303910e82f71e3c3b9410f821e11c422982db1e5a037caa19143268609e47cb824d30ca1afc987410fa28602acaa199c904e60a341748269088e1134180826d059e0b2cb53840313ce08f408780db23ae09bc0bd870d021e1d749a193411bae54fc0db90b90f1e0a1427f85890f9e) (q (ReplayFast.packedGroup 6 0x131e26d84c689c313ac5fe44df89da2ff226ec4e917f901c60388bfc893312645fe44658bda2ff2228c4e717f910f62728bfc886f138c5fe441b89c22ff21fac4df17f90fc626e8bfc87d33c1c29342df8c060b7a1cec47508790a46228839c842b102414841818302085200ec6750039094e129959282e707345cb416782ce05ca1efc0db07d107be37681ee876b048c09343578016150a15ac6c305690d5628996348683036c4fc433588e20f7a12ec47904b90cae1fa826f87e20fac57141ad920e106c4ce4001800209bc1a081ac844f32c42c4818882af155422a41518be62ff205ecbf1017a2e043078bf1017630a430887df017a2e0419a8a65044e2eac1958151104a055a195cb811bb22fc20abc8311e9505466148649010e29e405c80fb1d2902f605d8c29066a29945f886110fbe089c5d580870ce20fac0ca8465062a11e40ff87950cda3d34c9e9679106220cc60b814f02ae054441288f310c61fec1da832b06aa3a1c5f8864914f2021c3258437169a5cd41a380bd0f6a23d43ba8e670d1a307c2f18356866b2fc405d8c290c221f7c1138bab010e19c41f5819508ca082c328844f066a2e0423c81ff0f2a19b47a6883310c60ed41aa865f085a08ac170897b02fe61bc60f86910b7e0c6a19ac087068a25ec8da860e844f089c19a8b808c2310dc33688d68c1f0cf45a64335810e07fc3ca83348c171f8c04345ff97565c1459b419f833e5bca18dc31b0c650ab61568d2480df01bc5fe45fd891e11ac08e45f9aff22ff22fbd373082117d604386d10072019437c84d9083f1a5c20f45f18df2019433784d881ff03fc4e641c9af7607221a1c34d068517be6a982a518e511be5fe8b97082e028c237434386862da22f5c08900fa003a2f4c34116f1179602a943111ce070a2efc2090392279a2e8d1c7010d171602d8f94826358ec29180b3026117068c280868b77365c5fe45b9800e002c05045b7a3ae438409b45b5816604da233c46702e116b60eb82a5118e34ea2aac55503c3078469e45a38a12166e6238bfc8b331be437681048b1b15c46754589801a002c090439b873604ea288c0870fd21a520b8c1710a222ff22c2cbfd0e2a05c22b8cc1702b629922afcaa5032e2fa22aec45f1611155eb158c0c8aab31f40ec8c3e8aa32c445c0452f8d923dda293cedf20ba0cba287c2b50976038409d450b8f1e26640858cfa892f4f9420a443b8ce64f947ce43bda1920c321d9c3b3077a22c44e743b387662682039c07317f910c61dc88ec820b142c08243ed892e2ff21abc5bb0c3e16e2113c35708c20fc42188226848f091ca3843c58ab6145433485268763160c996439f818654821c6d92f081a3112126c6710fce5e9a11dc19907d629b2112c3b113cd086e1f68b86838311841124175a36a049a05bd0bb016d059625b96ab0969043e29783c700c219d40b2817504765bf408741758cea01849d28d6502920702087c175078e018423c81650aa23f8477b81c1001a4f0408781390436055407691c71f82578432689e70e9e25b46a3421b801a113c1e2962f0435043e23c817502ca0f1c030855103824f040a4800d1dee3be47f0852f0cea08ec14482b7051a3ccc85d83251e6a4a3cadd85d5071a10ec287824d027603d48ee955320420e7c0874551878e14bc799908d21764d1c2ea82598876143c5fe424d88f210b47438451089e021c8ee874f13ce03cc6a395e112d905d60ba81bf837e021a0bac165078e10420b2c52f0cea3ccc1e3806104ca064c1f081f10aa208ec144840b081205942ea8f35217605d20bbc95712c2259c48a94ff129905d609c95f712f5055609c815482cb10ec28781750fbe1a540b24175ae1a05dc9148fdb238e19445458bd9149e05d20bbc259049a4a240bb45518cea0994833828b1dba35942058409298e1bccbe5843b086609340bb87df25120962297cedf1e661544287852f17f9154e23c91e88aa30f1c0f882bd2da2453c0e2973129dd14be79983c709b610ec15e8d328a5b540475595668a43194446d821f288a014c7dc44af97560e0e6148779182d05ae02f898722fd03ae1c184792782438416d84af01d611340b582eb28de04e2277d00500b64232245d731274902d605a842c86f73aec1bd43d588f21bc21a8c72d20a90b8e3f3801e80f701ec17142f9811244a2142c2d523b20b2a085c4ef1619007e052846b091e108c085801f08165b648d183bf05f21a5430186090c1a07f43b181390276444cc1a87152176148200fd7a7003e1a5431681f503f60532085c46b091e108c8b783bf0a5a060c8db855102161934bd391eb070a18b40e28545029a57f2085c551077e11ac0c1828d0a5a123c21296d9014a468c76d921722de0c5409189e7050a136c04b8c9b0d2a04e409d81c50c0e042c4eb878f01ea142c0088031057e1d3c61d83d5175a3f2c2978077100a047c8998d6b19be0dd46a5428593ce1544235848f077e060c8db828d0a5a1094b6c80a523463b6c90b812308fa154c0858555027603d4008803109163c3c2948285303a1e3c1e88d53062a06e4122883d10a60d42245c13b0aa6042c07a803122de3f844f3812313623bf492a874f07aa155c54c91650f1e122a2abcd1d1a2e2144692455588d602942478425077e060c2a9852d084645bc04490e10aaa45940e291b88aab) (ReplayFast.packedGroup 6 0x3894642841b1c29149e2658f3704021b74816450d8cde3b2cb1f96f08a1731446c3841b1b2502d605a863289db10e41ca44eb9aa659840128c7689d30fec1d044ad895a19cc8ee847324d6462411b86130366124a26fd35d309e03d226dc4511895135e9ec8ca2895b19cc2398fb7046e06cc7b344ab8d3e12b4291408f966e023c606416589e644040b284d681db03b462544a9974a056c51a44779c623884b228d3e88d738dc70c84e11911119688987010275072609781c888b3021c30181b107fa13ac10343e78a4e366a0f3c46500de079a1e8c51f13ed032e323929522c2032a1e6c6a722624f421dec6b7321213121cacd8d1b020fd46cd43679912106c714436399b204e21abc64d2d990ca616d84711d124d8a15ec42120650ae61de854684ef062c285424b8496333a10dc1ad04362bb41f38ae4843726fc10d424b999a16ac65a42158e2a13b20f4c2a7096504ae043827702565aec584412b810e45140439185010e020410a824b081601ec043846b242e3a8c3c781e9010200d40918c551d7e04ac9f38f971939092e205807b076a021c23592171d46048c12582b90f1e315475f812b2a2a327215cc08701020852125c08708d602040f482158c960db20f4c087242e3a8c25740818102032630680868103021c04091450246180c0258081006a07f43f380c88097012c60f41e59c2e389c20d8c8683370afc16292fa81db366c26f8d808103023404080ed0812066c0f2963d04924b748be82848337021c30181e9042a02340768409076a1824040812304961f8caf095f70336528c0558fbd06ae4644aea424ba25a07fcbbc84272c7a1b9c73691a4842b4da475741e9811a03b4204808125ba08aa076c08d0102099c07681e5880609cc94981e90dd21b9c91f40ed810e180c60f83b50c1200d45d58c1717a22994adb8ac6819319c409195e12bee1a4c3269964811b2c241a68bf08103020404681e5019211340918479285d02360438609010202343c78da102160d34cd4408d8102032404380810ff20792040c087042a099c09180811ebe0ed43018609011a07f40f981f92a3611e491780ed065e0ae4125878f057a18c405795db001d03b617082db01d90af623c86710f1e31640ff868b0c663d942b693c120e9092e1d081e2842b180c304808d010200d409192c302323b1c7cb8f7d05c219c491782151d2a092c319856d0d42420425c85490aad092e917864d0e021d3c2ab42158f1e078e2578da08227102403d40c1872a063a01ac0350182099a064c1232c12136a060c0350b823f3c5c04035810e11dc93681e305b60fa406480350496023414697fb022619cc11b97cf23120af4306996306c6085498a9929065204ac060878f095e365464e80452f7600cc67783d11b1201e46d640c18c1a192c77684a90b3a03042d04329983e312462685a91b4653047dd852318aa1db432584ae857b11dc93681e305b60fa4064803504960234339918906524da47578285059e4f9415e432983c611dcc94926d05b60fa406480350496023433982372ff646249a390bb302a560416793e503da1c5c29985a1095e13a20f1c03503c609de3f3916a83c7032401a808d0ce60ed409181e332c618b20f1c2772f9e11dc93684c5019219cc0f1832884ef11dc93680c92ff6462413b832d064a03dc9a38f150f564fe43b7842d0fc61162194c08d059e6174ac08fbf27ca13b20f1c4770ce608dc93680c92ff6462480f870f0d424da436081ff268e4fe43f1832906cd00d606480072ff6044c23b926d2f9e19cc26281e30c1a5efc01a94490956142201ac629231211dc93681e30c1a5fec08980c9000e5efcbe784c50a1a00cc01b8209081e00d411541e38c52078c0f2c98f15aa0d2c57b41e38e2a5f3c23b926d0c52462426297fb079a044c339823701920ed416d992903c600d4a3380330209078e38a8123183e103c31b85e30c1258843138c4f03c6156c0858aeb0b020794502463789da00dccb546298192001cbfd81130ce60ed4091862932c65efc8c2862d81e65782314c47724da19cc1198715122e41f403d93e504b1078e622806903c635c4019841b1add0d9e1b38d8a8c4f2f8c1a68b028c43212c456461f91de131a30ec09900f5046e08e811b00b65a6a30dc0030971186673b97af02710ffe4dc83ff1bea16cc70443ff8b560ffa30ac8311cc2260c4388660841b10d410642bd857a0afc12c4611a18e42249678ed080e7054403991548c1f1f8c97145f386e636322f6c4431f3116fe6af91631f9914ce3618f6a8197032c39985328af31d9c5c4407b80f6021c3f381fd0a871a5404344e78af24b9a03dc07b03e24014563407b8a8601ec04381fd03ee10cc27184e68aab19c404345438a8601ec38a45438a8601ec0fe8e7709d9150e03d808703e207f427244ed89da36446d383f11b09149e6c084dd1b3113b62768437886e13746bf44ed9b1e0fd46c144eb8c5243948af96f080f702544bd81fd010e01ec275867123ba01a40968c0c89d729141a68a0c825b030c07e812d101a203c73088250987130c9a944e7805a139c25a44e99c4a38541f88e3489cf192cb6544e58cde10ccbcd82de89c719347e0407b810e049c0fb8651043e108c46d81fd019a10cc03d44db95ee0d0e1a1897a80ef136c03b426b89b609aa24ec4db0939))))) (q (q (q (ReplayFast.packedGroup 6 0xfc36280ff059641540918d530d861afc360828d014a079441c883d023e214c0948e011bc63884240804f22661b7c0a8c315207638ea094c2f3069e0d4c18a84812076375418f8e0281ff01d409186c51aa600fc36186bf0d821c34355828d05823bf427581510a66142c07f883d0f5e0bcc46a885306a6414439a8481062a1c6c81d8e0280eb1b0c35f86c10e1a021c84c807505823bf4299850b20b603fe1b38e1880eb0a34386803f01fe25ec35f86c121321b146a986c30d3a19c403a81e703ca20e408f812920761f6c97e963c83cf378c82d8de683cb0a340c88df11c223854179848106e217fa0c8c02525ae064487d82f31c7905466a984eb0a6643ec6f88df3083631ca094c315051a44cc6c690552b9903fe3628d530d861b0434e86ab1c3237ac7228025048a20e408f81ff01fe40ec18a91331c524154471846a81ff60d407b8e43023a012466b40c583e63f7c4854075807e0292025c64b010d010617996c0807f0afc16486c50d861afc386828d1aa613ac020850b048620e408f8129051a1c3436182c9057e1b146a9803f01fe0104360853309d61afc28582431072047c025841b1a0615ec24c8086809731dc6ed8e0b2f7a44cc0f38e12808300fc07f86c51aa60afc16486c30d7e1b0438686ab051a3f8c0208e1118ee376c70a8cfd1a760bcc09f8eff20da073c40b8e17010215bc2e38612808300fc25e80ff0bc61b146a986bf0d821c3434e828d02a2010471e847707da342a020c2bf007e3f8c0a8804101fe1b1416486c309d6354c360870d0d560a3412182f31082202444081e500ea0734025849f0ade184c2e380c50af60c5a062ccf719b63bfc687404b818a012c03540418086010469741e5810201bc4f34151807e03fc36282c91aa61afc3608c81190a30d417983750af60c747b8403f8d8a0b2436184eb1aa60afc35f86c10e1a1aac146803f03ca05446408c7d048615d44208881093e0c76025808682a300fc2cd84e11bc238c41218839023e5ef47198ff3159a0c7201fc59b1c1a384463b8ddb04860bcc41c8841023e2024bde8e131fe6332c804803f0dc6054470b90590b5903fe0fd80ff087512663628d53051a0b2436184eb0e1a1afc285824310822204355804b093d10ee3628d53051a0b2436184eb0e1a1afc28582431072047c4f382bf05921b0c386828d02521c3435f86c505921b0c2758d53057e0a3424c806f087512666ed841b1bb910eebde843b20760c5489990511c4110ee2ab8e12825331dc63c8c6902520cde89981e7862a40ea07fc1fb0d861afc360870d01fe18ac2c7843b2112185a07fcfe303f61b1416486c31aa61afc386869d03ce151c7ee966b09aa238c005808730ce0cdca71904b01c245a407f4337801600bc0fd85e3029e619ca71904b031a038474983fb080a3674afb82f3123a24ec49c866d066d10ee21d8da083cf1c3434f869d03cd10ee0fd858f0c2e3674345864f1b4a1ebc60c858118190fb62bd81cf30a10f96133897a862f073c6a141e5990a138471a404b818a149415f82c90d8a1afc386828d1aa6012c17490b525ae20e408f83e503ca0c5c094903b08f261940488447089a114c15e8411300e10ec7cb43178d3e1a74b3584d50cde002429185c30d1d079eb3584d52d5a170a0f2c70d0592031402583e50ca2192c3868525018a1b0436182c90d3a42d4c0384d50a660a343628d5305d24b5c41c811f057e1afc094903b30ca11342574129825231e463490d1190504a620d85572f7a3772025c6c50a4a354c1f686c30d7e1b0434e8129067a14ac29283ed12da079c0f280f305e614944b683172f1e307c025837313ce0b760378c7883cf3f7426a94d5024904a664081e72cd63f7426a978f19a653540948c931279083634e87ee83cf388420d8c8083cb30ac20d8ca8835f312c20d8d8c818b0b2436186c10e1a021c16e80c52cf610142998529095d031626880870e1a0fb436186c1018a0fec2018bab13ce11d40d78bf1182e5e3c60f8e63158d06be338869f0d3a5a2c80295970fb9031626886bf0d8206bc0f29731010e0f8419e8c1f158e2fc45e89729017a03120f2c0870e1a0fb436186c103cd06be16e86c10d861c34164849907da134429986c51aa6021c35f869d0d420a34338833d041a5e3ccaf87ab082207941b48765035d08365f18bc716f21174106433d8fc64262106c08707c21b1435f86c1095e0cf45a191b5216a45fc52c80b9029e0832268c0870e1a0fb436186c10d3a1a843ef8c172f1e13443d581ffaef207fc81d44d1810e1f7c38686c10d860b2416e86bf0ce2048c24c86c5051a5dc481d831509a21684301841b20a23232301d0511c5916866e6841b18c1134604387df21321264268905b18be106c6e544d1862a048c14690510a1513168fe8086863b31f46f082f320a25b0418e8e331fe6333a16ec70d07da021c36186c10e1a1a7426881e7af1e305a0ccc19903cd06f6075844d027604dc62d805305ba06f45b68120837b113462d82dd027604dc02984750ce20c342d094fd037a131401680890116663c1ca45a1889a316c16e813b026e014c07581208b3b1834c0985088a1f142412c86c30a1d10fe20b957287470e8c20b4073966e2bdc5f18a450aba10fc039458187da36022abc41b1c451526328816c890733942418d8e8a67) (ReplayFast.packedGroup 6 0x181c04343ff8c02021a1f8c673010d0fb63f4808687d31a4c04343db8d1e021a1c6c68d010d0e1e345808686eb194404343718c9a021a1b3cd99010e0d9c8ee8095010e657c232836b9b1a0fc46c04367a086021c8ee809532be11941f3432984060804049807a859702ec85341318e3e04c2141c439034f069c09c42758aa6021a12ec0870de619347b484410d51087e0438671043d095e24d887d00e9087e23c81ae830b06148e74173a5660cca0b7c0870276141428182d682a7021c01797bb028217947ed8fd90ca23d6a083c4f11755034e3198587020d01960b9872480a3021c3288453043e021c028845305b601942388f0d0b2d019612b805101a60a24352815280a3021c8da812705966614160825701a609f4028840d00c20194005816f08a6279c12e90ad0c0e11ba12ecc1f05060ffa0b7c08708a6194410f808701a646d4093816f00060194030998506d617ecb78416f810e165c043825701a646d40938453000e002c2b4816f02820974194828884bb021c33786f70df2178212bc08708a6194410f808704ba114c7c784790ce262c4069827504e60b6c7869201302e095c79a425d810e114c7c7867101a609cc12e938d24023cd219dc7df06750d4e8de8086850748047c741ad8506021a069c087236a049c06982c13395014602881ac865f016484842cb810e114c8de40d381a6021c22998b081a7021c229865101a6087a072c02521e5034e165808701a6039477a40d39caa034a110d97b010d034e04391b5024e0b0420b808708a6194411080d305b611c48da812706620cbc73499c907b60ca43e587d30b0e1a421a7cedf02090cee23c857e866f429c84e432bacc604e218fc2a32a1250f218ed6bd059d0c6e37587ee862f0b3c76e8258862b0b9c1ca4309ac1e0b9e016854a85a3456418442cb9caa0242160d169010d078603481e108a90abe05980ab1da109be070875313ed086e364922083ff181416841e79dfa5c6c26a41559ea20584b8381b102aa5abc201807a82ab06c477e81e707b610046eb82df040207fc0b886eb02a907fe01b954d070e1faa0f3c7a909aa079c0aacfdd02a9079e0d8987324523f6c10084592b69079638a803f1d5d039e0d78715007e11e475780e70fa9076eac3803f059906bec60803f0e29015602a81ae8303347c69283f51a3905d609d80d902720804663805f0a1d059e02f810481cf1b9c89a40df8c96181c2c985830b22580206ec3a1293a177a05ac0b50635035633c86328003021c000803b024e000401d8e550cb60bbc06e88af1a5a087c06a97f106750376000803b03ca19cc32d82ef084210947dc8457089e514c11b80dd01ce63c4c969555036a47b429c840d07d204141d987152a0e65ec2578d7a81bb113c0008f4f084219cc11b81410302115c7dc84250076079472a865b05de079c93b840d00d70ecc6b9403b81c24b94c6a98c9245604ec210875300525f22000c001010e05d4339865101ba059c46d821f01b2033483c803a8003021c1af82ef011a0002028c32b043500061608051000201ac49980b905de0a9415780df01ca10fa06fc2af054a64b420689a72a163532000c05100d20b0417780df01b23f240008651325a10340ff80d9325a5cc42df80cd0ca219cc06f89e70842115c10b93ab273658ec25981da83ff400c10f4001ae620002028c2c113ce0b2c06f973103fe0006000805083ff037c7e480d92e620bbc328992d03fe103462285bf04de086a165c9e705de01ac0f282cb08a6650c1c695c504350b2e03581e505de0cecbd8874f12da3142160c2cb05823bd41208eb713ce0bbc3a7896d082e05cc6bc42cb85de0232160c2ef048202340354241810e236c32886732f720424696842105ce5f220ffd1591f723a4c559821e83033c9c2c5818083cf151c2a2851d155a4e9c4eb810483cb079402a92d1289a236a0f2c6731d2608dc0298421289d01461778050835f192c04e984f0bf646820c8c64d20e1058e37381518e2a00fc38741298a7e2d5207fc29900864484bde4075802e0a9403b403f8d861c3401f8efd058201260d78d80807f01d43628d53007e1b0c35f86c10e1a1a7414680ff1c02384471e8de3004a43ec41c811f025241547ee8c8119a63e4c6db8048825300fc35f80ff1c021b0471e86c51aa60a343618e11004a43ec41c811f1bc6388402791331ff20542024c0491906380c7c984e11c82238c71940ff80ea1b146a9803f0d861afc360870d0d3a1aac14682f30596415407f8839023e23840b181230252064418a8b11023a00d43114191851a0bcc07f8839023e06446ea91331be50646091828d05e603fc41e88d51072047c0c891331c16389471183710092414c8148ccd175632a429297051f5506460918ddb1bce37746f283f106e2153c6f08cc517560204356969082531a7482a903b0f960c540948dd51bb6379c6ee8de907e21b843b287991bc21e5c1d383ad0b4e58846974163851a1aac36086bf0d8600fc3628d5305e603fc41e88531072238408f869d0e1a0b2c82a807502c660241a74163a0761f2c18a8d61025344cc7138df31c4a0eac371902a81ff0644120968d1be101d63628d53007e1b0c35f86c10e1a1a741468075024603fc1659055025238fc70c8deb1c520644179804f1072058c08f83371c8504a634e870d00ea)) (q (ReplayFast.packedGroup 6 0x12bc1148d0c81df012c27840c78c62452c12d40c18652089205bc2e711d9020e220804b234101ee011807b0132126c38083710a6501ee011816101320f9c0b0843301dd008e220816106ce169c0e6807b030e020c21981ff0dfa07b40118155013e486426e850d005602dc06082031a0e354c2ea81aa804701ec6b981610dfa141c22083db0a260ddc03386290a86045c24d836700d2169c0e68d990046339c0f582df1a4204b46b092db018e51d43c781db040107b60ff818700f605842d381cd03da35bc6c1826b1122234415886988403058403d820308320aa4a1541ff83da366c27e8d8c825707dc095897a83ef02344bd41ed82c2061c10a904307cd020e0c3816100b2020c10a41ab86de008c1558f63107e219c6b181ab1b45076e1cb87b8830f126c01681870da2107a0c3c44102c20d9c0898d51030e11040b08367022601ec6b84187856a11040b08367022636440ed82b5088205841b38113005a01ec2d381cd0d620aac0f693c725a6080c1358433112258fc46881870db61c120f6c44102c20d9c08981ec83b711040b083670226076c68281ed83d610ccb7741db888205841b38113056a38ac155802d00f6053c7b193c71e2e233c34c41879bbe33d46de8f63115209aa010c02116a504b61d4862104d5044e016805909ee027a063cabf180a25cc0968a5a818337fc26e8dfc816f10dc15740b18226061c27e84cb0dd6436c24d8067022e05842a180b1052a07bc36285d50e221024343824f049248ec1cc82ed2b3e0b943e880c0816311040b096d3030e166c1bb811309961bac86d8067022e02c476e828908f210240ff8339018e48ec2ea8e5901e60b8405b94b28163061c08984fd2c4e061c08984fd09ea1bac95a85330a2611040b0859b0a86019c0e687111e5e076c259917d016245fa0edcc511b0e359c6d48db50086174a0c3c11302f31bac0a841138936019c0b08441086614cc2eb851306e25fb408982b5221e063c173803313ba57840fb411382c205e40c394c3007e044c2848584830f11040b084330bae150c86d8067030e03bcbdf850882f305842208179086617640f585a3031f1b0c20f417786e23a7208ec39f11162254730882d098503be220815103ca5392033c1610a66150c2898371023a0804853815100ce02c40c7406782c2150c299851306e208040bb849b023a07b485381510a121afc233806730b21d3c109843306ee045c1038307034a058422097bb068200bc89b830501de076cb18927d1db90c1e09d8222840314cc24d811d03da053c0b085430e5605c40f582df20260802104c161037d08060b085430fbe14cc1b885130936045c100947514b630149eb8c1a840311040b0817106ce150c3ef85330a26045c48c96d712fd06ae1d583f6823b04740b08543093614cc1b89858823b04740b0853306e2126c10d844106ce1cac08b85430fbe0dc4289849b09ce296c6028c1b27ae25ca0bbd0a7213a02640a8411d82c208040d5811d093614cc78e82e72b26126c2a08125824a25ea08ec16104120f84100810f036206ac0d28433088266642a187df0a660dc428986350936045c0b886bf04263fd43a790a70e221d24387970f0816102416286a70baa0f54a59842108b6454c05c91d7023a57dc08e817709ce594c5888a22831f14cc289844102c2166c0c7874e83db00dc78e418f82c218740f682df2bc61f2c299849b022e12fcbec90050f3e1f34207818f07be00bc111418f881e063c78e81710d7e0ebc15f83d5079a16241838139044757844bd41f7992625020b4c4a7015604e2058c1ed088207ec21985d90996261c0b48179080e0b7c0fb87cd205a149c7ca80b10272088a1b5c36b1b310fd62aa8366855f383470e83f51c5d021e157808683230644043433d867a021a0b2c165010d18debf38086895b12b4043450d8a1a021a316cecf010d06f60de808680ab0154043403b8076021a2a4c549010d16762ce808681bf037c04346118c22021a315d08f010d0db61b6808686af0d5c043411b8236021a307c60f010d138e27180868be317c404342318462021a2f2c5e5010d139627280868c53422404346279202021a311d89d010d093612680868a43148404342e385c6021a19cc339010d007e00f80868c2f601404342df85be021a11ec23d010d18368f580868c13627c04342d785ae021a20fc41f010d181e64d8086870b0e1404340fb81f6021a219c433010d0a7e14f808686ef0ddc043433f867e021a302d199010d0d261a4808686bf0d7c04341cb8396021a136c26d010d08461088086835306a4043419d833a021a301cf3b010d18064a280868bff64a404345fbb16a021a2f0d8a5010d170ebbc80868b7f624c04345adb046021a2d0d095010d166e8ee80868b2f3f64043458fa25a021a150c2a1010d162eb6680868b0f5fbc0434581a422021a2bfd7c3010d15eebfe80868aeb5e9c043456faff6021a2abd6ed010d154e8b880868a975a6c0434545a63a021a29fcfd1010d14d696280868a6748a40434529a40e021a287d13f010d142e8b2808689e33f0404344eba2f6021a270d1b5010d134646d8086893f41fc043449b9fb6021a24ccfff010d11de34b808688df3ee4043446b9f3a021a22cc793010d115629a808688a73b4404344418cde021a21fc689010d10ee30480868837) (q (ReplayFast.packedGroup 6 0x5e404a409981920554010c1f30041024e76f8c4e80f7024c078807b013207da0c8cbf1069a25ea03dc191097a01ec73b4191804213940c881e5086d064601084e502c3067c60f40218192058473b8021072a02560f28161010a307a010c161019239dc0498c1f041210fc0fe81f9087640140e682b5052a3ddc7f59103074234840c8805300ae354c0108da326d21f2c23a860b1cca02520c8ce77056a307c88183a1005a07340c8809f1aa600846d193690692182c04ac4af020632fa010c5b319ca35c46c880211b29024e1fa81fd012a024c38a834103550d26c7a9519240605da104c305069210042a183710096032414a820886930d24200c16100f6181425e99408693150c04c8439069209ac1ca43498876081c14a40f181e21302104c1fb0e2a13b20fdc04902f203b20aac15507cd03c6078840104120d22078c1bf01e2154c0fd925681e3093417185c101e1102e20586c1073a1e2a21bce770b751066173831288171a84a6543e38932133a1e9ce8906310e76025843b09e10ce619c804085f7148401497932d2214f2169c5670ac6184a0f6c56903d9020e17b808284f714142cd426d919604e211ec6130081080e6e9829918e1072e1438612808f080cbb640338066032421d839c806700cc1ff82f72bea011a019c129047a00cc0e2900b09fe184c038859109d104a62a0841b2045011e1ff82f7025100ce11e81c5006657a40384033847a00cc30980470d9a128c0e597bb0271072e0e281cb0852092607a96551e4508f601983f1027202ac02d97bb062615240a4902101ea0f8c8bf4047838a396c7ef81930836094425d80e301c208f421f8363008e0524810423d8bc618b44f38a65182e1574b0e96a280c707340e28063083601c414483fb05a62324030827b07a604140e189d5047a055c7074063827607343098fdf00c60414136825101c6097a031c1cd038a0d6c7ef80631a8a15247d7800d081603d405d824905f60bac1e195f12bb21362205c0e304be3b7c1fd82d284a304a41ff828704a200cc25d84770a72102c0e283fb05a609cc1b1440b87e212b409c822f2735094634e825126560b3c1fd8061038a5cc414541298c261724082812922250aa61ba80e10b2e0aa2204c54f1991101eb0e9154880714fc2c784152c610fde10d8f1d0a8233521f9d3851e3a41da11ac4a701920fd40b48587046a0eb6173927280430eb4010418f84b2142401b818e81e703cc017816901e90aa67c5905c82ab03240b082a902a9083e2ad815b041e190cb6d43e79b1a136c6cd43df953a2f3a11bc3f12e9106ce23981b3046d0f5623681c4879b528c09d42dd86e60b721d8c2cb0e210e3622083ff07190eae02e811887530dd430183a909a107260e48d0883230644ac984b4875300cc29c84b90d4261a20c8d5931f2e04648e78190872f01c430941c98392340a111c39707560ea47f38222875f248484643ab872e01c41ce43a9872e3f9c038813b073b00cc25c86a11f12444c2aa9020825314e4220813900b604a21cbd6b507290c560388f1b082901c618a843b08360e5c4bd806f00e226821cbc315083610ec0518c4a86df1554319431588360e7418a8397051204dc6e0836e862b0e5c20d839d08761c541d4831514d50ea6144812f1b8204121cec41b07370bdc30c439785ee106c30c8396873304e409b80591ce50e5e20d8715072a106c21d82e714d6012c1448583096e1a7cbcf863286df1c541ca436b918a591a1b3c2e709710d0621d80c905ce39ac232910302c207e491583a103410c6e1ba83e885cb100c913428785da034c04b8bab050e0fcc58442878836178c06483ff01a6025c176820b0a5212bc3c78e05082611a43c784bf1db6062c096420b882e01941058217982e00041438a648417305c5f88bab02ba2b1cc0f8c1e82ff04e409d818b09c2038491c82630b3e09b2069c13b0636032420d818b01c213841ff8c1f0416085c4f382e5024605fc06985a10582023a18dc2e501760ffc06489e700ea106c121c78f025901d6091820b183e154c91684e1245605fc0474017802e090c41d8074860f06e425443058aaa0fa2176c0c913cd0b9605d841b0f1e12bc71e42e1a6f6431c2a342af8066420cb0783b120410aae21f830902760b9c2c19021210502064f3808112f50aa60b0843b0a6a134c34e861a852b1404380416580b200b40b24289887e07fa135c16303ca170a0d5c1610355081e2aa85748393114461a40418082072473b82070b75096e2988dd70821093e1b0839c840f081c02084e32109080e2b096288393010410384410936166c3804041808204e20abc56520410106103813b049e080c12c902302c6054438a86ed051a055c162825b0392354c020843d009e31a212dc2070276093c10182590e2a0a340a886ed02c6408c0918e3318fa38c46f08d5305e6210a0e4c1231aa6010421e8c8318d25e5464040418246388463c8e23008237720abc13b0736279c0e48156849f012c1b89112840f081c1f34215908a3c5c874420786360daa101c3db08821862100c3330aa107fe2a1843b0836142c0d640d38b2a0324883878f0316559428991f3087e49fc29180d282cb615c0b241ed8aca184a0f5c5e5062608b20edd13b186200a40d9c473036664120d5c6190729061eb1d85b524a50556b3580ec825b) (ReplayFast.packedGroup 6 0xe84bc586c73016297c84d40ef87a6105206ec28d0086024c02b944d08a618bc2e780050b4a563401583ab064a0374077841504fe3eca077c3a127ee61f206ec28d0086105c03285188127093414680430126008c01580870a0e0ecc20a83ff2e6207144f383df1a35024e1468043010e0e4460e808b004600ac28380710bc601a423883bf06c2024cb5f90df2d260a1c89c82ed0576026206bc5ed14362fd204cc28d01ad024e146804300563db414680430056354c04990192d85024e0438023051a010c015850701260bb46a980e1072230741b0847100e2178c034837104ea0c9c21685552686163c21780dd0a7618cc04c83e101d3305c8aa8a6481bb0a3499284872d85035e2ae80dc8127010c04980d704e9037660b840714c9035e19681368127279c80c83bf051a15746b94087851a010c0118395005700ac28182b5014601c4020402b8056021c9a1809306665e6437684710431024e8ac84530c5e09ec38a40878d7e3fec2a380870e2a1afc7fd85050c4601fc25f8318810f009c13d809e805700ac16d80870d7e3964ad5968325fa55f2043c02b26864cecc4382db1d620ccc21082d0805700ac36281010d521b9c376833322b251fc029816f013d02062aa944880870074146812a8047037401184f309c5008e14680dd0046010c0438453012602041bb40a187de1052040c6f909f604ec040409381ba008c1468043010e024c16b84fb07fe417409a8080812708c476f40438dd613d484e85468047010c04380dd01ae008c1ff809280470374043804301ae0dc40b886ff0a72008c06880ef0125008e01180a1051a0c6206bc4fb0b3617c47b640a18086008c06e80a109ee13ec288859b04620c447fd40a181ba010c04380a1097e0ffc76f808101a204e42bd801f2579028602180870b3617c4149404381ba1bac146871109f213d435f80e88047037405080230dd61cfc27c80e88047038c04384bd051a035c02c944d0086008c76f82a281d33fec2cd40d78142021c06e817107fe041a050c28d0142021c06e84f506e203a406b853901de041e76f829281df11042658a24810f0a3404380dd020e02842fa8c4e810f0a3406e8107010e03bc34e84c9099a43f408a92cf08a618c428f811902e2010c015809b22723074a8481a906ba0534a2b83c30389046637c84fb189d045e2218bf4822b43f41b885471ff618a4996803107b6147c130825f0042003c1be9889029a044e1e183d5082903be14680dd0202041c04383710d521b2c2a38ffb219e0f6c01084fb07fe136482e80ef1dbe044c17e8f7b0ef5044e3658547051a433c08940ef81ba0a341b88107010e040435486cb0a8e3fec1ed83ff20ba136427d90cf21da03bc089c861071e04e41a9964281df0a341b886cb0a8e3fec1ed802101c6095420b854501dd04061b88100820f0dc437584f50d8a1aa4080c51d0d0a4b3c229408781ba0a340898087020e038c08081d109ee0b5a083c3770c210406043801d0226037414680e305721cfc37c943d06ee0402043c113020e037425e8371051a045402c84f72b1a008c2358edf065e0d0c19980870231045608981710bea50f2089c11301b9041e06e8107022713ec1ff8edf2879041e078828d0b360ddc2f8943d0203184402c84f7033a563206ecefd02f20a3406e8c4f01e70164015809e81df040c61640dd82f20c82064c021072d02c626783188143016404a409f8142007404f408192f6437404040998292052c1ec4095822613dc016801d0141023e164841680f7173c7b6407986b6197a033d10f01b9010e0f8807a807f2eac5858a0d0a5a2c0a00ec02107ea04e402084a7007e09640b886ff073a0aa40b4843309e20dc40338043003a0682021c02101e213c41b8806707ea00fc0b8839d221e150c02082590fbe0ce4207929b062e099417282750f2a2eac021928717a1010e0788021008613c41b88067073a0ce45d580790652053c2a187df07c22f8c5fa8463176901e6078802109e20dc403383f5007e05c41ce910f0082129c37f81690272096402f800f0672043c0d197a280cf008402084a707ea04e401f825902e21bfc1ce82a902d203d4b27910f0a8205aa021c0210ba100fe01080ef004200fc19483f5008205d4253804309c603ca021c04300420fd4020803f0652129c017813901c6604c877404380420104253803f065200bc1fa817502d2150c09c833901e25c34118806705be063c05880f50f4e1f2c02f81210336103a01fc02107ea01040b481390672129c07897bb021e016c01f815f0a6608c403381b1034a045c058998b0c6a144c8eb840f05ce0be43c7828d012a66a40478c8d1ba2391c70d8def1a26010c35e8078812b1e3c01085430fbe0ce41f08041094e02e404a998d31fa041a04ac0210a861f7c19c83e10082129c05c809531fa0c046da409580422afc1818e471c3615dc689403f804200fc04a85d10815025601083f502720104253809501320d542a0859c8133008419c809507fa045401f8041094e0fd409c97bb09e20dc411a83371b8604048bf90ef0d8a4b1a04ac03f00420fd409c805b067201040b480f1081e068c00782e70b3900fe0108041094e0fd409c84e330265a52010c09901921c5401f809503ea008421d81ab22060a120d5c0c9004207ea0aac423084e15fa04ac0990192)))) (q (q (ReplayFast.packedGroup 6 0x5cc410891230d3e1c74a6081b30a861e2c0e5808b0799015e09981970cd62fd413c844308b6091c3ca858e80870f843ef8f51014a26f4021806500ae15ec303846480cb144c0aa838d0521010e3ef85430fbe010c97880bb00af1f7c4f38f5107c20294220831b17a20fac5238bb7139e2f94553820517e9010e1ff87df1ea2171c2e5900507c21f7c05289e704d606042408bb7032a2a9a015c44107fe188a011c8a1076d006e28983e88013008400487df0359002600d8009072a03242a680210c26279c144804b0b26160c1f3863308622994011802b17560564673402b80fa164c2c8802107f613a406f90eb0da2124c28e824e804707141ef8d20803700241ca80c90a9a008430982890096164c2c1922b207e18cc25b80cd095500266d2843f0042184c02583e9072a307c1f380c5005a027400480231a42032414685930b22160caa980852d22027402b87cb1b1a35846738cb9192e367c09f801b014e0c8c47a40238042184c0258583096e369434f843f22b5002e0ff823c800700ac005802300f609642d186c300ca010c14685552e8e1c4400186a3014101ee1468715004600ac005825880cb002c1b8836c8017008c015800b020a010c03283ff00f60a3403880dd07c611a472d8371031642b4224850f028a123c29c843f0c650376015800b00f603740808fcd02060f24267410380ca0ffc1f1807a820301ec146807100ca0ffc25190c729ee5cec3c5970307c50376015800b189d01ee0328043051a000c20b841500f60a341e9834280f700ac005802300ca1294021828d049a000c20a807b01470fc40d9407b808601941268003051a105cc3789e707fe125403885e3005601ec09d80b901c6305c532855f041e0d1c5a4407b808601941268003051a105c005802b00f64724863407b80f604ea040cc1714ca3cfc5f8407b806630e41568d1680cb002c015802307cd002e03d86fd051a01c4015804330a61c541ff824d0006105c20a808130de028c00580650d7e40e406e999f08e6279c14680710bc604e4113858c81bb3e2406e83f106c503761b886332c7604ea058c5552bc9028e021828d0e2a09340018081082a614c01583c90b320f0484e8ffb04da1f72040c0a3051a1c54c29824d0086000c20a847501021afc03283c91b45028e1468715049a010c0018417082a0d6c3ca855508ea407c3ee9697063101ee03d828d0d8a1c547b981ef30a600ac96780a30276114c28f802b0162002c1a140b1aeca046c09240a3851a4b3c36287110dd202c4015813a80f71b1414698530e2a1c440f786e9099e0192036c57113cd0196011802b020a002c146834321be0b84b13400b851a010c00184150056008c20b800b0a8e0a34238835b1d0e04149bd96268017010c1468003082a11c40158023020a1afc040400381ba01ec01580230006028c005827f04fa01b41468064814700ac011828d01461bcc13e8065014601b60f782a51aa5019608290cb1f99002e238943d1abe122419886c50dd242a2001c02b053a01ec01580230442010c146806d256207bc950800b0006040403285ee82030d6ca61884f089e0622036c0dd0056008c02181051f9a040409d806c82030a3486380e30685037602180dd08be279a06ec02b18e5028e146943d2236357a036c9e700da25ea03dc28d00860ecc01580230322028c03d8c7104060acc1528df703de3712051c02b00460884021828d2e8e028c84f8f7309fe0a1cb4986c10d8a40ecb1894c32746357ca71832d2941028e0158023051a04147e6943d0946431c071825c80f7380c146840918e60a7415995031bfd00ae1b88043051a01ec06e80a329de00ac83585970bca14f206ec07b07e200ac146804300460dc423580dd07fe022c080800d1ca64d5c8028103098a1052081c28d06e211ac1ff808b0202051c1f881db0a021414151810322b2038c2378c150941040e09b8547045e5afa080c1eb172103762dc871504462e44016839480f701ec271409b8bd22f8a049c5e7182d01ee04d828d0086024c043850101320374146837107d20e147fd8453004e4b3c03d40dd8126026421f828d00e2010ca77856d045a00ac835809b00460dc44bd81031ebe009c2e7810120764a14262842b01b9040665e829b2dea330a04cc207049a0a34021802b0126021c28080ef01c601c413789e70bc601a4305809881df0f4422940878192021a04dc28d0e2a1414271409386e211041ed828d259a024c146807107fe008c1ca9103013600b404f409b80ae3db2049c4410b35021e02080a28057024c1268087005a0a34021802b013629ac07796c92fa903be01685b90082027c535936f21c201c480080e1057a520c88183a28137021c28084e28127021c016828d0086028c2e7947f09464d0c199408786e21314049808700460a34021802b0a0e0ffc1b8809b1ff6151c0139159289a15bc2e783330222037425887cb07d1037620a83b3183e02344818d3481370a34021802b01ba024c04d80533135026e021828d005603740778093057a0ccc080841506b6041c04d95a50f01041e1468043010e00ac06e8101082a0ccc077837102220f3c3e587d307d1040606e8333051a010c01582a30d964d0a077c28d082e0c7a06ec28d0086024c06e80ef051a010c015809300ae105cac697d481df015c2d2958d01de) (q (ReplayFast.packedGroup 6 0x541528d5322520014017841b07fe00541528d5300d201c40e78072805f00541528d53032601a400e807c802b064c034801d005e0044b30801500ea01f612c90ff044901d6034800507fe106c039c005003a339c1c7817e80e30bb4002402f805e016600e89e6805f075c6cc80690276073c6c68ce70172001420d83ff008a048c03b88071e2e3b3400e802f00b20a1c0c6872b0a8214dc60f813d1b02354c2d885af0d7a095c24e863f0fe2145c3124059800a0da41c9838f1aa6591c12286bd0d7638e427f8e1480932c140ae815b15d61524507404382520962020cedf0be2176a013cb1115c1006e364829e8013001420d801d027200240069483026e033c057806d087e0e1c04b8633240615b435086a70ed244e43a682872a8a1f72004c1370272009c07a801d13ce006c17f8009000a04e4016c4bf00d9006e09b8139004e03d405d8005183a106c2f1801d13ce01fc0368069050e11349ca801b0ad605240a2853d27620f8425f8080803704dc09c802701ea0014036843f070e00744f38a07097e002609c8005012e00742ae841d1ae50016016800b00820e1c002801b010e18642de8633001217ac059804280130104016800b00361fbc3518619000a01f4839838707ba021c00694690012038c2e6827513ed0026020802d00361fbc34e800500fa3bf4b5a8f0f0112002416682630092152c7b08589000a00b403e801b20e63bf42a8404980360014016807d00821864b5a81e7003a279cb5b8d7280130104016800b070e006c30c80870fde1a8ca34800500fa02242de83e100b2101400e96b5001a4e540a683fb306e053c004869d01761d2a004c049000a00b403e801b20e63bf4020800b0c321f7c1ee80690012178c00e854706aa04bc4f380d706a252cc22d8b1110422da202cc041005a002c1c3801b0c32021c3f786a328d2012417b801d04d249d4208860103c5012600d8efd00825ad4002802d00fa3c3c005838707ba002400e84e102da47e4b49825b25c900b600480ed003643d409c401b805a006c0a886ed02c60014146800902763584c048d811b1a325c1639133042a354a016c01b02a21bb40b1802d025e0802021c0af026d001638a8004805b0024024401b80120e52002c01d13ce010400d800b070e088c06480710012021c00e8395073201642de80f3025e027c82784d50c66134477e80050d3a1a8c7f68f6d0a8e1cac0218601005a00fa021c009072a135400e83990082088c0648071008604840bd8297076601ae20a8d728087007402080c924ee0c54035402d8c02152c129874a803703b4004c0430082002403884648013006c0208043220200744f3807300120bdc03a8d9c8037010c05b400980863c6402080c52202006c00e807305ee00b416782d5014a23248bf85c1061a104400480db014500b602080730b060bdc02580430036021c0168165096e002434f863333724232052c04100e60bdc02180c5067a3c64880801d13ce006c16782d51b3a232418081c902b22eb41fd848b001101ce2328043892a021c02085e3003a0b9c2ba80a500861564169858303da061400182c3138e034407085eb097e279c0398a0d31562c0a021c0870772010c88182c31b3a408417a8b4c8087021c0bb80a5008201c42f581570b260bdc1dc80430036039cb98800881cf04dc9158069010e15d43ef8589095a12fc8028193003a279c02085e317e22994b5b8435161e5332052c04300360f9a043c041003a1104144823c808701041cd820d06cd006e184871500361534841401b80820a24021858302ee054400d82af1b4a01040b1871503ca0aac09b807d268e087c09040438fbe039a00dc3b90595002e0368543003a006c146808700e21c54220800b003e15d4380839501e643b47b6400b803a01b400d828d010e110418d854300e2279c6d2804300d2002c074401b83fe029400e89e700da150c6d2804300d2184c220831b003603a62f18a65182e455406fc435022d0296584801d13ce01b42a180a503fe5c4c3098441063618040c590150259002e289801d00da1834005406d80da04bc2a182ed08360ffc03f80970bc600746d2804300d2423406e845509d6037c222828681bb00741058549010101b603685430a020402036c54308360ffc045807f0bc600746d2804300d2279c036854901ba03a40518081982e2994081808081d3037404b801d082a36940218d7281bb4294036cda5003a025c021806d082e35ca036c06d012e1494052801d082e104c234848f1dae111c3a7406d81ba150c280841b00fe025c2f18da5050e18b42a4801d0086135c29289e700d203a4083811500da416c70a8491061a07a46a9406d803a04641c7806d19fd04666e4830d054e0bc456941158a560454649830d0ec2354a08ac01d071e01b468541078246041c656885120b6354c2488cae820f329482d8ca709220c340f48ca082072ecc2af40e988fe03a2080c38508a6303206fc71d003e155481d85750c021d2206ec5430a0a366a066c5d5205d03162c89910814f03c44f340a18aaa5dc2029c05302cd027605d821280f7008417d82f70882008423d81af0b9a40141af8105075206d4793406587e21b34695857880af00b4a4a40438fbe07fc1f080430176279c3ef80a5182e155418d8a65183e019402b8ac680cb155411e92f101ee) (ReplayFast.packedGroup 6 0x3400e89e700025cc4002833f211a042400a809701160ecc20a81bb1eb60ef41c0850700ce085a00ad08d08f6001400385132e620cfc00a813b077a1754bdd81b52966106481d91230f16001c2898005027600541de95590e9e00744f3833f1a8e139c140400d800a49ac051927701160eb2003c46b000a001c00b8286800f006400380a3001a00142cb97a90a461c8c5104019800a165c19f801d003202ec2779005211a0ebc0e38109062666e41e587a1183a1a7c3c583cc803300142cb846b2e620cfc1f8801d09de401406a8f891552071a00bc0050b2e0cfc0c380bb018e0352000c3f1000a0dd424f803b0482000406c809702720434189816d23da04c414340158b46001419f81a905ce43ba008c0191a42004402c8015002e35ca00cc01500b2004400c8025003e35ca012c00501160074012833f093e3d6a012c141000a022c03f801d28963ebc22086090f4e011a00fcd9903be339a00bc1d91b31005600b80050022005412c809700da674c283801d097e105c20a835b016211d42e8829f09c61a7436486d12d2e354c24684b31b39005e0028011002a096404b806d0a0e007480c8017003e105c20a83a707961f2c012812f037a431c7b68b08804b00446c680052dea2c44372804f04e2212444384c70b560de4125401f8022005412c802d0009005600a80178022366200ac005003201b404b801d002a354c36290391ee612fc0588414802b006400a80171b1a00440278005003e0e9c1478012803f001404b801d037e105200bc0050a06025c02c80111b1a179c2d58017033e34ec81c828f0d7e03941798d3e802f179c2d38005003a005c0e2833f0125005e002808b00fe025c00e80a31f5e08b414781490c562c1200acd61000a0064036809700fe0164008801d20325e6408783bb21ae1bb495085dd033e354c84e83bf011e39640588335071600546cc81d31a7e0bcc5a4401582fa2d22009c6e50c3d00460088c4b00260054002806d012e007425f806a802b00140368097003a12fc1d94013800a141404b801330aa366a009c0050836025c038801500fe005c0094015802a00146b983a70a0a36340028d21091a366c895804d1aa61b6480c8491010a368c6d084c711d21e6a00bc017000a141404b801d003e009414384172a125f52012cd73000a14141c79212803f001404b8b08802f0014036808b087e06cc04b841b003a180472d83bf050e542400f8017031613848fc874e803f001428280971eda3e143528099214d005e2a9800500da396c21f860100e2025c20d801d005e09da00ac005002a007c1ff806d087e076c038807f012e005c20d8012803f01c41ac9774802f00540088005002e354cbea85052ea1005e00a80171b360ac46b94017851a00141ff801d0a0a0a7403090cd25425cc47ef401580220054002850518950056002841b003a005c0028d8d002a0bb46a9841b07fe0074089801900da022c28081eb087e050400f81c5074e0f1c7b6802f082e36046b08d9b06d200941b5900c805f18041fc85531332042c3c78d0c803f10fc05184bf092d00660088c4a802b001420d801d002a005e04b8105027604a41284015800a0ffc00e8113002a04ec036807f011614040f5843f070e424cb5f854702920a1c1c480b4802b007400283ff0226106c88290cf06a60014967828700620bb420d91053112317412f90c7015a1a8408880f50006004e0248ce680233634002801d00d201cc02c80110026106c09c813b002a005c0828063025208bc069825100666224863401780d204ec00283ff003a3ccc00b82c500624354a869889090a43c200bc069027604e46b086e500b602e407c8045000a007409196612c4e01dc0178807100a0e9c08f8f6f038e44cc263813d0cd21fc428d82d90152226c4944015802a3482009c0151a4201cc03482590b4601646c680050026006400b804b06e25a5409d4017800a007400b401980e601a412c85a30022363402c8013003a12fc20a401788d6165c0e24013821e01a41d383c30796006400b966100260b1487f8c8f011253da00cc3cb0786043c361828d2c4e53dc01c90ff30ee431c00c8149011231742e281348033189c9cc8003097500460088542802f048c0178de11efe37a2008c073002a36340228069000a007409183ff00ea13fc00c85e10af604ec0408011051a0b146a99661002e01dc4038d611e2e00bc1d384df05d254a4789823e802301a409d81391a4208bc6b0801f074e028c00880312c4e00ba00fc01d0306105200cc00500ea13fc03980151b1a0074040801f010e10541d3809f1a7634bc03e8019005d027e00e8415206214fa017c045000a048c0174089b1124dea043c00509fe0ffc022801d02460a341628d532cc201dc402811f002e07141d3900d1ac1005e002812300ee201c78b8d3b1a5e005c12b92d701fe34fc29282e92092350200fc00507fe01a46908139003e007466c408180ea01cc03482bf0102007c195408180e601d415f801d20d214fc20a407d853234ba03ac05900e60054034810500ea001420d801d07e21784b98857b027204ec17384bb021a04240d9869d01ea0a2ca9485f680eb01a409d8d2100c7001420d854101a60ffc01986d100c501ce00e89e7002a3484034813902765eecbb94015802a01640ea8d72805f4484806401580d2))) (q (ReplayFast.packedGroup 6 0x6453281c1158d002e010802518520b04006800b00a201e45e88027817a2b1a005c0190016087400c400d803200841608c29004a17ec10e800c804b000416083e4804300640108c290c8a2d342e08266804330a400c800114ca14949eb94612c961cac4128b4d10e60b6c0108bf1088e41f475e83650616601c7d28f7b2b4e0adca4f402180320dfc1a68bd101222c2200fc04b0989007625f90a4803711ec2ff40058002001200cc00112f5005e21a823a802b144c8dd40138a265c92008c0210b15003e0008126801b17ec005c645167100261b48009060e1e3c078818b095e33ba004c3690f1e03c40c58009001619240ac800d13c60e0c9dd87df181a030c648800f06f627145e3400f80022c0ca129820801b19248c18829111a0e7c606400b94b600263bc815d06d21e3c07891be800f398443888311d0a18545d5400587fe01ea000c0011b360014016800b000e002400c86bf02e604bc0b783b08017003400280971895001e003800f00210006003800d00320004002801d0dfa002c009806d012e01fc4f38555097e11642ae8c1701ba179c60f40138276010c082400b800e002c007c32f034d002e00480071dbe0ccc11c827480130064002802d001e025c35f90391b4600744f38505086601fc95084fd0a06002c00480070002004c89d8cd9038a070c241862b026e2c441b092cf07ae1084a09835316fa08a42d48ce880270064002802d001e13f404b86bf207214140038160801f0014016801f003200b40058007001a000400e8011002e3b7c0078cd90d5d003e002802d012e002400c8137259e5f5400580071dbe009a005c0050002405c2aa80bb061e0b2c22c859b01c614bc0774009801211f425f800d0032048c0058543027204ec012801300ba04a401e8c4300a61b7c84f8c528013001c0048015003a10541d3800f0022424477080b08027000409c893f0275003e0068019000a00f403f8139189a006c1d2805f1872310c62485ab0025002600c801d001e105420b802500124b3c0de95fa80130014012807f0a9202ec282841b000e0064000801d1eda3e1c7c286a50d3a1a8caec80030ea210a41138008804b003400c8001027204ec05592cf257e0092007c0bb000e0064002855509c611641ed800f066e0fca012d4551885003e35280030595001e00283ff0882182424d801900020074003800f0272006c11380c0801f006400283ff0866181c04b8025097e003a012c3ff0d7e13f481c976c801f001404b8007003208c41658f850936165c00083f70a261d3c30387df07fe1104304872b003a003c7b692cf026e366c113809b0562139c2488d72801f2b7c57b8a0d14e62c2c01f86151e95001e00c80050b2e144c118914b0e9e00744f383ff0882182424d82e3001e006c04b821b004a3c9410986cb01d6001c0bd4025800a00641ff800f0036025c11882cb00fe165c289874f011616dc0db9427145d003e00285970a2608c400c874f05c600744f3860707fe43943e5800f01823f1404b80252a821052007c00507fe126c00c85970a2608c43a7801d08821824075818a801b00640008005003a01a409c813b005e003400786bf006211041ff82310b2e126c30480c10a26050c113906f145d00c600780690272604c008400f801a00bc034813b027202ac00c8001000a0074019825902e21bfc02f85410d92107c007812113ce0b8cb2f8ee10062078418e840c806701a409c8001027602ac00c812900a6048400283ff020a0a0c7708274806311c4cba400d80d204ec00c8005001a00c41ff8129069d00c609d800504b205c437f8edf0d92107a006c02f0032007437689e7001a4b540f0402f80d204ec09c80ab00320004002801d25b2006c1ff8129038a00bc2cc8edf04e64274082402f803201a400d802f06e204ecb1d801d0272016c000800507fe070c0a4836e805f04ec00d8129000a0ffc09c80ab00024b64bdd802f05060274082402f800200740e284711fbe0cc4758842506a6092200dc139027602ac00092d92f76001400d82310b2e126c2ef85130a82043c0b88213145e1d3a00dc1390002016c002801d1fbe006c9394019803200b609d8139002a3664625805903ae077469097bb19cd006600a8005003a025c03f8019026e00446cc8cb9012a13f46c08d9b13ce00b46b9802f0062406446640319b3210cc02088cc805f001400884fd1b36025c03f80951b02000400e8153019a339c36b8da2805b001400e81d903be34840a98ce6804b043c80c90e4803304bc00280192c56007e27b8010803304bc00a82a11819005600a8017800a004427d8c4a802b01a4002801509e6004200ac139027602ac006800507fe0004082805305063b8413a8120801b001427c8010800f5f540878f6c8003001c2bd84bf17e2000453280070af612fc002800d014606a403887df067e305cb5b8814801b00140458b66800f001c25f84cf037e63dc10897192981001e0038513001a0e1c005813b002a028c06d874f000e00341c3800b02760054051803102724014bdd8005003a0a1c00b94a309d20f2c2014017801a001400a8007067e144c1c3800b0272028c17383ff2bb2417408297ed0a7d0056003800d070e002c09c813b200a08bc0868109000a0ffc00e80012e62137c0e38147002a0a1c07d82ea802b3ae4831400da00a) (q (ReplayFast.packedGroup 5 0xef407b8023182e00241358373072a0104032800118f5003e00387df001a03dc3aa847b000a29940018c0d01be19a48458030801b0034563800f000e1f7c01d92e300261cac0248c0c801f0014532400d803600ea004c41b0a85001600280070fbe1782002cac7007e003c00182c117e2279c05e84612c922f4441a87fd0016000c00387df014214fc3aa87950bf2517420d8c16800700dc60f800501e2001c3ef89e70582000c563801d0a1663dc5d583570011000e00387df05823d445e8800d0eaa133c3cf8c2914ca110c07889e70cda00cc014993d128630344188c17175600ac0018825009609ac5848015314e2d32002cc1f000e1f7c7a88bd1003229940078005004e279a00cc037000e1f7c60f8f5117a2037c6148649003200b46068ac70a2a0084b8680cb0e561ebc4f38b4d06f603ec5d599490089006600387df17e2013456392f10f3e000c01e8b09169a001c3ef80f725e21bbc3cf873f2e1a00ac1358f5100860064a97833b082200944f7404d800e1f7c1b88f5117a202f430289e6806f5ccc60f85d1000e1f7cc7b8036800b00142ab4037800e1f7c563802d25c600ea016cbf1006e20c441280070fbe30340168a65001e279c05e8a1c807f001c3ef8580804300848b0803e803311ec16d933527ee396412a93928013002400c40018002015a025c0010105012608e8018808f0b7400c4045811a006201ac0350031010e1338018808301bc00c403f873e006201ec34b003100ee11580188073548c00c4037a7c60062019d93f003100c6a1f8018805f4ff400c402da7d60062014d4a500310096000949480434b8400c4015a64e0062006c5551e81002e07e8018800f001c5f8800d049a002a006c0010032005456380fd000e2fc41f6844b0bfa3302003c01900420054003800d181a183c10e4021803202fc00a802108ae11f41da89e7158e02f42df8bd0802b006401480250c1600541154029804a00845f840258aaa03c4177854b0c2e029c0168e5b0052009422c8242804b00b493b8c1f08da0092014c5551f86062c014803708b207ea016c0a70a960bbc078802d003a03c40c58bab037212fc678402d8aaa0064000845900aa01bc625400b80163032010c019000e11f40058c0d1caa08aa003c0190aaa002caf58c29000e3034532802117a211cc9da9277046e279c60f81930cd20d141a68b81161200942cd84590bc6305c2be824726722eaa012c2330be5008600c8a65000e30a4010803513cd00862aa801908ba0fac1bf982710e621d460b881f0b5a11640cc8c1e800f30a400c8a65158e4f8c003821c8017006400589e701e20ed401a8bf1001b) (ReplayFast.packedGroup 3 0x97330002093400080050a96064c6068003014e133c3ca801f1852305c04983c4800b2b1c0018001014e065c33580070fbe002c01c883510661ff43fd80050bf2002426787951d1e305a002c6370003001400387df14ca0004563800f181a0034019802f0eaa02842b9400d800a003406f8a64801f0dc400387df060900060018007000a003453287df01ee4bc423d86ef17e200d44f38001001e00240088c17095e005c5e8835b2d2e00ea000c0030b4e0ef400387df04d60e54000804680230034003800514ca037c00185a70fbe0dc400889e725e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37216 : (runProg 6 (evenMask 217) (s37216,get4 s37216 0) p37216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h80 h88 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u39 := (R (R (R (R (R Z5832 u56 56) u60 60) u103 103) u120 120) u124 124)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u61 := (R (R (R (R Z6319 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have good : Claims4 f s37216 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3339,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z613 u80 80),Z5073,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1445,(R (R Z5786 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2273,(R (R Z7707 u40 40) u104 104),Z2273,Z2273⟩⟩,⟨⟨Z175,Z3639,Z175,Z175⟩,⟨Z982,Z5224,Z982,Z982⟩,⟨(R u24 Z1624 24),(R (R Z6858 u40 40) u104 104),(R u24 Z1624 24),(R u24 Z1624 24)⟩,(R Z2458 u16 16)⟩,⟨⟨Z314,Z4733,Z314,Z314⟩,⟨Z1138,Z5388,Z1138,Z1138⟩,⟨Z1859,Z7254,Z1859,Z1859⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨Z503,Z4906,Z503,Z503⟩,⟨Z1337,(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),Z1337,Z1337⟩,⟨Z2159,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z2159,Z2159⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z721 u77 77) u80 80),Z5104,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),(R (R Z7771 u40 40) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z191,Z3715,Z191,Z191⟩,⟨Z999,Z5261,Z999,Z999⟩,⟨Z1749,Z6949,Z1749,Z1749⟩,(R u113 Z2508 113)⟩,⟨⟨(R Z352 u103 103),Z4773,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1158 24),(R (R Z5439 u56 56) u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1917 109),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z539,(R (R Z4949 u60 60) u124 124),Z539,Z539⟩,⟨Z1357,(R (R Z5622 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2186,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),Z2186,Z2186⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z905 u17 17),Z5141,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u29 Z1509 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),(R (R Z7813 u40 40) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z261,Z3763,Z261,Z261⟩,⟨Z1025,(R (R Z5299 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u39 Z1782 39),(R (R Z7081 u16 16) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z4810 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1206 24),Z5479,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1969,(R (R Z7373 u40 40) u104 104),Z1969,Z1969⟩,Z2777⟩,⟨⟨Z559,Z4995,Z559,Z559⟩,⟨Z1391,(R (R Z5676 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2219,Z7498,Z2219,Z2219⟩,(R Z3205 u125 125)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z933 u81 81),(R (R Z5180 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1556 29),Z6803,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2382⟩,⟨⟨Z288,Z3850,Z288,Z288⟩,⟨(R u93 Z1082 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,(R (R Z7191 u16 16) u80 80),Z1822,Z1822⟩,(R u49 Z2589 49)⟩,⟨⟨Z478,Z4852,Z478,Z478⟩,⟨(R u93 Z1292 93),Z5530,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z585,(R (R Z5044 u60 60) u124 124),Z585,Z585⟩,⟨Z1413,Z5732,Z1413,Z1413⟩,⟨Z2241,(R (R Z7605 u40 40) u104 104),Z2241,Z2241⟩,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z617 u80 80),Z5081,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1453,(R (R Z5803 u56 56) u120 120),Z1453,Z1453⟩,⟨Z2281,Z7716,Z2281,Z2281⟩⟩,⟨⟨Z179,Z3656,Z179,Z179⟩,⟨(R Z986 u81 81),Z5236,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6862 u40 40) u104 104),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2467⟩,⟨⟨Z328,Z4739,Z328,Z328⟩,⟨(R Z1142 u88 88),(R (R (R (R Z5412 u56 56) u60 60) u120 120) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1866 u104 104),(R (R Z7266 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R Z2654 u56 56) u60 60)⟩,⟨⟨Z507,Z4911,Z507,Z507⟩,⟨Z1344,Z5592,Z1344,Z1344⟩,⟨Z2170,(R (R Z7450 u16 16) u80 80),Z2170,Z2170⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z5113,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R (R Z7775 u40 40) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z218 u13 13),Z3726,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1003,Z5266,Z1003,Z1003⟩,⟨Z1753,(R (R Z7001 u40 40) u104 104),Z1753,Z1753⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨(R u24 Z359 24),Z4785,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1190,Z5447,Z1190,Z1190⟩,⟨Z1934,(R (R Z7305 u16 16) u80 80),Z1934,Z1934⟩,(R Z2731 u125 125)⟩,⟨⟨Z544,(R (R Z4962 u56 56) u120 120),Z544,Z544⟩,⟨Z1368,(R (R Z5640 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2197,(R (R Z7469 u16 16) u80 80),Z2197,Z2197⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z920,Z5146,Z920,Z920⟩,⟨(R u93 Z1529 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u45 Z2339 45)⟩,⟨⟨Z265,Z3773,Z265,Z265⟩,⟨Z1035,(R (R Z5308 u56 56) u120 120),Z1035,Z1035⟩,⟨Z1799,(R (R Z7120 u40 40) u104 104),Z1799,Z1799⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z447 65),(R (R Z4823 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1213 24),(R (R Z5495 u56 56) u120 120),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z1974 u104 104),Z7391,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2781 u120 120)⟩,⟨⟨Z563,Z5005,Z563,Z563⟩,⟨Z1395,(R (R Z5690 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2224,Z7526,Z2224,Z2224⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨Z955,(R (R Z5190 u60 60) u124 124),Z955,Z955⟩,⟨(R u93 Z1580 93),(R (R Z6810 u40 40) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u45 (R u39 Z2393 39) 45)⟩,⟨⟨Z292,Z3856,Z292,Z292⟩,⟨Z1095,(R (R Z5348 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1832,(R (R Z7195 u16 16) u80 80),Z1832,Z1832⟩,(R u113 Z2603 113)⟩,⟨⟨Z488,Z4859,Z488,Z488⟩,⟨Z1307,(R (R Z5538 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z591 u16 16),(R (R Z5052 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1418,(R (R Z5739 u56 56) u120 120),Z1418,Z1418⟩,⟨Z2247,(R (R Z7610 u40 40) u104 104),Z2247,Z2247⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨Z35,Z3395,Z35,Z35⟩,⟨(R (R Z694 u13 13) u16 16),Z5088,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R Z1462 u124 124),(R (R Z5814 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2291 u124 124),(R (R Z7743 u40 40) u104 104),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z183,Z3675,Z183,Z183⟩,⟨Z991,(R (R Z5243 u56 56) u120 120),Z991,Z991⟩,⟨(R (R Z1657 u80 80) u88 88),Z6914,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R Z2484 u80 80)⟩,⟨⟨Z334,Z4752,Z334,Z334⟩,⟨Z1146,Z5420,Z1146,Z1146⟩,⟨(R Z1870 u104 104),(R (R Z7271 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z511,Z4926,Z511,Z511⟩,⟨Z1348,Z5602,Z1348,Z1348⟩,⟨Z2176,(R (R Z7455 u16 16) u80 80),Z2176,Z2176⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z768,(R (R Z5123 u56 56) u120 120),Z768,Z768⟩,⟨(R u29 Z1501 29),Z6742,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),(R (R Z7798 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1007 24),(R (R Z5274 u60 60) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1758,(R (R Z7015 u40 40) u104 104),Z1758,Z1758⟩,(R u49 Z2526 49)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4795 u56 56) u120 120),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1196 u88 88),Z5452,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1947 u40 40),Z7325,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2751⟩,⟨⟨Z548,(R (R Z4976 u60 60) u124 124),Z548,Z548⟩,⟨Z1381,Z5654,Z1381,Z1381⟩,⟨Z2207,(R (R Z7473 u16 16) u80 80),Z2207,Z2207⟩,(R Z3181 u61 61)⟩⟩,⟨⟨⟨Z113,Z3546,Z113,Z113⟩,⟨Z924,Z5158,Z924,Z924⟩,⟨(R u93 Z1533 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u109 Z2359 109)⟩,⟨⟨Z277,Z3799,Z277,Z277⟩,⟨Z1039,Z5322,Z1039,Z1039⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7146 u40 40) u104 104),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2558 113)⟩,⟨⟨Z460,(R (R Z4834 u56 56) u120 120),Z460,Z460⟩,⟨(R (R u24 Z1226 24) u56 56),(R (R Z5506 u60 60) u124 124),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R Z7402 u16 16) u80 80),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z2785⟩,⟨⟨Z568,Z5014,Z568,Z568⟩,⟨Z1404,(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),Z1404,Z1404⟩,⟨Z2231,Z7558,Z2231,Z2231⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨Z160,Z3614,Z160,Z160⟩,⟨(R Z962 u17 17),Z5201,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1590 93),Z6830,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u127 (R u109 Z2411 109) 127)⟩,⟨⟨Z296,Z3873,Z296,Z296⟩,⟨(R u24 Z1107 24),(R (R Z5360 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1840 u40 40),(R (R Z7201 u16 16) u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u113 Z2613 113)⟩,⟨⟨Z495,(R (R Z4885 u56 56) u120 120),Z495,Z495⟩,⟨Z1322,(R (R Z5548 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2145,(R (R Z7435 u16 16) u80 80),Z2145,Z2145⟩,(R u113 Z2939 113)⟩,⟨⟨Z599,Z5060,Z599,Z599⟩,⟨Z1425,(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),Z1425,Z1425⟩,⟨Z2255,(R (R Z7689 u40 40) u104 104),Z2255,Z2255⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3424,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z715,(R (R Z5099 u60 60) u124 124),Z715,Z715⟩,⟨(R u29 Z1468 29),(R (R Z5848 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),(R (R Z7747 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z187,Z3684,Z187,Z187⟩,⟨(R u24 Z995 24),Z5248,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1725,(R (R Z6939 u16 16) u80 80),Z1725,Z1725⟩,(R u49 Z2490 49)⟩,⟨⟨(R Z348 u103 103),(R (R Z4765 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u24 Z1151 24),Z5429,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7294 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,Z2681⟩,⟨⟨Z522,Z4939,Z522,Z522⟩,⟨Z1353,Z5612,Z1353,Z1353⟩,⟨Z2182,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),Z2182,Z2182⟩,(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z5129,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z6764 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),(R (R Z7805 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z247,Z3759,Z247,Z247⟩,⟨Z1018,(R (R Z5281 u56 56) u120 120),Z1018,Z1018⟩,⟨(R Z1762 u97 97),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2530 49)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4801,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1200,(R (R Z5461 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1957,Z7351,Z1957,Z1957⟩,Z2759⟩,⟨⟨Z555,Z4981,Z555,Z555⟩,⟨Z1385,Z5661,Z1385,Z1385⟩,⟨Z2213,(R (R Z7482 u16 16) u80 80),Z2213,Z2213⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z929,(R (R Z5174 u56 56) u120 120),Z929,Z929⟩,⟨Z1552,Z6793,Z1552,Z1552⟩,(R u109 Z2363 109)⟩,⟨⟨Z284,Z3824,Z284,Z284⟩,⟨(R u29 Z1056 29),Z5328,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7173 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 Z2578 49)⟩,⟨⟨Z471,Z4842,Z471,Z471⟩,⟨(R Z1278 u17 17),Z5521,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2083,(R (R Z7406 u16 16) u80 80),Z2083,Z2083⟩,(R u39 Z2806 39)⟩,⟨⟨Z575,(R (R Z5026 u60 60) u124 124),Z575,Z575⟩,⟨Z1409,(R (R Z5714 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2237,Z7587,Z2237,Z2237⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨Z165,Z3619,Z165,Z165⟩,⟨Z970,Z5211,Z970,Z970⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6848 u40 40) u104 104),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u127 (R u109 Z2424 109) 127)⟩,⟨⟨Z300,Z3877,Z300,Z300⟩,⟨Z1120,(R (R Z5370 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1852,Z7224,Z1852,Z1852⟩,(R u113 Z2617 113)⟩,⟨⟨Z499,(R (R Z4895 u60 60) u124 124),Z499,Z499⟩,⟨Z1329,(R (R Z5568 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2152,(R (R Z7439 u16 16) u80 80),Z2152,Z2152⟩,Z2965⟩,⟨⟨Z606,Z5067,Z606,Z606⟩,⟨Z1440,(R (R Z5776 u60 60) u124 124),Z1440,Z1440⟩,⟨(R Z2267 u60 60),Z7702,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3340,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z614 u80 80),Z5075,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1447,(R (R Z5798 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2275,(R (R Z7708 u40 40) u104 104),Z2275,Z2275⟩⟩,⟨⟨Z176,Z3642,Z176,Z176⟩,⟨(R Z983 u81 81),Z5226,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1629 u16 16),(R (R Z6859 u40 40) u104 104),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R (R Z2459 u16 16) u40 40)⟩,⟨⟨(R u39 Z315 39),Z4734,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1139,(R (R Z5399 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1860,(R (R Z7257 u40 40) u104 104),Z1860,Z1860⟩,(R Z2651 u56 56)⟩,⟨⟨Z504,Z4907,Z504,Z504⟩,⟨Z1341,(R (R Z5582 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2164,(R (R Z7446 u16 16) u80 80),Z2164,Z2164⟩,Z2989⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z722 u77 77),Z5108,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1485 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),(R (R Z7772 u40 40) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z192,Z3716,Z192,Z192⟩,⟨(R u24 Z1000 24),Z5262,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1750,(R (R Z6984 u40 40) u104 104),Z1750,Z1750⟩,(R u113 Z2511 113)⟩,⟨⟨Z353,(R (R Z4780 u56 56) u120 120),Z353,Z353⟩,⟨Z1167,(R (R Z5440 u60 60) u124 124),Z1167,Z1167⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7300 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u113 Z2719 113)⟩,⟨⟨Z541,Z4952,Z541,Z541⟩,⟨Z1358,(R (R Z5635 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2187,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),Z2187,Z2187⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z906 u17 17),Z5142,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1510 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),(R (R Z7814 u40 40) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z262,Z3764,Z262,Z262⟩,⟨Z1029,(R (R Z5300 u60 60) u124 124),Z1029,Z1029⟩,⟨(R u39 Z1783 39),Z7098,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z440 65),Z4811,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1207 24),(R (R Z5490 u56 56) u120 120),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z1971 u104 104),(R (R Z7374 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2778⟩,⟨⟨Z560,(R (R Z4998 u56 56) u120 120),Z560,Z560⟩,⟨Z1392,(R (R Z5677 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2220,Z7500,Z2220,Z2220⟩,(R Z3206 u125 125)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z934 u81 81),Z5181,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1564 29),Z6805,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u45 Z2383 45)⟩,⟨⟨Z289,Z3852,Z289,Z289⟩,⟨(R u93 Z1083 93),Z5340,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1826,(R (R Z7192 u16 16) u80 80),Z1826,Z1826⟩,(R u49 Z2590 49)⟩,⟨⟨Z483,(R (R Z4855 u56 56) u120 120),Z483,Z483⟩,⟨(R u93 Z1293 93),Z5533,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2893⟩,⟨⟨(R Z587 u16 16),(R (R Z5047 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1414,(R (R Z5734 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2242,(R (R Z7607 u40 40) u104 104),Z2242,Z2242⟩,(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3370,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z671,Z5082,Z671,Z671⟩,⟨Z1456,(R (R Z5804 u60 60) u124 124),Z1456,Z1456⟩,⟨Z2283,(R (R Z7733 u40 40) u104 104),Z2283,Z2283⟩⟩,⟨⟨Z180,Z3671,Z180,Z180⟩,⟨(R Z988 u81 81),Z5237,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1654 u88 88),Z6873,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2473⟩,⟨⟨Z329,Z4745,Z329,Z329⟩,⟨(R Z1143 u88 88),(R (R Z5413 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1867 u104 104),(R (R Z7267 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2664⟩,⟨⟨Z508,(R (R Z4917 u56 56) u120 120),Z508,Z508⟩,⟨Z1345,(R (R Z5594 u56 56) u120 120),Z1345,Z1345⟩,⟨Z2171,(R (R Z7452 u16 16) u80 80),Z2171,Z2171⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z5115,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z6723 u40 40) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z7776,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3730,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1004,Z5268,Z1004,Z1004⟩,⟨Z1754,(R (R Z7009 u40 40) u104 104),Z1754,Z1754⟩,Z2522⟩,⟨⟨(R u24 Z365 24),Z4787,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1192,Z5448,Z1192,Z1192⟩,⟨Z1943,(R (R Z7306 u16 16) u80 80),Z1943,Z1943⟩,Z2734⟩,⟨⟨Z545,(R (R Z4963 u60 60) u124 124),Z545,Z545⟩,⟨Z1369,(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),Z1369,Z1369⟩,⟨Z2198,(R (R Z7470 u16 16) u80 80),Z2198,Z2198⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z921,Z5150,Z921,Z921⟩,⟨(R u93 Z1530 93),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u109 Z2356 109)⟩,⟨⟨Z267,Z3774,Z267,Z267⟩,⟨(R Z1036 u88 88),(R (R Z5310 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1800,(R (R Z7129 u40 40) u104 104),Z1800,Z1800⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z452 65),Z4824,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u24 Z1215 24),(R (R Z5496 u60 60) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1975,(R (R Z7398 u16 16) u80 80),Z1975,Z1975⟩,(R Z2782 u120 120)⟩,⟨⟨Z564,Z5006,Z564,Z564⟩,⟨Z1396,Z5691,Z1396,Z1396⟩,⟨Z2225,Z7534,Z2225,Z2225⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨Z146,Z3591,Z146,Z146⟩,⟨(R Z958 u17 17),Z5193,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u93 Z1581 93),Z6812,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u45 Z2395 45)⟩,⟨⟨Z293,Z3861,Z293,Z293⟩,⟨(R u24 Z1096 24),(R (R Z5349 u60 60) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1833,(R (R Z7196 u16 16) u80 80),Z1833,Z1833⟩,(R u113 Z2604 113)⟩,⟨⟨Z489,(R (R Z4865 u60 60) u124 124),Z489,Z489⟩,⟨Z1310,(R (R Z5539 u60 60) u124 124),Z1310,Z1310⟩,⟨(R u109 Z2128 109),(R (R Z7420 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z593,(R (R Z5054 u60 60) u124 124),Z593,Z593⟩,⟨Z1419,(R (R Z5740 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2249,(R (R Z7611 u40 40) u104 104),Z2249,Z2249⟩,(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3399,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z695 u13 13) u16 16),Z5090,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R Z1463 u124 124),(R (R Z5840 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2292 u124 124),(R (R Z7744 u40 40) u104 104),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z184,Z3677,Z184,Z184⟩,⟨Z992,(R (R Z5244 u60 60) u124 124),Z992,Z992⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6932 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R (R Z2485 u80 80) u104 104)⟩,⟨⟨Z340,Z4753,Z340,Z340⟩,⟨(R Z1147 u88 88),Z5426,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1871,Z7284,Z1871,Z1871⟩,(R Z2678 u124 124)⟩,⟨⟨Z512,(R (R Z4933 u56 56) u120 120),Z512,Z512⟩,⟨Z1349,(R (R Z5604 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2177,(R (R Z7456 u16 16) u80 80),Z2177,Z2177⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R Z5124 u60 60) u124 124),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7799 u40 40) u104 104),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1008 24),Z5275,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1759 u97 97),(R (R Z7045 u40 40) u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2527 49)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4796 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1197 u88 88),Z5457,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1948 u40 40),Z7344,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2754⟩,⟨⟨Z550,Z4977,Z550,Z550⟩,⟨Z1382,Z5657,Z1382,Z1382⟩,⟨Z2209,(R (R Z7478 u16 16) u80 80),Z2209,Z2209⟩,(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z926,(R (R Z5161 u56 56) u120 120),Z926,Z926⟩,⟨(R u93 Z1534 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u109 Z2360 109)⟩,⟨⟨Z281,Z3810,Z281,Z281⟩,⟨(R Z1040 u88 88),(R (R Z5323 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7147 u40 40) u104 104),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2574⟩,⟨⟨Z462,(R (R Z4835 u60 60) u124 124),Z462,Z462⟩,⟨(R (R u24 Z1227 24) u56 56),Z5509,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R Z2786 u120 120)⟩,⟨⟨Z569,(R (R Z5017 u56 56) u120 120),Z569,Z569⟩,⟨Z1406,(R (R Z5705 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2232,Z7579,Z2232,Z2232⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨Z161,Z3615,Z161,Z161⟩,⟨Z967,(R (R Z5204 u56 56) u120 120),Z967,Z967⟩,⟨(R u93 Z1591 93),(R (R Z6831 u40 40) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u109 Z2412 109)⟩,⟨⟨Z297,Z3874,Z297,Z297⟩,⟨(R u24 Z1108 24),Z5361,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1846,Z7212,Z1846,Z1846⟩,(R u113 Z2614 113)⟩,⟨⟨Z496,(R (R Z4886 u60 60) u124 124),Z496,Z496⟩,⟨Z1323,(R (R Z5555 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2146,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z2146,Z2146⟩,(R Z2942 u125 125)⟩,⟨⟨Z600,Z5062,Z600,Z600⟩,⟨Z1427,(R (R Z5748 u56 56) u120 120),Z1427,Z1427⟩,⟨Z2257,(R (R Z7697 u40 40) u104 104),Z2257,Z2257⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3432,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z718 u77 77) u80 80),Z5100,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5850 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),Z7760,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z188,Z3688,Z188,Z188⟩,⟨(R u24 Z996 24),(R (R Z5254 u56 56) u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1735 u33 33),(R (R Z6941 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨(R Z349 u103 103),Z4768,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1153 24),Z5431,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7296 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u49 Z2682 49)⟩,⟨⟨Z525,Z4940,Z525,Z525⟩,⟨Z1354,(R (R Z5614 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2183,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z2183,Z2183⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨Z87,Z3489,Z87,Z87⟩,⟨(R Z776 u77 77),Z5132,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1506 29),Z6766,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),(R (R Z7808 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z249,Z3760,Z249,Z249⟩,⟨Z1019,(R (R Z5282 u60 60) u124 124),Z1019,Z1019⟩,⟨(R Z1763 u97 97),(R (R Z7075 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2531 49)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4802,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1202 24),Z5462,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1960,(R (R Z7354 u40 40) u104 104),Z1960,Z1960⟩,Z2768⟩,⟨⟨Z556,(R (R Z4987 u56 56) u120 120),Z556,Z556⟩,⟨Z1388,Z5666,Z1388,Z1388⟩,⟨Z2214,Z7490,Z2214,Z2214⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z930 u81 81),(R (R Z5175 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1553,Z6795,Z1553,Z1553⟩,(R u109 Z2364 109)⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨(R u93 Z1070 93),Z5329,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,(R (R Z7180 u40 40) u104 104),Z1818,Z1818⟩,(R u49 Z2579 49)⟩,⟨⟨Z472,(R (R Z4845 u56 56) u120 120),Z472,Z472⟩,⟨(R u93 Z1281 93),Z5526,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z579,(R (R Z5038 u56 56) u120 120),Z579,Z579⟩,⟨Z1410,(R (R Z5721 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2238,(R (R Z7589 u40 40) u104 104),Z2238,Z2238⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨Z172,Z3620,Z172,Z172⟩,⟨Z971,Z5216,Z971,Z971⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6853,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,Z2435⟩,⟨⟨Z308,Z3878,Z308,Z308⟩,⟨Z1127,(R (R Z5378 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1853,Z7245,Z1853,Z1853⟩,Z2626⟩,⟨⟨Z500,(R (R (R (R Z4898 u56 56) u60 60) u120 120) u124 124),Z500,Z500⟩,⟨Z1330,(R (R Z5569 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2156,(R (R Z7441 u16 16) u80 80),Z2156,Z2156⟩,(R Z2970 u60 60)⟩,⟨⟨Z607,(R (R Z5069 u56 56) u120 120),Z607,Z607⟩,⟨Z1441,(R (R Z5780 u60 60) u124 124),Z1441,Z1441⟩,⟨Z2269,Z7703,Z2269,Z2269⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z615,Z5077,Z615,Z615⟩,⟨Z1450,(R (R Z5799 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2277,(R (R Z7709 u40 40) u104 104),Z2277,Z2277⟩⟩,⟨⟨Z177,Z3644,Z177,Z177⟩,⟨(R Z984 u81 81),(R (R Z5231 u56 56) u120 120),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1639,(R (R Z6860 u40 40) u104 104),Z1639,Z1639⟩,(R (R Z2460 u16 16) u40 40)⟩,⟨⟨(R u39 Z318 39),Z4735,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1140,(R (R Z5400 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1864,Z7258,Z1864,Z1864⟩,(R Z2652 u60 60)⟩,⟨⟨Z505,Z4909,Z505,Z505⟩,⟨Z1342,(R (R Z5584 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2165,(R (R Z7447 u16 16) u80 80),Z2165,Z2165⟩,Z2990⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z724,(R (R Z5111 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1486 93),(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7773 u40 40) u104 104),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨Z193,Z3718,Z193,Z193⟩,⟨(R u24 Z1001 24),(R (R Z5264 u56 56) u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1751,Z6996,Z1751,Z1751⟩,(R u113 Z2512 113)⟩,⟨⟨Z354,(R (R Z4781 u60 60) u124 124),Z354,Z354⟩,⟨Z1186,Z5441,Z1186,Z1186⟩,⟨Z1924,(R (R Z7301 u16 16) u80 80),Z1924,Z1924⟩,(R u113 Z2720 113)⟩,⟨⟨Z542,Z4953,Z542,Z542⟩,⟨Z1359,Z5636,Z1359,Z1359⟩,⟨Z2188,(R (R (R (R Z7467 u16 16) u40 40) u80 80) u104 104),Z2188,Z2188⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z907 u17 17),(R (R Z5144 u56 56) u120 120),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1527 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),(R (R Z7816 u40 40) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z263,Z3765,Z263,Z263⟩,⟨Z1030,Z5301,Z1030,Z1030⟩,⟨Z1785,(R (R Z7099 u40 40) u104 104),Z1785,Z1785⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z441 65),Z4815,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1209 24),(R (R Z5491 u60 60) u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z1972 u104 104),(R (R Z7376 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2779⟩,⟨⟨Z561,(R (R Z4999 u60 60) u124 124),Z561,Z561⟩,⟨Z1393,Z5678,Z1393,Z1393⟩,⟨Z2222,Z7513,Z2222,Z2222⟩,(R Z3207 u125 125)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3582,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),Z936,Z936⟩,⟨(R u29 Z1565 29),Z6807,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u45 (R u39 Z2384 39) 45)⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,⟨(R u93 Z1088 93),Z5341,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1827,(R (R Z7193 u16 16) u80 80),Z1827,Z1827⟩,(R u49 Z2591 49)⟩,⟨⟨Z484,(R (R Z4856 u60 60) u124 124),Z484,Z484⟩,⟨(R u93 Z1299 93),Z5535,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z588 u16 16),(R (R Z5048 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1415,(R (R Z5735 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2243,(R (R Z7608 u40 40) u104 104),Z2243,Z2243⟩,(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3392,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z692 u13 13) u16 16),(R (R Z5084 u56 56) u120 120),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1460,(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),Z1460,Z1460⟩,⟨Z2286,(R (R Z7741 u40 40) u104 104),Z2286,Z2286⟩⟩,⟨⟨Z181,Z3672,Z181,Z181⟩,⟨Z989,Z5238,Z989,Z989⟩,⟨(R Z1655 u80 80),Z6875,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2482 u104 104)⟩,⟨⟨Z331,(R (R Z4747 u56 56) u120 120),Z331,Z331⟩,⟨(R Z1144 u88 88),(R (R Z5415 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1868,(R (R Z7269 u40 40) u104 104),Z1868,Z1868⟩,Z2670⟩,⟨⟨Z509,(R (R Z4918 u60 60) u124 124),Z509,Z509⟩,⟨Z1346,(R (R Z5595 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2174,(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),Z2174,Z2174⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z5116,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z6735,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2318 109),Z7788,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3732,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1005,Z5270,Z1005,Z1005⟩,⟨Z1755,(R (R Z7011 u40 40) u104 104),Z1755,Z1755⟩,(R u49 Z2523 49)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4788,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1193,(R (R Z5450 u56 56) u120 120),Z1193,Z1193⟩,⟨(R Z1945 u40 40),Z7323,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2742⟩,⟨⟨Z546,Z4968,Z546,Z546⟩,⟨Z1370,(R (R Z5648 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2199,(R (R Z7471 u16 16) u80 80),Z2199,Z2199⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3531,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z922,(R (R Z5154 u60 60) u124 124),Z922,Z922⟩,⟨(R u93 Z1531 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2357 109)⟩,⟨⟨Z275,Z3793,Z275,Z275⟩,⟨(R Z1037 u88 88),Z5313,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1801,(R (R Z7137 u40 40) u104 104),Z1801,Z1801⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z455 u77 77),Z4827,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u24 Z1218 24),(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z1976 u104 104),(R (R Z7400 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z2783 u120 120)⟩,⟨⟨Z565,(R (R Z5008 u56 56) u120 120),Z565,Z565⟩,⟨Z1401,(R (R Z5694 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2229,Z7536,Z2229,Z2229⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨Z158,Z3595,Z158,Z158⟩,⟨(R Z959 u17 17),Z5194,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1582 93),Z6815,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u45 (R u39 Z2397 39) 45)⟩,⟨⟨Z294,Z3866,Z294,Z294⟩,⟨(R u24 Z1098 24),Z5352,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1834,(R (R Z7197 u16 16) u80 80),Z1834,Z1834⟩,(R u113 Z2605 113)⟩,⟨⟨Z491,(R (R Z4872 u56 56) u120 120),Z491,Z491⟩,⟨Z1315,Z5540,Z1315,Z1315⟩,⟨(R Z2133 u97 97),(R (R Z7422 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u113 Z2933 113)⟩,⟨⟨Z594,Z5057,Z594,Z594⟩,⟨Z1421,Z5741,Z1421,Z1421⟩,⟨Z2251,Z7622,Z2251,Z2251⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3413,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z696 u13 13),Z5091,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1464 u124 124),(R (R Z5844 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2293 u124 124),(R (R Z7745 u40 40) u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z185,Z3679,Z185,Z185⟩,⟨Z993,Z5245,Z993,Z993⟩,⟨Z1712,(R (R Z6935 u16 16) u80 80),Z1712,Z1712⟩,(R (R Z2486 u80 80) u104 104)⟩,⟨⟨Z343,Z4757,Z343,Z343⟩,⟨Z1148,(R (R Z5427 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7290,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z518,(R (R Z4934 u60 60) u124 124),Z518,Z518⟩,⟨Z1350,(R (R Z5605 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2178,(R (R Z7458 u16 16) u80 80),Z2178,Z2178⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z5125,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z6756 u40 40) u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,(R (R Z7800 u40 40) u104 104),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1009,Z5278,Z1009,Z1009⟩,⟨(R Z1760 u97 97),(R (R Z7060 u40 40) u104 104),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2528 49)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4797,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1198 u88 88),Z5458,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1950 u40 40),(R (R Z7345 u40 40) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R Z2756 u56 56)⟩,⟨⟨Z551,Z4979,Z551,Z551⟩,⟨Z1383,(R (R Z5659 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2210,(R (R Z7480 u16 16) u80 80),Z2210,Z2210⟩,(R Z3183 u61 61)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,(R (R Z5162 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1535 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u109 Z2361 109)⟩,⟨⟨Z282,Z3813,Z282,Z282⟩,⟨(R Z1041 u88 88),(R (R Z5324 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7148 u40 40) u104 104),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u49 Z2576 49)⟩,⟨⟨Z466,Z4836,Z466,Z466⟩,⟨Z1254,(R (R Z5517 u56 56) u120 120),Z1254,Z1254⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z7404 u16 16) u80 80),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,Z2787⟩,⟨⟨Z573,(R (R Z5018 u60 60) u124 124),Z573,Z573⟩,⟨Z1407,Z5712,Z1407,Z1407⟩,⟨Z2235,(R (R Z7580 u40 40) u104 104),Z2235,Z2235⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨Z162,Z3616,Z162,Z162⟩,⟨Z968,(R (R Z5205 u60 60) u124 124),Z968,Z968⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6833,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u127 (R u109 Z2420 109) 127)⟩,⟨⟨Z298,Z3875,Z298,Z298⟩,⟨(R u24 Z1111 24),Z5368,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1847,Z7218,Z1847,Z1847⟩,(R u113 Z2615 113)⟩,⟨⟨Z497,Z4887,Z497,Z497⟩,⟨Z1327,(R (R Z5556 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2150,(R (R Z7437 u16 16) u80 80),Z2150,Z2150⟩,Z2946⟩,⟨⟨Z601,Z5063,Z601,Z601⟩,⟨Z1430,(R (R Z5750 u60 60) u124 124),Z1430,Z1430⟩,⟨Z2260,Z7698,Z2260,Z2260⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3433,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z719 u77 77) u80 80),Z5102,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),(R (R Z7769 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z189,Z3708,Z189,Z189⟩,⟨Z997,(R (R Z5255 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1736 u33 33),(R (R Z6943 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2506 113)⟩,⟨⟨(R Z350 u103 103),Z4769,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 Z1154 24),Z5432,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1905 109),(R (R Z7297 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z531,Z4941,Z531,Z531⟩,⟨Z1355,Z5618,Z1355,Z1355⟩,⟨Z2184,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z2184,Z2184⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨Z88,Z3491,Z88,Z88⟩,⟨Z894,(R (R Z5135 u60 60) u124 124),Z894,Z894⟩,⟨(R u29 Z1507 29),Z6770,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),(R (R Z7809 u40 40) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z255,Z3761,Z255,Z255⟩,⟨Z1023,(R (R Z5294 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1765,(R (R Z7076 u16 16) u80 80),Z1765,Z1765⟩,(R u49 Z2532 49)⟩,⟨⟨Z406,Z4806,Z406,Z406⟩,⟨(R u24 Z1203 24),(R (R Z5477 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1967,(R (R Z7370 u40 40) u104 104),Z1967,Z1967⟩,Z2769⟩,⟨⟨Z557,(R (R Z4988 u60 60) u124 124),Z557,Z557⟩,⟨Z1389,Z5667,Z1389,Z1389⟩,⟨Z2217,Z7492,Z2217,Z2217⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z931 u81 81),Z5176,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1554 29),Z6800,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2365 109)⟩,⟨⟨Z286,Z3842,Z286,Z286⟩,⟨(R u93 Z1076 93),Z5335,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1820,(R (R Z7188 u16 16) u80 80),Z1820,Z1820⟩,(R u49 Z2587 49)⟩,⟨⟨Z475,(R (R Z4846 u60 60) u124 124),Z475,Z475⟩,⟨(R u93 Z1286 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2095 45),(R (R Z7410 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u127 Z2828 127)⟩,⟨⟨Z580,(R (R Z5039 u60 60) u124 124),Z580,Z580⟩,⟨Z1411,(R (R Z5722 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2239,(R (R Z7597 u40 40) u104 104),Z2239,Z2239⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨Z173,Z3633,Z173,Z173⟩,⟨Z979,(R (R Z5218 u56 56) u120 120),Z979,Z979⟩,⟨Z1606,(R (R Z6856 u40 40) u104 104),Z1606,Z1606⟩,(R Z2456 u40 40)⟩,⟨⟨(R u39 Z309 39),Z3879,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1128,(R (R Z5379 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1854,(R (R Z7249 u40 40) u104 104),Z1854,Z1854⟩,Z2628⟩,⟨⟨Z501,(R (R Z4899 u56 56) u120 120),Z501,Z501⟩,⟨Z1335,(R (R Z5573 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2157,(R (R Z7443 u16 16) u80 80),Z2157,Z2157⟩,Z2978⟩,⟨⟨Z611,(R (R Z5070 u60 60) u124 124),Z611,Z611⟩,⟨Z1442,(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),Z1442,Z1442⟩,⟨Z2270,(R (R Z7705 u40 40) u104 104),Z2270,Z2270⟩,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z616 u80 80),Z5079,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1451,Z5800,Z1451,Z1451⟩,⟨Z2279,(R (R Z7711 u40 40) u104 104),Z2279,Z2279⟩⟩,⟨⟨Z178,Z3649,Z178,Z178⟩,⟨(R Z985 u81 81),(R (R Z5232 u60 60) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1645,(R (R Z6861 u40 40) u104 104),Z1645,Z1645⟩,(R (R Z2461 u16 16) u40 40)⟩,⟨⟨(R u39 Z320 39),Z4736,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1141,(R (R Z5404 u56 56) u120 120),Z1141,Z1141⟩,⟨(R Z1865 u104 104),(R (R Z7265 u40 40) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R Z2653 u56 56) u60 60)⟩,⟨⟨Z506,Z4910,Z506,Z506⟩,⟨Z1343,Z5587,Z1343,Z1343⟩,⟨Z2166,(R (R Z7448 u16 16) u80 80),Z2166,Z2166⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z5112 u60 60) u124 124),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5866 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),(R (R Z7774 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1002 24),(R (R Z5265 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1752,Z6998,Z1752,Z1752⟩,(R u113 Z2515 113)⟩,⟨⟨(R u24 Z356 24),Z4784,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1187,Z5443,Z1187,Z1187⟩,⟨Z1931,(R (R Z7302 u16 16) u80 80),Z1931,Z1931⟩,(R u113 Z2726 113)⟩,⟨⟨Z543,Z4954,Z543,Z543⟩,⟨Z1360,(R (R Z5639 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2189,(R (R Z7468 u16 16) u80 80),Z2189,Z2189⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3503,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z908 u17 17),(R (R Z5145 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1528 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),Z7824,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z264,Z3767,Z264,Z264⟩,⟨Z1031,(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),Z1031,Z1031⟩,⟨(R Z1789 u33 33),Z7101,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z4822 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1212 24),Z5492,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z1973 u104 104),Z7382,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2780⟩,⟨⟨Z562,Z5003,Z562,Z562⟩,⟨Z1394,(R (R Z5689 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2223,Z7516,Z2223,Z2223⟩,(R Z3208 u125 125)⟩⟩,⟨⟨⟨Z139,Z3585,Z139,Z139⟩,⟨Z941,(R (R Z5188 u56 56) u120 120),Z941,Z941⟩,⟨(R u29 Z1567 29),Z6809,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u45 Z2386 45)⟩,⟨⟨Z291,Z3855,Z291,Z291⟩,⟨(R Z1091 u81 81),Z5345,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1828,(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),Z1828,Z1828⟩,(R u113 Z2602 113)⟩,⟨⟨Z486,Z4857,Z486,Z486⟩,⟨(R Z1304 u81 81),Z5536,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2121 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z590 u16 16),(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1416,Z5736,Z1416,Z1416⟩,⟨Z2246,(R (R Z7609 u40 40) u104 104),Z2246,Z2246⟩,(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3393,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z693 u13 13) u16 16),(R (R Z5085 u60 60) u124 124),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R Z1461 u124 124),(R (R Z5812 u56 56) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2289 u124 124),(R (R Z7742 u40 40) u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z182,Z3674,Z182,Z182⟩,⟨(R u24 Z990 24),Z5241,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6909 u40 40) u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R (R Z2483 u80 80) u104 104)⟩,⟨⟨Z332,(R (R Z4748 u60 60) u124 124),Z332,Z332⟩,⟨(R Z1145 u88 88),Z5419,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z7270 u40 40) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z510,Z4919,Z510,Z510⟩,⟨Z1347,Z5601,Z1347,Z1347⟩,⟨Z2175,(R (R Z7454 u16 16) u80 80),Z2175,Z2175⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z767,Z5117,Z767,Z767⟩,⟨Z1500,(R (R Z6740 u40 40) u104 104),Z1500,Z1500⟩,⟨(R u109 Z2319 109),(R (R Z7797 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1006 24),Z5271,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1756,(R (R Z7013 u40 40) u104 104),Z1756,Z1756⟩,(R u49 Z2525 49)⟩,⟨⟨Z380,Z4792,Z380,Z380⟩,⟨(R Z1195 u88 88),(R (R Z5451 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1946 u40 40),(R (R Z7324 u40 40) u104 104),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2744⟩,⟨⟨Z547,(R (R Z4975 u56 56) u120 120),Z547,Z547⟩,⟨Z1380,(R (R Z5650 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2204,(R (R Z7472 u16 16) u80 80),Z2204,Z2204⟩,Z3169⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3545,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z923,Z5155,Z923,Z923⟩,⟨(R u93 Z1532 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2358 109)⟩,⟨⟨Z276,Z3794,Z276,Z276⟩,⟨(R Z1038 u88 88),Z5316,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1811,(R (R Z7145 u40 40) u104 104),Z1811,Z1811⟩,(R u113 Z2557 113)⟩,⟨⟨Z459,Z4831,Z459,Z459⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R Z5504 u56 56) u120 120),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u39 Z1996 39),(R (R Z7401 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2784 u120 120)⟩,⟨⟨Z567,(R (R Z5009 u60 60) u124 124),Z567,Z567⟩,⟨Z1402,(R (R Z5695 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2230,Z7551,Z2230,Z2230⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨Z159,Z3613,Z159,Z159⟩,⟨(R Z960 u17 17),Z5197,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6817,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u109 Z2409 109)⟩,⟨⟨Z295,Z3868,Z295,Z295⟩,⟨(R u24 Z1099 24),(R (R Z5359 u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1838,(R (R Z7199 u16 16) u80 80),Z1838,Z1838⟩,(R u113 Z2612 113)⟩,⟨⟨Z492,(R (R Z4873 u60 60) u124 124),Z492,Z492⟩,⟨Z1321,(R (R Z5547 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2136,(R (R Z7434 u16 16) u80 80),Z2136,Z2136⟩,(R u113 Z2934 113)⟩,⟨⟨Z595,Z5058,Z595,Z595⟩,⟨Z1424,(R (R Z5743 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2253,Z7624,Z2253,Z2253⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3417,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z714,(R (R Z5098 u56 56) u120 120),Z714,Z714⟩,⟨(R Z1465 u124 124),(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2294 u124 124),(R (R Z7746 u40 40) u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z186,Z3680,Z186,Z186⟩,⟨(R u24 Z994 24),Z5247,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1723,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),Z1723,Z1723⟩,(R (R Z2487 u80 80) u104 104)⟩,⟨⟨Z347,(R (R Z4764 u56 56) u120 120),Z347,Z347⟩,⟨(R u24 Z1149 24),(R (R Z5428 u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z1880 45),(R (R Z7293 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z519,Z4935,Z519,Z519⟩,⟨Z1352,Z5610,Z1352,Z1352⟩,⟨Z2179,(R (R Z7459 u16 16) u80 80),Z2179,Z2179⟩,(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z5127,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1504 29),Z6761,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),(R (R Z7802 u40 40) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z244 u77 77),Z3758,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1017,Z5279,Z1017,Z1017⟩,⟨(R Z1761 u97 97),Z7061,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2529 49)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4799,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1199 u88 88),(R (R Z5460 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1956,Z7346,Z1956,Z1956⟩,(R Z2757 u56 56)⟩,⟨⟨Z554,Z4980,Z554,Z554⟩,⟨Z1384,(R (R Z5660 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2212,(R (R Z7481 u16 16) u80 80),Z2212,Z2212⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z928,Z5163,Z928,Z928⟩,⟨(R u93 Z1536 93),(R (R Z6792 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u109 Z2362 109)⟩,⟨⟨Z283,Z3823,Z283,Z283⟩,⟨(R u29 Z1044 29),Z5325,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1815 u97 97),(R (R Z7151 u40 40) u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2577 49)⟩,⟨⟨Z470,Z4838,Z470,Z470⟩,⟨(R u29 Z1255 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R Z7405 u16 16) u80 80),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R u39 Z2803 39)⟩,⟨⟨Z574,(R (R Z5025 u56 56) u120 120),Z574,Z574⟩,⟨Z1408,(R (R Z5713 u56 56) u120 120),Z1408,Z1408⟩,⟨Z2236,Z7582,Z2236,Z2236⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨Z164,Z3618,Z164,Z164⟩,⟨Z969,Z5209,Z969,Z969⟩,⟨(R u93 Z1593 93),(R (R Z6840 u40 40) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u109 Z2421 109)⟩,⟨⟨Z299,Z3876,Z299,Z299⟩,⟨Z1114,(R (R Z5369 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1848,(R (R Z7219 u40 40) u104 104),Z1848,Z1848⟩,(R u113 Z2616 113)⟩,⟨⟨Z498,(R (R Z4891 u60 60) u124 124),Z498,Z498⟩,⟨Z1328,Z5557,Z1328,Z1328⟩,⟨Z2151,(R (R Z7438 u16 16) u80 80),Z2151,Z2151⟩,Z2952⟩,⟨⟨Z605,Z5066,Z605,Z605⟩,⟨(R Z1437 u60 60),(R (R Z5771 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2266 u60 60),Z7699,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3434,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z720 u77 77) u80 80),Z5103,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2302 45),(R (R Z7770 u40 40) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z190,Z3710,Z190,Z190⟩,⟨Z998,Z5259,Z998,Z998⟩,⟨(R Z1737 u33 33),(R (R Z6945 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2507 113)⟩,⟨⟨(R Z351 u103 103),Z4771,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u24 Z1155 24),Z5436,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1906 109),(R (R Z7298 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z536,(R (R Z4948 u56 56) u120 120),Z536,Z536⟩,⟨Z1356,(R (R Z5621 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2185,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z2185,Z2185⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z904 u17 17),Z5136,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1508 29),(R (R Z6771 u40 40) u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),(R (R Z7811 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z256,Z3762,Z256,Z256⟩,⟨Z1024,(R (R Z5295 u60 60) u124 124),Z1024,Z1024⟩,⟨(R u39 Z1770 39),(R (R Z7079 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z4809 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1204 24),(R (R Z5478 u60 60) u124 124),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1968,(R (R Z7372 u40 40) u104 104),Z1968,Z1968⟩,Z2770⟩,⟨⟨Z558,Z4991,Z558,Z558⟩,⟨Z1390,(R (R Z5669 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2218,Z7495,Z2218,Z2218⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z932 u81 81),(R (R Z5179 u56 56) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1555 29),Z6801,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2381⟩,⟨⟨Z287,Z3847,Z287,Z287⟩,⟨(R u93 Z1077 93),(R (R Z5336 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,(R (R Z7189 u16 16) u80 80),Z1821,Z1821⟩,(R u49 Z2588 49)⟩,⟨⟨Z477,Z4847,Z477,Z477⟩,⟨(R u93 Z1287 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2096 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u127 Z2831 127)⟩,⟨⟨Z581,(R (R Z5043 u56 56) u120 120),Z581,Z581⟩,⟨Z1412,Z5723,Z1412,Z1412⟩,⟨Z2240,Z7599,Z2240,Z2240⟩,Z3264⟩⟩,⟨⟨⟨Z174,Z3635,Z174,Z174⟩,⟨Z980,(R (R Z5219 u60 60) u124 124),Z980,Z980⟩,⟨(R u24 Z1621 24),(R (R Z6857 u40 40) u104 104),(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨(R u39 Z310 39),Z3881,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1131,(R (R Z5386 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1858,Z7252,Z1858,Z1858⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z502,(R (R Z4901 u60 60) u124 124),Z502,Z502⟩,⟨Z1336,(R (R Z5578 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2158,(R (R Z7444 u16 16) u80 80),Z2158,Z2158⟩,Z2979⟩,⟨⟨(R Z612 u80 80),Z5071,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1444,(R (R Z5784 u56 56) u120 120),Z1444,Z1444⟩,⟨Z2272,(R (R Z7706 u40 40) u104 104),Z2272,Z2272⟩,Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37216 ok37216)
