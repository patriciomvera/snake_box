import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s39424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 1130538757407031332) (lf 57349)) (node (lf 3691307015) (lf 11677319203) (lf 7674737337554715590692) (lf 3691307015)) (node (lf 8486466154191170060422) (lf 774704903049543708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843811) (lf 7822284278442500816950) (lf 843811) (lf 843811))) (node (node (lf 9731907719) (lf 3375425) (lf 138001997561926) (lf 9731907719)) (node (lf 61026049810447) (lf 13423370312) (lf 891820484265033796) (lf 61026049810447)) (node (lf 130306155323589) (lf 95668115193886) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117020816129425608) (lf 954873077803106376) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731956877) (lf 3244397) (lf 747672310840082440) (lf 9731956877)) (node (lf 1107989974220161174) (lf 1144052856904466556) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704470319301) (lf 7822230229749414133804) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434528969722038816768052) (lf 85221278965768) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7896026205551422750854) (lf 136352529252472) (lf 747675609374965774) (lf 7896026205551422750854)) (node (lf 8523358271) (lf 100065222443062) (lf 8523358271) (lf 8523358271)) (node (lf 2056395) (lf 9298023799943902789678) (lf 2056395) (lf 2056395)) (node (lf 66528440164409) (lf 1130537656284774412) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1204359) (lf 3211529) (lf 1130533259983028262) (lf 1204359)) (node (lf 860199) (lf 1135006070465912884) (lf 8781695104366632828964) (lf 860199)) (node (lf 57730333745221) (lf 100066027552796) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 117659958689846) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 1062963869524000848) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1144026463994478659) (lf 8560226107782356140102) (lf 1466419)) (node (lf 61028331806735) (lf 8264961087021922041886) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 139651399532616) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013723795) (lf 3277175) (lf 8560172030501967134728) (lf 12013723795)) (node (lf 499739) (lf 783713206245113886) (lf 499739) (lf 499739)) (node (lf 48934106488855) (lf 9371810775139363586092) (lf 48934106488855) (lf 48934106488855)) (node (lf 134705544077493) (lf 882780302010253320) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478164998020038606860) (lf 10469531676) (lf 140747420925972) (lf 10478164998020038606860)) (node (lf 17114325151) (lf 109960827093064) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 8265096203806836424750) (lf 16980386013) (lf 16980386013)) (node (lf 140754200461544) (lf 936833944174329870) (lf 140754200461544) (lf 140754200461544)))) (node (node (node (lf 10000343173) (lf 3162391) (lf 129752774836280) (lf 10000343173)) (node (lf 7181017131) (lf 1144021519950659638) (lf 140748628885542) (lf 7181017131)) (node (lf 128106595131529) (lf 9298077833243826683932) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 7822338327135587500096) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479126669) (lf 3424597) (lf 17181925464) (lf 112710479126669)) (node (lf 64325255864341) (lf 14227767363) (lf 1153051260938453072) (lf 64325255864341)) (node (lf 114912724066449) (lf 9298059819944828796958) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826438324303) (lf 14362001486) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10537312389) (lf 3473791) (lf 140746615881736) (lf 10537312389)) (node (lf 1466539) (lf 918828891647868972) (lf 1466539) (lf 1466539)) (node (lf 1108007568553853078) (lf 7896161321232462676012) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975031351) (lf 1071941932593037320) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302673) (lf 10940039198) (lf 1153011674626949142) (lf 1302673)) (node (lf 1613893) (lf 117657408553038) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 100067638165556) (lf 6375989279) (lf 6375989279)) (node (lf 9445872513900345000124) (lf 1130533258775068692) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 138001863344196) (lf 2617434119)) (node (lf 130303739125925) (lf 1135012667535679552) (lf 114355115524152) (lf 130303739125925)) (node (lf 13758980235) (lf 9372080982320913285148) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 117660629778496) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794823) (lf 3440993) (lf 1130538762373087342) (lf 43432789794823)) (node (lf 31339772796951) (lf 15033172035) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134419) (lf 9298122870339612098590) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 139652204838996) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856606773254) (lf 100066498052150) (lf 1153029266142167052) (lf 10256632915856606773254)) (node (lf 8389107757) (lf 1116988374764159022) (lf 8389107757) (lf 8389107757)) (node (lf 761939) (lf 9372080991117006307372) (lf 761939) (lf 761939)) (node (lf 140204310323415) (lf 747682759690207244) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368227) (lf 954857684640227372) (lf 9076545771971115532324) (lf 1368227)) (node (lf 8412670170696942895236) (lf 17046831230) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401323098192) (lf 9150503893848021368884) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304359002361) (lf 137999715598372) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 155655) (lf 3227907) (lf 137999849816102) (lf 155655)) (node (lf 127005338427527) (lf 1135002771930857507) (lf 8781541981979301953572) (lf 127005338427527)) (node (lf 48933166964805) (lf 9150359765465805717532) (lf 48933166964805) (lf 48933166964805)) (node (lf 942147) (lf 9298023804341949300790) (lf 942147) (lf 942147))) (node (node (lf 110510650499205) (lf 3547567) (lf 1130533262130511942) (lf 110510650499205)) (node (lf 131403384938639) (lf 1135017065582231619) (lf 1153030369411907652) (lf 131403384938639)) (node (lf 130306960629957) (lf 810734799580200990) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742795) (lf 1117002666804363336) (lf 7315742795) (lf 7315742795))) (node (node (lf 14026940559) (lf 3244399) (lf 1153012773199069192) (lf 14026940559)) (node (lf 35737953558581) (lf 810733704497758236) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 819749695416352812) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 698136016694919176) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220745) (lf 139651064135806) (lf 882783598196326414) (lf 1220745)) (node (lf 4228243487) (lf 1116992772810670134) (lf 4228243487) (lf 4228243487)) (node (lf 6510321749) (lf 7896107279136445759534) (lf 6510321749) (lf 6510321749)) (node (lf 66527500640313) (lf 140747891376140) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335435) (lf 3326217) (lf 1130538757541249062) (lf 1335435)) (node (lf 466981) (lf 900827140072210486) (lf 1153051257985663012) (lf 466981)) (node (lf 48933703852041) (lf 864776895597117468) (lf 48933703852041) (lf 48933703852041)) (node (lf 8929278100447367282850) (lf 136351656640566) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957888517) (lf 3293515) (lf 1130538760359821392) (lf 24740957888517)) (node (lf 92487031301390908245950482) (lf 1335374) (lf 1098987168514900038) (lf 92487031301390908245950482)) (node (lf 61028197523471) (lf 9371765731446508404766) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 1117004865827618892) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 3449251) (lf 891787498916200456) (lf 1220629)) (node (lf 1007679) (lf 900806796556959774) (lf 1007679) (lf 1007679)) (node (lf 65426781003799) (lf 109962706092076) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150688575524852891828) (lf 1130512367248523272) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 103914386137229) (lf 1144021518205829148) (lf 936830092259754004) (lf 103914386137229)) (node (lf 17248559295) (lf 13422952520) (lf 17248559295) (lf 17248559295)) (node (lf 16980353229) (lf 117659421818926) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 1071941932995690510) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 134150821412920) (lf 11074117765)) (node (lf 15772000427) (lf 105558351306816) (lf 1071947978161979430) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 116558702215196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 9298077853035035983936) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3539287) (lf 1130534363923857512) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 1135023667417153620) (lf 9076870070726705397868) (lf 93091568025198314593337364)) (node (lf 1008921229187940496) (lf 954849988058923038) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140203773485231) (lf 16643981390) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295408773) (lf 107214463729699) (lf 1153055654153191432) (lf 14295408773)) (node (lf 2056363) (lf 1116987275252531244) (lf 2056363) (lf 2056363)) (node (lf 66526426882133) (lf 9371900847131911159852) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204444672243) (lf 1107970729612066824) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1286289) (lf 1135014319085289502) (lf 882787996242837526) (lf 1286289)) (node (lf 97926681079912863791333380) (lf 139647641436238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587351) (lf 7822284277342989189172) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529118) (lf 747682760361295894) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10134560903) (lf 3326257) (lf 1130533261996294212) (lf 10134560903)) (node (lf 130304812884109) (lf 918844280247222307) (lf 140751447654456) (lf 130304812884109)) (node (lf 59928820162635) (lf 774706002561171486) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781959) (lf 123158187999296) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387275) (lf 3539297) (lf 675614716802023432) (lf 96216999387275)) (node (lf 65424767508503) (lf 16912769148) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972369429) (lf 138549069316126) (lf 48933972369429) (lf 48933972369429)) (node (lf 16309182643) (lf 9371954913417183887446) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671546515) (lf 112163273441356) (lf 6051198666989325418510) (lf 10671546515)) (node (lf 12953559197) (lf 864790094165835828) (lf 12953559197) (lf 12953559197)) (node (lf 1827037) (lf 819750794927980590) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968363734) (lf 1130511268005314572) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3557138469) (lf 1116987273641295907) (lf 936838887815708708) (lf 3557138469)) (node (lf 56630151012359) (lf 6346391615862070296604) (lf 56630151012359) (lf 56630151012359)) (node (lf 15101305041) (lf 1135006070466002996) (lf 15101305041) (lf 15101305041)) (node (lf 141304358969537) (lf 891802896575283236) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 548883) (lf 3326211) (lf 1130512369261789222) (lf 548883)) (node (lf 1035927981061849222) (lf 900827139937992756) (lf 936838888352776228) (lf 1035927981061849222)) (node (lf 57729796874311) (lf 7084333436405832597532) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925349) (lf 109963377180726) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3260741) (lf 140750777180230) (lf 1006739467)) (node (lf 1071961176664260750) (lf 112161125417036) (lf 1153035866970128452) (lf 1071961176664260750)) (node (lf 8707800064226900869260) (lf 98966650126366) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 116561655005256) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026940553) (lf 3482023) (lf 74772696727560) (lf 14026940553)) (node (lf 66524816023607) (lf 918820095554846748) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098995421161226388) (lf 9297978762848117375020) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028053) (lf 698140414741495816) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 253979) (lf 878301993364799516) (lf 9076861011850404134926) (lf 253979)) (node (lf 12953575599) (lf 918839886764146752) (lf 12953575599) (lf 12953575599)) (node (lf 6241820749) (lf 7822338317239982850094) (lf 6241820749) (lf 6241820749)) (node (lf 136905775554793) (lf 747682759824424974) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 872488965) (lf 3293453) (lf 108862053597240) (lf 872488965)) (node (lf 7046733833) (lf 12214255651) (lf 882796790993584166) (lf 7046733833)) (node (lf 114912455614661) (lf 9150449837458353291292) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852630117) (lf 900825483825446976) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743115) (lf 3457359) (lf 129752774836312) (lf 95117487743115)) (node (lf 12282388627) (lf 138546787237955) (lf 1044949469739286608) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 7896071241543333707806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 9298113888429124780108) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46731190509573) (lf 3391869) (lf 1153030365385375752) (lf 46731190509573)) (node (lf 1548467) (lf 963857191340261406) (lf 1548467) (lf 1548467)) (node (lf 103367511432038939215151126) (lf 112161729380396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827109511283) (lf 85221278679048) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10551960982613777399830) (lf 878300893987373086) (lf 738672806019235862) (lf 10551960982613777399830)) (node (lf 565315) (lf 112159850348620) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 136351119769646) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 747682760227078164) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 17181139000) (lf 13221798021)) (node (lf 3020251173) (lf 963875879145463872) (lf 1153052357631524902) (lf 3020251173)) (node (lf 1663051) (lf 117658213859356) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 12885540928) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046280383705464964) (lf 3342681) (lf 140753058619496) (lf 7527046280383705464964)) (node (lf 134702322458773) (lf 14362894422) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229187940496) (lf 1134993975838097438) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 131407344877742) (lf 117661971955796) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136348821) (lf 94567664025635) (lf 738667308461096972) (lf 117110136348821)) (node (lf 4362575925) (lf 819750799357165614) (lf 4362575925) (lf 4362575925)) (node (lf 66526963769429) (lf 9371909854331165917228) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204444672215) (lf 140746616168456) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1843345) (lf 819749693805658147) (lf 747687701855387684) (lf 1843345)) (node (lf 125907840344261) (lf 1135023663994601556) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 9150449850652492824628) (lf 1843297) (lf 1843297)) (node (lf 141304358887647) (lf 882787998591647766) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 1107993268728021060) (lf 11208351879)) (node (lf 1062952877763674252) (lf 109964249645128) (lf 17180590136) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 9150359766565317345310) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 139650862661696) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3260771) (lf 738665111585325064) (lf 96217938911367)) (node (lf 93696104730989123407855654) (lf 17046986878) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610181) (lf 6715398563727063498796) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415221) (lf 9298276023513268551766) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12282224791) (lf 117657408553027) (lf 7231862345302922264590) (lf 12282224791)) (node (lf 16980091061) (lf 954862086713409588) (lf 16980091061) (lf 16980091061)) (node (lf 1810587) (lf 100067235512366) (lf 1810587) (lf 1810587)) (node (lf 9372063017957162926262) (lf 137998105247756) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 125906229502117) (lf 864786790262095907) (lf 1098968476816965668) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 7822131141761518780444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843877) (lf 123157382692916) (lf 843877) (lf 843877)) (node (lf 141304224555201) (lf 137999715860516) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 137999850078246) (lf 1204357)) (node (lf 2617548809) (lf 1008913530995081268) (lf 1044925280483475492) (lf 2617548809)) (node (lf 57729259986953) (lf 95667980976156) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 12214452278) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3211591) (lf 138002668650576) (lf 9597722763)) (node (lf 4362461229) (lf 1008918479804039244) (lf 140750642413636) (lf 4362461229)) (node (lf 44535523139599) (lf 7084369466302363254814) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941613) (lf 9298122893429356281928) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 3277173) (lf 140746615619592) (lf 3422724115)) (node (lf 8120639541) (lf 1116978479159509020) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587207) (lf 7896071249239915102252) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641074869) (lf 1130494775062216712) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269899) (lf 954870333855924252) (lf 738671706507608084) (lf 1269899)) (node (lf 12819292319) (lf 1116998270368809024) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 963865983540903982) (lf 6241755165) (lf 6241755165)) (node (lf 1153058410315284712) (lf 882790748645785614) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 4630618117) (lf 3326223) (lf 10402594872) (lf 4630618117)) (node (lf 7046897673) (lf 1116999922186387510) (lf 1044926379994841126) (lf 7046897673)) (node (lf 114912455614601) (lf 109961632350236) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 9150485886046581620800) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835723) (lf 3277139) (lf 138005084799064) (lf 112711552835723)) (node (lf 31339638579221) (lf 963886874261880899) (lf 140751447720016) (lf 31339638579221)) (node (lf 53331750412361) (lf 9371810767442782191646) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135037413930401964) (lf 138552156323916) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10537312403) (lf 3359103) (lf 1044909887320686600) (lf 10537312403)) (node (lf 1564851) (lf 1144001176435408926) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951430) (lf 963864884029276204) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975260759) (lf 1044909888595886088) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12819095695) (lf 107212987547678) (lf 738672808166719510) (lf 12819095695)) (node (lf 1614019) (lf 1117004867438575692) (lf 1614019) (lf 1614019)) (node (lf 6510338079) (lf 7084369478396991160372) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719069) (lf 137998642118676) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4764803079) (lf 3440927) (lf 1130512371275055172) (lf 4764803079)) (node (lf 3020201997) (lf 12885450816) (lf 1098986069003108408) (lf 3020201997)) (node (lf 7181295691) (lf 136349911810076) (lf 7181295691) (lf 7181295691)) (node (lf 6912794663) (lf 116561118134336) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3539291) (lf 1130537662727225452) (lf 1171471)) (node (lf 1098977826827436180) (lf 1135024766928781398) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430150867) (lf 9298113863140357341214) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 123159530176596) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327059) (lf 107214061830190) (lf 8560027917512914272268) (lf 30238650327059)) (node (lf 4094074925) (lf 95667175931950) (lf 4094074925) (lf 4094074925)) (node (lf 12691900403601495457864) (lf 138550008840236) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775308983) (lf 698139315498287116) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 319523) (lf 918828892922937388) (lf 747687704002871332) (lf 319523)) (node (lf 117111747289221) (lf 15033565280) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 900818886755680308) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106302) (lf 1062934734277804054) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 140754334285892) (lf 13356032135)) (node (lf 3154468903) (lf 963880277192015907) (lf 140753326932024) (lf 3154468903)) (node (lf 100344237589254090412032012) (lf 783713201815928862) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899593) (lf 918844280381472840) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 783713206245908618) (lf 3228009) (lf 1153011673687425032) (lf 783713206245908618)) (node (lf 135802505322663) (lf 1144050653250650179) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135043605) (lf 9297942734051098345516) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300533) (lf 139653010145376) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14429905047) (lf 1335440) (lf 8560027918612425900046) (lf 14429905047)) (node (lf 1564735) (lf 1144013271063314484) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 7822284274044454305838) (lf 1826971) (lf 1826971)) (node (lf 66528440393817) (lf 1130533258238197772) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1026919682161262724) (lf 918841538044854318) (lf 7674728330355460833316) (lf 1026919682161262724)) (node (lf 127008023044231) (lf 9371657643955939688476) (lf 127008023044231) (lf 127008023044231)) (node (lf 827427) (lf 139650057355316) (lf 827427) (lf 827427)) (node (lf 9482770506747171569856) (lf 1130533259848810532) (lf 9482770506747171569856) (lf 9482770506747171569856)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 140748495216676) (lf 90117)) (node (lf 88859811120685952352403462) (lf 11678277678) (lf 891802892078989348) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 7822194192156302082076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942187) (lf 8265006136212335362102) (lf 942187) (lf 942187))) (node (node (lf 110510650499207) (lf 3408193) (lf 1044943975603830854) (lf 110510650499207)) (node (lf 61026049777679) (lf 1117002666804314179) (lf 8560181070686570725444) (lf 61026049777679)) (node (lf 114912724033677) (lf 9371729702649489375262) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355080093896) (lf 963880277192065096) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 114908697059469) (lf 3309933) (lf 8560036922513145774088) (lf 114908697059469)) (node (lf 1107986125593821334) (lf 711654512695427100) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 117112149942421) (lf 8264952087519248678956) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028083) (lf 108862054031430) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237141) (lf 138548129792035) (lf 1153012773601722382) (lf 1237141)) (node (lf 4228309039) (lf 954863186225037366) (lf 4228309039) (lf 4228309039)) (node (lf 1663131) (lf 9371810776238875213870) (lf 1663131) (lf 1663131)) (node (lf 66528306077785) (lf 1107970729880502284) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1335431) (lf 3227913) (lf 1071947981182058534) (lf 1335431)) (node (lf 3825524745) (lf 1144013269854871604) (lf 9076843009546522525732) (lf 3825524745)) (node (lf 48933166948361) (lf 9150404801462079504412) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 123157516910646) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3457353) (lf 1071971070926241872) (lf 1155085)) (node (lf 3691421747) (lf 1144026468625399884) (lf 1153035867104346182) (lf 3691421747)) (node (lf 61028197556295) (lf 100066161770526) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429720636300764741676) (lf 9372081006510169096264) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14161207443) (lf 3309943) (lf 9076680864566774104072) (lf 14161207443)) (node (lf 1007677) (lf 810734804009386014) (lf 1007677) (lf 1007677)) (node (lf 65426915254295) (lf 7527172396562072010796) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298276040563618513108) (lf 1130511267736879112) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537312397) (lf 13087506460) (lf 7305793440084505690132) (lf 10537312397)) (node (lf 9371810785588483047582) (lf 954873081829687368) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832804045) (lf 116559910174766) (lf 14832804045) (lf 14832804045)) (node (lf 1024123) (lf 1044920335231418382) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074084997) (lf 3211543) (lf 138004547862584) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 918839882200670272) (lf 882796792335859750) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 954848888547295260) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 7896125303430559924288) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 3539285) (lf 1062977065811017832) (lf 112711552868493)) (node (lf 64324987297813) (lf 14228676692) (lf 1108015258624950360) (lf 64324987297813)) (node (lf 123709085556881) (lf 112160789856286) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438324271) (lf 15033172046) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147990677) (lf 3506559) (lf 1153049057083326472) (lf 12147990677)) (node (lf 1466523) (lf 94567664304172) (lf 1466523) (lf 1466523)) (node (lf 9076798001593970114710) (lf 116559775957036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113039213253971786519593046) (lf 1130534357481406472) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1581215) (lf 10603749406) (lf 747680005273993238) (lf 1581215)) (node (lf 46734412161093) (lf 1179726) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 7379562419573154644020) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513899808129212) (lf 1130537656821645332) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 1044942876092203076) (lf 4764917767)) (node (lf 103915460010125) (lf 1135014321366990912) (lf 1044949469739221048) (lf 103915460010125)) (node (lf 15772246155) (lf 6715389548831227346974) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 9150548936441364922432) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863667727) (lf 3473761) (lf 140753863925876) (lf 43433863667727)) (node (lf 34638441930775) (lf 15033983072) (lf 34638441930775) (lf 34638441930775)) (node (lf 8929188018558074372242) (lf 123155906297886) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 9372062998708729348180) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777031044682629126) (lf 107214598701110) (lf 936825694213242892) (lf 10256777031044682629126)) (node (lf 8389107741) (lf 1135002773273673774) (lf 8389107741) (lf 8389107741)) (node (lf 778323) (lf 8264952088618760306734) (lf 778323) (lf 778323)) (node (lf 140204310323383) (lf 1130494775330652172) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1400995) (lf 11543085091) (lf 1153012775078117412) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1135043455203901560) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345490641) (lf 9298077846437966217268) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304359002337) (lf 882795697320525860) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548871) (lf 3260675) (lf 882796796832153638) (lf 548871)) (node (lf 819750800901554310) (lf 819754092724666420) (lf 9002902910864219226148) (lf 819750800901554310)) (node (lf 57729259987013) (lf 9297933718055750565916) (lf 57729259987013) (lf 57729259987013)) (node (lf 548899) (lf 9371810780636921724982) (lf 548899) (lf 548899))) (node (node (lf 13490004101) (lf 3178821) (lf 1130534361642156102) (lf 13490004101)) (node (lf 855780147877691534) (lf 1135017070347386952) (lf 936856480538820676) (lf 855780147877691534)) (node (lf 130305886822541) (lf 7822230222052832739358) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960523) (lf 1135017065582280776) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731940489) (lf 3285391) (lf 882780298319167496) (lf 9731940489)) (node (lf 3825655861) (lf 819740903752515612) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269653364932) (lf 7822239236948668891180) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576181) (lf 1130481580922486792) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10067542152) (lf 878288799225069596) (lf 891790797451083790) (lf 10067542152)) (node (lf 8523341871) (lf 1135007171320184886) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 109962840309806) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466033208) (lf 738668406630473742) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597579) (lf 3178765) (lf 140748629434406) (lf 1597579)) (node (lf 303113) (lf 954863182198366262) (lf 9003083054849314373668) (lf 303113)) (node (lf 57730333745161) (lf 7822284264148849655836) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876069) (lf 138550679928886) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932933) (lf 3391821) (lf 140751448006736) (lf 42333143932933)) (node (lf 12282405043) (lf 1597518) (lf 140750776631366) (lf 12282405043)) (node (lf 100949364644900102929465414) (lf 7527136360068471586846) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590605) (lf 1135019264605536332) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29139004465171) (lf 3187075) (lf 8560181037701221892104) (lf 29139004465171)) (node (lf 1007667) (lf 918821195066474526) (lf 1007667) (lf 1007667)) (node (lf 65426780905495) (lf 9150485875051465343020) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298262528114529304756) (lf 936833943771676680) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8117414155484147122316) (lf 774708756708950046) (lf 1153035863748902932) (lf 8117414155484147122316)) (node (lf 17248559293) (lf 1117002668415320136) (lf 17248559293) (lf 17248559293)) (node (lf 14832738461) (lf 123156980039726) (lf 14832738461) (lf 14832738461)) (node (lf 2056435) (lf 1130534357884059662) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 138005084799032) (lf 13221601413)) (node (lf 11745452171) (lf 954868679756505152) (lf 140748629147686) (lf 11745452171)) (node (lf 1044945627757707400) (lf 9150539909450900865052) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15369543845) (lf 9371864829330008408128) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 3211609) (lf 1130537662458789992) (lf 112711552966797)) (node (lf 99517816152213) (lf 1144030862041055299) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912656949392) (lf 963857187447881758) (lf 114912656949392) (lf 114912656949392)) (node (lf 140203773452463) (lf 16912449614) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295670933) (lf 116561319460899) (lf 6051171644292049518604) (lf 14295670933)) (node (lf 2056347) (lf 1135001673762045996) (lf 2056347) (lf 2056347)) (node (lf 53332287348809) (lf 117659287601196) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775538391) (lf 1107960283379187720) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1581213) (lf 1144021518340046878) (lf 936831191771381782) (lf 1581213)) (node (lf 97926681115941660810297348) (lf 963886878154211412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038111) (lf 7896071253637961613364) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902398014) (lf 1130494776001740822) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208302727) (lf 3195187) (lf 1071964473856475204) (lf 11208302727)) (node (lf 846771849111306380) (lf 918844288233209928) (lf 127550328864824) (lf 846771849111306380)) (node (lf 42336231399437) (lf 7822194193255813709854) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 9371954901322555981888) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387271) (lf 3162467) (lf 738665109437841416) (lf 96216999387271)) (node (lf 65424633258007) (lf 16912449603) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158341) (lf 139648580960286) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 136353804124246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 13087408206) (lf 6051207674188580175886) (lf 12282159251)) (node (lf 16980123837) (lf 900818891184865332) (lf 16980123837) (lf 16980123837)) (node (lf 1810643) (lf 7822239238048180518958) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968363702) (lf 891797947766325260) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3557072901) (lf 1135001672419213347) (lf 90165859516452) (lf 3557072901)) (node (lf 98530627489893313900199942) (lf 6420178592157042720796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17248821469) (lf 116560312827956) (lf 17248821469) (lf 17248821469)) (node (lf 141304358772929) (lf 891802894427799588) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 936839992360697894) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 954862082686738484) (lf 8560226089090658467876) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 7527055294175667142684) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990885) (lf 9150485880549023481910) (lf 1990885) (lf 1990885))) (node (node (lf 5033271307) (lf 3293509) (lf 140750776918086) (lf 5033271307)) (node (lf 1071961176664227982) (lf 112163272900684) (lf 1044942872669519940) (lf 1071961176664227982)) (node (lf 8707854109071898132620) (lf 9150395795362336374814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 9298113886230101524552) (lf 15906726059) (lf 15906726059))) (node (node (lf 936828446616682632) (lf 3178869) (lf 1044909887320424456) (lf 936828446616682632)) (node (lf 8120639543) (lf 85771571281948) (lf 8120639543) (lf 8120639543)) (node (lf 9003002017000365523092) (lf 7527136367765052981292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028021) (lf 738675560167014408) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286299) (lf 900827138327379996) (lf 1153052356020912142) (lf 1286299)) (node (lf 12953575583) (lf 105562780581952) (lf 12953575583) (lf 12953575583)) (node (lf 8389369941) (lf 112161863598126) (lf 8389369941) (lf 8389369941)) (node (lf 141303956300009) (lf 1130494775464869902) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 138001997414456) (lf 2483101701)) (node (lf 466953) (lf 12215148598) (lf 891803990382542886) (lf 466953)) (node (lf 128106595147973) (lf 9298023790048298139676) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 7822320312737077985344) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787531) (lf 3178833) (lf 138004547862616) (lf 112709673787531)) (node (lf 16308953267) (lf 138551552344142) (lf 1071971067906162768) (lf 16308953267)) (node (lf 1712209) (lf 105563719991326) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598604) (lf 117661435084876) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46732801187861) (lf 3416479) (lf 936823495189987336) (lf 46732801187861)) (node (lf 1548459) (lf 10604380190) (lf 1548459) (lf 1548459)) (node (lf 135804116164807) (lf 9150503889449974857772) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511255) (lf 74775045799944) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10551960982613777399822) (lf 864777994370547742) (lf 7231862349700968775702) (lf 10551960982613777399822)) (node (lf 581699) (lf 954875280852942924) (lf 581699) (lf 581699)) (node (lf 6510338135) (lf 138550143057966) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675216444) (lf 85222083723284) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 17180876856) (lf 7231862348606289805445)) (node (lf 3020251149) (lf 1008913531800387648) (lf 1153056755678101542) (lf 3020251149)) (node (lf 5302231115) (lf 9150548916650155622428) (lf 5302231115) (lf 5302231115)) (node (lf 7986864231) (lf 1135012667535769664) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980976582794) (lf 3359067) (lf 1071986464089030764) (lf 7527046286980976582794)) (node (lf 846776247694688404) (lf 1117010363385823299) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728595) (lf 7896161313535881281566) (lf 1728595) (lf 1728595)) (node (lf 139654017663150) (lf 9150548947436481200212) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 117110136283269) (lf 94568939913260) (lf 7305649320498383061004) (lf 117110136283269)) (node (lf 4362575917) (lf 864786795630952494) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769417) (lf 123156845821996) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204444672183) (lf 140754333794312) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1843393) (lf 878307491996762156) (lf 7231871364596804927524) (lf 1843393)) (node (lf 125908377215173) (lf 1144030863249358932) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690018385) (lf 9298023803242437673012) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304358887615) (lf 1130511268676403222) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 1130538759554515012) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 954873077803057187) (lf 140753058463800) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 9297933719155262193694) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121032777) (lf 9298276011418640646208) (lf 8121032777) (lf 8121032777))) (node (node (lf 6420178585566483398790) (lf 3309923) (lf 8560027915313891016712) (lf 6420178585566483398790)) (node (lf 93696104730989123407855638) (lf 17046683715) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 7527055302971760164908) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867093) (lf 9372062999808240975958) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429708439) (lf 117660831580246) (lf 7305649321597894688782) (lf 14429708439)) (node (lf 12684992669) (lf 12080775220) (lf 12684992669) (lf 12684992669)) (node (lf 1827027) (lf 7379562416274619760686) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 1044920335097200652) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 810742502000967812) (lf 900815593925050414) (lf 1107975676205924388) (lf 810742502000967812)) (node (lf 127008023060679) (lf 86871887822876) (lf 127008023060679) (lf 127008023060679)) (node (lf 876645) (lf 9371954894725486215220) (lf 876645) (lf 876645)) (node (lf 141303956119745) (lf 1044925283906158628) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1044926383417786406) (lf 1335429)) (node (lf 7046750245) (lf 12080144436) (lf 1098968476817227812) (lf 7046750245)) (node (lf 48933703852101) (lf 98966515908636) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990887) (lf 116560447045686) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3227975) (lf 1044949473161969744) (lf 13624254603)) (node (lf 532527) (lf 13691805772) (lf 1153049061109858372) (lf 532527)) (node (lf 61028331806791) (lf 7527091324072197799966) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792478797) (lf 123158724870216) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5570207763) (lf 3342709) (lf 7305793433487435923464) (lf 5570207763)) (node (lf 8120705081) (lf 1134992877669023772) (lf 8120705081) (lf 8120705081)) (node (lf 65426915254355) (lf 105564659515436) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664461525) (lf 85221278416904) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286173) (lf 963877533110681628) (lf 7305649324896429572116) (lf 1286173)) (node (lf 17114325175) (lf 1135012668878323776) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 1008901980485697582) (lf 8389369885) (lf 8389369885)) (node (lf 140754200477940) (lf 1130511268139532302) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 4630683653) (lf 3178773) (lf 16845045816) (lf 4630683653)) (node (lf 1400875) (lf 1135007169977540662) (lf 1062940778772758566) (lf 1400875)) (node (lf 128106595147913) (lf 9298059818845317169180) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 9298059838636526469184) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 3293523) (lf 138005219033176) (lf 95117487743109)) (node (lf 64324987412501) (lf 963886881576763476) (lf 9003056057440805912656) (lf 64324987412501)) (node (lf 53331750395977) (lf 900806792127774750) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 139651667968076) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925139) (lf 3383707) (lf 1071931485487562760) (lf 12147925139)) (node (lf 1564843) (lf 819749699845537836) (lf 1564843) (lf 1564843)) (node (lf 999917328870719638) (lf 11543363628) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975260727) (lf 1130531058946473992) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14966579343) (lf 954870333990141982) (lf 8560027923010472411158) (lf 14966579343)) (node (lf 1630403) (lf 1135019265948090444) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 7379517383576880857140) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653533) (lf 1044920335634071572) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1543626759) (lf 3473695) (lf 936856485035114564) (lf 1543626759)) (node (lf 7315234853) (lf 13087801408) (lf 140750642249784) (lf 7315234853)) (node (lf 5302214667) (lf 138548935098396) (lf 5302214667) (lf 5302214667)) (node (lf 16040927463) (lf 9150539929242110165056) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750411) (lf 3318163) (lf 1108015261108060268) (lf 25840603750411)) (node (lf 9002857884217955877012) (lf 1144031961552699459) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 9371900839435329765406) (lf 16309199059) (lf 16309199059)) (node (lf 7852679251) (lf 9371954912317672259668) (lf 7852679251) (lf 7852679251))) (node (node (lf 47830836371475) (lf 98966986424372) (lf 1153011673955860492) (lf 47830836371475)) (node (lf 4094074909) (lf 954858788178526254) (lf 4094074909) (lf 4094074909)) (node (lf 12691900407449987498056) (lf 139649520484396) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204310421719) (lf 1130484879725854732) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 352291) (lf 918841537910636588) (lf 8560036937906308562980) (lf 352291)) (node (lf 8412670172896167502018) (lf 1117015862554853472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348696) (lf 109963242962996) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099733975230) (lf 1130538756467507222) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 936857584546742342) (lf 7305658333200028598407)) (node (lf 3154436111) (lf 963880277192015939) (lf 140753461166136) (lf 3154436111)) (node (lf 130305886871749) (lf 7822203200455068467230) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117020816129425608) (lf 7896125307828606435400) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 783713206245908614) (lf 3309929) (lf 747672308692598792) (lf 783713206245908614)) (node (lf 135801968320663) (lf 1144050657881211000) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632900) (lf 7084360466799689891884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 138555109113976) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145171) (lf 1179715) (lf 8781388847497343172622) (lf 118209782145171)) (node (lf 4362592311) (lf 864791193677463606) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 7896071250339426730030) (lf 1728715) (lf 1728715)) (node (lf 66528440393785) (lf 1071941932861472780) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8412526040113556504708) (lf 95668451000366) (lf 882795692824231972) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 6715389547731715719196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 876647) (lf 9372080995515052818484) (lf 876647) (lf 876647)) (node (lf 1157564759124213952) (lf 1071946881670430756) (lf 1157564759124213952) (lf 1157564759124213952)))))) (node (node (node (node (node (lf 155653) (lf 3195139) (lf 140754334023716) (lf 155653)) (node (lf 100617059360903) (lf 13087653934) (lf 8560181053094384680996) (lf 100617059360903)) (node (lf 1646665) (lf 7895981168451274506268) (lf 1646665) (lf 1646665)) (node (lf 876611) (lf 105565330604086) (lf 876611) (lf 876611))) (node (node (lf 13490004103) (lf 3506497) (lf 1130531063107223622) (lf 13490004103)) (node (lf 96218744414351) (lf 1117002671837872200) (lf 8781541999571487998020) (lf 96218744414351)) (node (lf 130306960662733) (lf 6715425577628246376478) (lf 130306960662733) (lf 130306960662733)) (node (lf 136355080077512) (lf 1008916274136858696) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 9731956873) (lf 3342701) (lf 8707610875103090622472) (lf 9731956873)) (node (lf 1107989974220062870) (lf 774704907478728732) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134705007206597) (lf 98967589650476) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320661) (lf 698134917183275016) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10134659209) (lf 138551552508028) (lf 140747018272782) (lf 10134659209)) (node (lf 4228309023) (lf 963870385479794742) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956932425629850) (lf 7527172397661583638574) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528306077753) (lf 1107962482402443276) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1597575) (lf 3260681) (lf 1130534359494672422) (lf 1597575)) (node (lf 7046897703) (lf 864791188308672547) (lf 1153049058962374692) (lf 7046897703)) (node (lf 57729259970569) (lf 9297978754052024352796) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 9150593966940080570422) (lf 1925283) (lf 1925283))) (node (node (lf 24740957888523) (lf 3162443) (lf 1130534362313244752) (lf 24740957888523)) (node (lf 3557187603) (lf 116561319460942) (lf 1044943972181147718) (lf 3557187603)) (node (lf 43435743043599) (lf 9150404802561591132190) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639757) (lf 963882476215320652) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161436819) (lf 3342711) (lf 1153029265873731592) (lf 14161436819)) (node (lf 516147) (lf 819742003264143390) (lf 516147) (lf 516147)) (node (lf 65426781003847) (lf 900814488709169196) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513076) (lf 891797947497889800) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12684861581) (lf 1116999920441557020) (lf 7674728321559367811092) (lf 12684861581)) (node (lf 1581121) (lf 963880281084444744) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 9298113871936450363438) (lf 16980353237) (lf 16980353237)) (node (lf 1040507) (lf 1130531059349127182) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221568645) (lf 3277079) (lf 130852286480440) (lf 13221568645)) (node (lf 11745468587) (lf 918841539252813888) (lf 936839987864404006) (lf 11745468587)) (node (lf 1044949476249747652) (lf 10469621788) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676901) (lf 112163071557696) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 3359063) (lf 1130533264412213352) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 1117009263874179139) (lf 140753863868504) (lf 93089501971846011145191444)) (node (lf 123709085524113) (lf 9150503881753393463326) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826438094895) (lf 1117015860944044110) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295474325) (lf 3539327) (lf 9076861008551869251592) (lf 14295474325)) (node (lf 2056371) (lf 954857688666898476) (lf 2056371) (lf 2056371)) (node (lf 53332287348821) (lf 9150539918246993887276) (lf 53332287348821) (lf 53332287348821)) (node (lf 113039213253971786519593014) (lf 1098963530357309448) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1843359) (lf 13087522846) (lf 140747555143702) (lf 1843359)) (node (lf 97926681115943860034904130) (lf 136349106503758) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321431) (lf 7527136372163099492404) (lf 15101321431) (lf 15101321431)) (node (lf 9335178535360133824700) (lf 738675561106538518) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 1130531062973005892) (lf 4765048839)) (node (lf 130304812884133) (lf 1144019866924613667) (lf 1098992666072973368) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 7084324430306089467934) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 9298122889031309770816) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961448981879698046982) (lf 3490145) (lf 7305541231908302716936) (lf 9961448981879698046982)) (node (lf 31339772698647) (lf 16643981379) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 9371954882630858309662) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 9372081013107238862932) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044238822162438) (lf 109964250185800) (lf 140746884317196) (lf 10256777044238822162438)) (node (lf 12953559221) (lf 1144009972528431150) (lf 12953559221) (lf 12953559221)) (node (lf 778315) (lf 98967723868206) (lf 778315) (lf 778315)) (node (lf 140204310192311) (lf 85221546852364) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1466531) (lf 11544059948) (lf 882795691481956388) (lf 1466531)) (node (lf 1630279) (lf 1144050654458658936) (lf 1630279) (lf 1630279)) (node (lf 15101321425) (lf 1008905279020580916) (lf 15101321425) (lf 15101321425)) (node (lf 141304359002305) (lf 1130511269615927332) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 1130511269750145062) (lf 548875)) (node (lf 1035927981531652258) (lf 864790088998453300) (lf 9076689887159191650340) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 9371720694350722990108) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 900819986267308086) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490069641) (lf 3195205) (lf 1107994368239648838) (lf 13490069641)) (node (lf 1071961176664260774) (lf 1144024264971190339) (lf 8560226106682844512324) (lf 1071961176664260774)) (node (lf 8707854109071898132676) (lf 7896017198347805163550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 1144024264971239496) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697043081) (lf 3309935) (lf 891787497708126216) (lf 114908697043081)) (node (lf 66524279136309) (lf 864776900026302492) (lf 66524279136309) (lf 66524279136309)) (node (lf 990909030104334484) (lf 100067101294636) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 134706483601589) (lf 698139315229851656) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269787) (lf 783715955829489692) (lf 936826793724870670) (lf 1269787)) (node (lf 8523341855) (lf 1144014370574942262) (lf 8523341855) (lf 8523341855)) (node (lf 8389402717) (lf 9298059828740921819182) (lf 8389402717) (lf 8389402717)) (node (lf 13872496542763149099064) (lf 738675560569667598) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 107762541953080) (lf 7158066364012550996100)) (node (lf 860197) (lf 963870381587324982) (lf 9076897052742051069988) (lf 860197)) (node (lf 99135754527527676485877828) (lf 7896071240443822080028) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315726437) (lf 9372080996614564446262) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 3457357) (lf 127553751547992) (lf 42334217805837)) (node (lf 12148170899) (lf 136352529055822) (lf 1153049061244076102) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 864777995108745246) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 116561923440716) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46731190509587) (lf 3219847) (lf 8707754990291166740488) (lf 46731190509587)) (node (lf 94905178124558540946620442) (lf 86871082909726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 103367511432038939215151174) (lf 918828887218683948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298276040562678857908) (lf 1130517864806744072) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302559) (lf 878296495940796446) (lf 9076861015148939018260) (lf 1302559)) (node (lf 140750441922748) (lf 1135017066924834888) (lf 140750441922748) (lf 140750441922748)) (node (lf 16980353181) (lf 9150593962542034059310) (lf 16980353181) (lf 16980353181)) (node (lf 2056427) (lf 1130537656418992142) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 135250333057080) (lf 11074183301)) (node (lf 15772016811) (lf 954870336271843392) (lf 1153049059096592422) (lf 15772016811)) (node (lf 1044949476249747592) (lf 9298113862040845713436) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1892455) (lf 954868679756595264) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 3277145) (lf 1108013059937321064) (lf 6346382602072256233604)) (node (lf 134702322573477) (lf 1008923977362178134) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329734800) (lf 10603839518) (lf 123159329734800) (lf 123159329734800)) (node (lf 139654017663206) (lf 17046683726) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516339626117) (lf 107212853870620) (lf 6051207673089068548108) (lf 99516339626117)) (node (lf 9224227824150015983770) (lf 1144008873016803372) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 66526963769431) (lf 9150548925446248644652) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775538359) (lf 1130538755527983112) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1843357) (lf 783720904101576748) (lf 1153035863883120662) (lf 1843357)) (node (lf 97926681115943859833552900) (lf 14228258900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114587295) (lf 8265006135112823734324) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544365527102) (lf 85222217941014) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355786375) (lf 3277107) (lf 1130534361507938372) (lf 13355786375)) (node (lf 1062952877763674276) (lf 109956397858851) (lf 130849266401336) (lf 1062952877763674276)) (node (lf 59928551710733) (lf 7895981169550786134046) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 136352327729216) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938927759) (lf 3195235) (lf 7231862342004387381256) (lf 96217938927759)) (node (lf 65424633159703) (lf 16913031292) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 9298275992726942973982) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 138552827412566) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 116557896908867) (lf 6125057700878335901710) (lf 14429642899)) (node (lf 12685058221) (lf 918833289694380084) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 7896026214343152943150) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968232630) (lf 936833944040112140) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88255274414894044026257412) (lf 1144008871808172067) (lf 1044925280483213348) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 6715326497336932417564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248821457) (lf 8265105214304626065460) (lf 17248821457) (lf 17248821457)) (node (lf 141304224751841) (lf 1130512369127571492) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1130517866820010022) (lf 1106053)) (node (lf 319525) (lf 963869282075697204) (lf 9076734923155465437220) (lf 319525)) (node (lf 57730333745223) (lf 783712102304301084) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876163) (lf 112162400469046) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 3342661) (lf 140754334302278) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 954875284275494988) (lf 1071964470836396100) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 9297969747952281223198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 117661166649416) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 3195253) (lf 1062924286098341896) (lf 1204243)) (node (lf 4362543157) (lf 954848892573876252) (lf 4362543157) (lf 4362543157)) (node (lf 1098999269653250196) (lf 864785691690139692) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641205973) (lf 1130493675550572552) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1302683) (lf 918841536836894748) (lf 6051207677487115059220) (lf 1302683)) (node (lf 17114341567) (lf 954868683783176256) (lf 17114341567) (lf 17114341567)) (node (lf 6241820701) (lf 9371864819434403758126) (lf 6241820701) (lf 6241820701)) (node (lf 141303956283625) (lf 85221681070094) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630585349) (lf 3211535) (lf 114359611818040) (lf 4630585349)) (node (lf 860217) (lf 12214362166) (lf 936839987327336486) (lf 860217)) (node (lf 110514274869385) (lf 9371810766343270563868) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 7896107289032050409536) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049483) (lf 3211601) (lf 138004682096728) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 139651063988302) (lf 1098992666073038928) (lf 8929043885775664726162)) (node (lf 44535523156041) (lf 9150449838557864919070) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413930598572) (lf 123158993305676) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10182981046450943836164) (lf 3506557) (lf 8560226073697495678984) (lf 10182981046450943836164)) (node (lf 1548443) (lf 1116979578671136798) (lf 1548443) (lf 1548443)) (node (lf 135804653068487) (lf 9298077842039919706156) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827109511223) (lf 137997836812296) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86441664369572064459407374) (lf 900827138461597726) (lf 7305649325995941199894) (lf 86441664369572064459407374)) (node (lf 614467) (lf 963882480107700300) (lf 614467) (lf 614467)) (node (lf 6510338127) (lf 139649654702126) (lf 6510338127) (lf 6510338127)) (node (lf 14020088513050138345532) (lf 137998641856532) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1105927) (lf 3359007) (lf 17181925432) (lf 1105927)) (node (lf 7315234859) (lf 12885426211) (lf 891820483057057848) (lf 7315234859)) (node (lf 7181279307) (lf 123155772080156) (lf 7181279307) (lf 7181279307)) (node (lf 7449927751) (lf 1144019866924728384) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980775231620) (lf 3391835) (lf 1130534364192292972) (lf 7527046286980775231620)) (node (lf 1098981675319574692) (lf 1117010368419266646) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839167571) (lf 116558836432926) (lf 5839167571) (lf 5839167571)) (node (lf 139654017630382) (lf 9298122900026426048596) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7822230220957683957892) (lf 107213927612460) (lf 7674584201973245181964) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 900815592649981998) (lf 4362575901) (lf 4362575901)) (node (lf 103972048137830297584173128) (lf 9371954890327439704108) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905775440087) (lf 698136016963354636) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1008911880251736208) (lf 900814488306475052) (lf 7305658340891777351716) (lf 1008911880251736208)) (node (lf 117111478853765) (lf 14362476630) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332555800657) (lf 9371810779537410097204) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204310388927) (lf 1130512368188047382) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 140750642962500) (lf 11208417415)) (node (lf 1062952877763625100) (lf 954873077803057219) (lf 1099008059235991608) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 6715398556030482104350) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282196222757368004680) (lf 9372062987713613070400) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 711647915559436422) (lf 3342691) (lf 8707601867903835865096) (lf 711647915559436422)) (node (lf 135801968418983) (lf 17047249022) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610133) (lf 783720898397323308) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867061) (lf 136354475212896) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159239) (lf 123158389719136) (lf 7674584203072756809742) (lf 12282159239)) (node (lf 16980091053) (lf 1116991673299042356) (lf 16980091053) (lf 16980091053)) (node (lf 1827019) (lf 7527136368864564609070) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 1130531059214909452) (lf 2039929) (lf 2039929))) (node (node (lf 1026919682631049378) (lf 900827139535339566) (lf 140748494667812) (lf 1026919682631049378)) (node (lf 118210990497927) (lf 9150296715071022415900) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 136351522422836) (lf 942181) (lf 942181)) (node (lf 1157564759124410592) (lf 1130531060825522212) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1130531060959739942) (lf 1597573)) (node (lf 466983) (lf 13087703092) (lf 1107975676206186532) (lf 466983)) (node (lf 57729796874309) (lf 7084369465202851627036) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 9150539923744552026166) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3260743) (lf 1130531063778312272) (lf 11476787339)) (node (lf 532525) (lf 1117004870861127756) (lf 9076861041537218084932) (lf 532525)) (node (lf 44535523106831) (lf 819741998834958366) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792429645) (lf 136352864600136) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3422740499) (lf 3211639) (lf 7674728314962298044424) (lf 3422740499)) (node (lf 516157) (lf 1144000076923781148) (lf 516157) (lf 516157)) (node (lf 48934106587159) (lf 9150449846254446313516) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664461493) (lf 137997836550152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164980977407000588) (lf 1008913529384468508) (lf 7674584206371291693076) (lf 10478164980977407000588)) (node (lf 12819226783) (lf 1144019868133081152) (lf 12819226783) (lf 12819226783)) (node (lf 15101305045) (lf 11677581358) (lf 15101305045) (lf 15101305045)) (node (lf 136905708437736) (lf 891797947900542990) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 4630814725) (lf 3195157) (lf 127553751547960) (lf 4630814725)) (node (lf 3154485291) (lf 1135014320695902262) (lf 1098969576328593446) (lf 3154485291)) (node (lf 128107132035269) (lf 7822338307344378200092) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 9371846814931498893376) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787525) (lf 3342675) (lf 17181139032) (lf 112709673787525)) (node (lf 31339638464533) (lf 1008922877850550356) (lf 9076843033735778336848) (lf 31339638464533)) (node (lf 1513254010252525640) (lf 109961766567966) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1135037413527748780) (lf 14227767374) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14295408787) (lf 3408255) (lf 1098953083654438920) (lf 14295408787)) (node (lf 1564827) (lf 864785696119324716) (lf 1564827) (lf 1564827)) (node (lf 1108007568553951382) (lf 1116987273641574444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975162455) (lf 1062934733338279944) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8191210140077751713934) (lf 963877533244899358) (lf 9002749780780306956310) (lf 8191210140077751713934)) (node (lf 1663171) (lf 1144026465202847820) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 7896026217641687826484) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345131228) (lf 1130531059751780372) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 1130517868833275972) (lf 2617368583)) (node (lf 7315234829) (lf 1116998268757762112) (lf 1098987168514752568) (lf 7315234829)) (node (lf 99740291179273090748661770) (lf 139648446742556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577798375) (lf 9298113881832055013440) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789794827) (lf 3375457) (lf 1130538762238869612) (lf 43432789794827)) (node (lf 1098981675319459988) (lf 1144031966183538774) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14295916691) (lf 117658348077086) (lf 14295916691) (lf 14295916691)) (node (lf 7986896979) (lf 136353669906516) (lf 7986896979) (lf 7986896979))) (node (node (lf 47830836371463) (lf 107214464483380) (lf 1098955282677432332) (lf 47830836371463)) (node (lf 8389107765) (lf 963865987433283630) (lf 8389107765) (lf 8389107765)) (node (lf 12691900407449987481672) (lf 9298276000423524368428) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 140204310421687) (lf 738675560435449868) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 417827) (lf 94568939372588) (lf 8707610890496253411364) (lf 417827)) (node (lf 7822338331541218279556) (lf 16644178040) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348688) (lf 9150485879449511854132) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099197104318) (lf 747687708499165220) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1122313) (lf 3522875) (lf 1130517868967493702) (lf 1122313)) (node (lf 7449468967) (lf 963880284506996808) (lf 140753863868472) (lf 7449468967)) (node (lf 112713566560397) (lf 7895990176750040891422) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355080093924) (lf 112163608428616) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 783713206178758790) (lf 3178861) (lf 7231871349203642138632) (lf 783713206178758790)) (node (lf 855784546461073558) (lf 1144052852273938467) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762089264516544363790356) (lf 7379508371979579588652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676557187077582389332) (lf 139654620758136) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 118209782210711) (lf 1597584) (lf 9002749776382260445198) (lf 118209782210711)) (node (lf 4362592303) (lf 900819990696493110) (lf 4362592303) (lf 4362592303)) (node (lf 2056403) (lf 105564793733166) (lf 2056403) (lf 2056403)) (node (lf 66528440295513) (lf 1130534357749841932) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1368103) (lf 107214061289518) (lf 8560172045895129923620) (lf 1368103)) (node (lf 963880284776317062) (lf 7084324429206577840156) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 942183) (lf 7379562420672666271798) (lf 942183) (lf 942183)) (node (lf 1157564758855778496) (lf 1098968477287219236) (lf 1157564758855778496) (lf 1157564758855778496)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 91269867438118) (lf 548869)) (node (lf 127005875364007) (lf 1116999921649516590) (lf 8707755005684329529380) (lf 127005875364007)) (node (lf 44535120453701) (lf 94568469331996) (lf 44535120453701) (lf 44535120453701)) (node (lf 876579) (lf 9150449851752004452406) (lf 876579) (lf 876579))) (node (node (lf 9731907717) (lf 3522881) (lf 1062958374113345606) (lf 9731907717)) (node (lf 131403384971431) (lf 1135017065582231587) (lf 9002902928456405270596) (lf 131403384971431)) (node (lf 130306155323533) (lf 7527082316872943042590) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 13422411848) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059465) (lf 3162479) (lf 9002758780282980319240) (lf 114908697059465)) (node (lf 9076653868811560468630) (lf 783712106733486108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 7084369473998944649260) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320629) (lf 1130480481410842632) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237129) (lf 139647641436227) (lf 7305793436785970806798) (lf 1237129)) (node (lf 8523341879) (lf 12214992950) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 900815588220796974) (lf 1810525) (lf 1810525)) (node (lf 66528305946681) (lf 1130538755796418572) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1130537658029604902) (lf 1204363)) (node (lf 7046750217) (lf 864791188510081078) (lf 9076861023945032040484) (lf 7046750217)) (node (lf 57730333810761) (lf 9371765730346996776988) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990851) (lf 9371954895824997842998) (lf 1990851) (lf 1990851))) (node (node (lf 42333143932939) (lf 3244363) (lf 1107999865797787728) (lf 42333143932939)) (node (lf 7717953587) (lf 117660831105102) (lf 1071965570348023878) (lf 7717953587)) (node (lf 61028197556239) (lf 9297978755151535980574) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639725) (lf 13690847308) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7674737322161552801800) (lf 7748434236364146507923)) (node (lf 516123) (lf 864777999537930270) (lf 516123) (lf 516123)) (node (lf 47834326425623) (lf 7896107278036934131756) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618382004) (lf 891787501265010696) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14832345229) (lf 1135014318951071772) (lf 891794095985967124) (lf 14832345229)) (node (lf 1441187619047702584) (lf 1008916277358231624) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832803997) (lf 8265105211006091182126) (lf 14832803997) (lf 14832803997)) (node (lf 2072827) (lf 1062934733740933134) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000375941) (lf 3326231) (lf 138004682096696) (lf 10000375941)) (node (lf 11611234443) (lf 105558351282211) (lf 1153035864956862502) (lf 11611234443)) (node (lf 936859236700815496) (lf 7896161312436369653788) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443547845) (lf 9150503900445091135552) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 3424599) (lf 1071984265065775208) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 1117009268907638868) (lf 9076861061328427384936) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 9298077834343338311710) (lf 123159329734856) (lf 123159329734856)) (node (lf 13503516619794991923246) (lf 1144037459110920270) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12147925125) (lf 107213926793251) (lf 1153051256106614792) (lf 12147925125)) (node (lf 1400987) (lf 11543904300) (lf 1400987) (lf 1400987)) (node (lf 48934106603593) (lf 9298113870836938735660) (lf 48934106603593) (lf 48934106603593)) (node (lf 113038991888536552793096246) (lf 1130537656016338952) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12953313425) (lf 1116999920575774750) (lf 7674728322658879438870) (lf 12953313425)) (node (lf 97926090784102505085681668) (lf 138548129792078) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114603743) (lf 864790089736650804) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 1130493676490096662) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 1062957274601717828) (lf 9597689991)) (node (lf 130303739076749) (lf 1144019866924638272) (lf 1107999865461932088) (lf 130303739076749)) (node (lf 1679437) (lf 7527046288075924013086) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 9371909865326282195008) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593105863866925062) (lf 3514795) (lf 666607517547266056) (lf 9961593105863866925062)) (node (lf 65424767508519) (lf 16644595832) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610195) (lf 136350046027806) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880243) (lf 123159664394326) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546408279781031942) (lf 112159850332227) (lf 9076861010750892507148) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 819754097892048948) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608356753915930) (lf 7084369475098456277038) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805189939383) (lf 882790748511567884) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 13087637548) (lf 891802890870915108) (lf 1351717)) (node (lf 47834058006599) (lf 1144052853481914492) (lf 47834058006599) (lf 47834058006599)) (node (lf 17248821471) (lf 12080234548) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969569) (lf 891802890870751259) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 286739) (lf 3293443) (lf 891803996086911014) (lf 286739)) (node (lf 1035923583015338118) (lf 878307492533633076) (lf 1153030367264423972) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 6715398554930970476572) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892581) (lf 7896107283534492270646) (lf 1892581) (lf 1892581))) (node (node (lf 900799099506311300) (lf 3227973) (lf 1130538759688732742) (lf 900799099506311300)) (node (lf 1071952929991475342) (lf 1144024269602144328) (lf 9002947964452679057476) (lf 1071952929991475342)) (node (lf 8117504253868195217548) (lf 8264952079822667284510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 7896161336625625464904) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026940557) (lf 3342703) (lf 936823494652919816) (lf 14026940557)) (node (lf 4362543159) (lf 900805697045331996) (lf 4362543159) (lf 4362543159)) (node (lf 1098999269653364884) (lf 9150404810258172526636) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028069) (lf 1130484879457419272) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 237595) (lf 878300893853155356) (lf 1153035863346249742) (lf 237595)) (node (lf 12953575607) (lf 900825488254632000) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 918829986730311726) (lf 6510321693) (lf 6510321693)) (node (lf 141303956300021) (lf 738668412469018638) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 1089541) (lf 3244301) (lf 138001863180344) (lf 1089541)) (node (lf 3825508361) (lf 963877534855512118) (lf 1153055656032239652) (lf 3825508361)) (node (lf 99135754527527676485861384) (lf 105563585773596) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 7527172407557188288576) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270128132100) (lf 3359055) (lf 138004279394392) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 138546787237923) (lf 9076861042636729712710) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 7822284265248361283614) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 9150539935839179931724) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465157) (lf 3375485) (lf 9002902895471056437256) (lf 29139004465157)) (node (lf 1564861) (lf 954849992085504030) (lf 1564861) (lf 1564861)) (node (lf 103366625961301253300994070) (lf 7822338316140471222316) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 74772696489992) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 783713199668355102) (lf 6125057705276382412822) (lf 10551960965571011592206)) (node (lf 1597507) (lf 1144024266179592264) (lf 1597507) (lf 1597507)) (node (lf 9298167940976408625308) (lf 9371954891426951331886) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2072701) (lf 1130493676355878932) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221666949) (lf 3473693) (lf 138005219033144) (lf 13221666949)) (node (lf 1417261) (lf 963875879145439267) (lf 9076861025044543668262) (lf 1417261)) (node (lf 1044949476249731208) (lf 9371900838335818137628) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449944167) (lf 963875879145553984) (lf 7449944167) (lf 7449944167))) (node (node (lf 7526974222789667537028) (lf 3293529) (lf 1130538761970434152) (lf 7526974222789667537028)) (node (lf 134702322573461) (lf 14362001475) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329702032) (lf 1116979577060179998) (lf 123159329702032) (lf 123159329702032)) (node (lf 1144045712696983726) (lf 1135043453861691470) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670533) (lf 107212988088350) (lf 6125057699778824273932) (lf 117108525670533)) (node (lf 1548349) (lf 810743600102408238) (lf 1548349) (lf 1548349)) (node (lf 53332287332425) (lf 9298122878036193493036) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204444672231) (lf 140747891343368) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1581201) (lf 878297596391964716) (lf 9076861016248450646038) (lf 1581201)) (node (lf 117111747322053) (lf 1117009265485086804) (lf 117111747322053) (lf 117111747322053)) (node (lf 1144037465621446814) (lf 105565196386356) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304358953199) (lf 137998776074262) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 1130537660042870852) (lf 10134610055)) (node (lf 1062944631225090188) (lf 109956397858883) (lf 134148203937848) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 94568603549726) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 138551351017536) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 3228003) (lf 7674584199774221926408) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 17046683683) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158293) (lf 9372080983420424912926) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 139652339056726) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671546503) (lf 116561319952468) (lf 738668407972724750) (lf 10671546503)) (node (lf 12685058205) (lf 98965710815284) (lf 12685058205) (lf 12685058205)) (node (lf 2056413) (lf 8264961095818015064110) (lf 2056413) (lf 2056413)) (node (lf 9150697582724241866934) (lf 85221547114508) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99517413499013) (lf 819750793317302307) (lf 1062939679261130788) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 7084261378811794538524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564942032) (lf 117659824472116) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224751809) (lf 90170356072484) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 91269867700262) (lf 1138821)) (node (lf 3825524773) (lf 963877534721294388) (lf 1153035864822644772) (lf 3825524773)) (node (lf 48933166964745) (lf 7822203199355556839452) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876131) (lf 1008906378532208694) (lf 1876131) (lf 1876131))) (node (node (lf 5033287691) (lf 3162439) (lf 114359611883600) (lf 5033287691)) (node (lf 385069) (lf 963882483530252364) (lf 1107993268392230980) (lf 385069)) (node (lf 8707854109071898083468) (lf 9371756724247253647390) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 9150548940839411433544) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 3228021) (lf 1098953083654176776) (lf 1543675923)) (node (lf 66524816023605) (lf 10470162460) (lf 66524816023605) (lf 66524816023605)) (node (lf 1761367) (lf 7822284272944942678060) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 747682759421771784) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269907) (lf 107212853329948) (lf 6125057704176870785044) (lf 1269907)) (node (lf 12819292335) (lf 12886081600) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 954858784151945262) (lf 8389369933) (lf 8389369933)) (node (lf 1153058410315284712) (lf 137998239203342) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 138002668585016) (lf 1409392645)) (node (lf 860169) (lf 13087719478) (lf 91265371144230) (lf 860169)) (node (lf 128107132035271) (lf 7527172387765978988572) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 109964048269376) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093899) (lf 3244369) (lf 134148673929304) (lf 112710479093899)) (node (lf 1482805) (lf 963886879429279828) (lf 1107999865461997648) (lf 1482805)) (node (lf 53331750412365) (lf 9298023791147809767454) (lf 53331750412365) (lf 53331750412365)) (node (lf 1067481769849749676) (lf 136353133035596) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182981059645083369476) (lf 3539325) (lf 1153035862943596552) (lf 10182981059645083369476)) (node (lf 2056381) (lf 1134993977180651550) (lf 2056381) (lf 2056381)) (node (lf 135804116066455) (lf 9371864818334892130348) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440148023) (lf 1044920334828765192) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10671546511) (lf 918841536971112478) (lf 7674584207470803320854) (lf 10671546511)) (node (lf 680003) (lf 13691387980) (lf 680003) (lf 680003)) (node (lf 8523620447) (lf 9298276001523035996206) (lf 8523620447) (lf 8523620447)) (node (lf 141304224719085) (lf 1130511268542185492) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 891820488761327684) (lf 1543577607)) (node (lf 59926403964941) (lf 12886237248) (lf 107758045659192) (lf 59926403964941)) (node (lf 5167996939) (lf 9371954881531346681884) (lf 5167996939) (lf 5167996939)) (node (lf 7986798663) (lf 7896161332227578953792) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980976582788) (lf 3490139) (lf 1099008061853302892) (lf 7527046286980976582788)) (node (lf 1098981675319574676) (lf 1135024762163740739) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 102158438002440724053245970) (lf 9150539910550412492830) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 9371909876321398472788) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 95668451541038) (lf 738667310608580620) (lf 1237015)) (node (lf 8389140541) (lf 918829991159496750) (lf 8389140541) (lf 8389140541)) (node (lf 12691792317210438565960) (lf 136350985551916) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905775440055) (lf 1130481581190922252) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 303139) (lf 918828887084204067) (lf 7674593222366639472676) (lf 303139)) (node (lf 125908377247941) (lf 1117010364996714582) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 7527172400960118521908) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106334) (lf 1130531059885998102) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 140750642700356) (lf 13355901063)) (node (lf 1433647) (lf 954873085252239432) (lf 1108015258624950328) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 7084333437505344225310) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 9372081002112122585152) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 783705509597364358) (lf 3211625) (lf 9002749773083725561864) (lf 783705509597364358)) (node (lf 135801968418967) (lf 1135043458626453624) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327672045637) (lf 95669054717996) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305913909) (lf 138553498501216) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642887) (lf 1179683) (lf 738668410120208398) (lf 14429642887)) (node (lf 16980091037) (lf 1135006071808557108) (lf 16980091037) (lf 16980091037)) (node (lf 2056415) (lf 864786791201767470) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 1062934733606715404) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1026915284114751620) (lf 918829992434565166) (lf 7305793448880598712356) (lf 1026915284114751620)) (node (lf 127007083520135) (lf 9297870667660967264284) (lf 127007083520135) (lf 127007083520135)) (node (lf 827459) (lf 138550545711156) (lf 827459) (lf 827459)) (node (lf 1157564759124410560) (lf 1062939682415673380) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 1062940781927301158) (lf 1138823)) (node (lf 319497) (lf 1135006070465789987) (lf 140748494929956) (lf 319497)) (node (lf 44535120437257) (lf 7822239228152575868956) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 9298113876334496874550) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3293511) (lf 1062963871671484496) (lf 13624270987)) (node (lf 167130062766124) (lf 1135019264605519939) (lf 936857580050448454) (lf 167130062766124)) (node (lf 52232238784527) (lf 7822239229252087496734) (lf 52232238784527) (lf 52232238784527)) (node (lf 68726792429613) (lf 138551887888456) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12013707411) (lf 3252619) (lf 882780299661443080) (lf 12013707411)) (node (lf 499763) (lf 774706006990356510) (lf 499763) (lf 499763)) (node (lf 65426915254343) (lf 9298023798844391161900) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664330421) (lf 882790748243132424) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164998020038606868) (lf 10940022812) (lf 738671708655091732) (lf 10478164998020038606868)) (node (lf 17114325167) (lf 918844284810657864) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 7896161322331974303790) (lf 15101305037) (lf 15101305037)) (node (lf 140754200477928) (lf 1130512367651176462) (lf 140754200477928) (lf 140754200477928)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 138004279394360) (lf 9463472261)) (node (lf 3020251147) (lf 1144014369366499382) (lf 1107976775717552166) (lf 3020251147)) (node (lf 114912455598217) (lf 112160655638556) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 918839882334961728) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293082253) (lf 3391829) (lf 17180876888) (lf 95118293082253)) (node (lf 64325255864357) (lf 14227767331) (lf 9076861048134287851600) (lf 64325255864357)) (node (lf 123709085556937) (lf 9150485867354883948574) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 1008923970718318670) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 3441023) (lf 1107960283043397640) (lf 117110136283283)) (node (lf 2056383) (lf 900814493138354220) (lf 2056383) (lf 2056383)) (node (lf 1108003719927611542) (lf 1144008871808450604) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975162423) (lf 1130533257969762312) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1302685) (lf 1008913529518686238) (lf 9076536757075279380502) (lf 1302685)) (node (lf 1728707) (lf 116557896908878) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 8264961099116549947444) (lf 8523604047) (lf 8523604047)) (node (lf 9445872513900345131196) (lf 1062934734143586324) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764852231) (lf 3522847) (lf 107762542116932) (lf 4764852231)) (node (lf 95119232770189) (lf 1135012667535654947) (lf 140750776483896) (lf 95119232770189)) (node (lf 15772262603) (lf 9298275991627431346204) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 9371900858127027437632) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750407) (lf 3408225) (lf 1130537662861443182) (lf 25840603750407)) (node (lf 1499191) (lf 15033720928) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 9150548917749667250206) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 138552693194836) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 100065222246435) (lf 140746884055052) (lf 47832447049751)) (node (lf 4094009373) (lf 11678122030) (lf 4094009373) (lf 4094009373)) (node (lf 778333) (lf 9372062976718496792620) (lf 778333) (lf 778333)) (node (lf 135805995245751) (lf 1130493675819008012) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 107213927071788) (lf 9002758795676143108132) (lf 1351843)) (node (lf 8412634141899923931268) (lf 16912613500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315920) (lf 112162266251316) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9408965512754617893054) (lf 90170355810340) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1188989884648439812) (lf 3350935) (lf 108862053744710) (lf 1188989884648439812)) (node (lf 7449468943) (lf 13422362659) (lf 7674737355146901635140) (lf 7449468943)) (node (lf 130305886871693) (lf 8264925058224903012382) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108541542600) (lf 9371864833728054919240) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 79724190736521) (lf 3195245) (lf 7674593206973476683784) (lf 79724190736521)) (node (lf 1107989974220161190) (lf 1144052852273938499) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762974726248130400632852) (lf 7527082324569524437036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582389300) (lf 139654889193596) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 118209782145159) (lf 136349106503747) (lf 9076536752677232869390) (lf 118209782145159)) (node (lf 4362592287) (lf 918834389206007862) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 9150449847353957941294) (lf 1728667) (lf 1728667)) (node (lf 66528440295481) (lf 1098963530625744908) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691372583) (lf 1008901980485435427) (lf 1153029267752779812) (lf 3691372583)) (node (lf 1035937878814244998) (lf 7527046286976412385308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 843843) (lf 864791189248278582) (lf 843843) (lf 843843)) (node (lf 1157563659344150720) (lf 1130537657895387172) (lf 1157563659344150720) (lf 1157563659344150720)))))))
set_option maxRecDepth 524288 in
private def p39424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fe2a0fc6e30699507617a82f90699506e219867e912f195c44b54199052505e43f8924a82b236c49154138c7219f2a08c1e10421503e410807ea81b227c36388db1219502e11991e8912f01641d9852107de225c44e892b1216207c422807f000a059206ac02701a9502634786b6a80f09f43635405886619eaa01c68f0da1500632d86d0a7e74fcc35953ff9096215a9fec24d06994e8e9d1888c82ab06a40aa53fb806a4fc29fcc3b30cae147c1f753f7809e062a90bc793242d4fd69958898a7e7188439153f1876218d427883ca90c31dac36486288a830eec21a88608a7f14fc2b98540a7df01e49a453ed89b214f29f5c6df0c8e18a29f4c18923394f9e27983ca8da70ee436953e5808e068c9dd53e38cae14ac1f7482791b6209a182c66900da1002181c30306720c129f0c05b0122004a9efc723055e1af241bc91f106d0fee1dd83faa7bb242c42242dd80e60ffa16cc2dd06620b629edc1910f4a16dc1c687cb25aa06c2994c07926514f660b985cb0a794f5e0a285a70a1d4f5621e93d38c7a19ea396c56f0ad20e6c3ed47278ea6141235ec72d0c261c9a35cc6bd0c221ae29e8c6f50dee39729e7c5030b094f3604c80cca7971b7c3238724a5770e5c17e47858f0a4f2c95d92b0a7971e1493152bb8f0e4aea3c2d3cb256a1e1493053cb8f121e0c93253c982a20b5a9e3c09901a14f163d487a70ff11dc62bb834c8edb1db430d8770842719ac10953c387224cfa9e0c0f7048e0264139487d865a222443e53bf85e624fc43ac92910e94ef61368275048e033a9ddc099019d4ee60cc8193019d4ede26d86ea922b24b448a53b5813203d29d9c1e3048e00b29d8c0230c514ebe32c83ed87660fb29d6c3b300ca0fba48cc90b12314eae155834ca75307843338628a74f09ec5ac53a5a74a2ddc3798b70a74b1bd437b8bd0a74724b441053a1912e24ac40f536180424d829cfc245051524c682582bd1f85230649488c090c301141f046e58c521eac372858483db196c33e41d783ae21840f648139262204c46f85da924f0d541d34815902a249a1e4c3b107914e764958896a73715c42c1848ea7330b3439246e18f561b829cbc3b10c5e10741e453958da209141a646e18dc2161204ec245013a03ca9c9c71f0f814e46229858b08f14e3e0b985cb0379035e2e683a10fb9034e069801701ad4e362d183cf091d4e2e3d485c90eca1f6a9c4c1910712038c0d953878e361c2431447c98f4a1ccc3e4538586c21a843da538391ca239c44253818b12153c2eb537f8f4e169438887c4a6fb0e543ee537b8a62231c42c5379831e176c27a819e8f8716a43e153778f4e1f043e186df0c8218a29bac04f07b9201e009880710094dce34a8464a6e31ea43a487db0ae61baa9b7c5dd0f9a4db649c88dca6d70e7c3ef53698c7e19fa282c39b0fb1140628085050b094d9e2e881d4a6cb198410853638c7619f29b0c02701e94d7e159834ca6bb168c24952bd8e321e72933c2ab05fd2336466926124c61df493348cd919a4ac43c092bc919b1e243bf92b6901b20344668558a63f064c98f47df8f521f7a98ac3b903be0144016400988664d52000c00900024c5241ec92d1079241e4958906a6b70d940ea4fa99f563ea42c253598c9601441ef489391b6224a98ac137262a15629abc43726ab197c9a840a1833202829a9c90b11994c7e2c283370355215698f885487fb0eec1fe535187760ffa9a7c6650cda0a329a4c3bb26914d0e9a18854a69b1afc14852df902e216a40ec81d10a922c696f88b0a6971ea410986670cd61f7a9a4c66d07fd4d1e3358210a68b07841095343927623729a0c13d029200b299fc24505214cf62d1850c915f16d42c784ad103a22ba201c3bb08054cee99085dca6730eec3368402a66f07843368212a66b167c25f848ea667223c417c91f105d4cc649d88ae907f242c41f4901923e2402997c6df0e454c5698a883ca65b1e9c3e1532b925a2232994c66d04214c9e46e88c592762312992c84b11bd205e40b88b0903b2074991c8dd0bb94c8696d88dea63f24ec49748c7902a231a988d3111972072c5fc531183864c42430c89311b6218298ec5a909294c6e1b392f4a633156498bc88d262b24b4465531390e224a44265311837e30d23ecc7a90fb14c3e446892d11ed4c360ca819901e94c2e1c0838b1ae54c2637a835d0f654c1e122828c8d0b183c3b546838d06183c34253058c36188436653038c1e18443665301903224d297fc0a30d324bd20a9c15307b2145297ec939125d4bee96d92f186b64bc297cc34105294bde0f181e506994bd61228270a5e71e9c1ba86b10f891b563d186d4a5e31e8c2cd86f50f65221e1bd8886a5df23ac1d352ed9106212e499884a90df24cc43752eb877a0efc2c252e9819207bc13952e782521bb428752e585564b8e122836d06994b860c7859b033d23ae96d8882910f0a8c17946d58b361eca369c64707c103ee36986190da903e607c801f01f5206e40d88869007200c475860ca5bf24444a052dd89b2143a96dc93312614b6644092d79276215296ac94310bb239c42e4939927624e2969c0a304e14b461b6826ca59f24e449d888090a316d42dc8cce9033206442852cd831e163c1aa819e8bc306442dc837f0361177e75b84b71d91157e2f0855f0bbd4b2e34b83470b09) (ReplayFast.packedGroup 6 0x1002485c58f26f12186331886091eb019c9a848f383c24d2a478c7ad259523be1dc945091cf0ee49f548e587664f8a46dc7a3270923663d393928f9316ec3e448d7896e4e420a9c5a302a5067e0c7819e836706440d941a1831e06820cec18f03390f161d883c4878f0ec41e343cd87620f32443c309110d06d60c881b4836306440d841af832206ba101c1d904050fbe1d983ee8f971e943e548d58f464c223d9c7a30f650fae1d983ea87e30ecc1f847b58f461ed23e6c7a50f992226210936490bf222442f48539112214a453c8e7114d21fe47388e4902321fc408486990fe21a241cc87f107120a643f882890f7236c43d486b91b621aa44fc8db113d20c646d8830915b244445648a39222228a438c92910e1229649988a490cf24cc43348ab926622aa454c93b115121ce49d887290f3242c43c480b9216202a469c90b1241117648f845c8487247c12148b7923e22da154c92d055120b6496882c90db24ac436480192562002306c8f50c1922f6479860c917723c430648b991de18322b3c8d90acd22a64698566914f235c2b348a591aa159a26bc8bd09ad21ee45d84d690f322e426b445d914e1172436c8a508b921ae454845c865b21ec196486790f20cb2154c86b0551202e43682a88487219c12140139016004a404c8090025200640080129023204400954558cb2019424e83ec9247017c491430587760c12a10c41728410b761dd82dca76f1eac9db53af80ca4eba9c7c195271d4dce1de93728f871e9c3e153898b824e229bac3b926e94df63d4937ca6d319849b44127832e049a375c7ab0dd51f5e3d487d68fb71ea43ed47dd8f521f72107c1e1041d08360f0820c88cb0ef423241ab832606aa0fdc1df03f507e60ef81f883eb077c0fa41f783be07da105c1e104150f761dc83dc87c70ee41f146978f5a1a5a3e0c7a70f811efe3d387be8f7b1e9c3de44018776100215ac1e50569138e1df84e283e7077c0f941bd832a06f23e2c7a70f891b561b186d487bf0ee41ef43db87720f6a9a3c075268d43be33490eea7170e6c9c540d78f52035a99bc079266d4d661dc9358a5e716a4979545380be01948b6545189060f7aa27c34106760bfaa26c4d90a7105a60b4802ca89720cc44554498be61b1a13ac7fd0e221fea137c26f066609d2a20c7590f3950f621a9350a8774fc498b855c82c3036c0b051e980da4d42108c211046a47a29b2c03b26c950ce3329350a69301b49a453f5a7ea0fb2a15c64328554b961cb92e490cb21fc43248058ad62012a02c6d90a560bb4a0252178cc6485aa0bc5c926d5502e331868f0c5150160b293e98e8e211ea0b8846a7cf23ec33a534783c20bec9a353e1900e22629e7c44f26a14dbe27d88df117f24cc45f5365876218bc9f35329835a075290ac3b32429141e28393ce87970ec41e552178f9e1da2109c07503c20bec10952158a420fba909c0730805480634787cf0d9947e603c9338a36f197c1dd9200a1df0eec03b853708010ffe2d1850e842346dc909865f042210141dd90ef00da0ffa877d1f921dd48469eb81d4a40310141ff51f9a42646dc32f83bb0422101403c83fea3af16dc9b7400f8ca6003a47fc92d11fd46de900921323d250f41089211081247e49098405121318f433f4833925620ca476c91f1211225e12e863308ea50d243bc93b10ee0cb2007c6870e8e2474492892d10fe23b4423860d001e0592422c84512162092108c211112e01e403690efa1de475c11191e8a33b197ca0248978422225c9095175822e13cc01d8136a2ab1b7c3b44897912e01ac8eb821d23d12e9631c94089247195425483ec912f43bc8f4889700ea088c8eb48d18c421b4244bd201236e43bc8f49211112e485490b90ef0446475c3309432912f0ba444b45f5876217d2446c3bb11190846a0590ef24260844467c3bb0cbe223621d83fe90c70784994462b8eb20c0a108d40b21de484c108862a8a2b07849b24211830e0842288c5110ad614522fac4f30076156446588cf125a236c4468923079617d43a348058ad214e2108d201236e2014908852123d211048fc80630eea08448eb82e510c508464029201236e4844290844123f219dc031877503c2084416f8863a7d220d608b84f302ca1564423887f11a120168db9201100a475c8f482e50cb2018c1d992110a420fbc44e890b108a059408b93e8900b19840f08211236e48049088521101e2e948db866103c2084416f8804901f1d6429f480580c60ecc0c4810b020a48448ce915522ea148408b803702ca210c422892d1216201444e93e10c020fba315d213281618ac87740e58cb201940ec83b3012209ec9f08811101e201443f88db125a2284431883507de080c0af80e487c30ee41f0462ba3d250ec31594272881511e1f6944581ce20dc44d543d8cc25102a1dd43b2879510e32e867ca87747a4a1d9441843a475aa1fc341051550ee900806307660784330943b042247e416f92110a4250e49f4543d830e46daa1dc66127a711049e95439807613cc08b83cb02ca2106445892b108150de1748746a8570ee4025942aa82b227ca0a8746a86b1a1c35154338cfa1a0c31e8446a863045c0b2542f836e03d2a16c61d0c3e00b2a15c48b07bd501631e9404a853068c02380ce837706ec07a54278cc219f2a12c6cd28471d24314542180b2)) (q (ReplayFast.packedGroup 6 0x586537852114e504d60b0806b026a0b8c99c917285c704d40b082e3080a45dc2ad917b0caa061c8b580630a42127c44e93dd00d606248b4916f28620b7c17494110cd645fa2add177076601ac202866728220b7c0c4818722d245ac031852128624f7444e849f0be21944a1c9179088245c224fc06324290bee3818628850f1e042fa42698db24fc43a388d31121069646e85da826b0b8c0468211026a12745e14135830e0624171808d02c20bec03586612822083c220843b0ce210141088a7923ee466c8f391b500b62f0c24c849f232a0a1c7448e8522a6045c7f68feb1fce3fa416f88350ab61474a0e834f034a04d4233846f01a609a49034135807613cc1e3855d1122175441f8567026a214c0d04e8980b625dc7444e858f0e3a148be4e7b812211c473d514d807211c48a651b38bb6456645288dea29b12f445a88b326564e749c942fba29a017c108849d02c201ac1718405236648648dc810b22b202448de92210cce083ca08827701ce20dc44d83eb27f2148491182fb237546f602f892304fe51128dcd1b3243208448a6849d178214840c391baa36745348d98211093a0b8c0468bc10a42061ca2b51b3846a47aa8d8c2ab05a546be335820ea33f0acc9db514da29a4d2a8cbc24d0c5117ce2f984bca32b4ce4904517d8eea1e1c3c09363245945b628483e2a29b058403593388be7193c45988b7120e23e436385f30ce93e3e2ad91b494f3480c21d921894db4c3c33a416182c245b410e916e90cb18cc048803904ba02bc99983c884074c0c0f6416185c60844046818722fa127453681611f1e47620b0c2e3080a061c8be8211093a29b41d981890ba61104046865928aa080c44c889d11424cac9ee935310ca0584290919514f245328cac21d233145f617185d3087647528abc65b2825080e10e91e482c301740ec8187031247ac8dc919f05ca045c01d820302c2201a53cc7751782148453791950cba29e433e4e85a4163a14907514d89e615622aec55d262e0f1a8a5c62d0ce93e3e2908bc09d1300ec04884711d113e2e45488489d130ec408b84f31002222c1e34e858dbe1e3c90b4e7b81ce512c1e34e0f80724e126ccc63507950c1618280e69ad3011431e83de94f318f431d91b3237a00ec9f84a6da36208748d742e394da0b8c0858ba894e714ac90e4a6fa372147c8df4a6d85c600fc085921b125a516a49dcd9902be35a2496c06b011d248632e879122a918065c3815f17a9174e49d91ed044247422abc5f107910c1641b880885c70b8c0c382110aae0c148a5917122d645dc2388a6f22e6148473d818922d213cc4888e8e860b08441718557030e0c149cb81890c02016c2e9920323f6455c8cf83b3093a00e40488471022e29b22e9c05b0422174c8fb915323360ec401c809108e2045c27983c7111620045348a731223168c484c50d0af6123a300d1b5093a3a0c5d08e8903a23a12182c21105c6155c0c3830512121804901849d2611180602d81890ba647dc90291532336479c1d88039270a18bc3c48091022e222c995880111ee180433a4909a29a46ec8da91b30ca2127402f803927ea4e122e9c49d0a423a0a2adc5210a464832182c21105c6155c0c3806d060a247c0c483030ab6174c90c91d9044a47aa2e9c05b0ba6488c8ed82ed28c5174e48491e5233247cc8e883b10c5e0bb42e94909844a474c8cb91e1076218bc17485d38a4650e22add1bb236208948d74557925a01b448891fd23f6107490c42e3830e24248b5914b124208448bb82e322f24e5c8b985211d06519496542e3a2d63e2c7c7804514de45cc1d980630a42194453c83ef113222749ee93530aae174c2ea818922d245bc08b803728621e240b1880705c6156404981b309d2217c2b345578ab6155c3c184e522f929be8b5806d060a247c8bf916d05da148c1818e0e921351844908187042229bc24e8e83174207447428e890a4214ac90e865d12113a268dc851f0a9a46fc8e087931d1129bea30863d272e01141ef818908ce24840c38211236a454c8cd805b0122045c01b8a6f2412519632d8908a8c7148c7074a6f94de29b65368807116a12f2a30d21b1242061c1089309093a4d2a984ce8326965184290930923d551868dd9457846a46c29f1c091100d4826250849d24114f4e28486d2a43701b41fe49218422248490d939722e6103c8bb539780da244290dd46100d601b404089210c7a061ca2f82110312486c9cb865d0f224f4a9cbd45706064f8c9cb920924064834250852317814e5e207849d23b24e5c5c05461924251843308908a8c32484488945aa8bf196c33f545ba8b60842a2ec65d0cfd516ea2b91d5081e08748ec54598b9a06f290dd45705b2516c207849d233e516490d545ba336482490584a128b30b045b75457a3ce103c8f553e3a372103c8da492184224f8c0368920a8a3118405053eb9fd23fb42c253e384220ff4490539785ca0b9c8df5393879217c41f651d5a3aa08748f3534ba696479a8fec427083647f29c8c46709794e162389396a6f31e8436f879ea6cb190c1ef534b846a4812984c235243145f61f0864722f94b2e24e849b22f5248649092030822486249dc235043a476a499c667041d24b64969203080e47ea496c41b081e47da495c30f1c2124a641f80129243109c2079204923f19b420049118cbe) (q (ReplayFast.packedGroup 6 0x14f2a5fc7ad297b1a542c254bb8b6e1e940c7858f114952e626c850ca96f0ee41de848ca96b1c2c38e8628a96716dc93b936d0bb552c630d860f0e5152be22784470cbe100a93bc38724ed52b699285dca957191c8ca83e12953031c0d545758af615d429e54a7836652969a185daa94716dc2dc8cb887270e4c1d087fca943133c248549f86ee1f02a3fc5ad28fd4f7e9ef82d2a91f050c16c4e13873e0a4e3a885c90fb50a3e149833b051d37763b2948e9b77384c6ee83111b75384e18b83091c2552760a2850ca89f513c14645318e6614c2a4dc5c70fce52661cf87dca92f4b6c96354898b425222a4ac66b0419524e2c688d4a9231384093548f82f20c02a46c38d0b861f32a45c64503ed4e4e0949392a9131fc4996425184a20b12a43c6e723f94d3606c934ca90b1d4c3ed548385460c3416354818b1215442eb41f583ea192432287c4a4ef16dc93b547f86ee4cb246dc59711b514c626a85490a6151f63f6947b8e261f02a3cc2052575506e2dd941aa8ef1bb436a547587021f2aa39c35d0df61ecaa22c5a106ea171c3f1839b265a1f6c3ee86a7288902c605d80b0a8e309141cf8290a8df0b8c18140b1816200b2a36c2ab05ad51ae2ba8492a8d3190c1f054678e5e055c181529d8b864a72a32c50f0af6124aa31c3750fda16843e0546188a611daa2dc14b0a1d06d61c285bd02be1cdc0da82f328af21d442c54558c8e0f7aa25c667041951163319376a87324e43e6542f89ba049a461c8531185506e39987caa7eb170407181b4a7c309ac9e9c64503f14f361b1859b0d321ed29d0c14305ad4e5e26c853aa7271bb416b539180e200b29c2c93510fe175a96fc0c304e112be96f84aea6e715342af5363871a1f2c9a5d2d503654d2633483fa916316fc22988b0a68b028c34c8270a6671b143e65319927a4b6c46a48b18f9a22c42575317868209b2987c4d90a154c2619d826ca593164c37987b2a58f1bcc36a52c3a5fa1eca95fc8a712854abe3a087caa53b0e1c93bc7350f95493e33491e8a45b19240fa522788ca1612911c50b2443013c9b2521d8c421aca90cc1570e5e0c0290bcc6f015a2fca90ac63f03e9483669d8ea7015a31121e5c4f300764c641e5520b8c7e482602181f6a40f10ec9cb52058c7a506a8f9c63b23e547f608f82b48ab701c42ad51f38cb61e5433e51e78b8e1f6a8f0c0732865366627c8d9885c701c417148d18c3623428edc04903ed46d632591b4a3ab1b8c15a4155808e05528e7c64b00a229ca8e0c04d0c920b440fc51bf8c9601441f151bb81364dca8dcc6210c221ca28dac05107c146b621888eea2ff01bc8bf519b8c7a10f44775195809e4f4a477c04b11dd464608480f4a2ff0424a17516f8c7a45ba8bec1a302024f328bdc63b0f2a19ea8b8c65f22e145e60a582d6a2ef117c34b517385560c028b8c43705b945be21983dea2d719b410751698caa0164018849b22cf454c1f65145905201fa072d27701ca08cc8a25153a74201fa8a6c82b015d437632481f89fcf0aac1cb83009d1315a429e4bdb8c1e4d42072c0e517b53a161b692f481cb20d407245d58186124224bc14b25b90fc60b6812681cb2f6c7f385d5255e3a14913804301ca4b0c86e90db0c7e07e41b69153249e196403284970812103c94e92bf26b2041c08684c32322459c97a867f04f6024432d92c90952039c6cd88370a96226c1f8449781ca3a2407284971d0a489c31f85d5255e0394085914ca2a7010c0358a78a29b12748b38091237a517c9644fe78baa4abc74292270086039496181050222042c8c892bf22ce017c207849d1fce4b1c7f6c63f03ed3f9e32883ed229a226c94e88b727224d622eac0e5092e175407280831d0a489c02190dd21b612cc2228a791fcd3a2608291908bab11045ed449782224afa142c4f3079503960c380e522ce00fc74492af00da0a14963843b011d0a1674492af00da0a1428b84972672493a142c2850442493a142ce89255e473c142919100b64b0c7f68405086a4a741d8862f10c60b7ca1c85d49fdb3a249a492ae9d130a140729167007e4b0c1f2853f1fda3a24496924e9fdb10148e785212322016c7f692c70ca20fbc44c932b22a64afc21f929d111217528a9d1cf0a422f048c84feda39e14848c88443257e2f0624e8bc0850b0a147f3d24f1d13087493b428580ce03948b3803f0132078414292af077619b4431802d041e0e5c469c2b106010a1603382e3259203948b3803f011e101404c91cf2586437486d80630a4219541f788992656234c963844114f2198494e9227041e18dc01e83c9050a119c06893bb06e609b25dac521081e0fba072c0e523222ed4033808f0086489c742c22924ed2ed60518bb5255e10d421c929d257e12442388bb6976b4b0c8e783e50a4214fc5da8bdb91a64b1a5dac0a30882110c94e92bf092211c45da48d3846a49da072c8d3239e06248d68117006e49dc042808b080a437486d8229244e08d4963843b14f24abc072924e94f3198431f8a73a822083c0fc92e503ed29be32581f892670cec13848d3a4ee08a49138043011e01ac10e924e919f192c0fb483580da233a406c49f0a421d1e406889c8beb045c048803707664f8424f45d5831246b224bc22524ed1246248856d092d15765eb8bdb0a8a2f3a2adc2890cce4d12171c2891265) (ReplayFast.packedGroup 6 0x421c6928f591eff10248584f5982222cfa692d087213e101c24e8d2491eb024c19a834704e226ac14f906719e63cf402193f90ae2160c24a8f7711ea50cc0448439168211c484f48f5812626ac6798f3d00863fdc1a3833d042a08b480f90c30cc2083c21d88f5052133ce04984ca93bf08dc86144cb8466410214fc051008a3fdc1158f3c812726ac19a834704e2160c2b88093053e277c12e8f59008a125426580891efe33cca6894e116815346221822d20c53dfe12e84751681132e2b880450b0612544ef804504ba132ca7094e4899704442654f59866a0d1c13889ab01260a7c4ef8f5908ea53427acc29f012626ac19a834704e2277c7ac94331e4a3cc412e8f7f29a13e2604880ae9eff160c2b883c1081212546914f599356024c14f8335068e09c44ef8f590b0615c47c483c108ea12547bf4f8999e63c7c21e822d1e6d3dfe20289ab01260a7c19a834704e2277c7ac825d29aa3c240c68f7e9eb3097419a834704e2160c2b88f589eff064c5ff8335068633cc78f81e7009e3c341ea8d2f02660b4c67f4f5989263cac2398d3093bf160c2b88f05008a010c020849527f23d741168f7313be3dfca708f591ece15c42bf8f6f0a1a13cc6974f7f8cb6110c8bd8f8893bf3d647ae8f67066a15c41a1857f1efe0b6c28994d2853f0a7c4e7c2331ec924160cc819501fa0a2410f8f60853f024c4d58335068e09c414f8905139e277c11b8fa329be0a2410f901a93bf08dc4ef906300a23c0e1158ff293bf10340c649cf939e08dc84149cf8b0615c43329351080a10c424a89cf29aa0974a758f98939f06344e74905853e24142398237213524162c1857109260cd41a3827111e30974698429f84560a7a434c86920f610a483f48698826105c84b486583262ffc2b8857f29cd0a7e14f86d78466087c803429f8466024c0cb819905c63f7c98a9369080a3e54816818d88ea2192049c29f04663d9482285710b0626ac2bc857f11e20d1c19e89df051a0a7c1158237046653a424a8291005e006c00e833504e2097436b94ed012611d4a70917120ad024e330902d04ba0654633819317fe0634319889712062414418889310d20f341e48093080a4d4478154eda0c653ae23a8d308daf1b5c8318633112e11d420689d79206224c1e446d78caa0ecc12e86870cc23f7c816863f0c66225c23a862911fa275c36b8802a9d301447ef429f935653a414f83c129a333cc780c2291e350a7ea748f0504ba3c0419a834704e226ac19e89df052253440178583031a064c2b88195092a3c7c319889708ea240c4828bff18ce20c44498869079a024e2ca80d904ee02bc14f8d2d01260dfc1aa85c10366215c42588a509da067aa74c347067a277c1488105033206541a3833d13be03d414854d389f20b0c68054d1a9a208a482254d19e82010c7fd4cf399e601440228f1299e73c7c0218fe293bf277c67994d129a5536e2dc94a6a9a73c4ca6d8237041e19847f954d199e6277ca6d822b045a083c3308f3699e7277c6798f5d045a08547b994e31ec1431e0cc819529a133ce2b885831356011424a8335068e09c44ef90c727f20114a748fe308ea33cc13e94d31fb953a6022822d042a539423a906329c6402aa72c0871681431e7fd822d042a431a4efc9ab0086277ca728f40a9cf04cc2868d2ea9cb087c11b90c7a046431ca71c661041d277e2b885830332065c98a84951356010c19a834704e2277c782821f1ec2083c33082371ee5277e0cc819504ba277c23a8cf329a603f47d454d399e615e419e820f0cd61f7c69b86c51a59277e78f821f2016083c33089cf846e418a4d5c335068e09c4a6789ab066a0d1c1388197067a0664a6993f9139e0a340f089e70059273e9fc81970332273c4ef90d304fa407c0f0802d0c3a083a4efc9cf0332065407e819703323ea40f0802d0772277a9fcd4e327f23ddaa69c9ab066a0d1c1388583032e0cf42b88199092a0ee401681e1051a537c7d489cf29c6534c7bb54e384b209747fb4fa99f5209fc13d90229f53160c2bc85710afe3e4413e8fa8a9bf06640ca80fca9a73d847aa8f5d04f6096c4e754cf832e0664a6749aba9a60cd41a38271032e06644d5825b04ba3d74a67c1f703be185401649ab866a0d1c13894cf29a6537c2b88583092a26ac98689d9021253824edc37f074d27660cb819913b2276c01654e1a9c211cc2378f66a9c33db423a905a93bb041498649ab868e065c19e8199032a0a2c4e789df005a27744d594e113b1277e0ca89df13b626b4a70c0e31f3211d47aa54df866a0d1c138819703320ee44f2802ca9bb536422094dba9b608541158f16a9b73f7410f8f12a9b3536411682211fb953667f982152035535e083930ca9ab042498654d3832e06647bb94d3005a077c7fb8259066a0d1c13889e4a9a70cd41a38271299e407ca6982151fed534e30a81f6a9a3041c07954cf8b06065c2b8819903c200b41dc8615092a533c7bb94d103ee3fdaa68c3b920ce1854333825913b611c484f822d218608ac33f84431e79533ea67825b13cd533e30a94cf04ba279aa67c1f71eb9273e0cb8199139e273401653f984b63d7246cc5a506e223623a3c51f0e8e4fe2a66c0ad0341532e2a78551175553265e6855117b9531e1df83bb0a75531632186410a15530e2c692ef0f6953062e5875902fa)))) (q (q (ReplayFast.packedGroup 6 0x3e0c347890503c24804359811312d64dda45ac05922cd21a600483c908e221a4224905708260a1c00484471d0d21a61e48467068e065c19a819303324c54135920c88930f24233942d050e00241e38093068e065c19a81991e0a3c942388f1f262a09ac7898ba504b23d0424d8d3a8793024ca16828700120f1c2c181970ae206642248f0510d23c4c98a848f1e3e0f2432d868f1e4a1b4445a849d1e120a24a7e48b59e4a06640cb93151e3e101c2238e7887933c942038039033206547a0849b0caa46f461b8f09116a22cc07e932b120e09dca2483c890d33c04224c287001221a4143942d00120f1c0cb81990892087c1158f611e063d727a7c49b1ef5367e24e89051ea9112611593d5050e50b400483c7089206640cb9315043e367c8074449806201648a98448904741ac7a78f988893112411988229e9f0b8c8054f03a62a367e2239368904701640cc8197262a00c4816821f200e208ca074c37893612f2411d32b105a0f247c485f11f2a0fb4171849b208911261438093285a00241e38583032e15c40cc824f04b2112441188b704663f7c98a848f174a411425e849b20611126004844900b229a61199030889300c403f43c78b06065c0c9857103323dcc79b909b210600c420983b300b2367c78182591fe6077c98a848f0892418c61b8a6914d60294016804d1f76503c9958807025a0f1a781cf731e6e426c8418d9f00b2104c0188583032e064c2b8819904563fcc0ef9315091e11248318c371a4629ac016804d03de3eec6eb813300fe4e8c1e34d9f832e06642389063262a3c0a004d42d29d2367c14380931e9e00227c8c7030dd53d3e31c83bb0d1e4ea433685830ae20d0c2bf8863240a455c3a6848f0dd61c0c3594009a36e3d3c004823320a100267a789cf1e9e0a1c0048233206900261438f4f0b0615c4004848f1b3e19b47c8823320593e46a7884710ae215fc7c88eb70f2a142c1198ead09e241227c8c0930c72408a7a7c583050e15c4004848f012618e46cf866d1e0a3cac7a08f1f08e23d3c7c890238eea19f27c8cf310332065c1dd81e1005a00bc75b87930f2a218c99c8f491e8a0b7c28b865304d13c3624786b69b3f1b5ca7e429fa026402c7ee847104b2348a143d42d29d24cd40498347066a18e414f826b1f223c146cf92211e4a3d0432a8199032e4c5478f8039068e0cf433f867d080a46f47988f0929be0a34a0882df050e53bc7a442878cfa1dd433f84050a3e09a47a291c11e360a1c7864d9f9e8206640cb9315068e0cf4330865f0cba219478b828d009a09f47868f491e4a3c7c2bc85710afe3cc429c850d09e6147c6cf4f91a42a535499a90230cc2197c7c85023a42a53541a39335067a0a4404986392442083c7c8c21f1ec2408c80791bd1f21488621b867ea42b06640cb8335068e0a7c1359315012618e420294e70cbe19fa8c8c031006a3d9a14fd335068e0cf414f94d505210a7e99a8093053e48548c892210c72537ca7681cf2a0e3ea4a825507866a0cf4330867b075a1fcc267550596aa4d54a7354eda3224cd4049829f242a48849ab94ed29ce362aa76d4ed0532539c69454eda9ce38da910c4c129da4882a81cb5f172e540614c8b46a4430d1c19e829116be538c7d45191833206548c89220a9ff08ac9eac2331fbd488604986390d6e186490a9335068e0cf4148821f0466083c803429f8c7215c42bf8481087a48841ed86b70d72186414f93d4a42b4854a7ed4eb1e2d485699a80930c72485435c86b50c320d1c19e820f052219fca76c4c126194856a048f4f0f6e0cd41a19215299e013416b54099e023c4a99ac0930d1e4cd4a7c863928121ad4a7e94ec806700cc0188f5ca9fb196c2bc833d0cfa5044a7dc6cd0fc25212a76c65b066a15e419e85710d9a53b433d87e10f821e443ed54f9a85a53a6a7a8f36a66b50b4a74933529eb08cc81e54f1846640e2a70c65b0d994cd632d80930d1e0cd41a3826b0af20cf499a94f129c215fc32d8335068e09ac049864503be1a3c1a187950dd618a4a7a86cca9ef25cc2a2896ea9eb196c0498335068e09ac322868f0fc21acc33f94f3898225f2a78c65b0c8a19f299ac65b01260cd41a3826b0c8a4cd433e54ed868e0cf40cc819509821b4407a828aa66b196c049868f066a0d1c13586450332065c98a858303260cf42b881950f261e441d687c10d6619fc99a84c103a953a6a1680930d1e0cd41a3826b0c8a53a40cc8197262a077c78f8f370cb64d5c7928f3129da00b4314804d1e1a19f4279877529e23c5c03294ef1e623c943a38f48a9e31dd47988f2528220b8c3a68f091e92017c3a354eda6ae196c322867d29da53be3c98f4ea9db3cc479285790afe3d2429c851f15a153ae10e8f1aa9d306640cb9315080a50cca738f251e3e102479854e7a9ce1034211907ea9cf415c20b905ea9a7190ca6946bb8c421aea8dec091095246f2a72c663240153863ed86cca9af08b478954d389025022a16c237046a3c6a9fcc68f275134962908a7c99e7190c47a49ab83de09aa47ac48107bd21960cb819928590a7e388850e83af0f04202886503ae0f22049c9ab066a0d1c13885830ae2024c7bb829f092a419c6798f3d00864fe47fb88f51a4a02247ac909f29a3110c11690c29eb311c45a04d25a10e34947d394d7213e11c42038d229a4b) (q (ReplayFast.packedGroup 6 0x9c4089807910ca421a4ecc4292161219624e8864931b170c0d949298b360d8c3da4905a5b20e9a47ac07922d522d62cd87b490cb2c4c5a180ad1761208e0c9819503a918de80f855784464102044c00901123c240398f2500e23c5c0378f110af20cf41a1857f1e360bf41728f310a76148471043ef84fa35c2044c00901123c9403c94fc879324a409b429f89422d62044cf3107ca036400485790afe53ac78b80751e2214ec29080891e56044c5e04089801253ac78b80751e2214842bc857f07ca14ec7828347066a0654044827704fe3d0414f82711e7a097463680e31a710a7e333940281130024a758f1700ea3c442bc857f07ca14ec044829f0a423c141a3833504e23cf412e8d4a853f0d1c06c833d0522002403a8f0500aa00541e4829f04b2522c789429fa9a63c7c2048f110a4215e42bf83e50a76349c14f8ba508950f261a380d9067a0a443478009041201d478885211e0a01540118015004a0cd42b883430afe093c1358645275207e414f86b3296a1bac90087c0853f119c2408f1f007210247c4882b105e4e74447855707dd022600480751e2214842bc857f07ca14ec6d440338ea214e2004c093001200cc04481d78c86011421f88f48113022414f80090792010c0eb8235045a3f7a1e4c1d70012065c0cc802d046a0eec2bc85710afe06240c3850d1f6614ec7e6902d206240e427983c78a422aea0ebc009078e241c0eb43c781120a7e0ef81e129b1075e0449063001200cc2b8857f02220624856850d1f7613cc5e64089806600240498347067a18e4221867f0cb6198414690c71f520d1c19e828d02222d7a019c0090126160c2b8803303c2241c247829f0cce02240eb909b079250420ebc089046a40d2044c0090066078448380890c6e075c208841d20ad075e31b808900660a7c333820f04ee0f1c35f800903c2241c0fe81d720ae208c328805f01221274a2341d78332065c01981e103ae00b41e385830ae20024483848f08e225a40468a6a83af18dc04480930066160c2b8800903c2241c247829f0cce50441e482e3078e010c0eb84711c1e223c45b84bd045a3e3424e8fe88c6f00cc00481e1053e199c0cb8199077600b4045935083af010c4ee4089812600cc2c1857100120784483848f053e199ca0883c905c60f1c1a38197066a06648318471007202241dd802d008601041358ff31f76096431b81d71a46106c85640899f46241c83181970332420c203849d152639e45d8808900590f26333868f0af20cf41e443c780660a7c33380930d1e160c2b8800903c2241c2478579067a50441e38f73079318e48ab94fb0d650f1e019829f05c63d5400481e1120e3d9c0cb8199083a0f1c021802d07763dac24e8a71011a25aa1e3c22d1eb90a7e1e48009006607840cb8199078e426c14f83bb005a010c1168210853f0f241e3909b2146002401981e1120e416c7b68199032a41ec20591bd053e3e821e3c00900660d1c19e8199032a22d40218865078d22d60048033079226342c1857103c2241c2478093068e0cd413589d9116a19b448289dd1eb202249a848b58b0615c424788b51a5a2774238890493bb418c1168fe2916b22d44ee84711eb202246918407083a420a4eed057093641aa4ecc197033200b430a86230d6d2636127898d139b010ca67498d920a09647f982351fbd24167ae822d1ee50f260048033068e0cf40cc81950cc20f1e1078291053f041407a403380664c340198105001100ce1a383c701260cf414580331f525364347940080670f2419e8347051600cc19a83c704d600240c9829f0c3e27344c68259015a3fa44fb943d27350a7e01983c70012241c14f840529b2160c2bc85710afe4d544824907832e06641dc804500590a7e1e4834700660cd41e3826b0012160c2bc85710afe123ca6c829f08762416482900e853f53642c185790ae215fc9aa829f120b08549f543c9878e0f22434c7e10f8100ce1e3803307933d8410a8f5c80670cf41a383c90516160c4348335078e09ac01980090ae2241c4ee848f120a11c44ec89f304b2348c0448f5893e73f74a298f8d0cb21274048827b288d27660cb8199005a27644f98a9093bb0cf41a3828b120e065c0cc804510ca00b431289dd0da23ea24f9c259093a3e324eed4dd13e5241e0cb8199080e24140228865005a18943688fa9139a27ec12c92ca920b3f8c7cc900b04b2127413d8cf490d3188c19a8347078e09ac04986150b0615c41dc8f0c878f00cc00480930b060d1c0cb833d0ae206640ef93150086123c432802d078e0f241458869120a500c7d4490593f227f4238849d1f3121a67b08f550893127413d89fc8793277400443c7877600247b5905708e225a408283bb201e0d1c19e828b1f3a09ec4fc428783be010c0164033a026087481a4009850e00cc795942d00120f1c0cb8199043e08ac8098f03042100ce2248033079250b41438009078e024c4348905120e11c47b58d9f1169241e82b849b093a41ac7cc868f0cb61b44144821f201524161e48449006621a41438467285a00241e380930b060d1c0cb83350af215c42bf8199262a09ac5d2890504564faa482c49b04563fea45acf4f1ed500ce0cb819900664c548c84869889200244348f6b08260a1c1e48467012650b41e38639066a15c445a864d0caa196432b8f7b1ec2) (ReplayFast.packedGroup 6 0x4f920aac1b9073e03e206ac047035203540aa411f823e4752224c4390891273e027916c939b198433f4487832e0664243493b8d1e241e33286cc90cb19049f947478e221f0236bc6d720fe41ec20d90568daf1b5c82f840f20b51b5e2048407212d17d601293b08aaf04049da44cb8d66032435a448783be0124016443b8c821ada142c7650a85086e2188cf2841b10c4240935881131994368408381060186106821b041a01840448f3701ca535a10dc23729e9083631c821b03be03940048025041a1974142868f284a455a142c21b01ca0184044828504664112142c0610436039404480090dae01e4534848700e210ec2548284890f10149b4443b84663e52142c65500c2086c0728089139e00c4004805522cd0836106806104360394044800900ea1b5a106c20d0436039403080890cc21b5a106c63904360394004801503f20094030808903be0d1c19e83430afe0c04a0986d700e20834148868f0c521c1c37540e58092039210dc06129fe5022072c64504ce07da030c1870312086c14285790afe01842ab8441087614ec24385f5099601ac004822901ca3f122fac06b0b0615e42b8857f001208a407293ea899701ac2658009045203947f744cb8332065c03581e1005a148456844878af215fc29d84cb043a15fc2b8850d032e06647d89017201e121c8054557850a01842bc833d068615fc2ab892d011e0bf4036853b0996087480b900f0a4206543008b30899708747e4406189960184496806b02160022030d00700c2155e08580810011132e81c8fb31f9a065c2bc85710afe0664220843b0a1a40b429d9031090f13cc2908abb156e021401640619f9a01840ec90391f6615e42bf808f00ce01b47ca853b2062148432c848703ae50ac81a8f65081e17d2243d0391f6615c42bf850d205a13cc2048e8e8437086c142c015007e002210dc285207a086c10e901a850b086c11a8221200d086e0cb819903c201ac483802d00120eec085821b04631114047421b890e4ee20c2c283095224ec63c40e584ce2732049c6630da1020e041909f0436024c7fb84cb29a23cf2049c0e5002a012404940e5850a470410d8405030a430c041909f216210dc84384431e7a01641428fbf0462419c27980e50c7e41041e3944321b50f1e3c0874681cb1dd43c8874701c90a160c290c30436020c84f90b1086e421c2218f3d080a08c483390d727f6222c9ce942121b622449a984f120821e1c1118559203e14842ab418583be08c4833821b0106427c0cb85790ae215fc0cc82371e7a10e4858908710ca435c28584f1050a02140c2802d1fb2531c1e342858106427c10d82371e7a42c4432823120ce10e484386510c5e077c2028197066a0d0c0cc8fbf00760a14445939d093e3f64034802d0c2a0b5c0fc48658436020c84f82371e7a10e484390b10462419c317840520821e248e08fbf0796089428f8521203e436c2abd3471fb108c6041909f043610fc79e843d13bd086e118821b0aae3f64034807710c9155e041909f0aae3cf4088821b00da27cc8438157203e15e419e83430afe42c429d904105fa14841728b8493e708c410d807900d621968438f3d082e42c2118c23120ce086c02a8083213e155c79e806700d601b403481111f4e407c8438fd913f242c40c481d90cb23ddc2fa8fbe8aaf08dc861823120ce086c00a8083213e466c1a3833504e208ac7f68ff68463086c4f9901f0aae407c118821b068e15e419e857f00ce01b40348fa70516421c7ec90b10a7609ec2908d88846308c479e8423216108c610d806d1efe421a10dc0930106427c08788652186086c01f80491e7a08c47fb421b90ca430c4fb90870776065c0cc8637005a407c0ef821b1fed27e60258483277127de43290c30106427c4ec848320ce102c1f2886521860d1c19a81930af215fc0cc82371e7a00fc06690b1030e09b47ec853b1a4a0a1a4ecc347066a064c0cc80cf01a6012413648658126020c84f89f710ca3cf49ab9087021e4c347d384a921a6196c33f863f13b127de041909f10ca3cf49ab90870012466c833840d021e2e82432c0930893043401f808e810712cc4fb88651eee020c1a3833504da042c22449f79e7a020c4ecc22b1fed18de0cb819903c201e401644498b06064c2b8819901a60334025848c810721947bb84b30b06065c2b88199009227dc80f8083262a12349dc844901fe155a224c8651eee066402481970106077c01683bb210e27dc80f8347067a3e9c14584488107020c4fd8fd8810727e484389d913ee407c1a3833d02ae18dc7d3849d0516020c9d3463780ce18da4fdc9f7203e01a42ab4083868e0cf406c849d04f601ec14580831b0d27e603686379e7a27dc31b49d993f2276479e49f993f201b4843840f216127e64328f770092077c0cb8199262a00b41dd9067080e421a4fbc9f713e701ac4f949f78332065c4328f770092160c2598571262a12349dc810b13e7132c79e49dd8a562a9a432c0a310ca3e9c4f989dd0aaf155c79e49f3a03e01c400449dd90ca3e9c051806701250a1e0cb8199050d219605188651e7a277424e908700da024a4eec9dd203e036425985830ae2028c2498347066a064c19e8271051609ec60a8d8f015a33d24eec8651e7a028c035809290cb036425985830ae2028c2498347066a064c03e86370012))) (q (ReplayFast.packedGroup 6 0x11c02482d8aa330a441458667282121a61b8871310d1545e38987e11ec105362d5836f02991a1636f86850e45544e38c85a72a25476ea8a91db05a548662e1838d25ae24e490c548587365212a8ac2d30c920b5a7f1c2ab1fc5544e0a892dcaa232174196550f85aa1914851550d92723c4aa85c7530601542647586d4aa0f168c24655058b9605f40de54ff8cd21daaa7ec76522e553ee335876aa9eb20ec09b54f185563772a77c5690a1953b62be856f0a19527e32d949ea9d74bb41d354e98e6e1354693c5bd1a4d23e648088f8a9bf019c035828aa8f305d4a3c54dd86820b3413654d98f4e33cc06b85cd0cc64f52a6bc36d05a2099c0d55309a6120eb2a07c36d03de503aa29c36d03de514aa6ac7e50759534e1198237043e48e2a68c6bf2919533e1b192e0a99b137c3a587070dd520261218808a98f1e543fa533586da4cd2a61d143045a43e2a12c38d28494d8e1b19362a9570aac17e545b8146516a9bdc3630b364deaa54cf1d046a3ceaa50c1ed0cfa527e32e87dea91719f40f6865d0fb1522632e876a89c7138c2c253a18b7a0e34784815f274151ce1c5941aa8df1b14761546b85960d32a32c1290315478e9209109045e478aa2dc81915215166155875305fd4ce61b19338a8a700fc1355425848a0a2c98380d90d7e50944c654498cc20a32a23c2910516199ca16c06b2821509696a948ca7cb0e7c9f254238ea633caa0bc4f50f65504e278925aa81f031413550178b4e405aa05c59708e61ed2105d495266e082c03a853ea7e70aac95792e50f564fcaa04c5a328c9084e2e683a1042550061ab87b2a7f71d943ef53f385564b941cb87ad1f514fae38c814b05b13e9e1b68fa705a54f9636586c920fd1cb63f087530e5a1f029ead2eb26ed156e1cf86cb051a19ac80d42138426156c80d53c98e3e3ec2999c5bf26654ec60c0818aa74f3fec4a253a382ee0fd429f53a1a5aa06c290ccf13243206c29cdc56b0af612529c9c1e52105491e1c09246a72352349a6898ca6f71ed49808a90a6c74b6c425859b15221ed49abc0a30d323a129a2c56928d54ce696d884b06da166c7868a910f6a0d049a25335828641ea965c7ad04920d32957c36d03e21c5c16a5247925e24dc910cf011ff505a60b78168a42b019c047507b819641ea906c18905b148160f8871705b148060ab93eca3af13649eb51b7832e0ab4971516d8b360d8c8b6819ea18719e438b879c81e303c4861519783de051c16c5191a48e47341729268829b0534a54516da6021b52712c31b061e38928b5c06d031545a603a820ea2cf1c8c16b515785b2233c28850db86de4f2286bc1570315434e347826c91e70db41a082cb04d5084e10988f300e2277a2adc55b11e601d40de50c786820ccc1a39066a18703bc01650b1827600b2856c48108951bae15786eaa1470b5416b804d03ed2b7e56f8ae30c51427e157870726e1421e3a89416a1070ab4016507f86da4b8c97b82af0c513f162d183cf1f8a142a83dc5ab0355403e37682da8ec71d8c807506b851a415c148475d873e1ea43b1875d20cf4bdc8cb834c99430dfc1bd8ca0a0c7233c225505780e25042824c5f50c5200ac07b5045855e0d32820c6130c1e1dba81ecfa705b540b61a692f7049218a2811c04b07c5407e679809301ad406e2e683a10fbd405e0a881aaa0271b2c314500f8eba18a2805c24922ed401e1bd92ee9ff7206c1d34ff78daa3fce09486ed0a213fbe36491769fd30dcc06592f49fc70e641a64fdf84921a5a7ecc15f1f9b16f40d84fc9879e3efa7e2c57b09193efe0a585109f770aac0b883009f67233c0fb8043089d3ec61e785109f5318a47ce820705fd3e9e1a082729f470b2c1394f9d8e9a1d5c3144f998f4a475a4e6c44313993e561ab94c29e6f1c6479b4f038c8e3c0a6c7c5a71b1d3e36327914a9bbb0e6c6ee4f8389b252727bfc5c326c53dee1b793a09eef104c8b44bb580c62ed243dc3b710f521e61db887889af0edc26b480b83ba202a154c1dd0551090e0ed824288bb0ed422e486b876a21aa436c3b510d93d3e1af8f4e9e27170c7894f09870e3c225c2c37117092a461b18a90889301b42244f738b2651ca7b7c65f24093db621193fa9b3300ec6cc4f6b8c7e07e2472c06311c93d9e254865504fe1a1c363411f859e047a4e7c647139d18de1dd8636919f01444674f6586d652227b0c5ad293d35a62208d68923f01e448f4f5d872a4df4a0587da9eb30e3496b89390b863c4c0d8872f02ae14f27aad19529413d3e2cc94cc9e8316641d392ed29993cf69ac942b04d5053e0a781aa9e6f0aac9e44f2b86ae16343d98f1b8b8624bc96b893903663c5e13f948c9e270e343e54f0d86c6166c42592db033e4e4c36a4f098b764aba782c5c707361f6a781c3db0b5652aa780c5c325ae24e40d882e90f95367e2db85da9b1f05446c4c7190a1d34e62d9858f0bb534b67b88f6f0b09349e9bd81b09a4b17341d087df02e251bc4ef43c9812200dc1e44d238bb633d69b687ca99e717341d087da98f315a42b98c158e32516a5e0d3830bb92e1638987be96b30a34148809927212cc61b6931705a92ade1ab92c89523166c0d04a698ea21e6a4fec04f0a0e51a24fdc6b10f8527de2e087db0fae0de435f84af036527ce3a7942293bf0e84a2c448988f612242c241a98202) (q (ReplayFast.packedGroup 6 0x191c16c526ba4d608cc11a9138a4d7444411b926aaca718ec31f82d4a9bb16342c48e5c987b163c2c58589187940f6028903c99a753742a6855119a5537666b854519bd534e1b694dc9de7162c2c48a949dc73b8c2a685511dad3b8e77985451dc5444e1b894b50f89348e2db8d22a207534c8818221046a43ea881d4d32206087488944e3855a138a35dc6130d75138e1a282af09c55946b289101a202085487856518456087c8ec564fac6e276a40ec5b9103a06bab26ce350aa6398a05ec0bd0059592e322920887e30ab41f854a58b7252940d74b5d96a23f645ae4c418b1a163c2c58c40ac932c7c14e8b26ac8f1c349db56458b1a162c5dd502d86da40b2b21c8bf09f559062c6858f0b123132b1fce471a3a3d3c61850b1808e42c2b1ed29f25621064899563b8c860f6a811c6432045584602090b09933584464c5639828e014ab1bc35506a60d5c605563580da58ce021808ea6874d0c0d856318b7252940d8562f80864852b16c1b7031540f61b6804b009e40f2b15d617164d58261a0833305b52cc60f8863b1661395eb048e630aa2395ab14c64505b1589e0b9853a80df01bc03894aaac4b3f645bd5083a5ee420c1a6562390fe1772a65d4cb179e154c5d14bcb8ba215742a685511795492613f827b2491588630d860f0e45587e037806703155876676855119b1586e590829b164d586655b835725dd585e58f8299164158562dc837f2c2717749a181b2ac230c6c1878ca4ac1f0c3c63a560d920a06ca64cccb506263262b05cc63062231c2936d23704fa49b2758c58d0b16162475856098a9a151472d54a78b720dfca5346df85ae1b7c8b3d51522cd581e43f855eac0b0d4c1ab8b4a8a5b16cc296539192724b5c12283972721580eab393ff1fb155563829554ab131694ac4560187020dfc6724251831e04cc1289566abef0654afb81bcab8716949c387c0916b0d8c42592db152222d405195c2a6271bdc98955ff8dda1f02afec175040a0c0a3ccc6390c821e62afdc145035557e61ca83ac9f07169c7c155f782420d3217bc5a70a19048617b8120abeb43740fc86450f7d561e00b9586abe7005c00a80f4abe34b2c04955ef856a0d32af6c6ad0e1e1efaaf5c44b099d57a6078809282430484af3c6e70569579615182f3870a0bcaaf1c5a50a15578615e8210abbf1c648bc53bf82be4efa83dc37320f5053e2d38373018a053aaeec5cb27d955e61cb9578abb707a46a955d985464c4aaebc36b0e8d0b261a882c8abab0d5c3da55d388de39f213cc27905dd1b9633486e493f70dd44fd55d186ea1c0c3e0556986ea0d32970d56925c1573e32286b2a6270d6c9899566ab9b4bcc35887cf0ec2402c9c354d987421ea40ca92f729b24cb2ae5c027004203daae4c75127d9571e3a987deab8b0e541b383aca9b31a9ca6c55c38d3209baae0c6e30e4956fe357826eab7b1d949f655bb819209aaadcc3950fd20eb2adbd2ff110556d637484e1056956ce1ba86b12aa64bcaad8d5530f7d55de1c883672aed56be15182c6a74f0e049d355ad8c3e189436655ab804e006406755a9a5ae24e49c845bf8b7616fc75f55a786a25672ad2c71125e5556697086d502525562ad1d56726023dcaad0c363127a25147fdc8711ff51d1e2d28746a8df51bc77c559f8fde0eb2989c133262551bea378daaab3b0e04acdc317074d566644089392835565e20284ceab2316a4ac855958b7a3ba2ac9c6df0ed55646355870f0f794fee1cd93fa85f716a43e187c10d4a1aac17d558f871e0eb2ac6c65f0c51562e1988300ab131c443de54238fc2508aac3c01501ed54161cc9504aab31bb496e487186c65562128c849109a21dc4388250a77f0e1c3a093bf1e115616095812f102134963a98d24ab0708141455581a60607e2abfc2b1069955f638293b6aaf74b5c4c65579a5ae24e490c8341272155de12292ff127a215c9c855758eb205e431588f50a7d55ce31f826eaae31a64248556faa5e15ec9c6556d8dda1e6aab5c7150e0a404aab4c2c30da9559e1ad85950266067aab2c37b074d4bfe1b1859b10964b6c97f5391871a4e427ecc3851fb1558e49788d4a5ff2a4497f87b4aac33d6442453198b364c6494e555f8cba1dcaaaec84b033d556e0288a6e858b213443882c4aab3212c96d92e128af0b0436a42f382be16f417994570361380e31d87249b9b37346df83151c053736185830f1b99555e1c883aca6274c4c16455558e2a18a2aa9c27104da012486e5551845a08ac889554f877e0ee4285554d8092011c169550daa1a2202809c6c92025543e1b8950f0f89552e16b804d05a955260d191daaa8f007c00a80d09e030e1c7808848aa8b170c1c681b0aa870dc438f85a50f8955061c68f00aa7f0624a9d498d871a2632a9ec5a3092a15ec289553baa46010c1695539844a4422a9bc49d2309522ea4595358c7e18ec16c55338d7e0364147476f8c4218643b7553189b254be1e7933caa5b19ac3b753a7a74e1f32a95c1e303c20a32a94c5c90fbd549e1b7901702a2476a9a5d48d071a170c9a5552585220a3403893b4aa470b4ca8a81f6aa430aac38b87071f514ff63d693fcaa3f13642d183cf0a15534649c94d10f4a0e140c892d71272263417580d910ee08ec148551daa3201d414542eb870e170c78982eb036141163d59044aa37) (ReplayFast.packedGroup 6 0x46663ba943aa20b0c5493c47bf8f261e4433c863f0c7218f487787bf241e44143c9863f0c7a19e488b865d23321e4c877830b057e38143ac91e8a22f496c15f91fea20b1444882830b1c0a1d6490f911703125aea90fc51103125ad288bc51108460624b615105a3de49c488292591c8a102421185a32a0e497488b84490929483e3c986790c7a0c548fbd2710cba454492d51e98c7a18fc90f91ff241e108c90390f8a2bb18f43c892590f2649c4204842322b91efe3c987910cf218fc31c863d21de035487d865d0f7e47dc72c86fb23d20c2c70287591cc247ee2a392c4a3d349c4204842324ba47a488551f78f261e4431c863d21de19e431f80d521f61efc32e8315233349c48a8c409084645428aec7910cf2197492e91e9222d454688c91e924bd1efe3df8e59062a496a886c475223249a492f844922bd441693a926f24b2106c204842308ea499492e9117089245723dfc6fb253249642a38315061639843ac8e0481ab51fc5c29589280a1efcac887bd0b4203547348e451b9e346c71b8e59078607a42a791fa81ab441461c8ddb1d2234a473e8315026607a4056919901aa4542882d105062a37c46f591f72d65441691d9309220a44342a78deaa61347c48f284f1053a350a91dd25723d647dc0f48d43078634c28fbcdeb0786377a886d5db1be144160f495db0a9e350a87dd0ef0c7a18fc33c8e6f1d3e48ec882936d1dbe4fac6fb90fb1c561d64776854b261143ee18a8e9f05be47dc88690eb10c6085487d51f7a3ee108c43191e5043248c29b6d36d1d3d442e88584f1222d441691d87910cf218f474f91051dbe4db62a793099dee07445ef523b8f2643bc7379271062a0c3c6fb8e2b05564abc737829d1ab143be87787910c721e4cb5781cf17bd48be2ce850aa21b442c204910ca453133c95c51498252144288ac5b90bba4db478950ef839e445487796b90a9e48ea88ac7930f2219e431f86390c7a48a48779115245e452490686fb1bb548be08893091a521a84b608e7ca2931e4c3c886790c7e18f48779115241a376c0e98bd92d72151474a927d0eb20c2c7085115ad6a5aec2789149245e08bc93e50ef8c7a18e431f86790f221e4c88a81cf21dd574e25995070836574ab5dd6bb224943beb5a8bcd0a2247bc09493eb0396074c5ec858d21de376c61c835d033e212c46f96c50bba16dc2d996c79d421d4474a56c58966541c8ee50ef83a62f642c681cb27d61444094854b038643bc8fb8b73162e2f5459985350a660d740cf875110923d645f050efa1de5b0c87c875909b2142c2b485a30a7613448ee88632d8943be877934723ee5b0c87c84d90a16168c26891dd2d8b43fc10b910ea3ef108c20b9255045e47dab61d6c321f2085c88c56c3a3c6449448f8409226148ee0e98bd8a22b073c88a51ef8af615b42855115a22a2f328eecba909762eda88ac63d0f2244160c48510a1eb477487a9115042e44128eed1ef045e088c8ee51efa3de086491d56c182161242b5fc2c303124682b3ac5b72ce95af62d1850aad7747fc117925aa4531e4c31f863924f208a4914543b89e250eab5ad2712d6a487ab5cc7930c7e49c4b5bc229243d5ad61179140a6130d9c98456b38a9e4a62b58d3250bb1483e907840923fd5abe1b587bead5b167496e56ab8b36175c99086d4aae3237c42592db152224a40519570ad53533c9ff81b0ad4f0d5c6cf8d2311be23a496d881b28021dec1d35179855645e2b52c7132ced5a8eb038884abaf1fbcaeb56a1873e1f62b4fc55f27065672b4ec58f162d45de3529176ad371aac38d87c4a8370e34a0d569986a2566ab4bc5b30a9a176ab32c35b033d57b61c58d22a793052c9e4549d8b4e5272a95c3552cc950161ba95ec8b7f16dc2df4fef849a3fba999c38b26653cde1b78f36868f0d1c0418699066a09c25acd52b16b109a63bc826880cb0194a024f2b87163caa6b3c3871acd53ae1aa94ea9e370df478d54398b6e50e42ed563daa3658f488f841d22715a561b087b2ad2716342c789a6ad230d7c0d0480f82f2203ab47c8db17f95a363b9879caccb0d7cb32568bad163a642a28e92ad17152c2a78ed4ad135a1c53e854514ed2a3e53e8a29151e4e844da563983de58e2b43c54b0a9e2aeab42cd212966341aa75d4eb03410fc609d83f0ad0716dc2dc8b38a6034c0446d52d390962a44051836d04e20d047864b5d9e1a2a441a092d2924f0dfc4934b2196ba2c82b40cd671b064e846bd567f91be1772b3ed3430bb9408e33686288917122c811503da07a0f72200c60f080159ee2bd856d0a1d59e61af819eacef0dc43e25623ac46250ab3accf50bb950e6a1c88dcace716dca3a567186720cbc16a40d1804e0064068566f842a08ac87f565b83be596ab36c5ad0f890a5e4a9829712ad59ae1c08f98987716342c78c3aacd34e845f3566786820aac835566586c6347a09fc019055a04fca91501786de405ab31c1ef00a54c5e06781ef262e5532b23c2af2c8d3f8e0ca8fe29e830d7c7a0566184ce523aa54d4a9046608dc81f565f814659761aa81a0aa37546c949840d2549596e0f1826cacb3546c88f840b2251546e20c8425250136462c585891b214f1e2c6858915912116a8d93c687e313841f84163908a058ab2bc9930aa62692b2ac58b0b122eca9bac17929550f6e9ac83db26ea))))) (q (q (q (ReplayFast.packedGroup 6 0x192c8118917a03a087481f491383b2429411b906511df42940ef864b2046200e10f901c801b244c48b8803105e0034057477f8dca42ea212c77f205d08360ec8f23080a429479d91051e5a233c3258349066e0834477827083b30764212842122b9457e1108f18a2bb077c8118bdb84424062212c1d9084210942028bdb00da3cd26fec3bb0692160419b81df08920284138802d07e207ca0ecd0a5080a37f479d806d17b642946fe8f3b080a01b402196350776077c81181f9203a017484e841b215d01760ec82b707620d242c08107021a3e947ba80a100ba00b4b0881151f7a0f2427990aea14b077c31f90a4a2a310ac8405131896619b403c93cea0471eb43d583bb204544be3d486cca22f105479a47698f561ea43358768a21b1eac3d494fea20b109c79a4dfd884642ba6e1cdbb1bfa370c1868e38a1f717b484c50f9950a1cd451450a98f263d4a852c7ad0f560eecac650738f5a16041a585770ade41cc82c83bb0dc929063d689078f52241a51cd0af08323cd2173c2e71c2128be5208a2f0e6628e2828d0511e6a42042069060a0a34144791841720b1414620484231e5137be6f79061083a426273dd03b082a40ca6f7c421084e417261bc77d0f12413a5dacd571b620a6473643ef86920cfc146834505fe42a480a9037214a0b9c1f749d7830e3f5a480c7ad0f56077c1dc864b0c51232e31884f108de0f120ebd0b303ae426245bc06b2c6522865ef86a1176d22365a3829d172d222e6cf93832ac920de1c0858d2d4d20b62a885891b3d20963d493e48a8f151c341482186e21684a3e481f9106221432cc84b25b621fc301c90b0da917f618895648ab3203429085fd0ab21c0448a88ca88fb0db497192cb0da100f601e847d226117ee202854781aa5172283c5070a8e4aac20992b88a8f105c21492a28a0f450489b840f2261140e8f18223042e43e201ac03525464a2420d92aa88fb4a2421192aa807b00f48a0840d253100f62048417224900d601a9299080e4ae201ac3e5081e1efa001c0d50cba000c202867e80071e4c01a800322320354220945c80071e4c01e91c500ae000c8af803100fe1e4c938803d238a11f492f852100ae00d43c8927d01aa1dd440f8825273a4d4c2fd849f07d6156492086550a8e49ec21e926905c654da001c79324e200f48e2847d24be148402b8035233649a42819185093a0fac44d889d114220dc9ee882900fe000c00280e702ca087c13b82df292a4902281c793006a414482a865d043e490403891cf045647d223ec793006a01f401e91c527ee45bc233805701aa11f493491ad043645c48af9279230a00c4048807f104220b412e80ae88fb1e4c32e879101aa00d401e843300fa4fdc8b784b30c060f8482890550a0611f444585068a0700d406a84330f261e4403e803d27ee0f8432e916f0c06140c2d1905120aa1964244888b8a6a0fea32cc0d50cba124c9a4935508be1d2c2fa460380fa4fdc1f085a325ba0fea2a3c4e509ea0f8402791a0807b1e4c9a3821f248100d63c9925b24e21e4493e803d22323db444a8829006a43ec10f924100fe015c9a391c4807b43ec3c8879324fa496c31a92711bde19744eb9269007a457c23883c51116223c9ce88b70a8e180c92f806d1119180e01c8471186e49ec2fd9241268e01ac10782e3238a09dc8c28063093a39ea2fdc6592759151e28b920724be14840c391c4807b1e4c87d879124b649c401f854724f249f407291f5007a4fc4448883f0bf608549209347031247148ba91a08bf749f407296bf23e9151e3c989d724d243ec3c8927d24b618d49388def0eea11bc1e2888f1122240448c91050d46180c38082b70a8e3dac8fa45478f261e449388def24fa496c31a90fb13ae49a423783c5111e240488286a30bf6222c9ce865d042a49049a3942d238a1d645da8546a20b093c12d920b23e9275e06a865d088619fa44bc4750072275c44b50fb8f26496c938865d080a4542877c41b081e4a223dfd29108124a8a3d8d1f123ca13c48f54547a40e497a0f5c5451a710356877863d0c7218fc33c87910f261cbc06a90fb03d60b6409485470f6238dc1878e11291e1d643a98c391d2a1efc75047b18f261e4431f863d03d61ec490696ba8f63151c31f879103d60b643c986790c7a1ec4b5c8409084613c40c4912f21ee5b0c10b875910c6441a3d8c63f21de07ac2a387b1061e44149f58e1aa20b1e4c2a38759045247a23d8d3eb1cb1151e3d887930f2218f433c92710a8e3a446f7d41324f91ec63c986790c7a47da2a3c63f27d607ae3c987910cf218fc31c863d21de035487d81eb1b9e151c3d8851102521cbc1878dc1028a1d643a98c1b1bde37e43dfc5bb28ea24f442594ce8f631e4431e854723de19e40f58ddb0f2618e4938925b08361024211927924d2497c88691190892377c2d184948a8f07ac8778dcf0f2619e431f863d1bd61ec42a3941324e1151e6f58ddb061e37043ac8def0a8e5ada3d8c67903d6376c8778dcf0f261e443d8830f1b821d648fd8dee8f6319e40f5915d1bb507ae3c987910cf218fc31c863d21de035487d87bf1c6e0c540f58e910df649f20f5c31524fa47bc272831524e2445c88287b12ba647d40f593f111224d4c8cc872f0eea5b1c2aa920f8b6e588ca3a51998a2204a48cc85b3028a30e48ffd4ad2599) (q (ReplayFast.packedGroup 6 0x18fc02a80050f5a1eac0ef80630c52198480a821d206d018e00e8fed00aa0014031820d06920cdc1389037004a0d2419f8233043a3cb480a85f10522538a031c7ad0cb644ba02ac7ad0f52018ca70806300aa19542378471000a083413490c50462194232ac005041a0f9402684451cf919463d68349067e1ea436680fb0cce0a2a118c00507ca0b8c3288049044208dc78c806701fe08c2328c2211ec517d67d282211f2517c6033804301fe4eec0df93b480c7018c1f2800500aa083402687ad0f5615dc3d4857d03be09a486a846f0be2432431f8a9b1d7639f4314865d0cee438475b87330a723aca2f8c0630aab08d48234063800a083402a83e500c6126c02684451d0d0fb627c8aa480c7126c3d687ab03be18fc2f8863f09361eb43d386610d660fb41a4833f051a018a1f6c46f1d4d018e810805f84fa367202ac005041a1eb43d38a3920ca18fc2aa800520ba1944836849b0ca241b432a800500be28e4832905d041a013475385f508e624347b4889f01324ebc1f6900d00aa0164031866120ae3c8c7e980ff02e203d2328c05f05c6403410e902e8beb28e4832863f03be17d4326865b0cc241b48068687280d17d63d687ab0be32aac314405f94724194002905d009a3e6c24e805f0be2226a02fc05f0f5a1ea41f689230c9a1b3483645f18f5a1ea44768f6729c241b22aac6b320d10f2e85980e51a590f1e86c80e51f0109a63d687a72b9d08962378471030b3f040728f5a807319241344005807252a40c28039009a001432491c104d208941e583c7046a3ed21e5c04d0072061400291c10c9209a451c8224878f013401c8185000a47043248269044a19443ba862f14da2222112c77520ca3ef427981871fae148440685f10795000628f8001078d00160c28039009a001483290cb13ae40fc3c386350a420f2c0c48fbc800b001411a904a800b00141128185009a19443c18221201a13c44064225800a061c7e582251f9d127e28f9028800b06142be856f0a1600143c180390f3a08d42bb83e50afa14e4827902f0a3e17d2002c651030a01349a38005093e244a002c66b285a0b7c2be83e50aee06149a3853b0e5e1e0c259804d0f4e1ea444c889d26564f749a9891700c628e427893f1000a155251cc235205d245e9a38913846a3f3a2aac5211dae155476a81670b1a44522acc7750eee09a485c4185830a112611a903a8833410c11c8f3e830b42bc01cc0390892106401c942111324cac11981851eda40ba0c2c039083206142ac863f04d208cc825479189e63f0a2fac4f11da5156631f87ad0f56077c33b86290aee0f942be872f0a722b4428f8449846640ea20cc185007218fc02687ad0f56077c20c86770c5200747b58449046640ba224c2b70eea11243c88559268e08cc10f90088ab308cc825903b1f9e18d42788558889308cc82744198c7e510c31f80390cfa198410f902884d31eac3d391c129da1c8a0c2c185009a2ea20c2c109021e18fca2f833f06920a4402681851efa3d5c13f84a91b0d061601c863f28be01349b4818503b3087c8124185a37a087c7c940398072044401c8043088658bc0478069083100e631f818503ae03943d687a91e463c1c0ec84bf0982538479a80390c7e01343d683490f560cfc0ef8f430caa46f478584490cfa412483582df1ea61e4c3ca8f4d1e8e147c13444498f4e1ea433b87f51ea507669b48f19043a3c720c2c18503b23cfa0c2c63f07ca1eb41a487ab0aee0cfc2be80430886482ca2f810d2c5e023c03488b7052a17d432e8184883315dc1f2863f28be0d2419f857d0a8e4da414a8184821b0d2419b810c83b318fc1f285770ade15f4791863303b23d1c20c867d0cba142c79a85391e9a13c43bc851f1da5106620c90a91e9910667a38f230c7e0f9402687ad0f5615dc2b7857d03be1cbc2858f350a7213c428f8e8f157619dc31441d99e4618fc02687ab0f4e470478794ed1e6a1c8c3ba87911e9a147c1e541d78f5a1e9c359404d83ae0764202804d236a4142106c5810ade123c072848c809b1064106804d02963daa20cc20d080a1a0c0eb81d90832556c82844198ade15f46c4420d841a075c0ec8f3b210a105c51c420d83ae0764106841922a1083688b8f28821b043413841d7867e075c033806900d600940ec87ad06921eac1a281df010208347cf90111faa1124842863f0c520a2c32e827b060e423c1768b508893075c0ec806b20220894224420d83ae01ac10684150892089480c444983b239ea106c1d7067e019c2bb806900d607641a4857d0516083448b865d0cb606162a1833f068a0c1c2bb81bd030a3f2c10e8fce830b06147c9821d1f2d06160c290092052409429582e904fe35b20c2c185043a411a106c1d7004a1eb43d581df120218a431f9065081242ba0ebc043080a023c08884050086023c0ec85810ade15f40f988cf2ab64d648da80c3182a124c341869903ae083483e841521390836213840f2109075e84090af0822075a0f9c1f3041a42042039098841b106c204907c83e7416482e840f20c107662028913041a010c036963507760d242c081df03b2112408380a1005a07cc1f8921a83e70d2419b81f307df07e4322827083b307648828def03b244141dd87ad0b020d2c2bb856f03be192c48090230dca19941f7842717b5441685281df20ca) (ReplayFast.packedGroup 6 0x15400284352435019e02a80670a42147c0c38fda80cf423c29181871fa9017e002864b00be00043d683b90f564ea42aa8577000a192c02a85410afa240402f866b0a7200043d683b90f564ea4033807d093612847cf810517a901f611a807d093640ca033c577000a192c02a85410afa240402f866b0a721eb41dc87ab27523b04033807da116438428f90b480cf0004002864b00aa15048df890100be19ac2bb857d0a723b0411a87a91d9a3af4233804d00ce09dc1038e190e8242ec2a485f280cf367413f8bc3020a3e5a02fc00100bb088411a9008800301540028001088242bc02e90851202192c1dc87ad0f5615dc2be903f043a40749d4866b2192433c29c849b0a3e3b02000c05d000a2404aad804d067e0d148da8001210a40cc32e8661211e0bfc17390108003052c27282b7066e0d1416b87190d0640fc7de90af043a407433590cf0f02000202ec0050782441202ac05d000a192c0ef80551e524294081405d800a240402e866129510176002890100ce017c02e865b1005017602e821f204240940728f771ec5017e1a4833f1e323cec32d828d1e86126c02f4067846e457a02ec0050c96077c02e807d00ce040c07f8f2882073cec811915e81ff017403e80671e76457c1f2807d00ba019c00284b30c960ee402687ad0f564ea47a1849b089a3a1a033c005119e1a641a4833704e203fc033865081ff0014467869906920cdc13880ff00ce041c0858bc280cf0014aad805107720d142be81df00cd03fe00288cf0d320d2419b8271020603fc8454103800a233c21a963501864d6207fc07d0d3200144678349066e09c408184350831019e03380ff01324ed498a81692162049a081c005119e4d64061963503ad01f600288cf0d320d2419b827100ba24043268051009a15dc19f87a9068a429432d865d0cc201f42208d69236a030c047962f00d24fb40de83070206059c083c49d09363eaa081ce831d1a38349d08cba80fb3ca47a18f190d0e126c13e940d275d018e29d876c80bb01f402ac005120208c447794a90cb6197433081d9043e15dc2be85392022406424d849f1d8100e61a4833704e1001601c805d214a001403e913100a901760028039214a08dc4014039822a001602a84b3041a00141a4833703be00e431f90a520b23ca49058103211209c4237805d21163a9c2f8806280bb1eb43d5865b153618a201cc03900b9018e2508f9e80bb001420c403980aa12cc106805d00c600e41348f3e807300e408187ad120e4352081c05509660834134403983be00e4834864520460a0a01cc64f00aa013431780390cea23dc9958e0f020e222408183c723820612083c5810aee15bc2be83ca8207013432780550c5e00e433a88f72656366427883c50312089201cc055096608343ba803902061e0c13490d882070eec3d68581069615dc2b781df216642e432287770efd018e02e83bb00aa12cc106804d0f5a0d243d5833f03be43148328f3b01ca19147ba90230c5211c480e866521920a3413e8d85011a2d5a02ec3bb00aa01343d687ab03be0174a54806320ca432433286290c92432c85788cb112220fc0c381891fae3ef481f82c122e9018e51c81df00c6408c324805508de12cc106804d0ade15f428581032172437c1718fad031a3e0408581890f222eca081c1df00c6408c324857d0ade142c02a846f09660834036810309f213c40c48fb88207077c811864910c619b420184490f065104757406380aa11bc1dd84b3041a1eb43d5856f0afa077c08186650c521924110902700c64062081c22120490176a548055077612cc106804d068a15f40ef804300da0174316810d08de225c212817b02063dc432481071f01109635f8349067e0a4447a8d9304fe17d2086c06d0d7e0eec1a4833f068a15f4086817b052223d4141c221201905ee07f8099277600b409c8187024d043634c8349066e09c47b4847311e1041e14188ca8207010c0fb824f0c5a0154002804d03be040c8398f69084a11cc7c688f92869040e02181f7049e15dc1dd81df0ade1eb42c0834b0dca193c3168055009a11bca1a890311fe224c47b8e0f22963e1c3be855880bb0154832846f20ca0154259820d0ade15f4857805d0c92432c031c50b09e23ab202ec04d00aa12cc1068e7d0d7e0cfc0ef90231f664074983827d1b250156002805500ba1a640838103021a42140318f3a821b18fc8528f290886482ca2f810d02cf075c84541038206045600282332065040e852810714824324832805500ba18cc1dd804d06920cfc0ef88971eea012440188f50cda218c03c902305222d6420182df0c92040c9da81150a2e05ec86581ad1fae42bc02b816710823db2118c07d04610a0e995878311ee3e320ebc0430d7e01341a4833f116e48548088f9f052a0a0c5aa410780aa017434c81d70462010c03684392c6a041c0868dfd080207da118c6712951075e002823080bb001402e908903ae10668428231846a40ca0ebc6450f5a1eac0ef81d704623ca410f90110cc24da4a79862884632734808821d206501760ef83bb214a08c483290c50c8a408c80e821f1e76010c03684392c6a01740fc423183be08c4811864527de10e420c4231844208dc78c806388720444b1a4055800a41f48528230800b015400280630463427411a903680c70014106863f03ae))) (q (ReplayFast.packedGroup 6 0x1bb431a86992a7a0f3444781c1039e20bc4dd8a4d1f1258520b3c1db03ba219a02ccaab096600c41e2854f0abe237c42594cf25b61b54277812d11ba568c202859b031e1e8c2da88a908a6116c02c84cf0966157c46f92db12521a644258a91299e00dc2cd81c1039e097405183af015e20ac0c28e85136225240b38a0e830b0ebc4d6894713a6059e40080e1294d016650284b300620f142a7855f11ba4b5c2029389099e07044e2403180b20f14002ca81000a0eec1dc84c5044100160c28031079600140c68167158506362f485eb2571001600e819b00562a0420c80cf00620f2c0ec8167031a00144b4443fa12e17b485e4439a1f64302002d5a30062166c0c787a3077211d4056846b12ba24a44aa892f126a0db440c94cf025213b445485b101064bac1a2800505a507660c28ac2831b0ef41df8d2d22c6178c8b24185831a06120e3c3b9077e4cf40eb811a830b01641e2403387760efc01940598796166c0c281c700b200c41dc88df10964b6c0ec94cf15221b54494812901461bb434c83e9aa7a2b0a0e3c031038e237c112c84b25b62a4423a8928838f0f2c2cd81858bba16c42dc85b30b6a0eec1df843e82f70eec1df89bd0066272a02cc3cb0b3605ec02c85dd0b6201920bdc0310772237c0ec843c80cb0eec1df85dd0b6616dc54b8033154500c601883cb022a166c1dc818500ca089446f817b078901960328ac282f7071c2ee411b8b46553a032c185023600c41e581151502166c0c787a302f613044ba81c70bba237446f884b25b6533c36a84ef09ea04b4454877507724a644b583bb07724a04311861d0056128c252929523121b34368917f0f9e0a248e492972486195c032417b89ca061401883cb022a166c0cd87af077216bc0bd81c70bba237c42592db299e1b5427a906120be4baa0c2c3cb0b36063c3d183bd077215a42d8817b0bba237446f884b25b6533c54886d51252028c34c8495030a13bc27a88a908da2a4c311861d07760ee494c928109464a543e886cc830b0ee42d883cb0b3605ec2ee88df044a2b0a0bdc3cb022a0f1208dc3cb022a188c30e86150c4e2b7c1e583b9252200c42cd8185023605ec2b481c72ae217720e3c3bb077e16cc2da85b7154e00cc55a418587962a042cd83bb07720efc112844511be1e4c2ee85b10b6616d429c8aa682370eec1e583b924fe416c82e81150b36066c0c787af0f460ebc2d792eb0b62177446e88df10964b6ca678a910daa24a401b8631030a029c34d846d1152046c36d81c709de21ec26b8aa5129622f41f48810838f146494541858daa533c1e583b9152a13d49454031879604541b1859b077a0ee41e28031030a2a44427884b10a622b446f89370bba24a42b285b50d3211e402c9507155a4b245524185814600c41e58115078a2a043d78615077a189c1dc8185038e1104549938d0e4610e45524441879604541e28031014606140e383b906c6166c2da85dd11be4b6c49492c90d32124421ec2251529071e2cd83b9153a2ab424885b50d3217749908928830b2b9c1e58115078a166c1dd83bf030a17749b985b10b7211020c2c0ad0b36237c96d88d525b624a434c89e725a62872018c3cb022a0f14540859b0f5e00c40c28443014610f426087ff153602b44f38aab06ce16d497a85dd140a237496b9389038e2712221c3cb022a0f142cd83bb077e2a4442588df0bba16c42dc85b3088316d421fc9b92c4e2a9a02cc5dd0b62016454e443d879604541e283630b360ee44c0896b0b6a177446f884b25b6533c36a92c902521bb4288896e87d71bccb5541858796166c3d786230c2a1a6449486b30fea24d424287a910fe17742d885b90b6a4bac0ca89b880b30eec1df85dd26e616e454b9627136d00c61e58115078a0d8c2cd83b920ea41e401892eb0b62177446f92db030a01644c092c912dd01661dc861d0c2a0162018c3b90c3a185401880598222449411b867d253500c657383b925320f2c08a83c51502166c0cd801d0056153421e82250b46237c06785dd22c216d4018844325361e2492d403187720eec944912500b200c48a983ea887b0ee494c855112dd045621e85ed0bd2045221ec3b92522417482d82e688731bcc9474419897e10621e5c3cb150110961c083a68833167c0bd43cb89660ee41dd83c7888e02344be43c58c46187430a862715bd0b9e2f385eb25d50b8e568854515850a0e55d854d158d09a61b1884b25b6502c5484231955612dc54d422590964b6c7fb94ce84430234223420d8b96589a0ecc84b25b6533c27c86d4831b0ee41df859d031a14340ebc6ed025245b20c6c3b9077e48ba0c2c3b9077e212c96d94cf0daa04a4376851282f70ef41dc94b7091e1a640b4c0a326f5059e27884f322d904561dc907520f21794975410d87760ee4214841724fd041e27c83cc82071a3c349829081ff183c30c86b680cf17ec33d405f89b253bc9cb405d8e3e45e202ac4bb09723a9a026c67319cd00e633488e68003000401c9037009a08d484e404d8072000400290371202198410e901480730014467803926b210fc21e94a88073120c2408038800300040028901009a19ac02e404d80ce017c002955b000219c495e8055120201342bb857d089230dc02e866d0a723a5c0468bd680fb0d8c977892880cf03fc28b807d00cd03fe224800080fb) (q (ReplayFast.packedGroup 6 0x26220ecc031000a26740ddc1c912e9045618785b70b1a0dec1ab83bb077a0ee41df95651f2a22044428699127221fca3a85dd0e5e12cc29c8569091a08c202fc7fb0f3500ae531802b1592017c4d381c91309017e2a88af70a8a2b640198b01070216dc3d283bb101e28f418785890772063c1aa95651102220c49c884b0f9a4b3427484f3115249542518ab280570ee40158af700b31c647df402b87760ee42a68ad91f06052c02f817302f2269c0ab89c9147a0d542f092d90bf900160e88035005607641e6802b000a1e9c08a402b877a00142d083b90376123c015801d00b21ac40e680cc837700143d381bb079a0b9a0ddc0351502073400283e903e616842f785c50c4618541f686b706ea1f04490801d0056033c1dd83b9088e06ec30e81870cfa208486e81350c3a0eec012826b048a083c5688229042a48cc91f852b23850fb600285a10bde06ec311861d07d21b347b2932d065e0ccc1ba82912a050fa62d085c70fc617ba002c03515da00140e689a283e70ee41dd83cb088a112c25f86230c2a0fa408a87a7066e0d2400086b304da0fb40f98aec87db00047fc822d21890fa608883cd804a00749dc8008879700d454043c5951600c44c943af8e561e820f9ca9b0d42279a0ecc4bf09862592033c391273d00d60f984050c3a1854033803503b109a6487883901cd076633f826880cf07cc202861d0c2a0eec20484210836076401ac03500ce101408884ce84d30eec1dc82692506109c93f4269882a103c94641bb804a00ac0dd4225843a49120f9c4050c2a18741dd81f3044a19fc9524225877607cc1dc9281003a00940338405011e1074088929e83e7101430e86150cfe00740128067080a023c1dc811103e60886945840b256107ce20884072525019e202861d0c2a0eec1dc80670cfe06120e3d60712690616a8d84170856108c941417b8b92161208dc409082a4482086c7110441019e202861d07760ee403381f32cb2071c89c4067821a188c30e86150c4e019c08d854b15bd046e1dd912900ce06141f3817b02362a920bdc40502f60434263422187720efcaf1418587720eec01e913d030a13e487384050c2a18741dc83bb2cb244e433d80670f2644fc1dd91290a56060c874406795a2088430e81f3077605ec259913d22523cbc7998185021a188c1df80670a7216c42e486cd22762b8c56184eb09ee2aac25191592701019e0f983b90776596489c84050c2a187403342218c2a187420281f307720eecb2c91390cf60efc285856915a217ec29c41f38c2a187420283bb030a1024210867f2255071e8bd803c830b0ee488f8405021a0eec01e86150c3a446c20a91210cf617ec8bd91230a3e0f142a78ad1158614fc0c1851080671724019410d87720eec8288185021a071c20484171e3e04520e3c185021a0ee41dd9051038e3c9408a41c7830a04341dc83bb20a2539c08a418587720eec828818502f604561de83bf022905ee1dd83b902f6447c8948407226505ee1dd83b902f60eec1dc928b081a4a7a0c2c3bb0772539c798410f8b720e14b3e40598b3e52da018c03100b200d608783bb0772061401a86d7096617b421f84092121061608783bb077207cc25985ed0872102484a403587760ef41dc83bf05ce00d408ac5e90bca1612087c3bb077a0ee41df8115096600d42f585e703e61b5c2c2410d821a0eec1dc81c680b3016401884050c3a18541dd8025003a0ee4087808f020a06240c38035030a0884945928123924624208849d25261a042fd92970a7e2772110c4050c3a18541dd83b90442101c20e91a723164a94a2f86810f2a4a9c954851109420fb2110c4050c3a18541dd83b9253e46348d4840b2562517c340879525664ad428884a907d9061602c83bb0062043c00e8025080a023c0c38189020a187430a81850836108420481d98cfe4a820c2c3bb077200d4202861d0c2a061493f91c7082a148494686810f2a17ec288853f2d0e2b320c2c4050c3a18541dd83b9081e109c8c391a32506517c3408795250a4a1c28884a109ea2a92087c05900620eec1dc810f030a071e0c6911b081e44720c6c41b0812449a0c2d133077606142039128830b0ee488f410f80b200c41dd83b9030a043c46f810d0abe05ee20f841325010436211810c821f0d8c1dc884b25b605ec548892901461a6424889690382073c4db8a450b72043c40f843c830b01641b183b912ea07040e789bf14a6043c441884b25b62a44494869902f6028c2488a9882f700c41dc8269044a0434945410f8466276a02cc059078901969808f4e80b30164acb803080b300c420284c700ca05ec46f92db12521a6402c810f022200c43d783bd077212542d18569154a0614202861d0c2a0eec1dc83bf2502596494983e70cf617ec29c8aba830b10141dd83b90aa65a2401e8ac70066073c3fd417b896600c42cd855f0bba154c2a585b10b7216dc0e0817b138d0196088810f00b212cc018859b0f5e188c30a8185049e1ad40e388df0bba063403241c78c2a1ebc311824f0d6a0ee442592db044a533c36a81290dda0fa454d418580b200c42028185098d0196202861d0c2a0eec2af85dd0842108c20485b122564394896867b08ea01920c2c10f0966166c0c288df0bba06362da81c715490616233859b0772212c96d94cf15221b5449481290076) (ReplayFast.packedGroup 6 0xee47c1814b006a101c1e24439818217cc57a8381000a2b8c1dc8d230b1e25f43668f831345102e086801d15ea1cbc205803521f110861a883091115102e06083bb02f214fa1e3d33325aa4e221dec3512d3d03060868483018200d44da40c1821a17cc57a8381000a2b8c24184c3077a51d47bf893f1286231c43f83c70816348c69c855f12fa1584296849d0182265a205c10d003a0014571854b0a9a2a121e3caf5000a2b8c2f9810d003a0e0453e8ad50aa6348c1e38972877b0ef456843c7800a2b8c2c786a0877b0074086800515c617cc57a8733150a152c4c083bd294e163c0e489a4877b007457a873309e60014571810d150a152c1de84b901c6157c503957911b90ef600e8af5155a1ccc553410d821a06ec00e94f3088906ee0028ae307720efc779949d087104360028ae30be62bd424184c3037612cc2ee88dd25ae24e430a85f3000a2b8c57a8483098606ec25985dd11ba24e4b3988e910364b5c00e83b9077e04342f083bd0506148ca4e8ad513361e042fa43bd8be62bd41c08483000a2b8c26181bb0966177446e92d7127259cc08681b30bc259ac240801d0ffa0eec95584a913b9043600e8af5090604320ddc01d088904364e38733137900760028ae30906130c1dd83b9021a23740dd801d0b1e0ef200ec00515c60f1c2c48ac3003a0ee41df949d0ce10f1e0dd810d11ba0014571848309860eec1dc83bd878e17720ddc035037611bc4c941bb821a237442480350be6001457184830986163c1aa80310342177454580a30966259428c840b0779043601a85f315ea0e040028ae30906130c1dd92d7127259cc3e6872f0d0206cc2f081570a7e0434547827f0dc904360028ae30be61084018858f03360eec57a89392ce61cbc96b86810bc2055c29f84830986120436d810d0376237c42592cd0252062c04681d48dcb55e44fa4421877617cc0028ae315ea24e4b39872f25ae1a042f081570a7e007436d842113451b6e002848107761fec56c85230a564aaa210c3bb0be600145718af5127259cc39792d70d0217840ab853f0906108236bc713291d1b360028ae3039211b2350c1c913351a0624189c48ce304344d34655903619461aa85fc8c9f1ccca3a464b85564862319c88113b518be3fe88d88c5b1ff44fd46278b1e367c9c185f4818312cc0608518822b4b5c49c85e1022a51d2311d4a704fe50e230ec5c70fad18561dd94750e5e14fc0ab85e1138917d61aa84248be7120452d45f1871e45ca252c395094917ae1c89306817f02fc13545e98252067a2f3c7e526f917963f78b848bc71634b4a45d38ba608a411682152471102630a862707721022141c2830aa2151456a45b1ab524c8a2cfc6f52d55128e1ca87d8877b0ef41dc848f094612422b2c0011fe23f942788ffe8ab3204c3da44f389e628bc57d874115a91556b3782108a43474410f90ea8a33146454984bb14e1146625b84b914d513fe12d915a89f303649a540c1877a0ee406044f782020022251c6230c2a128c35b44f3945e1cd439b8adc89db0dc4a3d44eba95a3d3a262c35f04ba0682261c5b70b72272a25fc00106920cdc13643cb888a0f2a252c36b29a9128e2d486b4818316ac060449f896600145718033088b187430a83bb077219f4222449b94222a2c7b98a76890b0d941d640338066120e0e0897c806700cc568801d15da0434561854508de268c2c785b3006a2a041dd83b9138a120c2ec83c789660f1a241c48114b60074576810d158611bc4d1803315a2237446f92d710963f642f09567146e055c2088a1c8903073c4be4471ad62559a237c1c912f911b62c78589133111ae3f089fa88b722b44714449a7060e9a142c5c907760efc1424443896e1772142c179050911061d08292887b10f44c5443f832616ac975443d8062272221cc58f0b162652215c00114e5109e1cc8fba85ef051417b4423aace230c27f40c18182123a210c5cf07d9107e0a2907a883b23ac4ed440f8702103a17bc3b9077e0bda20dc377035510661b2946c882f16a443444158e26104e1b882d688230aac1cd950a881f0d44acc959c85e70a8c186873705e510368ef821f21ed102e1de83b90d62030c98e44098a221c94203c3b9077e169428643ed8f4e064c2d692ea87d34bb40cf43cd85560b9e1c782fc85c74c942af42318702348a08ac1570e5e14fa00ec01d14b600c40e589a2804b0d94afc401d803a287408a83570062009418a9565074e276c4c88381131634944d441d991be4b6c7b94115804a0d5c18a89db037e2712012c01d000a0ee41df888325b6009408a8a19293a3dcc55e4115804a221443f888325b6007408a83bf0b1a500437693d7037616cc55d8f73142d06ee17185da804b00c44d1401d822a00c400283b9004a26744cd858d0b660074441888525b621fca0085db0dda15147df8998803b0d5c00e830f2ac900960df81c9129e045401283bf1b1e06ec0e494f706fe1634b18815f003906ee0e48972804b00140dd401d8062076401289a305560e94002801d03260dbc0a18f7b05a6548c0df86ed0002072497289752c363cac4ac4025806200940f9c1c913450096018894d0556187430a8025003a064c1b7814305a600045398989073651620ecc03103b1045601883bb101e04540ecc9910392258a08ac0330062076408a89a90392)))) (q (q (ReplayFast.packedGroup 6 0x21ec1c891b7048a0d941d6804708de061496881f105960b441a6857f0af21114a6f818d01860b3c0d4945f080a07b43ba87930a72060c24683e1209a40c428f8bd487c308cc7a28f251e220f847a4448da07208cc79843e18cae1b64174862883530e44122818525a20d9443d82cb069a1114167818d0186537c1d681a90bda27e4af542cf80e601e414541a9848a06149688365072221ec165834d088a15c40c68583091a537c0f88047089a052c1f0418d872209140c292d106ca21ec165834d0332068c0e79316830b21ec34c808325ca0e440d18245059e183c35781a9051650440e780ce82370614b1e818d0236446a443cbd9096e2f0a331c663110e08d411990f2910f198c8f6823721d5198e1149550859f0e4443d869901064b8c167824506ca411402391b708de0eb434781a3093e12a41dd86630cb6019c08093bb03e71ac43ce81f290f7074c1a2836500020b5416987a70f520e441d694c7031252a2067c01f002a033a436c54929d1218648281b0909f01649ac93ea8b271e8c2c988a48dc31b84424424d849a45da420c1c9170d20e62d68139035520be96c9388904b0cfc3ed480d8b6619c2401c7610eb60cda3c8d2cf0be91e0e3588fe88eff16dc2c488131ee5030612280c08eef091499f80c185164bd4060826a84d309a436343e986aa0fa42fa476d90964b6caac4763a5ae178223bc45b08ed1d762e487d6887716b4a3f8f610d0210ea10dc5a10b8a17bcac487112d5a4c3c9cb804f04351c9642592db299e4b9c3d946e58fc60dc43e046e1a5ae4e2236dc5c70b421f6c19f87dc8847165409984228d9b0984132834c8d43022c042802c8d130b64467953c8d030dd4ae89405265a1a9c19b433f8cc64cb4347833e897b1d4c78243fd80e60ff2170c68f0cca0cda154c6e10a021caa08ec11d05c20aa4421816488d31a2404b8469093212f443688b28ce316242ed43c9a99e0f2454845d98b724d0c2ec462991ca14aca0a404b8096122c1f186470f891196348809b08c90016002902c8c2b001488945f3800a4e4a2c0c0052bd115de00290828adf0014ae14565800a55522acc0052b990bee00282fa8a330014a9044f3800a404a261c0052ad503c600280f089530014412449f800a41fa24ec00520cd126e00290c6890f00149f94483800a1d8a240c0050eb911be0028b5888db00144f94445800a121a21fc00527f110f60028fa8881700147ce4409800a3d72143c005050d101e002934087db0014a5a40b1800a02c21e5c00528890f160028860877f00149d943bb800a4ea21dcc005270d0cfe0029376866f0014314402d800a00b218fc5c90ea21f5a006c00d0e010bde036943c858716342db8558857f011c8be403f807e000411a822d1fc10a1640d828386125592031c5770f5215f48868062807f00fc00082831e3a08a478a4283800208ac1198fe083e7074c3fa403f850a0a0c00087ab066e0cfc3d38345030e062416982c3007e042c49682fd03e60bdc15f87951c050bde2be85770a7a00041a2833705a60ee418f82f71fe10ee600082f71fc10c7e19f834505fa000418f82f71f8d0c7e000831f05ee400218fc2e90a4636f2161c001068a0cdc16982830f5a0d242c0856f0f4e1ea42be826b0776096418f83b91ad21434161863b057e33f468083c320c241bc27a8fb6857f000415f8fe11ffe0b047d742c38f4e1eac0008345066e0b4c2be856f0a1a1cac6a185651a0a0afe49882bf05863ed21ddc6390d690ee62b7857d0aee160498f8349066e0004135834505a60a0c3d387a904b20c7c6b48d3519fe2ffc28695a31a5d0c7e24a84930c7a01141f085ed298e143a17bc229042a40220f9c79303e50a160008ff5045240fa12cc00104b20a147fc425984b609647bc428584ba3d7a141d055000208a480241f38f561ea4a4441bb800a0e5c12282ab25ca46dc0cc83472a9a00b40379582822b0e54a94410d80a2233c7428a6e817b001405980bc8183001432293f8806b001424380088067015473e401d897612dc7434005890627144be85f306fe007400281f306aa00ae18d83a6800b001457185b90056221443f85db0b1e07ca00ec00515c600740198ae680630c7c1d3402b800a2b8c00e803309060eec1dc83bf0056271c2a68551137a26ec2e48f830a7610f40c1840680570014571801d006600d4141802b05ee0302015c00515c600740198035050616e42f9858f006200ac09492cd1096237c2ee84b3079500ae0028ae3003a00cc2408409080e00aa060c00515c60074019899b0a9a269201ac00515c616e400e80330be60eec1df82850b9214ec0ab85e125ae220446e80c1021a00d422284b30bba06ecb4993c908d900d601a800515c6007401985f3150a28a43289656821b00742e4800515c61ea41dc8f8307da10fc9e385dd093e1462060c00515c617cc1df83bb003a172429d81570bc24b5c46e885910ea215c96d85390e5e0a142dc8035077204340608f8307da4f1c24d849f0bb904360028ae30be60efc1dd801d0b9214ec0ab85e125ae237444082850b720dfc01a80330b1e0d542ee83a7096611146dd40c18be6263c4438990803b001457184830be60eec1dc84c315ea007408680c1081600d454289b50aa2045453b88491f060f14b2b8409087304a4966440b881610e21e2c0c1021a) (q (ReplayFast.packedGroup 6 0x101a1f6c00907d902c600480b0879700241e543c580120f12473c00911cd0ee600483b8866f002419b402d801200b2011d41f0f8100260048a57053a008a479c58d0aa616d425c938511a90026004824f004523c619e85790fb9140e281924123ea086488c48ef8b1a4e147b948eda586506a472d2d712725514a338f1291970e7427c48c78b521f123ebd44b292a1f5a461c06b0086192421548bd822e016c400430580b60244182489b80f2226a45bc74d05660c022fdc79b0bf61e82459c3772cd922b631d86390f79065e0cb80b1068d1eb6137955b09210eee1cb87ab0f524cfc3d6824505164c0c1dd4777872e091414582050f4e0dd43bb80b1032e55fa3bbc3750f4e0e5c122834726be1dda450c5c90ea21f841cf87da913f0c5c0ef489d82660fa2366c3390829193e2e4889c899700043664033870a132a00ec01d0065041e2db864e807700ec083489d82f256f244dc00114f1125e2d2849691330d9caab4897871e499a02ec37100b9224e2d4969a86930cec1a444bd9082308223fc7e70979119623f846491231aa4805425186be0942447c7a727a910f61cb843c8ab315644fd488b86b64b82444c36f2a9114661cb851890f758ec81e44e38686138a436c3392ccd209631c8b3089370dd4a6c43498692126a404c5c926d6093440146db8b92200c3ed46cf8b9218a61b583950c4b1f9441285e68c3f1c448eb4617a5e61ac4065907b238209ba224c7e10e8d09eeabc888083cb1c441bb814526fe3ec4288942b04b5078e1ca87e9052507869f588cf00b1077e22485da819b0ac40b592ba817f1f8c36d402986ea1ac496f402393ca189430f81e103c607940ef8029017e0d9cb2d826b0d32020c314861709f21b3c1d480cd00360404011401b8036464c13d92508c2f072c30b462983c607943d483950699185e57481e303be0d9c13580a32cb61a649bd899e817f00a405f8a5689f31e9cab440bf8536280a014c0bf14ae27940f085eb00521ea4ad640bf817e2792114c39f069903b6080826a817f25e40f181df017e03b41aa899e81db03b44e081df03c602fc0f081e506fe13e43d4839f1552267c14585c101b206cc96b862911022ba41d38375043a08a47ee834c89f313e457840bf86e602fa27cc1e109f2185c1cb830f1465185e30b89da89f307840f1828d05161afc27c47f19e2e2632079c2a3277d01862cc94ea80530e440304023804600a40dc80f28df31514b18460d8df21bc430647bb86c61ad618783a68ce30c541d342018a9634e20ffc1ff0402202214bc6ed052d195e0c1853e8c5322d442b461791024b5c49c840c8bdb0c242c1c357200e1eca2bbc58d083b0d5c18b841d11a914862c685050a3f4c84b4b45058b1a500227fd509074d132e0af886c88370d541b4440d931a54cca4643ab8aa219c21b4c5b90b1e0e9ca758881110a028c96b887f0366177406c84b302250b9e2c685da852f04a4b56427d8366036408940ed83c2078c1ce80ec84b716b420d4259aa1a17d2004c0090722073c14b40cd839e255a00dc27f04fa460a004c00913ca073c0e586170f4e189400d8029019a1ad412c400983c60794004836b081900264f2825b05ce078c01181e5069a064c265800885cf0eac1b4825b05ce132c0ef825d09fd132e00d80290216033212dc2e70996096c0e7895284b70da400d802904ba096c0e780cc84b707840ef825b0a4208748a744cb83c60794206c34d039e1412173c08305ce4bda185c4cb081903b6076828a85cf0d941d5851f0aee073c0ef8953030e07a41738961061647d22bbc1df03c2189430b86b521e9147e0e7895a8a0b006c011802903260334004406183c607941b3965b00c20d32265c22b042a441a1efc3df0a190b9e0f081e505cd05860b08f8f2405127e0bc862a892f1c4496e448d8b925722222c7fd26590fae2dc85c30b823b1a1f0c3092bc90b462418504859f1d843ae42cb86125762133c71f092d07ce32f921283532ea425c8bc280e322845a3404780e20d1c43d8391236e09141b283432a9a11bc1d6804705ae0b4c8f9844529be53e208dc55107d501c643d8391236e0914971811b00e24b44a6981f1009211bc25481a90186032c97981c316662c5c5f0957717bd06a60e7824510f64b9408d839100e24b4402481cb035101c61c88365075a011c08d826705b20914822864110f606d40f980710386155a0f9c09904ce0b6432087b7048a1a3c265961f0aed06d6148843f051506a69dd8185819e546208dc39106ca0914135818510f64b9497b90451d0a19140d4811b03de19141c88a790bd61a3c32d849e83530b8443185ea82370e4443d92e306ca091413582cd075a3a140da879d0236061c29f81a8836b0e44a7285eb0cd6599a0d4c39106ca091413581ef10f64b8c0c285f325ca546407492f7236e03c406c82a116662e1c5ee8bd5062606d20c6cb2d096e2caa08dc87b07220d9497b824504d607bc8db92e5030a546407892e30be603a41668e850c8a411402383ad220610fc82b88630c3219ac0d4818d089a1e7406c81ef0c8a0d940f983df0d66046c28887bb0fe206ac0c58157174e477461e8785103a32fa0d4c115276106362f684cd215a133a0c2c39106ca091482280710182011cb0f4071a78601c42f54047848a21ec1b28391008e23cc1a3834c808f) (ReplayFast.packedGroup 6 0xcc419786430dfa4dc448d82e110521f6403f82f71ea114b6193877b108e23542c78993118218a427288d50ef6163c4c983230b72176c46f884b033e237446283270f5e211c3048011000e0edc2ff85f7076614bc2968745123a20f448a81370dfa1bfc57c895714ba0c5419046ff8e2242da314c8d50ef6163c4c983230b72176c46f884b033e22fc46e88c5064e1ebc4238609076e17fc1d989710a5e14b43a2891d107a245437f9567159618a456246ff91aa1dec2c786090762004400383b70bee04dc37f84fa92e3211c460cadb15a618a63f090be864f1dec2dc88d50b1e0ec41db877512e2268c4c985db0646237c474884b117e206c0cf8129134e18a419388c114a22ae42fe84fb132e28b2193c8d50ef6163c4c983230b72176c46f884b033e04a4194963102ae23a440d88bf11ba23141db83b30a5e14b43978327149628acacd839b22e6284a193c8d50ef6163c1d883b7064e272c27d8a27141a265e37684128c531dd43bd89a3108e299c3148ada92e31dec2dc88d50b1e269c4d98a5106aa0dfc4cb83210aa629ec4b8808d06d126ce4d3877b0b7223542c7854d0a5e5a5c4c988e906520c8c40d89b30056289a4d9c9a70ef6153446a858f13260ca4191969711d2206c02e89b32b3629624d9c323065200ac50649a791aa1dec423858f13ba15344c9895712eb073c4c349578fca42fa423c847039e25ea006c2c1098a0032423ca031366270c3bd83b7076a2354a5d893d2ce6163c3d2818f0b6e46cc1c0888306aa0e9c3c08975134e211c4ab49b38ef616dc46a858f076e0ed4a5d88df0bba215c49e89b3291a26342508a48940707044bd49f98dda45e24fac36522f125fe2a88aca92db1dec4b6855112fd27ce2d283b90f79279e38c841893cb04a4b3249dd839e25c24cdc2b31f21230655c8a15109b1dec46a956702662134460899a93af1d543a5833693a704a424b498591aa063c1db83b51309273e09489cd8dda51b24e5c8d5076e108a4e4c5a50f821ef419886ab0d4a120c16893b709e523c61aa815f0b7a2182375c4df0dd5223e3d487dd11e20cbc44785850d224cb2186c2a3061a4c4a4e3c6ad0f8927160b9848c8ef31de43d9409b813600b24e0c84702c92686260956e9333268403f443b8fc20c7ca3f866506ee1f8418f82fb0d1e10ea41cc37704b620e40a0802c89170ddc4cc8f030916096a4dfc177018e26f60c1825a818f02dc063802c93771f3c19f49b994ba154452549b78c7618e445949b5879e13048f7848e88b7110c22d88d69363162c4d6c94310fe110a4d4c6f50b05269e008800b076e0ed40c8837f1152258c440816505d20e9a4d2cadb0a8a2b2a4d1c9a315a6154455c49a38a9a15145624975876e0ed40c892bf12e9268641393e692eb0e344ba499f92e215144b6499d94a215145254957876e0ed40c888a512ad266e1d883b70b1213f24ccc04f232a51a4459448b891622ca0a8c5ad09b21c7c0a8850e932f0c4418b8a2d00ba28524cac7ff19e5264e1db83b5032216e48d949918fde1f84533498f87424e3a46ac9a1039225ea3bdc95315c118a656583278b660ec41db85890756263c19088df0ef6590a190c3b7076a176c19388dd06460c84454451f8b1a147c46a45098d624bcc28485d4864f0edc1da81df064e0ca48d945418b4a18a2025c3770b5a012c12d804f139e0f8c32188b2880301b42008540931f0edc1d9852d264e20324c5c1572b152626a4684a113192616a67859b1f150a5e96d884b299e0a5c36a49818b8a4fb24bec407005a0f6428649798e3e4bca4bac96312e7148c789496f8cd20b7205fc33d066a02fa4b5c39f017d25a61ea94b8921305f43b295dc88471bdc2114169879e24243768fc523de1a640b4938c92cb1bb43da86991f89258e0c883b7076a159c42f81b092c30d5c4ed495daa8a06c41bf8a6692b74b5c42e88811286276c3c0947492b30d5c3d18191076e0ed44548881125e276c3c3940092af0dfc30485ff127a215c4418f13036250dc4ed49558eca14fa4a9c1d112f5253e09488c9811a062a297c3b70766057c29788c910be3f6239bc737070a057c693494d873602fa4a5c5cb272d1cb61b293aa860f0dc4389872c85ef19a417b4295873e0cc419983070f9e0a524a4c6ed2d29251e2da81de837b03c40de425fa02e05441b7952704be0b4a498cbbb096e2f1a496d2732286088c9264923a5ae24e43f844138556104a48bc3b5076e2292484c5a322da1b54094893528b62422489c5a30e2247bc285950709b61a9419b490f87020d5c41b858d074e1e043c392c32ce5241e3628f988c4b0e541b585a90c49241697987fa92032404888821923d5240610b822321e123fe19c92f891f30e7c98348f78fce18723bbc6410d220cda004c0090eed065e00481968c4b00243124629801218a2367c0090d9d1b6e00486da9013002440442d180120b42350c0090d410b8600482e090070024401433f80120cfa340c0090d0110ee004843a817f002405f41bb801206ea05ec009017900e600480388c2b002430a4581801216022b7c0090add159600485648ab300242ac42fb80120bea28cc0090a3113ce00484f28987002426140f1801203c2243c009090d120e0048482911f0024447446d801211b221ec0090879102e004840a8813002420444078012))) (q (ReplayFast.packedGroup 6 0x245c46f800b0019001e46a877b0b1e16e41da83b7031e159c42981a1014659ec48b88df0bba12cc453893509ca002c9ae800712522a7c006c4431561001e46a877b0b1e16e41da83b7031e159c42981a1122e237c2ee800b08e62a7c0038a43039e259a003c8d5031e0ed41db877b0b1e16e445389350daa245c46f85dd0ace214c0d08473033e206c3058609000e17fc2fb860506fe0e9c4ac800c8023002c3bd85b9108e23542c7818f076e0ed457f87a306c626142b388a7122e04a4429893511be068436a87b50bba028ca0586ed12161a642598aa128122b2a005c327001613642d28011063e172419094c506461f0438482e10eba0b3c44742e1867e0b8429c43238b920cbc19a87dd297e1b6a190c5c909b216943d387bd265a1c6c19783350db652f43ee4011908e2bcc190837f064e002c008832307624b5c440959b0bfa193c1a743b18ef623542c78323064e17241bf800b09b216942f0815727da4e5c3b283b1062e566c441884b033e04a428682f706d225ea1d8c4d90b4a23543bd858f069e1944441884b033e04a4287871f14350d3e2d2826714150c8e3f08ae486430c9c00585a5063e1b3c52c431f908e2bca008c5a5108e23541aa835b00221f941338a22802316941338a0c801723543bd858f063e0c84005832306aa0042190c31f11aa1dec2c7832906fe0046200899280170c7c193877b0b7206b446a858f0336254c1908401074a07541d9808d069e1774259800b0762055c29b85e1089a4b5c3c9888100222b921d8c77b11aa163c4a9819b035a0c7c1908401074a0ecc0ea808d076251940cf43b180160c9c18f83210802211c425888300222b943a88af280231dec3ba85510bfa10a43b28a2a801706b446a819b12a60c7c1908401074a075419385170ef616e42c7818f076e0ed4005884910964b5c454888303620e9c0ab80110761002e3bd85b911aa163c4a9819b035a0c7c1908401074a0ecc0ea808d033e04a400590d710c1002e4a988d5033606b418f832108020e940ea83b3011a435c00543b389f6211c3bd8a8d14ea1f842a88a82876314fc27d8517076241c4218810b02223e141d990a680170c7c19084fb035a23540cd895308020e940ea83270a2e1dec2dc88470b1e18241d8800b000e17fc2f0896310ae4b5c42588dd034217741d990711fa21e043a18187124a451479043b38966028c28b83b3030e0114046857528d20f742d48492876713ec2198431236a0eca27dc8470ef6153c2a98acb0fc22b12218c433108e2a3421887e123390ece1d98f2704563faa219c8470c12002c00385ff076610142188433211a3c9c3c0807f28321d0a218c431219a08e47a54431908e182400580070bfe1e043a18925105201fc11a8f388023211c3048011001617fc3c082e913821d0a200c8470ef626444dc87e508510c8646a877b0b1e16e42ed88df1096067c09488e9103658c40ab831f064e100421887e115ca0c8452585fd2b3628ac509839b29f90c863bd85b911aa163c27d832114b113ee3bd85b911aa163c2ed88df117e0edc1d884fb0dda2134425819f02520c6c1898a0d0826289a1a7c8df1096237496b834e88631dec46a858f0bb6237c45f884707620edc5338acb0642213427d8a230dda0dc4a36830f147d100642387e512e90c7e3bd88d50b1e0c7c85f8992869f06b43bd88d50336254c1d285e1259a0754195c157129d0c7e3bd85b911aa163c0c7831f122e237c2ee83b5076e159c429881b10be0c9c28b834f086229641aa837f074e1784b2e92cd02ae04a40c5808d080221f4129832b13f614b2200c60900161002296c01d0ef510c60e7834e88030ae408e432b8ef627842a789d4863f0ecc84983b120ee0c9c3bd800b000e17fc2fb834f039e0c7c4dc842927160cac562854f08022a0a195c3b321260ec483b832b06521dec46a85530aa229d4515808d086619441888f5121a222043be8873044e0bc2214c8470ef625fc57c431f8766424c1d89077108e1dec00580070bfe17dc3ba831f1596153c5468401811a10cc7a8899921a10c7e1d99093076241dc149831f27160cbc1cf8665266e0bec81591bf2006085c829434f864e06b446a819b12a607541a781e312d90d3e4238986864f1dec296834f0d1e14b43bd834f134618a43f0852f0766424c1d89077064e06b446a819b12a60e940ea84011ea210a48558431123e087c81544298ef6268c31487e1076241dc1d9909308023d440058007085201fc41388fb0766424c1d890770bfe17dc33a90d10cbe10cc1fd4401811a1002297c6fd0a5e14b43bd834f134616e446a858f031e0edc1da856710361bfc1bf83a7062a0c3c50d8a350e8b1c4c20946ff8ef614b41a7868e8dfb14b43bd834f0dfa2352297c52d0ef60d3c4d186290fc2235429786fd86aa1a3e4ce81cf133d14be094877b0b7223542c7818f076e0ed40cf8849115214bc8294629908e26943bd452f831208cc7a8434f869e0c9c572434f8a5a1dec2dc884711aa163c0c783b7076a575c297856710be214c1a78a6715b62574966854b02ae04a454688c9130d0d3e38885a511aa1dec2c787e108925624197834f033e04a4288850f0c8615cc3ed87dd0d1e11b2297c52d064e1dec567854b108e2bcc38884e50f5e18241d8800b000e17dc1d987e10892562483b909321c6) (q (ReplayFast.packedGroup 6 0x2f3a416cbd1105a2f8a4d2cb9d177a2f2425b961485eb0bd496249679f06053c3a5d45523ad195eb4185db11ba237c96b92db0c5a529c4c68b9c8c5b2cbc5938b35156e2cda29acb2f0aa22cd2281c3f112cd0e8e350818a85eb4e945f18b750efe2f3a03cc38d04622c9a031c3411f4500f62e880cb20f600f403192f300f218b4381870f0f0603ec0a0813911220be41fc833680f34bcc4fd907b0ffa1e3c32b40638ba21fec06585d1083e41ec0c4818300c600f40a0813905f201e41fa82f507f216ac0c983a30aea1e6c8ca84cf091d0e8e29a85330e96261419b80d50f42192428142f58ba21fe4a65914124e2088c9254063819600f483d85d1037e050409c82f90306062499a853f00f619ac031880f0e9625c417a89a50ff60e8a4d2c37325e90e8e335874b12e24cd483d948701960dcc0c983a325960cdc06a8f550f410bd683d81830a7e19ac3a5897103120504065837305ea09144d2827292e31abc354833685eb203c1054063a0f617440df81830a7e1cbc20f809d266a5a0c3fc86bd00c6532c2ed92c511ba4e9449c8be51e262cd2031d33520f6060c29f803d0312032c0a0813905f201ec33580630ebe0bd217cc97100590bd60658373032601ec17a82f9134a4b2cadf833680c741ec0c48141266a032c1b98063048a26941354063837e4cd483d81830a7e018ca43803d027206240a0837303260e8c1a683bf041601ea347cb4f2b4e2d8204ec58d0b122f4201ec03d037e1e0c07c403d807a01cc83d9335019616ac1b981bf013a050409c802d08c209ac9e9868e807b174483d818301b226cc0df841f031214fc39787fb134e46d401e8baf1efe2ca24d3c9a701f126ce83d9335037e05040c480f9134a269e12280cb06e609aa4d2cf6b2ab6112a11cc2391259268e38992f2933f133c4cec48f13fa124a4cccda30aa236c243dc3731e0621ea4cbc00128d5118e050857508c6275a4c9c38b1acd264633b8679066d25d63a5878f12e906f61ce81bc930f0ad49654985a97e22424bfc4d90aca275c4bdc3d72d7925c61df945081df172c077897101e125d640888b2804f009c4b8c4e1244d25b605a89678d4223540c54965a5ae24e4aa28f1302ae1cbc29f8863081925760a1825b016a0fc4062802d0ba2247c4ae89638ffa51fa4aec93925ae1a9c1f68209081925660bc8fe692af10d40c5428386a20a0a210cc930842329246ac17711a9254e0c1894f8356213605a884c928f0dcc0c98245072e18a43fe8f6128fe1ab439446d9814220e2007c9391e264b5c2f085052baa258436c86312a82003a492c37b128d247e3fe8f60923b52cc704491b995e154465a491986121bec2c14917a896525408a491589b2168c60a48fb89764e0246ac16d0059230625991dd0d420fd422348bd8b6a12dca40441996a60e245c980e3083110ee3a8843b0a7d10665a98b9d172210645c948bb8aa2536a068c5ad01a122e6103849c91630dd43a3488fa80a11b2439c5511a81217e23696a08e9f0e5cafe874e909b0314016474f90720c0406282b10059047e2d681430e265a94b30825a81a3211c1cf837703261e9ca8b87e10e9e3d84a3f87030e1e03fc279849d0e4e047c15a80d104b51d3e1bb87e11ec2564417d87030e9d211e3f094050d0257443a7c4f30e9e5a8241ec16510534f7400948278e9213ca408c6ad0d4e0cda403d50d0ca10a164748351050920061ab887113b51b9ea0e86e72a591e4e1ad81a08f03191c9ef45478f36151c3d0477d819e4ed23bdc69927351d0e98295ee8e030f642884479878611e237fd3891c9d1b6e2dc86da8dfb212c5ae46db8b6a332a347d55b0929090e12185f6847308e4a9c46758e0224642b346298f564d7a306c36d04e1001e00388bc860b001c182460b800e18320ffc00703fd0f2600383c88c13001cac24013800e004a302c007102117fe0038800801f001c00745f7800e22e22b3c007117514be00388068a5b1afc9d344fba59657dcae582b4895f12cc0b4447392ca1eca219d2ff11bd10c61558f0c88534bf42f144198d8a12dc458427990ae2164433887504f110062db84b708a64e2407186c5095d071e2a981c6876f27ec13a92f2876b4b2499083aa876712dc362966a864f237c42592db064d0ec644088dd125e0e9c1a7c2e70f0e141219fd32108850bae1c687a503224b5c49c82eb10ed0cd62cd8849125e0c9e2628928863f16641c680611e02597218ec32f24310b8600386f500b64bc48b68935022e04bc40c816515224f8c421401190ae24f478995450e5e055c2f840079406001a005c84911ba24bc548940b0bb9001e4e188d50ef6163c00380111325001e3bd85b911aa163c0c783b7076a001c00587a306c6159c453891710a624d446f86d512162b02003c00700231e8c005c00b15d5001e005877b0b7223542c7818f076e0ed445389350022001c37686d515d5004646a818f0ef616e42c783b5076e159c429800b02522614b32814b1441001e46a877b0b1e16e41da83b7031e159c42f801100161444003831d06aa0d6c1b1896314c228840ab841914763f6456b84d90b9200369f6818b05ee14ea003c51111aa063c1da83b70ef6163c2dc88a7126a002c00386991252003454f83cf07fe2a2426c854b15ad003646a818f076a0edc3bd858f0b72229c49a86991252) (ReplayFast.packedGroup 6 0x25144d8881b08b5139e2db8bb916da2ec459595a706a20c5c442895b274e21fc4c684a10bb90bd600782d302a22e5c01e81bf0b6e0bd42c58bb916da2ec459595a706a20ef418b8881274e1284abd42f59b3e23a440d8bdd2b4e2dca169c03d2caa16dc2e88bb709ce00f45cb9655001e0b4c5db81bf0cae047c1b9819b0842091417a8179101e127c1cb874f0cda22dc05a881104e1195e2d6875512ea1a02273c8870bb90bd625e8b3305ea2dca210cbc307662d7a169c00f007a59545cb85d105a6532c21081bf0a6a11dc2738947053f195c2a8829f1789195e5df83c716b5139e27385d9971215445c144e78b6e139c5e28b7505ea110a273c5b70aa249dc4d68bbe88ef2ee42a88bb2884316b40a1894f02ee02140c542d3807a59545cb800f0ba2367c474881b037e0b4c21081a3128e1a3cb2a8d9f11d2206c46e89392666116e5b795a7178910861188d9f05be1cd42108b7505eb0d4420c42d3837e2e5c01e96550462367c46e800f0b5a17440a1891f06e60bd422d82ab05a6535c4b1445b801e2c945c0895d078e2d4217ac73517b90a7e1e38b6083472e24ad38b66812b114c23b400f807a025414f800f177a2ebc25d896716f22f9c5e9854f037e5a0c477400f853e0254007803d034606fc4b385b72c8a0bd45e88bbb166e2ddc5d6835111f6237420c8923171655e45b142f585ea10be4078387a7de127a17ac8a705ea0e1c22d83570b6e491c20c85dd09762e8c7b98b6a88330e0446e922111d10bd61ab83810b6e367c0ef82f517061dfc5b341a38b6e0a7c04a803d2c8a17445cd8b8f16d22e441ae84bb0bba237c96d862d0f6613643769211053e16dc01e9645172202545c784bb0bba237c96d862d09b2003c2d38b9b16d20d743d986ed0a1e1ed434c83732982068c97a8804853f0254007803d2a260a7c5ce8be7177a2f4c5d783570786153c25d855f11c623a4451881b037e2ce44ed8233046a10ba17ad54111b90a7e0c9803d001e0254a89887b0ba21324140829f090e55d2140cbd117762eb41e1854f05010a7e007803d012a544c43d85d109920a7c0df964505ea0cfc1c3841908b72e0c2a78b7c88330d5c0a185b7248e50043768f7b067210642a784bb177e17741e388dd29a22d6a20ccba3174213c427a84b723490e1e5d9854f173d0cfe594854f165d0bd62e88d9f0462237c39792db0cae500214fc1bf012a00f400795132c8a2e545938b8f17220e342a784bb0bb2348c0ab872f028614fc4e0818b00da253a140c4bb25150256007803d2c8a0dcc04a85a7029e544c7c181bf028a475c0d583c12d061bb405180b511aa0a0419f940105ea24d414f8bbc867f59145dd845b178d0bd6a00892f127259cc39789570a7d0a06b228b9b16d22e445c9835d067e1eca04ac03d2c8a02545f38bbd17a606fcb41828116f23dcc49a829f90fe110c5e44281812a2e745f38357007a003c0df9683167259140c989a517920a040718b8d090e2d92140cb9d06fe2ef45e4844311d2206c35a4095801e00f4b22824f037e0e1c20c8381012a2eec5bb83510ce216dc442887f120d0256b2284050832139c1c085b70ba20254140805f0dda500449789351e364b5c49c887f2af226343e6829f0bb90a065958b2d067e25b204ad645080a10642739645080a0bd44538357070216dc3a58469248e0ba439d873f0a0a57541d393a70c62220434392d705d626340ed8281012a090a234cb7f17062d9c5c0833f1ee50bd623482f4914f2cbc59289191645139e397875905ea59cc4a2881b08d22ddc1418b8a88d316dcb39894310fe17744a2881b127a4b6c1c087a506ae1414aea83a712da06447bf8469114e139c5b88309170525b65978f73164510662db9645172218b449a887f08862e4a1c3c5b7001e00f4b22838708324e8c4a7856b0ad227040ab874b17762cdc5e38f5911ba110a3a5c74b166510660a192050b6e591439789d72ce6092449e894325b621fc20c8bbb120f110c5e3441987e2050c1b985052baa1bb434c919712da09c21c3c00f007a59140c98b27070e121c20c4387807a0e1c39793a3129e27040ab88c3964e2e445bd8b93096e043a402cb911726264c5a984b7120d0e1e2db8b9116f62e4c1c38cf508851d2e2e8954510ae4b6c28286578dda017a316cb9517363dcc5b442f59a4608c41c38b7a801f00f417a8967001d140e3a58f82801f0bd42e887f9007a591428b94cb037e5a0c32b85db11ba237c47492d712724b6c40d862d13723c4caa2872f02ae016c00789b30a064e9435e92c48a070dcc0c9814328da0aac181818b05a65884461400f927252345cc800f17c50bd61b982f50b4e053c7c1814523ae191c0d580b511aa140c9e595c1274652444264503829e0dcc2d38145035602d428142f5807a59140df968305ea14d441688051387270c5f18bb9178a0cfc4d349c38aa22e545e8857716e120b65f2855117a520160df82f50a6a20141fa894f0ad615a47ac888111ba20b2402c2f5037e270c39793a3100a253a4e1c5351e26250c4a2887f103620b64168bdd0aa2243c5ca42f5807a06fcb4185d10ff259142ed88dd11be4b5c49c92db0c5a26e478995450e5e055c9d189c1129e1af417a494f86e6050c1f8894e938315ac74449b9973a2f9c5f28ab717a526cea598b7b121e2e2a4d3cb751ee6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e320dbc1b717051f565968bc72b462efc26c94c117020a0c442887f138a17742db8bc88fa714449ac826e870f5a745848b03162616d42ee88e910360a0c58581b78eb254141c381b68f5b4b64b4c475d89b216941ba8711092e4dfc97992228e9f16342c78c328e7f163c2c48c2a8def032400746d98a7a14e40bb94328c5b1d544bf461f9cbe3754ab38c348a6737ec772956718c108863b2850282ab133c0b9819525721ff43ff8393131e140c1ba85750eb61d843b285330ad62044ada929f0f8a4b2c8bd88e7044205522bac1730b964f644b7853a8a6f091446544418fc211020dbc1b70a7d139e5cc8553171d138602493ba85c70b8cab3448b8bba116e46f88e9103620021fcc85725ae220440042ed85da2f4a1f1c0c90f590de61dc87c4867f212c96d862d06f22c6c5e8956716ed0be658486f716310bde586956716d10bd65ca8b15179e19445c142ed963a2de4ad18be6859f2dcc5e68b172b462f7a140c32f126509ce3a8878f1209069e1ba870f138d05566e19260803f1d44281400f85f202e4016400d86e6003c2e4801f09b2169c0a78f83028a06ac05a88d50019032e17b818a818b2f0c25b8bb6803f003c00f94f107364e2c3b285c927f603141b981930ba21ffc17a80cb0da2091431488112aa622ca065c1790cca14fa025c5b90b6a2cb2013d24505ca498200fc027001e032c025801f02a9012e2e8800f004e4cd41f880cb0b5a253c0a1825b016a012c46084cd018a532c025845b003e4a2c176880482732df41e18b7e819717440078027266a133406287ff019604e40d3894f002a0fd4042844d088e18f41f141a7834e1d841f881bf0b920dcc0c9856b0ada14ec1fa884d05020914a4c84a903e209cc432948e850321341b980f901261f7419d80a1281e00b2049c0932806187a0d3d3a31382253a09cc3f1028606fc1b98177129e21342b68187059e04e429b87d52916113209cc5c90fb60cec1cf833e8197069c013c0c5001e17243d485d1091604e417a81550eb61d844018811136e22cc4738649004e1334065826e804f16b40c9873f089e009c042884d04dd055622d85ad037e17241b993a30a7a15d426f84e1109a0a0427386d88273031400781bf0ba202743ff815507f204e42dc89c28917031400781bf0b921ea41b981930ba2532c0d484cf07f2157c2d6848b05ea238447488151036195c39f9655004e1d3c397875b0ec2579c408822911661f4c376878b06222e5a3a7c0c5037e532c1fc85d1099e06a42af88e91036195c22d82ec84531ea412282288e7f032c358849085db472c29f92b705da4fbc922465796f62d9c5928b8908770dfcb4c43f9813a05542dc85db013a237c47492db103618b41bf837917c65a645bb4379934e4e94a00414186e600b4426814085030dcc42683bf028305040d541a7a66a0314a65873e82ab2c9c4538b36818b003c062880f02f2127c0aa820511e9031600787510ba2069c06284cf099a4e8c83d818302a9069e3a881bf0b920dcc0c994cd02860fc499a9205050205dc0c3894f109a15ac2b68539034e0fcc19b8249067e12a49b5433f81f20cfc050966311a9069e140887b034d0a060a187510a7e45ac0aa41a787e205dc0c3894f109a58e40d340c5801e1d4406293a302aa05b4426845b013a055c0df85c90f520dcc0c98183030e41ec0d588c30ad614e41f98281048a0e7c9b586c90e961acc13981f9048a005c07a951885034cdc14087df06760de4138869907f23e5449883dc87f30c541878b6687bb443c10f9234867f46fc13542818cae500c49940c5801e1d442e487a9032603142d580cb20f6060c2ba899c818b003c1b980c507ba069c140817702da254a140d6550352003c3a881bf0b920dcc0c9819b087614fc29e815505024fbc1fc84df09c20cfc15a92b72572472c922874f05da421c3ae41a78ea206fc2e4856b0ada069c4e0853902ee05b446a9433077e421c07c80a0818b1d442e48373002e00540a080c5107206ac2b5853926a24d5430d860f0e561e72402cb7f17060f0c5be433fa3ba027419f85b90bba237c47492db103618b44b084bd06122dca3aecb8116f62d443ae8b248fa72e645e28b3516c21d7607194a68e9f1ea43e992cb27291d2e30786130c220ad49ca473f8ba21ffc26891dd25711a3e2dc961282ab06fc3a885c90f520dcc0c989c10a7a15d44a784df09c221340d58141005a0efc050815501f21f7c1a68289093e47f2281c5030a7d195e46889870da1187e12482708a07406c8f089de89cf055407c87df0d96204497a445b82ee05b442689bc803f16b44a78177003e0fc40a185c906e61d6c3b089bb1022185412486970af6062c29d86a1249d0bd635391b911650b4e254846e80c71d6c3b088110c2a018c96542cf8b921d7416987dc827306fc2e48373032616ac065907b266a050409c8183059e0e7ca4c86c91fd21f6c3578802859f4e2c2e487a901f20be417a833b059e1f549d18575133d0b3e3ae82cf0eb625c413842f58fb61f74a4395f085a70ce436f41518b6a0ed201ec03d1ba239cc37d8e5a807b4f446e986f31b91003e5f0803d001e162c5db400f807a003c5cb82d30ba2187c48f82f5037e1c240a8814f070216dc0a2850304b602d446a84e708b659cc3e6872f0d7e15d429f83f3077220447ef445b8b6e) (ReplayFast.packedGroup 6 0x5fe102817f0c5506e612280f5276a005c1f7826a82e715f4ada834c82c716342c58eb882ab275caf392ca82730d741ad8c3281df163c2a784708197153c751409988a6038c4fb4005800a2e5a049ce6d0aa23962037c36300dd01fe071868e80df24f432c894280c71694133403986da4ba2017c5c90d4e1ab4254880326d5007e0a59530801b14d414f882c800b00342e881d5003e0554122836d02e60fc42e581bd03de56ec002401f800a007c03185d1001a055401c81d502e6172c41180fb112202643fe89fb00fe024c29d84df005e1d9c4b8876701f622441f880cb037201bc077402f8e5e5a74342802e819705cca8280cb29f6021403d40938ba200340aa80050072007c03180fb112202643fe807f13f61cbc41181d52d3a19a41fa80ef0d5e25c4997875f005f024c017830f0bb103be1f8836d019606e4ac393c1077e07c4822833681974e3c00780c90501026613989d70e2e03543d0409384624b145e98be50de62f9a031c5d1001a055401c81d502e605541f8836d0ba24f6429f84df00c61ff407d889100fe0fcc9d18971066e07c41e893c10dee4e6a03fc5d1299606a49144063a7b2137c0b9853f13461fec3cd879f0e2e197c19b805781f6224200fc5d1001a055400281d50072007c1d0898f02e60fc4411836d00ae1d6c3b0897100c601fc17c824904e209b405c8997074501fe3ff87cf1122068a031c75b0ec225c42e8898f02aa532c0d484cf0aea4ae42b587ff0f9e224430a405787421ea40b9850319e603bc3ff401f81320752002c5d1001a07540b9815507e2172c00f84d902964fb429d8669000a0e740de938f002e0e8c16e4005803e00142e8800d03aa05cc2e593ed0e5e5a74062920f17c1001600685d102aa07544c781730b964fb426c853b0cd2032c1b680572b0e00149dd809301ad015e16e898e805f0e1c41687912ce5009e5de84b71791007e00f85d1099a009c06285d1001a07540aa817307e2172c0de8147005e06b428b8063257246ac8e694cb022e1014045913700ae058c03f406382aa00342e881d502e60fc42e581bd028e0e749c7836d1046091482287ff0ffa018c045818a80c705cc2ba85030ad615ec3e7876110221a5c30a4027803e00342e8969d02aa009c00280c5257211dc03184211059018e06285d1001a07540b9815529e2084c8c885d8800b07540b983f10b96208c1b693c50ffe1ff41c9898f01de1d6c3b088112b0e4eec09c87b90e3a018c00282cd1f4d04e6ac396770ad614ec1fa83bf0c1903be0b9836d2036270429f93a30cca500c23e82212ced009e00f85d1001a07540b981552996477495c91cb0abe1ff447494f10426206c17a83db004e04e4945401f8ba200340aa81d502e60fc42e5801f048a0e740de938f028e514cb16401f8ba200340aa801f2d3a2edc2108be0803f53340ea88230f5211043a8898f0b5e406c00f84f30d9203bc0a3920487cb1c844bd40398b4613640ea81950b96261426c814b02e64f6499e83ff0072252a17cc98f19e6035cae595870b01032e26c814b00b205cc9ec80cb12950b8e1c0837b195108b62b183aa81ef197c29f4099931e007eac395cb0ea2406c0b9801f0a7e4e8c33280f7077e500c04c860c84430b349e0420d98be154462641a38b5218520aacb97001a17440ea8bc302aa08b426c800d0ba20be40d185a505c608841f288df10964b3409494b902e6255c10643e58b6a5a742218bb683470be45b98bc3045a1364006969d02aa114432b88dd11be23a4998884b10364b3414181a302520364a98820d07ca12b42648bba895b16d422984b70959195e2da844317be13261a8817d17720c5c37a85ed09fe2dfc1c089091779114617c8b731786055411684d9001a5a74a60845111be23a440d8283100911465ef85b5088605f45db42f9801a2c5a171c7a7045a13640ca85cb0b4a16142288bc3131e036410693d907ca156406288ae845b00345e185b516e60b8c11682f911be0ef6425956717990be62da8bcd07562f72116c3512d3a2c6458a82f9070e0c5c1d581df11be2384192886f102a0b1c116878c870f2c642a88b1485c700342e881d505c611040068b73162e5a745e6813317c20cfe18a83e885c700341674221aa3e09d44fd421189e620220ebc55103bd071ead18eca82fb547c0eb953082ab00342e8969d02fa2e3c5b48b0d172612e42da85dd11be071c273815503a9071e4259567172a599409492db06b61d745cd888b0f661db437685a30a2213249ac8210836f2f142a98ba082fb06a400685d126520034b4e81b704420d545b9817d00962ca459a85dd062e154c1de88df11d2077c59c884b10360decab386570c9e2cba0becb73001a06dc11085d10b96071c1ba817302fa13642d2894b27da15d4334898f2a0a564c3fe87c082fb0034a65855f11be23a4425881b2ace0bd45e7817d2b4e2f4a0e3d69d038e16d42ee88df11d20cfc40d84d9050615d40d1c98f2a0a068c5c641c7978a2f1c5d081c725e10886b4e8b0916062c645878b1306a20c5c2a985b503be0ef41bd8b1d161605f60be8220836f0034b4e838716e61f543ae82e30b6a177446f88e91096206cab38283036e2cba171cba1177e153c17147d5870e5a742e887d50b6a177446f88e910360754141884b2ace06dc26c94c1100b2e2c4e288710bea)) (q (ReplayFast.packedGroup 6 0x17249fd87650511033e0bc82810396070c1c8817f116e25c41ef8557263501a6006800500ce05e4140804703860e4412283670ba201a410f8629019e1fd4408931b04da54940249580819f072c02381c306ce05fc0dc80ce820714345974069800a003403381cb2d3a011c0e1839106ce078c2e487e50c9e4fec6ee804b018a0acc2ee84df0182237c051884b00d22a442b14069870e150a033c00d000a174403480670206011c12280b88207072c02381c30fde040caf982cf09b204840cc8579261a2354039853a8243070c08193612be6011c1c8824506ce0484357815502e654941f74173a60a24ec15a87710a7104861c8824506ce4c6c25f87432a49040e0e583de80cf01a4002800d008e070c12283670ba2072c26680c502061fd403382732be61df45ee87b704d63dac3c2406787220d9c9e1806726064c1421f80c113b20882081c04703860e4412283670fde040c13993610efa0d1c10984c904d5040e3f78391048a06140814069800a1f940f1800d03860e4412285d100d20084af98121033215fc1a3930d11aa549403984e0824300140e19361039617240068047072209141b381730452579c29e91d503060ffc1674069800a00341b38069043e08a2034c005001a011c3f281cb0386012c0f180c52d3a177446f92db041601a42e4812101b24d8440e95e724010486002800d008e1f940e585d10386012c0f180c52d3a177446f92db041601a426685c92786040c3e795ab27da47540ab8121021e23345c44069818a5a74002800d072209141b385d10b5e01a41c2868f01b24f0c08191bb02f611f4041417b82e605ea110c391048a0d9c98d84bf2b5657ba10fc08308fa0d1a10bc8df041f4b6c111420b966a2c8ca498b36811f2cd4a598b2480d302742348b8a80af2d840718bc480832d849c48bc4801b00140e1836700ae03e407d8b5f001a006cac7820a801b015c006800506ce174402088f5042e082c3fa81790f4e16949cb853f0af219ac3af941d102209241bc4041800a072c2e88057001a13641b380690fea169413382470312010428787b721ba4ef42e995310d0501a600281cb0386015c07d800d2d3a15d42028b5f2d0606a459985030bba038c46e89231791015e00281e3001a17242a08477072a1ea426c83670472174c8818043030e0624034842b27da4e5c0478287069a1d6c21a85110c924e62006c00503965a740e18057041e0f4c10b96830019083e02b80050386083c5af80fb01f2006a10ec21d2482087c88c421d84660882107c0572b8a001202bc00503965a740e1804b041e015c10b800d801a08bc2ed4217aaea082a02bc0050396070c1078b5f01f603e402b800d249249b410e918080af00140e180f90fde015c2ba8217044a021404583d0844b440c4c894cd059d085e2e881a9099e1142107c0050396070c0f1820f0fca08941d485c9042e021404580f906160f4600783f1059d0c2e00281c300965a7406285dd045f237496b8580842f08bc8818217293e0f4433e42258ba2532c0d484cf0449085e881949f0cfa209431d863f0616085c9d28bce8a072ccc2be838d07122d92228cbcd1752153c11244058a0610121e9c5c927161f5a123c5d10fea00141b391030d0608bc44995310cfa060c220422f8ba208ba11cc5c90d06527c33e863f08a218e41e9863b04da1444a8f82472851088e9e686fc841f0d9c2e4891727f61d943339169041e088c36885f1002a08e22c0cbc316be4e24599450387e619dc281422f899a0314117457d8d1e2cca02bc0570aeb2ccc5af8be1178610045db45638f262dda2a1cb09163623bc58a422384461b42286cb232ace2c0a281c7550cdd132e9ac8f3d04d9132626484ca89e308dc115922489bf57cc3be804707dd008e3d3947f0b5a008a036c06d0a7d008e01188108447092486940c9871e18a2010c047048a008405cd5b30fe9008603393c307220d9c01082051bba0acc15886f7018100861c893c300ce199c122802112e2137ca8c886302ee1382010d3c300ce199c1118047072209141b3931b04da032405c88d52a32218c0fc802109c215fc3a544e18b921f3c2a144c9a43a0ad2140c207050109ce122836704e50a26144830288fb1a644ec447791ea082c0bc895488e31b7c2f8417b8f5205ea228c6392ae511061f9865d0a7d10ae1a08127077d08961129260884317249fd43dd889a111c31e81ec85031d9c181406d89be1daa022d365232a1f12020c04500821432034c06900da4e5a090c4d903060484288919d0a7109ce98d84e104d908e630881f8845f0f74119828084471eac4b884be84331e7c13987a0842f08641119101045e085c87e84f1220d08be87b84f121d9088e117822323be476427891d284331ec411c89010432442a11cd23d246e13c49184227925a08e488c822724811016a8f88910ac90fbe122836727c24c6a1efc391008e09140f183672786033c9829303036a030413680c903f1033e03393c30cce0e4412287ef03c60d9c08180cf260a4c0c0da89d904da012421543db99d224a45f943af8b6e16e467543a38afe05ca1c9c61b0cfd0be642b92d710964b6c46e860285eb05b40c54103872209141b3931b0426040c35942dd8b1e316a166c71507bd0a7e9bc83ae8503087487f42738c92275a110c21d2211084e138864504d5) (q (ReplayFast.packedGroup 6 0x4d92158c2b1027a50ba384c5951139197639381cf1cd1120e15596530cfa509c32e88968423136424185c9101208443ad87090a25196e2608fc485a3196c4e486a50d561c2427982d0888b0dc4b528444849b16a4155950f06e20e7c38e824c8e3713041e794ae8dd71cbc4ac465b9fde27244f9871b0d960b42236c7e12b221124388958906620cbc9b886a508da0cdc3ec865b0f2d1b662e195948a27547c36c41a383461a94355821110061c2c37541a38b5259dc7f781a30e3a1b2c40444838e3625ea1dcc12d10790936385848309e6499c126820707d90d0e44985a90f4e1b2436589bb09e615bc1dc84db276e1f44463851306861222241c5a91376093424142fb873e1f84ac8874b05f60cc43a684f3049a0cda3a6c7e10e064dc23a5c6190d96217a398c6ab03451b860d68da709ee3afa296c2cb2ace35bc3708e1689ef20bc3a542f1867209ee1a082af0369047613d83a680631e940c8893910ee3c4c398811c805f3ad473481c9038200bc3b88ce318aa0d5414e8d530062388c9d0830f2aca13dc773403180620d2c17883151be100c677a803106360bc471144f792ca2202018c5c31dea00c4188852c8953338c6d583c71d8511be3f084f683e30dd4122826d25ea0e7c3d491b703e211bc36586c9095215c430a43a98fc20ea22bac39b2b8d11f61cd926722e611f43ef40618276051c016402f9cd200bc0e081c918aa16643a68ef919c63b0c2e085751b5601847118ef70ef21df46f8836d061e18ca3bec3550612568c1a6843f1db2055c2468ee68ef33bd4712841d0c660db46f840618382338c77b837f0f5206ec6f886f31dea0c5403045759d863bdc2cc938925ae220442b92db2baa200434c92d31be10c060ab946481831d4c1cf8245116e0c042798331056215d2030c753073e0dfc1aa83a700c20d3444080a302ae4b5c45b830103660cc406c80c128e11d366a980651ded00be0178e688a7b055c06c853d0f9e51c2017c70f1df207043938ce31d8600bc3f088b1080a3b646f8956710924b5c9c48dab0202384c71196031dcd00be0e08ce31d86170477a877102023894711824506fe0dd41aa87a7074e01841a6874d1106028c0ab8ee710964bd410985c9005e1a9c6f888032ace4fb476c4771853636aa202c7e1170a1c4c35384050f3513de1cf88470ad252643ed86c908090406122839f06ea002408080eb09ee4bd41098629102213cc10388f88e4f0a746a945d789b2175a387c1c918a90ea6a4287530e4e15cc2b486cb0d920ea419b870f0f321ef23b6c3172c191d9697689268eab35bc6d68c7f0e9b0c4421f474b93b60e9c1be8c7e8a9313542a4842282ff05fc09b41dd83b6077443b45918dea0d7447644b18a4e12c20f7c1ef005912d6405801288f3164422984b508f11cb61b68633ab6e2582178d3910c6500c62e1837f0e6a0c447bf947501b224fc4a2828f10ea206c0fe803105e11c961b1872487fb51cc39643fb87fa0fea3a1c309087d1cb6aa2898d1e26045c06f873510791bf639a880687fb0ff433293ef051d1bde227865f088d0f2608b83c88de71bd418b83788dbf206c4b046b38fce384a342c75111ed19fe0ab89808cef0dec123466f8b1a5752334d2db129119666ba93331c7d159e3d2838b2bda21f439c873d0acd195e125802c845f08bc6144655a7fe58fa324c29d18dd191e14c8c6e8c7f169434c87b70c7e5182024c04908dd18fe1e085128c7b12dc6224173896e05ca31bc7e92b1d18d612585ca8c571bb428242d786820ccc16b45679016159a306cb3d1e9e2c3212ac33506ae491c175825512510d2e243834b0375180e1ab83810b6e20dc48783b1110624e496d87792ce509ce13985fc89db1fbc27642e1a5e224bc96b954505c226322ebc5a5298a0c822e9c5b50b6e39522e5c397275516be07480eb0059160619792fe85a70e7c2e494990fb61d6c36587a7048a0dd401788112b6100be1ba839f048a46dc017857101060d1c34c80bb25a21f1423781f10e1613ca017c39f048a00bc74292d1017607c4169420b841630d2005c3630b16002a2bed5a92ac515d605882128ac7153c47745438aa6175a286c4bb096e3a2a281c5b509ff0d841da44e18d8a12e47cc44df97be236c5a344c98b6a4c94215447d8cce45a223bc4bb1d4111a658e80ad169911462d28968888716d4215404fa7123b32022c04f00890ece2c583b2887f0e1447844358b4626d2215c58b088510163f0888e87df151440643df82da26fa12fc34104bd0f4e1c7872c84371fb410d413986a204e2171c37f05c50f460028bd487531d344cd43958c6e226a01dc635007507fe0ed81fe8553191c154438786c61db21bcc35509fd0d361bf886086170d8c40f42cf86f61eea0ddc36d03750ace87787be85130df41c0837f19050a1e1be837f190109ce967927684cf038ca6d42478b1e0d540ef4239847238fc25c8e2e847312ec25b8e30845f3d3c68a422586e20fb43e042239c8a088625b8e5084173d3c69041b98b1e162c60941858b6a33320bfc83f002505ee2da85b9195905ce1c4807e82ab2f041d341218caa23a2067d68f186502e655b9321117901a662085dc8043533438b8336801b54ac0d04005800a0d9c006839100420eb2033c4b716210086002800d048a1744023806702f201a406780210172) (ReplayFast.packedGroup 6 0x1fec1ab92470a0a1bb43cd847d8f420c3c001443f8cba368a1cac43f072a07246b88c19100a1514aba8da8887f11f41cac3d1072a15141f782ab100a237c96d85050dda3dec5834425860e1b0c1a780ad0372083c144835706da16343ba89af190616dc21f8c7b02961c64aef967b240a45e41a082af18ea583c7ca8583084a4e9c34c86870c62220435f869712720cdcb39864d0e7619d221fc5b706ae586c0e48beb05aa0c2c2a2842518fa55d4b07420f86da31dca518d83041e35e463c871922f25a04a89891509b230446ba8f590015083e6c18b5303923044037948d06da1634107885711be26342ee84a11aed0c7e187843e860f1b0c1a780ad037232046be830703920db43368d71015a1b0c6408d7d0c960c7c6d4464b869e02b436181b9190235f432587510b92368c02c944d1ede4af2325c36d060e0724336864b1ae119b620881570bc2215c2188c188c970c1c23ec1c90b72306421cc30b059d0e561e8837f0b1a1514b18815f16a10c1e1e8858d060e15146d18c7908fa35c418fc3570b72057c187834c860f0dfcb18815702be10446b842d586da192a0dccd7d053a33da056c34f0d86202405681b91b6504b62c7837f0b72237446f92d7109604b20dcc4050392268c0dc8c810b7235f416a8c191b6a0c1c3a28129259a212442592d71272237c2f08f130bb6148c6d443079ae24e846d442d58b7210140e489a305aa30641aa8db51b2635c420c842b1b3904b62f081b3025a4b32056c34f03c21b0c1a7880b190202b46d9412dacba04c40968304815b35f418384391b52306433682d519ee364c6b88db5015a0c7a16ac71306e20aac4078759093e552c16a83950f3919b63898371118e1aac352866c88731fc460c8da306fe0fbc40688df0e8a212c21c466da99a275c3ce83370cbe19b429f81570bc24b5c4408d711832207e1878926860f0dfc38987f10fc20c1c5348da91b4620362a2963102be35c2405c1c910131b0c9b39503069e047c5b141e58e32436c15795131e6e0dbc9f5805900a21124aa181e501fe3fb4b46434f869e201e0e78b5e869f0d3c6d8480586da16e4325c58d042e176a1a7c6c30c9632042dc858d100a28046be8c1906fe0d5c1d883b525ae17840d983c91096214c44188df126e0d3c4b043c980b60f240cf480583922d7a3b3c3d12a05192e3618767190236cc3258db1039e15344cc806317a9192e0e784a5100a072c60c85b90b1e176c46e92d716ca192c5904805894a36c40e58063039e1fc42dc85db11be212c46e92d70a2e00145b2838d2966348c4c695450e5e016c0ab85f1181e35ac4f787d519e1026e2e487a909b2007c1f881930392169c80b949d000a551c2c283d501351ba62dc92d7127255042f081b3291a53ac1f4815909421ba20bfc03702fd1fc62c78589182d1f561af9691014a0ee60cf803707711d9e3b387d50fb336c42a68da88fab1b0c64085b916be07246be8db118321ef61bf831b048d1d9e3618c811b66018c4cc87bc8cdb05e43b383030cda14fa3dec7d50f7a07246be8db11b6a306418d86268fab018c4cc80630faa3644a7885b90bb623a440d87bd039235f46d88d710ca230623eac06313321f523ebc0c302251f56a7880630b7235f46d88da31ae20dfc2c48311048e077c60c8353266a33da3e8c5b5048d192e1c7864a8dd300dc18245e986be17a227dc5a909d90ad637482b484931ea40ca901f049213ea3dfc8df07dd0c9e19385da8f7b0014a814503986630a45fe8c310a0630aa3bdca911252028c3bd447d8ea611f2361c1c10d851eeeb26854d0a9638e23dcc6c51ca11d562a687548d87070c3dc8b968d1315142a68c4a8a8716d425c85428a27396473085131cdd159e96d884b06c62a44a6787b5014604a434c868882330e2c3d2823d06be163c0c78d39287257b416188dd11be23a436187410d3e21dc42581670ace04640cf47b983821b8229cc6d10cca14e23dbc36d0cb91ec6b5186508f5715342a88c468f330a646054797898205a23c8c2991ab11e162d486b108891df614c8c068ef31b1469d466f90964b6c262866e8ee315345ee47558e66348a387c29916911b8614d8b5e87330db40ca83990556109c95792cb0815197638c95df22f21e843cd82af2abd144e2d183868987172484387510986144a2cac38927e914b62d1897c89ef05ac4694019872e486200ac019002a06020cbc7a700124b94075819689531dc4734402f89ee19741ba802f01861ac497a81c1095113de01784f70a5a19744fd87e51cd114b60e78e6a805f073c01744f783821df432e837509ee07243bc89a301861ac497989fb26fe4bd437687e11db6339462b852d1be513de3be877919c61c3c1aa865d06ea030c35892f50b2a3b146d68e2509ed16561aa865d13f60e943fe837501861ac497a84671942093c3c28d9b13fe35bc3aa85c106221944370834d1102220c0ab92d7109606cc06e87911b421654b2e819f0262001c8a647918b9215623c2c3550cba0dd406186b125ea389427b8ec28ab315649f6477d83821df432e877913f61f8477c477d8f0a3bd2210c42129e2193c3be47858e1e1de4671865d13f61dd41d287fd020236ac32e89fb0eea0e943fe810106aa3b0c18d84f68efb52c48dc86d08a131304284956e8ef30e94017474d927a215c3f8474b810e)))) (q (q (ReplayFast.packedGroup 6 0x440a0c0c0150302548cb0f8075287d133e20185d1031220bc1cf861b0947440c331823510c6418a240c39f0e620eb2225c403073e06242e887ff03aa050c0c5948b044e4d1c03a94110cce5a82201c5d1031220bc3d482ab28f218d4030946d2a2a476c201870b04b613cc0ea85e7094615e424044038ba206241559479105e1ea431a80612a4654548d8946d099e100c38680f5051f13cc1cf87a9006a22e41474403890653c415594790f5218d403091b1119e51b4b108403089608d2267c5d10ffe0754266c14d09990fb6a9286cb0d9213cc1f696290c2908d62e881a9099e08d2466cb3328362f82251c7e50722128c3ed86cb0d9215a411247898fea0eb230dd5350cfa509c30d878922cd046e5c4811b170518d60cc8634905f0dbc9ad46b9973220bc5cd41898382062228ac7070a29133635c85d1018a133403892c09197387c7848ee4918706a42ee48c18b1a163c62f420b8416392a45ecf09020e2e2245bc58907de13549b746878ba208de2a6855c846b08d4887823724c518363068b90846b08d411991348bef0a745a441898386223203dc18900f6018213dc7a9073e46dc1b680c304f60d1c114427b86da0914061889b0a0209c4109827b005911760c885db11ba4b5c46f838d2872348c4c6954502ce1a1c32987390a5217dc8d984a7012e1172459c5b518d106e61b281b8915f04a441148a7989e4e8460f489d983a208c683463b8dee113c33e863b0c723f1203dc20900f5226e12580e908c202cc050489789824e3213dc0eb04f51b6e2d986da8e6304543989647112d1e3e335853e8ec3356c68694b31aad1d6e6758ca32966339a398c39f0f9e1d6c3c741158d961d8408a46118c1e1844398489789e60452447c7cf10da19ea42fc85f166d222e1b88448910f557446f47179d2a12e476045158e2e145243dd42d022521963f08b848a2b145427980d68a5744fc874852b22511e3e1a4906a8a334ff428c44f189e2530a199c3410666594c85145158e2e1c1c3c78514906f3fb4b28482daa32195c1a0954a8caf195ca8c482386be163c0cf480987de34e4624478986820abc279828c8cf7594ca504625840e455229dca912d222d2a28ac4f32035080e1018515051d01b6036853a8a730d94aab4501848a0db44d54401801601041f2c1cf17a90f7e02b80651e9e2f8c41b8bd080830ee4432800b0082073c16ec58b02e62f0a0dbcbd10aa22f8a02bcb1b00ae2c52020c00b039e0102065c0cb1dc903e662e83c7188901065db86c30772002c43281cb0ba2010416e83df122a007c3fa80f90352133c8c792b901c606da1efcb1707be0e242dc840103660be441642dd801621941dc81cb008213ec031880910f62f742a883de80830ee4361804080af2c1427f8b188083172431281e30f52174407c804109b2168c0a5801f0a1e0f9429c933d0352133c30c845f0a0219ec84b8fa1206a426c3c4805680832c5c16e8bcd06c616e417c83b500810b761c488231df60b742a88ede8a7313642e483e5100614e408a42dd85ba536a43dc3890802536a432c00b0d8621860e78b3290bf2cd458f8b2f009613fa423cce70aa2335241fc2f9271120f65dd8bb9076a2eca41cc3630b72536cb1885db264a0f2241bd325075520be59e84ff1729085e1b6821685f30d8c17c482d978e0f1c5f34825878e38c2411c0e3178d203676785531d15202e5a2855116911e662c6858f0f3120262c78589189e0f1c62148078532529c07183890c4634fa402c0e31ca51f463a783890b72536c2ed963101c6237c6148e53148e212ca9583c88767163c2c48bf080170ee400583b28f0b31242a78c3880ff18f461f400b8d860ee4005807e8eeb16342c48ede8803038c5e143df9d7a0f1c77040f786de1c4c46386ab0d4a275ca66833707be03dc3ce400b853632cc2dc87751c8a2e5c0e48c2f080239bc005866da5ae1fc2200ce450e2619b473884011ca11dd665985b90f0a30bc3ba87d10fe34e2472847d19cde0d8c2c7885725ae212c96d851311ba242c3d9478583922e5a3bac4170ecf39c41e38e508e7730a41e38c348d2f24bc49a92d7103206c418094ce8cdb1f84534465d98621544615407f877201fc1d9c29b1cc101fe1dc83b30ece0724336829b07720e242dc8e6f1cda30bc2c68363076a396432e85531c6e05f4111807f1ca119762c6865c8cdb0ee414d866c8ceb163c2c48c488cdb0ecc1dc8767039239b4617866d0aa2018c72c466d8b1e19761c4864da9b6038c72843b38d86337436183b90ece07242e883b30ffe32cc1be8ce717e633a42c7860319d64e2c65183110ca20de4b0c8883110a1bb466a884b10fe1364a67812907fe192e661844319990ece36183b90ece0724031864b06fa10fc6738cd517e616242a883550c9a330c666837d0b6a0ecc0ef8ceb062253c4651464d99ce018c66a85510ba24bcc3c28421199a32643e8464b8d8632ca323ccbd0972333221fc6471965109672c83ab1cd90ee60568d64872b212c1e4430786aa163c1bf85b90aa20eac09694a703be58c446f80e101ba0c4442583b90341083ea599545131a016c3ea40ad900e02b20dcc431002100963f48024815b0d3c36180ad03720c1c10784250c960e541b687af0ba21fec21f95751ae1192e1838db5015a1b0c1a781b9060e083c21285d10f5e) (q (ReplayFast.packedGroup 6 0x14fc36586c927de00843ce83330515046e72c85450a9e38dc0388e6081cb073c0f18bd5013f15145e6408b813e022c07285d10fea14e408d8093066a3bf449c82551e261bac714411b86be16e41da8e590c063b8204fc09f01ca3b7c2a885451de103961af85b901ca3b742a28eea81cb0ed42a68ed0813f53c4a6481cf01160d7c2dc809f1c520ed470d409f86be16e415b838501260cd496b81b10366027c21c8edc813f17f41da8883157e0e5204dc63108b9022e76f85511df50066155801880eb1d644ac4071a99a1d4484390c309e5012e2dc85db11be06443d18363076a059c41c401f98d62fa46398c7106c622cc1da4015802a007c025814b2a861c7cb2582d880972f7400f8189002a01c40f6804a80e31e9c1b8820900e9012e00a801f00962f74b4e87a706e208245c394b306262f843f2927080975a7400a801f0f4e0dc4104818904ee01c402585170116027c04d829d1731027e14e8b0c8137145c2dc85db11d2206c46f884b04ee3d3c04d94b30ca22e740d18b9081372dec5c1895f060d022e59e8b05168a2d244a8830680975a742dc85db11ba4b5c5ea804b1fb20a745bd408582b2353203ac14304b6476c19c8341027d012e5ea80e500ce237402592d71fb2343a033cd3907de300a025c8dd25ae3f6418d8b7a803f005403a804b003e050c10e806703962e6c5cc84e70a9a455c5ea86ed0136027a033c01f00ea06240e582ac803f012c0c4969d010a052c045811b17aa007c2dc806717c62c6c2a98bad2a622eec49884ea80cf02140a5804b02362f548ab86ed0312022c00f85b92d3a5a5449a887f0bba12cc0338b19178a019425c8bb902d22eaa033c553029606dc5878b132a62019a0dbc4b3018a05a40d4401f966e2c0c59a80650aa62cac00f8b288237022c042969d009601d40c4854b0a9a2f8c59a8b1917322eac032811b17722e240b4815f0966043a045c08502965a740258b4b160a2d241b1854d0aa6455c5ea8b3f0dda007c3d98b41168624d443f8442810b012c03a8015031214d4a6582ad0b72022c042811b00ae2f2c1f881b70bb20e141c885b903da2f3c17c81b301b2195a0f6c551179906062c6858f181505662a2854d1a89046e1b281ed0029012e03a81890096050c0e58b9b164e2cf4156858d0b72176c46f866922ad012e03a801503120adcb4e811b09ca052c02585b90bb6237c425818106ca54ec155823313062d2c58d8b8b0a76208c1c280a5015258c4a6d8159000e53d2119c2b702960d94a9d82ab2d3a16e42ed88df25b6139412f969d160a2cec4a8838510710606b4e85b90bb6237c96d884b161a2e6c30682330da9012eb4e8b3716062c7c0328b2b022a237c02585da822b4b6c2b386ed0229046eb4e8075002a0624156836507220afc2dc80570bb6237c474884b02362d2c41181292a760d04155824b1715046e2dc80572d3a212c29d80a325b606443d183631e1a533c49482a1055604a434c8181075a0f7c12b883d10fa12441c284b302350eb65a292c716910afe0c4885e855b1ae42dc8b2684bf051cb4a424b870a536c11bc0d9288d08d60c48c6e84671bb42b3421d82860dbc155953a84130aac030953a840732bc63284ff196907b6155953e822b1b54b4a8be880eb00540c481ed040601d414e880a80eb07b400a8189022a01d4101d0171112097c1558339027f511ca6f855680eb027409f807483db0e940b0c18926cd051e3769156827f0c6c2fb4115874a01c2072c5b32c92039439f85db11ba4b5cb1240f5870a057c39b85612c610396072837f0b66057cb18834d0b120d4c5a240e5853a2cea04fcb7b173a2cf4214927680eb16e41bf960503bd01c60c4964880db057c1a640158ba2062400a80710f4e20bc0308183013e01d403691030d06110433e86130e3a18e43b589c12ced01b6431813b041214fc03694fb2b2615a4157950e80eb17440c4801500e21e9c41780610306051c0a5809f17aa04fc0b0883724d50056038809f0ba2062c00a81cb04b616b43fe8889088a087415580e500ea045200ac5d1031207540c581890ba220bc0388035002a05dc04f84a32a6a080c0f680f4806b0e443d382ab28f251b48d884832a2a1c2c8818035117101c62e88189105e027c03883910f1107de7718cd30a8a15349d08e1c8303233c3c082d8827f3b8c669854d27422e2207ac3912be603d4a9181f7049621b4a2486628277218c3c7941080e301c42e88189105e027c0ea87f90286062c00a8177043a5044307866109e213340fb4115a82219842784015802a548c19c82ad030101c62e88189105e01c41cb85d1013e1e22038c2ab0ba20624417809f03aa1fe40a18f7b2a4e5454a918723029a1aec0389147046649e2030c2ab28f218d4030409f8312174404f84a5073e07540a1825b0b5a22241a082af07d9027e0c4844b027e052c0c181470276100c2e8882f073e0eb411b85c9022a08d443191030d063fb433d94a1086e3dbc1fa886d0be618e42aa86570f9e027c06282bf1382125211ac44b0312100c09f814b028e060c1cf85d1105e0eb411b81150b9208d4447853e846f2f540b091031fda5944115c5450a9a3b720b0c5d110c608d47f694272082058411b822b0a5508d611a90630cc504fe0c5844b080617440c4882f073e133c09f8181022a05dc24094112a6a) (ReplayFast.packedGroup 6 0x4b4021806f180d05662a293a11a15034e6a485451aa1021668b85451a3101be00c802103d6010c0d18d1b1ab634341aa82770116220440f40218042010c6ab85511a8500d60ac8873010900c61c687548043010c60385b90032163c2ed88dd11be4b5c42580210e2607ac01894a70bc24b3406c81570252105416b833905220a2c333942d031500c600c802103d616e42c785db11ba010c0188d0d25ae3f641f28d1880630064010812d0b72163c2ed88dd0086346c0e784ed0fde13ec069856b0ad245947ac84691a6d00862dc858f0bb6237c425804300320dc401094a7259a03640948031006a0aaca3c946d23625454385828e806b23a440d88dd25ae010c01a80579a1a19447ec8d4c806b010c13b8517006a274468583071a1d00d61aa88e9103601ba018c3550b72163c2ed88e91036276c46f884b259a597401b94a70122237496b85e1022e04a40ab805b06fe0adc01a80310a2e08243b0403182ca210c29781db13da00c44f4403586aa23a440d86510832357a010c019008616e42c785db11ba0084107803500ae5a1201ac3710f4e0aac1cb8061243254ec01a8d20841f347402bc1cf0029008602180190042346a021c18900ae2fcc0c480570c92010a106ccd50a8a3372021c057031232cc00c804303470e443f78484819b218465940438312015c423820d074a062402b83b300320dc43d385d103461ff43ad82ab072e0184a36863523625454385820f0086081c85e849c80870aaca3c839705fe0334490802d0086089a107c3710f4e01841559515236205e4904818a834708340c48057076600640d18ca329e20934673820f043b5a5c66e420f91be212c7a78cc283470624673837b0622091c7a086db0346330a106c18900ae083448d81cf0a6908360c4805707660064106821d044216dc2ed88dd11be23144258f4f041e2cbc0e78cae841f062410785b7072e0aac1b885d1002a073c3fe8cab0f8616a43528225040e0bf49ba81570a6232c2110c18919d5087600c805703120ecc106875a841f32d40e78b34841b06240108cb284130aac1cb946d1fce189417e41eb86e21e9c0308744811716e42c784190bba0dfc37481db05d5015e14e805680df0c3c4ed405780ae30bc0e78b1680af015c72c805f839e2f3202bc58f00ae16e400c805f011615142a7806f039e398471b81eb03db39147a7884b11be08842ee41eba99a1c4c1b88611118e1a944eb818593221e72037cbe1172e01bc5ea84ed1e9e15ac2b4956081171c4c2c785b90bb6237446f884b2cf23d3c094841505ae0ce403781cf2b5239c2037cb9709f62eda02fc05f0aa2024c0e78bdc80bf015c0c4805f17ba073c736405f8b1e01bc0e78e71071a52cc3aa805e80df16e42c785db11be212c46e893925ae2f844bb88cd041d017e2dc858f0bb6237c425835f0322536cb18805b0faa017c5324057853a0064010806f185601bc00c812d00ae19742a881cf1631015e2c4812d0b72176c46f884b00ae073c617406f853a0064037808a825b0e7c3f0871310d20bec43285690fba2e943d0408b8116073c72c408b80422e52037c58f073e16e400c806f039e022c3f0871310d20bec432909f0ad2088c3ee85dd09e6237c322884b0bd20b62045c01900de073c2dc842511be212c46e92d7003201bc0e7808b025a58fc731824d1fb2381a096c8df10963d3c0e78e451cc209340198e048117237c4258f4f00de073c0d18e4480df16e4037884b11be0eac0f58bd511422f72037c58f073e59e47a7812900ae1f84389886905f6219484f82d90ad22e44322840880af00843068b99034609345ea803316f500863f285388033006411a8019180e008402b80192c8209dc15b808b02362d1c6a1837f074a0d8c2dc85d100de0ed42a78d571ab634a4789872f01c9008600c8c0700ae0064b208277056e022c08d812d1a860dfc2dc82f90a8a17840d9815701b200846a5413186c6212c96d9417033d04b66a183630b720ed46ab411b86fe0d8c3d185b90322176ca53963111be212c96d8167033e06841e487b30f6a04b409880910c6213bc003859311fa116422986a2811700645a381cf1a35015e6ac80198312015c5f981890032015c0459641030a0c9a045c057031233a203ac5b90bb6237c46e81912c62536c0b3887700b612d2038cafd00bf1e940b3405780ae2f7c0e7808a80af0064b208057162e073c14e8c2e80af16e419340198312006459981cf0312192465940198032316c02b8071003259042e88361162e073c3fd8c2f18ba31242a28c5100ea12f492396950dda11f402f40718032015c3c28c4900e215146284057803216e402b81cf0a060d4c08d820c827f1a243d58c52823731641da8c4881cb023402f869728ed0066b20813f0032022e14e8e6e8033022c072811b03da396419a8ee104aa006470d41ed8a8a153c0f682ab072e01d47779219066907b62dc82f900de019414e85d10ff6391471b8e711c0a39442608f13291a2634aa282e9094249a209fd641011603940e78bdf039e046e5e687a30b7201bc17c85b903222f0c5f0948d131a129c25085dd11ba237c454884b09d259e2072c0e51dbe15142a78e9f00e23bb2072c0e50b72046c1bf833525ae17840d9815701b21044010813f1da23f6470d413f8a8a0c2c1678e2080430e7c3a8908700e2))) (q (ReplayFast.packedGroup 6 0xadc00a84010d86042c00f80ad03962fc45fa83ef11ba24e4a3984a517f1042e00f82b7002a02b40858115039204fc2c4873f0532300a09fc2b7002a100428b801f022a072409f810b015a0e24a6d80e302a60a646144153856e00542008517003e04540e4813f015a0e24a6d80e31801045615b80150802145c5e5810b056e005405681150b12054c0f2c2991729054e08a85891689045615b8015015a042c1c494db01c62d0c14c8b928217073c0e5969d056e00540568401003e072c28b813f0712536c0718b12816f0e24b18815f161500d61018cb6803f0adc00a86c3006a02b400f843e806b0adc00a80ad0802145c01a80b7003e0a6472b401f839e007a066c73900e902de15b80350b1e005400f80ad0712073c14c864c806b0adc00a84010a2e00d405683890b1e536c0718d3a80430adc00a8401015a0e242c7963102be536c0718d08803f066c15b8015080216cc3618021016e007c1af8b35165e0ed459b401f802a1b0c00f40b78042163c15b8015080216cc28b80ad071202dc15580cd179634e4b1888df02ae212cb3c829902521ae41b28470819b066c28b803500ce237c5a28b49292e2d2a05bc3890b1e145c5e58d392c62237c0af92db17162e0c9638b88804300543618b330336005436185d103aa02dc15b801500420aac200838f019a129428b85d10aba34e446e921917c9033615b8015015a0e242c784010a2e1534b4b963111be055c42583cd0be21294b3c866b0252455420940b7856e005405683890b1e10045a48755169a1294a814021856e005420086c3015a00845994057802a1b0c63740218b1e0e240108b890a9a536c0718b808043163c28b80b68033079401040158032078402b8189002a07245f98019002a072402b81890b1e054c11380cd021608746768cdf00ca16cc662811511be08042ee84af197d087600c8015019a042c11381530b1e072402b818919d20194661811511be0872066c05703120334673423589721772066c22702a6005406680570312163c0e48ca30ca2220c42592db098a0f6a113c153019a163c00c80150392015c0a5818918e631c46348227021631b4b4b88df10960454b2e921718cd089e2da83550b1e582c63182272aca160c26c88850dda0ffc43f842b18cd054e066801900ba018caa188d90e3e0dc42d287a7002a0e940a585d102a5089e6388c6d2c16318c2a685b30ced033602b81890199015e00c81e100ad089611185dc828f24bc49a92d71032095a09bc84b0499015e00c8057002a04dc0e4824b00ba0a7460381812c6e0dfc2dc82b70296139411291570dda089c3d9814704be24ba113cd4f2d2e3572112c1812c6e0dfc2dc88dd11be23a496b884b103617840d982352c9e0c6c6ae4057826e0a7409b82b7003200540e482272c6e0dfc12585b909ca06046ac822500ae17840d98147046a3024b4b8c04846b0dfc2dc824d07920ec44f442278496006400a81cf029617443d385a506e21c7c46c954302a71ff41cf85110a1e233c32185730afe136cb0482db09e61f7c3b786e70d6e23fc44d815301d617ca02bc8dd11d24b5c40d8057180d04de1258019002a07240e785b9026e01743a782270bba176c11a87bb04b630c4b4b8c2c84b712cc0b48222844f006400a81cf039204dc02e8d1b0e9e237c96d8e6f2d2a1bb446d8c2f0ace391209bc24b003200540e481cf0b72089c104858f026e08cc2ee85db046a12cc3dd806502d2391cb4b8e42841330c460e80f5185904de00a81cf0032092c11381c90b7204dc2ee85db0f764f24111413791ba4b5c09b8c1d1fb230b209bc8df1096237496b85b909ca0adc1af81a1033e02a40528209022f06cc0d8805b022e04dc41d85ff144a057c527424b856e006400a81c900c6042c125829d04b5097e1268762828f052c4298937028e141212dd63706fe16e42728181044a17840d98d59180e34344f183c925da0b3a085c3f102960aac1cb947902f22564140915703161d7c390810b010e04141a48337005a0a4434a80a084970adc00c80150392073c031874f09b216e40a584e51a3639bc1b0824b125e24d496b88191c0a30bc1c282578362093696b87a3032206cc0ee83c884975a5446d86ed07fe391211ace652d2e39ca119c8dd25ae38147ec8e60844f347468380f51a31089696b88812c6e08941d88d56844b302c6ae86511a2108261c28e04835316e40d482090bba16345ef420997aa237496b8208802b00640f08014835303147d881a884433f645c3420fa7423092104cfd9108103d62a680f483575a5c5ee4021abae075200cc019039200820a6cca719de3c24670402183120084599412d9c1603de1c293a102be1be472f40b782be2f2cb1840218032072400c8021029a02dc09685d1031203dc5ea87750336027c0d541eb8a8a350a0d5c37f2c62057c25e414d82860dbc0c982ab072e1464a3640b78ba2062400c802101ee072405b8eb1035502de1f8814306de05342d580b6835716e406285dd11be4b6c26f8bb6818f151472c40b7aa4606ac19c8341016e031c46a94df031503de0a185ad2a2e096c0e487130dae1054b5282d706720abc322846503d603dc42281b483d7173c27141dba1ae0d320d1d63102be2cea096c019039201be0e58b968087247473940218032072400a40198312010c63780190042) (q (ReplayFast.packedGroup 6 0x7245cd8b7b139a178a012c00d004a072415b80150802151400681430032007c28b8b45006b1c6479b81a8804b009400682b7002a02b41c4801f080258c40ab8411039200d2012c00d03920adc00a8401004a1514006801f168a3cdc5a693a11675009615b800d002a02b420085b30bb623740e48923169900860e5800d80320adc00a80ad003e1004006858d0b1e59040c08c4102961c647d88c3b0bf6008414c874e80431fa44f3820f18c100360108025001a0adc00a84010a8a02b400f81e1022d0036012800d00420adc00a80ad0712007c20094db2c62038c0ab815f08220a646ff4025804a00360108019056e0054056840100ae017416f800d00ce0a6415b80150e7602b2033c2b7002a10042a2854b015a00641c485b32a56019c03281470daa1bb414c82b7002a02b400f8075078e078472640759cbe392c7e48e3c80cf0adc00a80ad05320adc00a8019015a39dc1e38e52801b16cc2ed88df25b60a640068c33186a033c3d1836100bf0b0c34f845c801b16cc2ed829911be4b6c42588dd071258c40ad94db01be036c11e952b001a04fc054805f1cee1e8c36a86ef00e9017e1c4963102b6536c06d87a5019a57b202ec2b7002a100405680190042015c02e854501ee007a02ec3892c62057c14c8e0b183a0464704405780320adc00f801508020d9402b82ab2bbe01742a281cf162a0d9415595df17a206e45e9405d871e0aac1b282b7080216cc2ed88dd11be48640e78b1d08622f9a02bc2b7002a100402b854506ca008400c801f015a017caef82a1039e08f41c4819100ba1e8c1b0886710ae088202ed6691c55015e0108019056e00540568389080258c40af81cf17162c2c08c8b8c80430adc00a80ad0712007c20085170042015c20881572c62017414d81e1010901761b2863680af0adc00a801f0802015c010805d00320adc00a80ad080216cc2ed880711be23741558d1f17fa348418e843080bb0aac00c82b7003e0054200851706ca577c02e806707de034c6a381b9180501761c783650556237446f92191ac210c46064021856e0054056801f0802008402bc1e103d50096012801e806b0e240d14021871258c40af8d0c8033007c15b801508021b0c05685d10042050c0e581c92a2e1d1400c80350b1207945a240358216151406a80568043007c01085870b1e1624434803500ba19d201ac2b7002a007c20081e1114d008615b8015080202b400f8021006a02dc2a2811501fe017408bc2991cb1045638983710fc2105c43488650f4215a45d287dd067259c4aa58fec81ff00d415b8015080202b400f8021016e151407bc1e101ab0a6407b8e00816f0e242d994db2c62176c071815f11be212c14c8c2f2cf204a43a28dfe806b0adc00a8401006a151405b805d1a8502de15b8015080200d42a2801f016e222c6a140b7806a007c15b80150802078402bc51702b2034a01ac2b7002a02b41c494db01c6300415b8015080216cc2ed88df109602b41c4963102be008400f8d0d0e8a04a49668d1a80430adc00f80150802145c27685710ad213ec3f785e50e261e9c3cd87a101aa2e942f380ff0d6e188434983d30ee5007e01082b7002a1b0c00f80ad053232cc0e780150d86007c599402180ae007e15b80150802008408a854d006a230400f4035856e005420081150a9a00d405681c90e1e39b200fc2b7002a100408a854d006a0084056801f0a2e02dc0bf8bdd0532045c618417f8a9a0a6473941178f7601943cb8e46816f0adc00a8401022a152c2a68021015a0e2400f814b09ca16cc05b8d2b0dda3ec469981731a79045601a8021056e005405681150b1a045c0a9c1c916960a645cd4117822a00d401082b7002a02b43cc874e822b00d401082b7002a02b41c4801f080216cc2ed963111be057c96d811506de072408b829917362dec4fc9694822f2cec59e8b4b0c5645e208ac2b7002a10042d985db11be212c05683892c62056c46e94db01be036c07180350042007c2728115022d04fea95824d2cf25a4452f817e822f0e2415b8c012a5609340cf81a113d605fa08ac2990fa100d60e782b7002a10043b88034816f35746048363028e1b5201ac1cb006a073cb4e4035839e0adc00a84010b66176c46f92db015a0e24a6d80e306ca007c0e5802109ca00d48bc86ed016e5a545e340b796962c144a88838806b0e24b18815f171602dc4af883880430adc00a80ad003e100401a81150392045c010813f0532153402e85170f76381c9e486551fb104fe15b80150802045c010854d1aad045e15b801f022a072401a805d002a02b420085170b1e082414c8bfb01ea3022010c2b7003e04540e4803500ba0054056838909ca10042d9851729b6176cb1880db11ba237c0af92d71096008414c8c1d113a5a4405481168043007c08a81c900ba00845fd4115803e00d415b8015080202b408a8299027e03d45cc413f80ba2dea08ac01f056e0054200811501ea2d2208ac05d1675042e1c4963102be2dec14c8b3a806b073c15b801f0396017400a80ad08021dc4b4e83890a2e1804b18401f856e005420085b30d86007c08a810b027e054c01a81c92c2d054e15b80150d8610042d9801f022a042c0e5813f97e22fd45f484ff17ed045600f82b7002a1b0c056810b022a04fc0e48bef05322fa209fc11502160054361962a822b) (ReplayFast.packedGroup 6 0x5ac158425b8b1e19ba085c25b0215097e6128f73183d096e2dc801301b20dfc0d992d71102003460d825786a205fa125c08d0e35059649e885711be05942ed40138312174400981d48483212442582272cfd075e18b81d682e705cc1dc423f9c9205cc6c0417582ea35cc71c938910aa524a0bac58f0b72045c25c8d7f02ea167a11ec2a32a223f6211ace531b02045c71d420b8416392c2648e54846720946b9422f9b0638f408b8e54845b0e2c2704227a5ae24e44c4405f8f4a152c02f4225ac2a09fcb3542219bc2154c6eb4211a71226246ca42099b0a39fc1e38e7883db12e42a98ea883cb162c0b941a3990e110c64441278aee3632049c5b90a96079418a8dd8811732246658283085e327200cc58f259a597409480a3022602040438187005a0ac426e812706720d04a8c40138032022c0098093185e35f4059ce450b1e05cc72840938026022c00c8093016630bc6be80a90b1e39840d1815903c3394408b8e3683471d9c6be41759ae6154c6bf40b38026022c2dc80190166163c2ed88dd25ae1fc46be4013811616e400c80930166163c0098d1b03da163c272889b015239840dc8e370aa6394473684b90bba237c425851313a6208a054c54d0a9639b471b80a90f2e39ba009c0b30b1e022c2dc80190bb6237c42580131a3603367a78e448027004c059858f011616e42ed88df25b6212c00c8093001a373c68d87932cca02940518129007639bca498e6d03c2014c119403b9ca2163c2dc85db11be212cb3281290f26028c4d08e370972295423388e1102a238c451846d042239b473083e702ea182444a83190ce61e3401d842c80a7226c3a980f7010e0f6402980cc82eb03840ae94a4802702cc04582770032024c272858f0b72176c46f884b11ba4b5c0068dcf14aa346c73887932cca04bc095838d2872348caa2898d014a016c1828013094e52ec29486dd10f103fe0ba818a81670064617408b831200646594077831232ca00cc09301fe04fc03b80190b1e022c67b80b31ab6068c69881731a75068e2c781a31a96056469d81171a51068e2a6854b1aae34a423687971ab102ce67b83c71a75022e04980ff027e01dc00c808b0166088411281a302b20822112c5530532163c2dc83b91b3a36c425c846d0bba116c6d942218a96145c0d1879705321f642368db283470a646c5408b811602ce14c8d9d1b2613247a7408b8b46068c104808b03720f3c26080b308c2123a045c1a30332154c0454209853236a2045c299077236c46d48db5085e022c6b841a38a9a152c0cc8797053236c40548db283333a8474383c71b15056604684c1079e111c3d484d90b9254c40dc83f5027a036e0cc80da80ef04fc03b8159053a34c40068d05062a249c442887f034507961aa81e48407110c6224077827e16e407f8093001a05642c7829d1a0a01dc6ac879708b634a42ee84b91a7501de0068d05113609dc03b8d5b0406022c6a58d0d037210bc69485531aad01de1aa837f08da084405b808d079e130437b8447089e52bc8fc8077044208242a687431c51088623682d1052a224c33e40b7816e3bac2a98e94816f153405b421d8b1e16e477687170915083e22d823484133bac18b83688407226c2d185d1040602341e784c101521bdc22787fd115a19f2101c54b0a9a163c13b837f1d423a1c74e808b0e22384406680f70e5e59ccb3a93db1efe24f424c851d297507ae25c8de683cb0d34291825883c3136426141b9811a0f3c2609531088e0fd4203418191be192a0adc58f0b1630fa07fc13f01fe163c0ac40ff81fe056a08bc38901c612e434741158dfe35ea049c0930302062472c800d185e32cc6e78d7d2ace19b44244093830206240498e590e7e003461781151096237c65985b90449045608a8116812706040498e5882cb25ccaa2409383021cfc0dc8189185e32cc2dc85510a8a09dc0068dcf1a36024c1ac95672b4621244258e6f25ae237c17d85dd1ce20e344c681652a8906e60c08e5903021cfc0068189196616e42ed88df109606e4ab38dce83730604617405d8b1e01720d4c3f92711022e1aa828301162202036c30900d9059649c805b03221e943e687cb0942194c0d4887702ca0bac15393e8835308fc120826882cb06443d282eb10ee0a940b241a3888634ea0c0c13f02b2056c14e8d4306aa559c425888302ff0c544ed415b801a0a746824159853a301a07cc0f91831054e2218cc2827f06243244119822a345c08bd56719f504567a788231c8204cc6e2410b83122fca07fc37f0b720d4418a81de81ef57f41cb84f70059014e916805281bf08bc71f40db8b461614230852c81ab103c5dc40d3963a2c24586840f1631033e5cb840f17b903360a48700816f152c74e40a98e22023432d83cf09821bdc3558912810b2f0c3628b5e80eb559c42588df0aa208b42114067801a341202ec133067d015e1418b8c806b3c249678282804b0c2418b8c22804300345b9401fa6663b2a00cc77d183100567848e60801b0adc00a801f001a1b0c00c401f839e005400686c31665006621f80ac801b0adc00a80ad0032003400f858d0396054a00fc00d0392015c0128021056e00340a18019003e00542008517006a0adc20080ad0532031a02bc02500420adc006814306de006400a80ad071210042d996310bb6057c46f92db0532))))) (q (q (q (ReplayFast.packedGroup 6 0x215c61c92db098205da05ec57718b216e41a8889b017a312406d8c5100da12f43a980f7010e052418a81da817b017c622858d01be1bec05e8c510bda30e48438751097a4e8c0bc80c080ff07045f9816d004a316c62e80f90b1a16e41a8805f02aa177403f8c450966163425c8227187224bc0bbc4731ee63122012c1c117e605b402f85d106ea00942c58675187e030c97986b113f64bd413a82031831009602f8177004a306410182ad187d080e1bf89fb0fc2311462c87ad271105de62e80f906a209140148c3f0406055646e8419272212f2012c37f0b720d44122846f020200a4012807f02a905b60b68267187e0abc1338c3f02da0dfc0bb8c5b0b1a16e415a8c590c7a1774474831b0dbd0ad602f8267187e05b41bf817718b6163460d85b9069612f431e85dd11d20c3c36f426782da0dfc0bb8c5b0b1a306c02f826705630a6c1dc426781860d5c1b6824504f64bd41a3826b18ba1a6400095d50b96491c25e41779836017c0bb8c3f04ce0abe1dc82ad83ca3112133c05f0106065c62e84bd274231444b288dd040505de1b680c30d62268c4bc92f518b20a4433a8241188a1534133416d83822fca041c7a9073e02ec8db81f10b5e1a6435682f101064b8a039c073088d036e3d485c909b212340b6817701b614b20f6c4bb03d902f62da80bc854f151445b41318b3604c2152c397289d0a5623b8eba80470dcc011401786fe005a05dc0bb0a01010628b804085230adc1a742798b721b62134c1950a6d093e1dc8d628027093c0094241856e1002092c125056902b615b80ac83eb0df431141e9870609e20c4c3570761008e0c9802282fb05a41e784b30bba237c42592db03e9017e1348013168d008698c82e08027004c1348189052a163c2dc80c50bba237c4258f4f176d004e0098269052a07a4010805f001a2f745ef8b7302fa147c5ea401384d2062414a858f03d2008402f801317ba0a445f0838d0eaa163c2dc8bc317aa0904457953085230d7c2d1858f0a821b3c2b98bd52a5e153414841f3811a0f3c0dc844703e6113a150c4c1079e18ea0f4c189052a163c010805f0b7209a4150806503d2177446f8bb710964b6c2d183cf03eb1dec39241e9896605a4062405f84d22ea40c4829504d216e400681e900be163c5b98bdd0aa6204c978405f83d2062414a82690042004c00685b900ca0d7c2c78b73176e07d45ea854b00be08045f088df0fd221c493841f58b46163c1c388df118507a613482a117be00842d2801306d609a400681f516e61a0c13481e917b90a8601080132bae09a45ef42958026072c1348b1683d307a4339831923d90a46094825a831306241348b328043004c0e78b47004209a45e641e3906a14fa010c0130396078c134802117ba01d458b41e384d2004c0e580130b1206240068b330b722dcc148854517aa078c58b8be12ace09045e1429186b22c5c2c4813304b50a3e5ba941b16f10a06988877f17ed09a60e7801284b716e444385da834b56a40d2412d825a399a066c5b70199075e1bf85b903ad05ee2d9817a82e7162c0b98de884a70ddc224420b965e037c59b40d581aa2db20ecc58b2d2d05ee2a6889e82c31e941bf819107de13542a288dd1152188ca539439046258c4229845508ae016c3298268827f331c25b8cd0823316cc5cd8b8f0b1a152c2ed410ba9ba1ecc37d8e5881d31a2c363886b1219037e0ec83ee8027004c44640cd8702077a05ec4b90ac5004e0e48012814b12e472840779ba2372c07a8db880cf397403a8e7280a739dc72f95a31ba900ee6e48dd51ba20e3445d4017871a0e246c1401380ce163c0c78017002603640c4800d02f601dc01d82230d1e177440e8329071a0e1446e88df04164cc442580df023203346898d0708a612b432788a50a4e346201dc017172e00ec0338017001a373c7288e6f2b46396409f801700ce00346e7803b1cde568c72c810b00ee06240bd858f0026036434785dd070a0e2446f8e051afa4b6c0b580e901d64bc405e840700a639b201dc161021601dc00b818902f6019c00980d9001a346c6e78e51007612cc25c8e37011a02941298e58814b01d4ab38e6d10920bec96b93891af900ee1af858f0d1e17741c2838911be38146be884b075206840cf95671cda028c05281291cb2268401d85531c6d094e1e78447089e05640f941fb8772559c6bc410b802e042c5cb413f896612e40b48e36821701dc00b818902f6019c2c7801301b2003468d8dcf1ca239c41c682410d1e5a4441195670972028c0948e59134238da03bc01700ed019e6178017831217440ea810b002604fc00b80d90b1e585414e8d31096e34ea00bc5b901b20dfc0d9885725ae220442e828104a60a041bf85b901b206cc96b888110ae019c400969903f6005c6ab41fb8f2233e200bc2810b7203641bf81b310ae212c96692d71102249c2c7961500ce0af416095670252587cb2e80a30966062400680fd1a86005c48883d708da1c440fd80fb2456356c3bc8cf684a7163c425965d06fe0d5449392cd031e096c14c82530772559cb4c82b9065a1e945da8db31b4611b46da42818b7203641bf81b310ae212c96681290b1e4b5c440961f2c2a03a414e858f1096597405192cd025212cc1bf800d1a0a2004ab382832d32350c2d1891107b200b426e816b0a1e34443888d0e82d7) (q (ReplayFast.packedGroup 6 0x38da02ac5b906fe1db2025c04d1d3a0154012804d008605b40e780950772012c2a6817480970e242c7804b1d3d025615b8095020e370c0bb81271c7505de1c4835b056e16e40f685772c1a038c406416d839e01340b682b11c6d05d61208dda82db01346c58e3700aa0e24012807506b6017c2dc804d0086163c21d831702f622141a6960d10fe055c07185dd1d0617247408559003905261aa83890b724e24071885710e2583209bc1371105049e0ba8e30820f163c1ad8075012a0e2405b8e3b1c66147c3278e34816f15dc0bd8e930c9e3a6204ac1271ae501560bc804d839e009402680950382010c02a8851016e39b4083805f03822144012858f1bea3bec13d82170291041e2c78efb041e3b2205bc055009a02dc055802500be02540e0804310a20e7c122858f0ba2020c0148177098e052434788df01b2212ca38828b0d9621ec051965d0f26374205bc025009a017c04a81c10086015442882770026174408087ff2716041c2c78e6d1df602dc08d41079cda3bec05b845b05cd02ae1c2837f1c0d01360e7804300be02540e08055199e12e442880250b1e177446f804d1926020c0b6404d8086025402a805f03822144012858f199e12e42ee88e9103632d42e880ef0506335c65281010156193c3ff8683009a0f9c1fd92ac80ab073c143809503b60154012855300be163c2dc85db11be041c73793631b9d0a561aa831b13b50a1e0ed8055004a163c2a985b90bb623a440d88df25b64bc421d8e6e80ab010c04a81db004a163c2a985b90bb623a440d805f0202020c02a82679b9e19446e0405580be0dd4122802900aa020c08080250b1e154c2dc85db11d2206c46f88ab10de212c1cf835b00ea1e4cb3280a302520d1c97a826b09f2079c092843b045b39147288e051cb2520c2d2863f2bfd076e0e7855300be0704012822d03b6099a13accb70f62329a133cc91199a33a42da82d4845b154c02181c1004a163c0ed822d04ce23cc37a8cad0bda3272133c35b0b1e32dc6688ca7062e2492116c5d10ffe08860e0938b040733a428f8cdc83b7010c02f8095038204040ed4095839e009410180950b1e36c408b8ec8840702540fac1c119cd02ae0e08cdf0c9e335a04ac095052200942c780ab022e069614d8e508157070414d8cb2812b154c01281c1034a02540f68dcf004a163c2a980aa83db163c2dc85db11d2206c1aa89db06fe0c5c0258df6812b32cc6748287012a32420d2c0250aa606940fa81ed0b1e16e42ed88e910360d544ed8651062e37020fac1a50382076e01281f511d2206c0ed8cb283eb00942c785431999076e3288ca2834b06940ed81ed804a163c6be81171ca1076e012858f0aa616e42ed88e910360d544ed83170772045c6f341a5838232cc6488317004a0d542a980430b1e017c0d292f308421b6c14381de834b154c02a855f11d2206c1439698815716e42ed88df25b64bc411a4043839e010c75080431d3a17443fe8043034a017c0e080250b1e38dc65e835504e6180c1c08e111d3e065c05541a5839e010c75080431d3a010c98585d10ffa00942c7805f034a1d5412080ab8b1e1d5453f8e371bb600840558e9f13f639f20d2c04302f3070465e4043839e010c77e8043038200942a98e7119d6041e2dc87bc8087073c02140f78b6e163c2d840638b6e163c0d2404381ee010c012805f038216dc2c78e6d19ce0d5403181db0bb9018e46e8419272238a2021c0f70aa616dc02f81c1004a163ca5985db11ba237c47492db1036018c02180dd071a4e440258e2a81bb32cc3018ce880c700942c785b700be07042ed88e91036237c42588dd12724b5ca598277020e0e349c89545283626345188e0501ba38841838dc100c6386a083ccb30eb6569c07cc197192103de0e780f6808b169428780450a1503de07b8efd01ee041c012805f0aa60704738858f051205e407c804b1dfd05e61448317012a091c2dc8ce881ef041c01280f7038239b42c78ce702f20ee41168ec882f305e40edc4b91d9103de2db80250b1e154c2ed88dd03b607041dc892301ed076e2a9858f0b6e176c474881b11be4b6cad3817fa5e239ba083c1071dfa017c2e887fd13f6041c14a85530abe23a440d81c11ce200ae0128355051200aa083c05f0ba21ff44fd8025020e07040bb858f19ce39b41128db082ef12ec75b41078b6e017c2e887fd13f600942c785530382176c46e88df1272212c07b80172c62536ca0d824101ba05dc6e740dd92723c4ca4692d70b6e1e942c7818f06b601d43c9966503ba024401b812b07fa037418240f78b6e176c474881b11ba24e465980f7020e100464840ab8dfa163c3aa83550b6e1e940c783172b4e53ac1f4834d2c1a220405380ab0256016ca1881dd105103e664b80f90b6609020bcc5b70b1e08942ee845b1b6d05de1dc858f044a07d425d854b048208820b6cced26c6324a070ccef26c6325a06ec4a701c2037445486050a521b7426b4043838200942a992f1008639dc21d8cee8087017c0e080250b1e569c0219391196d055672584791cbd05262ed81ed0bb903e667782d5192d03de14496988087569c02140bd8cb2392a04ad69911d6524a03fc4bb27020f0c04a4025839e0724617816d03822fcc0128c5b00fe02f461f8351188a110c474881b02fd02f61a880bd183231142c69389022e) (ReplayFast.packedGroup 6 0x16e4012805f0016163c015803b016600f41b6827b0446177446f92ff1cdd00f6015803d0166012c2dc8025008639bc1b183b500ce13040b48e5880cf16e42c782230bba237c47492db10364bc4133403d8166002c02f803b0056012c01280430ba203b43ff938b00ce05d435e803d1cae4b12033cdcf0b1e16e411185dd11be4b6c0bf403b816639c402580250b1e00ec0598e05070a017c021808d0e6a3dfcb3a80d909661f5c111403b80560094025805f00160914021808d072e03b406e803b0542088c2dc858f0bba03dc46f8dd525f639da01dc053007637242a880628077163c2be806680570094025805f001609142c78375005200ec1cf8083020200ac11180b91b7201dc1c2810f0b920b4c1d1853d0d1d02e6012804b0b1e16e4005805f00760914014802b0446177446f88ab10de212c080808306ea0d6c03a87932cca028c094834704d64bd411481e7024a08b2015c05f001600ec08080430106012c012808d06fe00ac20d83111b8100ee02f800b048a00a401d804b0b7200942c780b30446177446e89391c0a49dc73840b38096010c04680dd004900ee05980b90096009402f800b008602342c781970012036401d80dd86fe0c6c20d40b38172017c1ba80250096002c02185d10b4a18bc3fe932d0d4e15bc0598df91b9e1bf46e040b9804a012c021808d00ea00ac72c80250086023402f800b009600ac122802906ea17442d287fd265a1f0435386ed0ade02cc1ad85b90b1e088c2ee88df109621bc0d080a304d6079ca418e048167091404683970012081c9a7810907ba0a32025c1cf0382339c0e08cb301ba017c00581c1004a0d540a58121009602cc1b6827b01da02e4328888325fe587409f82748173327c6538c9d0172326a025c121004a037402f800b0382163c025836d01c203b61b682450376000407683ba8243009406e805f00160704122802902b2040404181a3024232120acc14b004a037402f800b038203e41718355075e328c139831119b6154412340f9838203e20a5c0dd00be002c0e0824500860234012815902ee1ea41cf8173031202ec0a591b70b5e54740c54189992a32143cb86512706068a0b9c177004a017c0e0858f0c9e05cc6468c952d2e237c42592db116a4b3436a8179aab63fca0bbc02500be07042c7804b06da05cc070c0e10ca232a43018ca681c32204441893925fe038493b8ca682e702ec0b585af077606ea0acc0dd00be002c0e08159010632420acc5d10ffa236464840dd838232cc0e080250b1e174418b807502e603743ff822102b233644d48c9e82eb0234150415982e603742e887ff04420704021820302b205d206ec173004a07042c780dd19d505ce02f800b038209140148173020205d66668ca3050a054a0b9c5d10ffa017c1ba802500ea0c5c15b800b03820914021858f19d633541c0840f07d21694a758cdd02524cb4051845127c102de75b8efb02d2568c76e400b839e002c736817300163b241488241004a02dc00580430b1e017c07181e5294e3adc2a280c31dba052c4d04173801637d400581731cda002c7648025016e002c021858f00be038c0a4938903ca585477d88571d6e12cc42586b12ace17541e78edc82e7002c6d8415186b6237c7fd88e8816f07d4005c1cf001502560b98de280430e242c794db01c6379a005c09500420ee40a882411b9e00841dc809502a209041c485b90086023402f816d1bbe030c260811301b2002c0d992d7031237da005c0430982017c061809500420ee400580b70d624bcc01493450baa46e4a58833b11ce1b443ef40b780be05b405b8dde82db07946f34151804a0e242a6858f29b6038c0d24095839e0252059cc89192a05446454095804207041588cb2809b163c12d83012c6100860e78021012a010c005802500ea02342c7802b1cb202cc026816d098205640b48e6482db16e42c7805504464cec97840b380be02cc05bc0c30a1102ce012808d005602ca04ac1cf00860084012808d005635f202ac23f1ca501361c4854d0a3e2014a6d402b86fe0132010c1cf008607046408cb3004a01d466a80250b1e0df4b4c888310965994094888510fe0c5ca7580a31342192a00bc37d02f5002e0e7800b002e0ee401082411bf20f1c6f34021804a06b42c7969711d2206c0158054802f002c00b80b71ce2002c00b8095016e00942e887fd00be005c2c7802113f6041e1118f990f7235f205bc0250086023402640958016005c012858f020e0152005c09503820ee40b6800b016e0a241c58cb882db070464840b7838200942c7875519d5025604a80b7038232ca05bc0b7004a1bcc093c1c119d1041e1ad858f02f502de05b8095824e02541c58106824f070414440b78ba21ff402f89fb004a163c05b85d30446177446e8939012a1f343dc8107838231da05bd699110a21fc0e0864a812b070465c4021812a0f1c52380211ca502564f880211b01015600b854d0eaa536c6c180e31ca9013618b841a809732543018c968087013474e804d0096010c04a81cf02f2015471b85b904ee00942c7801306aa0dfc74f83b5023606240a392d70daa17843c38765049901560bc8e37004a01d41ad805f073e09142c7837f062e015405b823708350256021804d009605e42dc805f048a00942c78101010600a400e85dd11d2206c0e78dc3124e))) (q (ReplayFast.packedGroup 6 0xfc3fd8073056e02b4020806701b2002c089801b010246bca71879e80e7066425c8ebd038e379a033c37f0b72163c0d994a710ae2174b458943009f04c4045403f8016017c35892f3134617541f186d28057119c1bf802506aa16e42c7818f002658542ee88dd11be4b5c42585e12cba4b3404880371f1220ac00381670f4a2bba00cc109004a163c2dc85dd11d2206c49388dd25ae0c541dc8225009d003e025800b00be174400784d9007e091400c80c3122a226c01487fb037200ac25980670102021c2a3852d080e437446a9491066209aa033c89b09b2044c075852d080e0bd2015c05f048a00a4233837f0b7200942c780132c2a177446e88df25ae212c07085e12cba4b3404880371f1220ac0158a1f000d006601f8019009500fe007804b0016017c2e8803f0b4603ec448862d00ce12cc03987fb09661e7c3cd87050aca264432f81990a7e061c2834067804a16e42c785dd11be04041c38db3044a3bfa01fc04b001e00fc0468517048200940338092807f007401f407386fe16e4012800b00be0dd49bf84970eba1ab43538129027a02344eb92cd2746212405892d704f900fe2dc80250b1e1774080809480770234055400f8096049c2e881ad0b9e017c01d80c300e6226c1a387fb001e12cc01f808d03e6044a01fc5d1035a173c02f800b0f6e226c09383fb007e017c0618347001e12cc00580250a8e1c54057850700ce376a057c0c3068e168c0408087080e07e4488826f08f60aa2039c05f0076030c2e8804b035a173c1a3800f096602bc04683cf049601cc08940af809617440d685cf0076017c0618347001e012c093800b00be174405787fb03321edc0f540af804a066410e84b90402116c765400f80be030c233837f004a0d542dc858f031e004cb0a85dd01b2237446f92d710961784b2e92cd02ae02440948037015e062c464882b106202040438111007e001c481800f1222181c2fc816709ba122435190a08077012c01d8019827e017c122800b0b7200942c796150bba036446e88df25ae212c2f0965d259a055c05181290316232404381110172028400c40b98af615b4166967a8077012c093800b00be17443fd87b70076024e1dc816d1bbd00ee0938095004a00ec046806680770adc2dc858f0172176c01d8209096e3a0c0498e8c81730dfc46e815125ae24e428682111d55025600585b9004a163c2ee88dd11be23a496b884b10361784966892702ae04a4464884f01720c5404a4127801616e4012858f00be0dd49bf86b102021774093813f804a0074046837f00be106c0058067061e04fc25b8e150696377a09fce190696379a093c0250b1e16e4090c5dd0213007404680250536019c1dc410180be002c1ba937f0d621c4401288dd11be4b5c42585e1259a055c0948511031623243a540f9897238da076c08d098202ae1e78435112e124437b87050eed022e75e8da326663b8203bc36d2bbd014602f837526fe1c441aa818f11ba237c474884b10364b341d38129057a0ae416080b7047609847fe887680970704659805f00960704122800b004a01440148127011601dc66495a319120db41a592ff0156327203bc08b00be09140148127018600940e0858f0b6a03e404684c1022603b42ed8077041a324405d83f10b5d03b602f8025038203b207cc5b5004a017c0e0858f0c8e1774076c8df25fe0db464880250382568c66a408b80be09140148127004a0704005858f0f2e191c070888311be17742d985b5075e09ec04540e18b46030c42592db25fe22d43928265021a1dea028c02500be012c0e0805101c233340a988df25fe0db466a95a3192103860c0805f10964b6c97f88b5259a1b54131826502521bb406ec10d0a2102e602f884b25b622d405992cc80a307040288ce903823334005805f08de00941aa81c102a6335446f88e91096206cab380f905c61ad465140518172070467481c1199a002c02f837526fe1a642d281a70e22023401281c1048a163c0a988df11d2212c455881b2cba4b34051812904d6144428780510782137426d85af036a00240898339194612ccaef828328c2321a05cc02500be0704005858f003a02e406e8cd1198e330466c85b502a601fc07788df0d323254425965f1d0903760e08ccd00be0dd4012858f003a0704005846f075e177446f884b2cba028c97a869919aa32f403f8cc28173007402f82450b1e33a423780b7075e04a48ff40b786ea1c44265851081671b549ac8ff28157220c167404b8382012c659407799d2568c3cb8cd480970a6c64040439c6e39bc2b18e58807b393c2a28e4c807712e410084bb1d4900ae1aa88e9103619c2005c1cf007600ac02f800b0086009401e804b08ce130413d8076809700ac2ef802b1cda0094025858f0b72177446f884b11ba4b5c02180838bc20cac966403d807600ac012804b00be002c0e08043011a163c01e84670186130444d8175022603640758077017603b401680ab07e2536c0fb8eea80ef02dc6fa403d8056012c02f800b048a009401e85df072e03dc77e406786fe0c5420d403b839e00ec02f800b048a00a401ec02b009602ac2dc80250b1e177c2ee8e6d0096237496b80250b7206c40ab88df1096010c0469465259900ee02f800b048a00a4015804b004a163c08083970012177c06c80f72c2a39d2015c1cf0096) (q (ReplayFast.packedGroup 6 0x942c782390bba237c42592db001e012c2dc80250b1e001c11c85dd11be212c005805f001239bc42782450b1e02dc09496651b9d006672c85451cc1002600e8009000e012c012800b00320234260801f1cde16e47288d7d107e396200fc5b90b1e017c23589fb0b524bcc0d38e7101f61e5438180211122113419b85db07e600f41e38d7c803300740048007009616e4012800b0b1e017c00f80190bba0784015401f8b72163c235822f1c6e007c010c8dd11be24e4425948d0f7207ea00ec05f0012030c00580ed00be002c02580092b4a168c00380250b1e08d4010822f01b600dc46e801d005a4b5c7ec8e04806f001c02585b9004a163c2ed80a91cc100b63a985a311be212c96d87250daa15cc3bd86ed0aea0f5ca2f879c8043163c02f95a5046a168c2dc85d10f8e08cc07d87fb1122006c70293a1003a007e05285dc803b237446f92d7070e045200dc5fb0dda1c542b286d5081624bc3cf866111c90026003800904460094003804b0b72163c2ee801991ba237c96b884b0fe207ea004c009000e0094025800b0b1e017c00c801b00aa088c012800b011a001c02585b90b1e017c2ee88dd11be4b5c42592db299e2a4436a812901461bb4b3d851107aa39c400e8e05021e3f640ab848d022900760b5818b01fe055c01683bf035e0364050401b86ea11247384019800e012c012858f071a041a009c0431b9d003e45a80b3299d0026003804b0b7200942c7805f0472177446e88df25ae212c45f800903f64e2471f8e311c9a153c1e180ef1b8e0db412084d51fb20a9c27e89cf1bfd002602585b9004a163c00382390bba237c96d884b0016017c004823506c61b543da94cf15221bb434c812901461f4a004c5b90b1e08e42ee88dd1272237c1ba87110892011411780bd09a65234a5d87b908a635da003c04b0b720094005858f00be00240078467018611ac00e827b000e12cc00c885725ae212c44088dd259a249c2ed801301c221c40988dea802704a425980132ade3b7c0998df680330e7c122837f0b7217840d9815701b20064a3840139d9612e474f400784ee16e4012858f002658542ee88dd11be23a400d92d71096206c2f0965d259a249c01b80911f1220ac0038315143d0076009802500960024007846700be002c235801f0966030c1bf85b900760084046811301b206cc42b884b259a0a6c00e4021805600840208517009a090475e95a31bcd00ae1dc8db30056568c6cb403b8096004c0128009001e119c02f800b08d6007c25980c301b600fc01d8021808201341bf8e871d8208042a58151042e0082026c58f022e05249c48ddb2672215a020cecb0b1e045c74f403f896636cc0b48d9d005712e46c5401f86fe0d542dc858f031e58542ee88dd11be4b5c42585e12cba4b3401b80911f1220ac00381670f4628249c48aae801f003c09f805f0016003c1cf82450b7200942c785d12c2a177406c88dd11be51c496b884b0bc259749668157014604a446484c70033044c04080c1288d003e084800f0b7200942c780130bba025414d88df10964b341dc801b02663692007c00b00be10143f08019001d00761dc81331b4500662dc80250b1e007c090400f80be0dd42dc80250b1e1744263801d2c2a177406c88df109649a4b2e92cd0146044c04395f52bc2024a004c04b06fe00942dc81ad00be004c2e8800f003209dc122800908ce030c01487fb005612cc01f808d0836044c06c81b310ae212c96681291192013402082f910e237aa026c0c3011a044c0758347113609141b680bb1d0a09ac01688d50002048c2e78489295d01060cd85331dbe01746fb403f80be004c012827708ce0914014802b0966002c44d80c306fe16e42c7803f0036176c0208081010e151c01686ed0da60de424886af0d5201342f9870707e210f41fd82b31255013614f83930e5501061bf85b9004a002c089869701b21b540d986ed05f217ec748403f80be004c012827708ce0914014802b0016226c06185b90b1e00fc1b680bb1d0a09ac10986a9009a176cb4580cb11aa08644eb81e3008101361bf85b90b1e237446f92d7109617840d9965d259a016c04880371f1220ac419800701ce12e4543403f80be091401285b90016163c01f85db2d16032c21780410102021c2a388d521ba04ec135832f28490106259811301b203ac7bf872f0f3e4d542838e9e807f066c46e88df109614cc1138eca80570dfc1aa85b90b1e063cb0a85dd11ba237c00d92d710961784b2e92cd012200dc7c4882b00e2001a004c019009616e4012858f0012007c09f85dc803f237446f92d71096020a004c01904ee003c02585b9004a002c2c780130ba20024263801d0ff6177446e801b25725a2c065842f12c9006e46f884b259a237496b85e125b60dfc1aa85b90b1e054436a801b09ea093200dc37f0b1e054408d400980be09142dc80250016163c2e88375098e0074b0a85dd01b2237c004884b2cba4b34051812925ea09ac0898081010e546436693d28033003c0258019005612cc00d808d007e006401584b300be030c1bf802506aa16e4089804d01b206cc42e8943008236cc00f8efe808321744a1804f10ad00fe046805f018606b400589fb0d6216a49798493034e1c0c3ca845f08c20cdc22683f701fa044a00dc04b001e006401584b300be030c01285d101f6) (ReplayFast.packedGroup 6 0xb615b800717ca2e7401680868047001c2e887fd0096008c043404b800e17443fe8f61056e51fc32087290dc600e45f28b9d00be021c13486b100a900b60df804f06a200b40258b388117001c5f28bd3173a06fc2c4835103ae2ce2011cf6128fe190415b87290dc652c4003804d07de237496b893900be00e4134824500460e5c00bc8bd002d021e02f800907a100e6361803881072c6cad280d2810305c4181407f800e17441db407b8eaa2f8a03ac00700122e72039c00700121ebc1764071800e3172035c009006d019e0038bd3163a010602095668073002401c40618b72059202dd3a106e6007c05a814516f605ac42680ff0d4201ac08c88e511b901365b88bcf17a6103c5ca403980722cca01dc84b06b659940b3860880732d7c01b83c7178500de0038be0805b03545de4017ac4a2c9a003c02d0f52174400b839f006e00348db836d048a001c002803b0072013401c87a9002e00dc006839f236e00ec016800707a216cc5c3805b00c24cd45cb8b17063e2cca030c0c502c6177201cc7a9002e00dc006839f236e00ec016800707a2101403381bf00720184474881b170e2e5c034cb170ca22f72033c037001a10143d48017073e46dc01d802d000e0f445c3805b00ce4cd44bc822b1011019e06281ab26e6162c75b406182b606aa02dc8dd25ae3f64599404d832a1734822804d0a2a465c07881bd02de20b2029c0c500d100e612286b1007207c2026c7ff132a035c82083c480770db431a8061055646c4a3c81ee806f002401b4017802e0ee414d8052806f2dcc00bc02d000e017c0268017056e014c01b803b1a4a2f7c02f83d101be163c2d98bcd170e0dec0db81510bb900ee016800700762c5a01bc3a10fc2508c1ba846f19e61d2401b404d8012013401dc009037e017c01d8053000a107c5ea85b300b62ccc062858d0bba23a440d825680b700ec00b825317bd00ee0228bd500ce005c5ea803b00b62f7a01dc03b17be019e06f8bcc8077005c068803a80a70024029405d9736037c5ca405b88d6017a00bc009002d010642587be802f2f74004805d00ce016c020805300e2017c97986ed07a215343588375062e0d44b4e801702f65a5c19288df11c2212c437881505920b1c3c5812903ce1cbc137901b01460d0cb2e8b0680e3017c0208067008a2f54029835100ba016cb4e81ab002e05ec46f837b109622ac5af85a5018a5a7424d8375032a0adc1148071097a2e045bf81252cca1e4c09480a30c7e4bd2038c2450ab60dd41d081950c522044aa987c480cf002402e8b1700ea2f3202ec1bf00b70024020804d00b6185c02f405b80a62ccc0228bd50876221443f80c526e501562a685b3062e0d44b2a81df06fe2cca029c02d172d013e20f805e809b00b49b3404b86fe162c0bd4045800a017a021c2f71729010602f802d000e0102016c00900be00b40238b73005a010c3f2889900bd010e02f83672b72017c020c3d117be147c5ee403f9712147c5c5402d83860024016403d87a2017a016c02d00772d7c5db82dd166500b601687e513f6017a01bc5cd049100b60e181cb00be00b401b83672b7200240028bd50772147c6d84037805a017c0048b17001200145ea85b306c616340048bc316664e240f280e3022e0e2442b82f9176e2ea434792db179a12cc239402d80122f7a015cb370a3e2cd2014c5170d0d009633083028043102c3cf401f8b4e57ea00ec191047900565e6830d170d003e1ad82b703ce556c8a4800e8027041409a400f858a5992005cfd902be06441a88309054607a2004c1cf000f003c02f8009048a001c012804b0016030c0148013011a130408980d9002a09ec7378e592b46373a00ace6f1ce216e44c682f91cb1004e02f8009048a002c014800f000e012c2dc8025003e005413d8012802b16e42c785dd11be39bc00a936300a5005612285b90b1e177407b858111bd002e007805f0012001c02585b9004a163c11185dd11be4b6c0058e6f06c64bfc1b6810b1b9d002e005801d011a012c2dc80250b1e001c11185dd11be212c007805f001209140cd837508de005430f80bb06963814096810f299a0fc40ab85af031604a40ce80a304264bd4231881107e601ea00ac04b0b7200942c780070446177446e893900be00249c88e0512ca005200ec04b0b7200942c780070446177446f800f00be0024005801d08de008497f836d002500862c785dd11be22ac72e8e491ca638ec07783c311ae01fc9ab8dd2803b012c2dc80250b1e001c11185dd11be22ac425800f00be00240cd801d1caa38f472f81551c96187c9ab807e803b012c2dc80250b1e001c11185dd11ba24e496b805f00120e34b3a840d2a8a4e4439793ef02ae381429f8014801f002c02f800f003a030c076401d80be0024003804b0b7200942c7801d0446177446f884b25b64bfc45a94cf0daa0db40bc401d800e39bc02585b9004a163c00382230bba237c455884b0012002c02f837508de4dfc3888699003a392c72a94610782016428889e51ba90076005805f06ea4dfc004804b0b7200942c785dd11ba24e496b800f048a001c1c6967501ee4e44aa2872f067238140ab957d002a14fc1f98810801f017c0048007009616e4012858f001e007407088df0bba007e07c8e50803b017c0048245001e00a40038e6e801f017c003804b0b72)))) (q (q (ReplayFast.packedGroup 6 0x1c043854d1731007e004803d000e152c2a2800100be007c62483750b4a1c449bf81a70d4e102c8cf81851871007e003854d007d001e0048023003e00e4003805f010e0014122802d1a72237449c802900620e4401595a9008500c6043802d1a72237449c80291e12237c01888710c4e2dea018c087005a34e446e893900523c247154029805a021c69c88dd12724b5c02f8005000e00a40158e2d1fb2010a014c02d010e34e4474881b005100b604385b30072017c1228001006201041c8802d0b1a176c46e89392b523c240e18bec808300c404385b3000201042c685db11ba24e478484bc808330cc01a8c248063021c2d98001000e309c630858d0bb6237447492d710363f641419310805700e41e88367086634e200fc02b00720e5c011805f010e09141b381c3003e34e446f92ff0062018c59b4031800e2f9a00fc0390386021c2d98001003e00b42c680490bb500b60008b1a805700ac011802d010e34e446f804517360c54313402d8056008c00081392d3a00b4586402b8046007c0438d3911be001c2e88be710e20102011c023006e00ac02680390722017c0438245006234e403188dd12723c240e18b248063575c0188086809b008c01b802b00be0dd404385b70b4a0004b4e85db11ba237c49c884b1e122c2c5bd9665070208c445e81290e5e1c44ad2937f0a1e1e74353805109b62642015c039072e00dc011805f010e0dd4122802b0b1e34e446e88df1272212c3c980a3009a575c98d81c300c60d1c0648811040e17ac35f87c91669013602f858f010e34e446f884b00fe599409483750b4a1744026871126fe069c28886a70a1e102c26d879d102206143308d6923ba13449ac8554809b033c043402b8046021c01b802b2bae00c60e1803080932374abc8bf280630004b4e8b1900622c0a01fc00118b100ae043805f006e1ebc01180010072001cb4e8b0d01060e0411894390e5e1afc0154029800e015c03a4023800200e400380232c8200fc01485b70bb6237446f88e91272212c40d804906b6021c3c995671e12028c465805f058621c434c85f526363802024c0010046590401485b70bb6237c96d88dd127200fc12f8f09010d00fe00080232c8200a42db85db11be212c01f956706b601340168048809b00e402f8245000259042db85db11be0e5c1b3806325fe070c66c40498002008cb2080290b6e176c46f884b007e559c72e804590e2001c2e880418ff649c201fc02900460004b20803f000259042db85db11ba00e40208c2b2af2070c5f84041800200e4003877f186655e40e182808053008c0038029010e010477040298002001c6278c6101be021a011c02300be00e412295b2804f00049b340238002011461e802317aa16cc2ed88df1096009c014803f86a200b2014c0390046000461e804517aa16cc2ed88df1096009c02f824511ba24e478492db000e00fc1c8802906ce097cad492ff0087070c0a6403f8002010a014c84b004e000401440278002001c03985328047000461e80230b6e176c46e8939004e0e0411894390e5e1afc0438f09170e00e4015c2a5040e0e5c02f84f706ea091410f8629102209c4024826c804f000461e80230b6e176c46f884b004e010c1b580390722567c01c805f048a000461e85b70bb623741c895a90386023a013c023004e000461e80230b6e176c46f884b11ba00a601c81c32af2040a013c001187a16dc2ed88df1096010a011c00100ce021a00fc00100e1005e01c966b269a5852000c0090002064c01c805f010e06fc0e580170046009c0148381003e2c8c59b9335090e16345928741031a59d200fc027010e4e84015801f108100ae0438027274200e40c9805f037e072c00b8029004616cc04e802b266a121c5bf8161170500ae04e806125b61e942d98b7716e20d5c3da87b30a8a058404d402996d22c9c24393a116f5009e011803900be072c00b8087037e064c0038b7917ce2ce499a84870b1a2e340af8027021d008e02f81cb002e047c5b94017837e021c0158017005200fc00f80351081007e02f8373003e02d40a285a700720914011403f810e082c043803507020d4401c803f01be2e0c025c315023900fe043809d06a22f442a2802d862a0332015c029002e017c0df808700ba016c5934029802e021c2d9803900be06fc1228373000e2f9c59c835d01be2f4c2d381cb028a007c5ce80b500da2e34011c39702d60504a6f80fe802f00e402f8373010e16b43c1803700de00d400b8711028a007c0a7937f0a2202d49eb936509ba1a840a080ff1081005e0df8b3300be00e43c19655010e00dc01a85b3018a177446e9579170d000600480230056072c04381bf0326000400b804f2c8a2f742a6873300f21d5200bc5d1000e1fe404385b300be00a404e85db11ba430400b40018072017c0df824506e6021c0c9800716f22f9c5f28b9d0096050c29083450002403a015c1cb004600e402f81bf010e00ac1b9802d071a4e8401f8397009a169c00f816b016a05041029424809b0adc003804d013a037c03d402d805a022a011c0090046072c1bb87a7032600e400385d100be021c12281bf0f06012c00b88dd00aa18bc5b681d916e9015601496551b3d005e01c800725ae24e400b92e5051e2c8a025c039000e2de45f28b390b9603d45c640238012072c0438023019e) (q (ReplayFast.packedGroup 6 0x540c1688f41176d002e0068b170012171c00d847f0fce2e1c1f096030e5e2f343ed801d065e2d7c3a3800b0f462f7a00dc02b00622f8400d8bdd001a2c5c37e8b8706aa009c2e1831b04b24e9c1a6872f02ae3f9c04240318012074c0e68b97162e013c004802703a62e5c01885c700362f742d087e306e225ac996871f0e3a25345af8bcd170e00cc5ea85ef09665404028c0090fc6171c4fd86a7176e200c04c8bc2809f00445ef4031801200c40e98b9680630024013804f00622f7a027c5a10dc900c601880088037009c004882117be006c5cb8031839a004458b402b972e006e0e980088023006c1bf83a500220024ad186f3179a2f740158be10b8e52145c382830e86220c14b8bd48037166c1b180270036212c96d8a910f6a028c12e8699168e3a14370401b804e0dfc008819b0012215c4418927009e06c40188be10036180423f831b17b900c642b837f0336220c02781b102ae24f41d280310e9a1f2c0348b5f0e5e3f9c5c3401b82ae00249c58b8700d20b9417487510f3e494c29f801b27dd013e2e08bc2802300240088be10fce1fac5ee8b97009e220c14a404f801200445f087e717ba166c3f58b97083a009c1b1884b25b62a443da825d26722d1a008c7af001200443f9803180562f34ad18027172e22341b6803112c218cc440892316bd00c61c685c3267224f442b874d0f9655145af82e906962e1a015cb970b3600240158bd527422e1c0188027009e2124440892f2cca515c493404f924655e45af4031801200ac5ea93a1170e0aac02c93eb00ee233a008c7c717be166c1b180090fee2f740088bcd00562f54476859127421bb401889f5170d00461b195a32592009c49792db1272004494e8b86809b0c5401381bb00970c3c01b4049839200d2023c02f003101160e0803e808713642d087a70b8a02fc19085d70b0a1a4419188030ade1874332944c8063074c0184001800251ba017c001005d01060008ee6807f0004671403d8002354a01dc0011d8500e60008ed8806f0004711402d80023bd2015c38d0b860a5c49e88571e2606c4397867e804f00ac5b940238b421fb42f74003800655b4a00401b8cf2074400d81d30045006e00d8b5e80470a6c5cb401b8fce006c00ec39f23cd006e413949a80270004734800f800207440178ef70002003c0e88023038231547738ce3000237c43a18e23002600042de8df106ae1d4c1cd801b062a0d344c58632803700047618df1035236aa009c0010e4d003e00081d1005e3bdc000800f03a231546f895a31db1003e00081d1005e3bdc00081d1038258040078023005e338c62a8ee71be23ad43fd8ef904f24e843cb95a11c463a6c3e6801b0d7e22446a98299006d003e00081d1005e00b477b80010f460704b00859906aa063c0138dcd007237cc7748ce51d8e389c2de83e108a60a74151815f1fb20074b54885710b62164095812f109621bc452881710ea2a4428d852505de029c0fe821503fe56bc34686ed0956003c25980132ca100e63d1859906aa063c2df806500725684a7583e9074e4e9c03e837928ea029c15d88810ca60a6c34e869b0de221dc0ee8242804f00040e09601004e37cc7748ce51d8e000414e8d55062a114c2de87a30b320d540c781a929d60e9c03e834d1b5e028c23a88810d3209bc08688a90a3a495a013c001038258041aa85bf004e0a6c01e803b1b4d00f600081c12c02338c1aa804a80770004ad094750f9a194c3d1859906aa063c63f8d9b13fe0c5436094eb074e0de41a680a71106182c0ae803a804f000403285bf02d616642728ded191e37946818147004e24a436a824f0d321bb41cb9579284a212410294cf016204a406e826e807300046f68c8f274236fa01bc5bb0f4a063c2cd833500ca4b5c49c9545131a3c4ca46873d0a5222a404b84a701d1009e2cb87a30b7a06442299333127a25044a188a5102e2174013403580023152018c0011be1008e000802303a23bd2011c001004600c40e88ef6806300ac01681d10382000418b92f1126e206c4938ce2805b00040e88c54805700040e88df080530dfc2cd8355124e0d3409b8880804f16ec2ca86c501c612c2011c00103a200ba00fc001095100660008ef6802f00046d5400d839a00260008bd8800f000477c40059cd2000600f801900d6021c0008f09128a206c18785f4800300040068039048a00240028007073a005c5c340198012006200fc001001a00e40048047172d005e1b683991fc605c421387692955001e0008009001a00e40238026800300245b98009002e001c00c8001010e152c2a28bdf179a007c5d44001802e006401b8bdf00be00e4000957703862cca000c017003200dc5ef80870b6600045cb838102a2014a00fc5a30b1e021c2d9817c8033000458b40178012005c1b580390722567c01440178012005c0358019010e00d45c340198046001c0358017003e0d6c2c785b70072017c04380050032169438895a5005609a4092850f0252067c06294ac80572dec9d08b26803f000458640178012007c2c78039072e01ac003805f010e0dd4122854b005200ac01685a52b4a4dfc38881a70d4e102c8cf8185102247741038017010232f2016c007013e021a015c05f010e152c1ba802b0b4a4dfc38881a70d4e102c8cf81851c6d00ae06380868053001c3b880868047) (ReplayFast.packedGroup 4 0x3f3400ec85725ae006e786833506da00f2005c009008e072401a81c1007e53c402085bd0022001415b802d0016139418d8028803307040044015869a170401d4011839e0022006c00d03a9000e2cd83810bea0de444186ed25b6000c3d0400b83a2002c1bf802f0072006418d961880170744022400980162ccc0e28008801700240e9801b00122e5c1a8800b17c2170c0068b1700222f7418b840f069a09643848bd502ae1cbc4c08bcc802300240088bdf0fda00445ef800d162e002c5f087a5172e0dfc00d8009002a2e1c18480f317aa007410d8bcd05961bb40109463168d008618482a304a100760088bdf0036002c5f08015170e2e5c18480f317aa003458b85c306fe055c0c181b1092e0ef442b401580222f7c5cb8015179a22c414e8b46802b00240088bdf0b42003458b800b17c2006cab3884925ae55140ab888d0d02069c30c8757004a0082008c00d162e00445cb400b803600242e3800b17aa00545ee87e70d661a143a881cd05262c5c19e9503003a2f7cad18bcd0b3a1364a2694bf0111007600487e705260cbc3598b5f0b8e1684011932d034e12cc028401580162f545cb837f003600240068b170de62f7c3f1938b00860052005c009172e0dfc00d800d162e002c5ee86f3062e0bcc2a48bdf170e2f343f183cb168e))) (q (ReplayFast.packedGroup 3 0x568c0168039091a055c00580370612011c1ab80148003001c0008017001200bc00887fb0392011c0028357038200fc0058037006a1bf4923802d04aa24a4001803d0d3212fc0264001801200040e0803f01c600ea000c27700020024022934b000d002e0088019001a0124023802f003200fc008800506fe002c013819b2b461bcc0098039005a203c24f87590c9e4fbc1f580e4801700240248011000a0aac00c803f06fe007400d800b000e170caa2898d1e261f340ab872f1fce09fc00b401b8012011c49e893900350076004801d008d002e0048011000a011c15581c129e2072401f8041006a0dfc005841102ae) (q (ReplayFast.packedGroup 1 0x72401f80350002009c0238005000e0a74396803c800f004400f400380220014005804a800300440248005056e011c000819b0b36003c0e0803f083a) (ReplayFast.packedGroup 0 0x903a200240e080030022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39424 : (runProg 6 (evenMask 217) (s39424,get4 s39424 0) p39424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h20 h24 h56 h64 h76 h80 h92 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,Z6396,(R u1 Z3 1)⟩,⟨(R u20 Z944 20),(R (R Z4405 u56 56) u120 120),Z7531,(R u20 Z944 20)⟩,⟨Z1815,(R Z5094 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2498 49),Z5656,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3614,(R Z6576 u108 108),(R u76 Z172 76)⟩,⟨Z1164,(R (R Z4576 u56 56) u120 120),(R Z7734 u108 108),Z1164⟩,⟨Z1962,(R (R Z5231 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2678 u84 84),(R Z5761 u103 103),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u80 Z381 80),Z3813,(R Z6811 u108 108),(R u80 Z381 80)⟩,⟨(R Z1409 u92 92),Z4732,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2170,Z5436,Z2170,Z2170⟩,⟨Z2970,Z5875,Z2970,Z2970⟩⟩,⟨⟨Z564,(R Z4040 u8 8),(R Z7100 u108 108),Z564⟩,⟨(R u29 Z1557 29),(R (R Z4841 u8 8) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2325 109),Z5540,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3062,Z6092,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3352,Z6432,(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z996 20) 24),Z4463,Z7553,(R u24 (R u20 Z996 20) 24)⟩,⟨Z1832,(R (R Z5134 u56 56) u120 120),Z1832,Z1832⟩,⟨(R u113 Z2515 113),(R (R Z5694 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3651,Z6611,Z244⟩,⟨Z1254,Z4619,Z7770,Z1254⟩,⟨Z1987,Z5253,Z1987,Z1987⟩,⟨Z2754,(R (R Z5785 u56 56) u120 120),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z446 65),Z3855,Z6842,(R u65 Z446 65)⟩,⟨(R u29 Z1471 29),(R Z4770 u8 8),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2198,Z5463,Z2198,Z2198⟩,⟨Z2992,Z5991,Z2992,Z2992⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4175 u56 56) u120 120),(R (R Z7247 u64 64) u92 92),(R Z695 u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z4860 u8 8) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2358 109),Z5567,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6138,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3422,(R Z6514 u92 92),(R u65 Z63 65)⟩,⟨(R u29 Z1051 29),Z4512,(R (R Z7587 u64 64) u92 92),(R u29 Z1051 29)⟩,⟨Z1860,Z5163,Z1860,Z1860⟩,⟨(R u113 Z2553 113),Z5718,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z288,Z3710,(R (R Z6652 u64 64) u108 108),Z288⟩,⟨Z1323,(R (R Z4659 u56 56) u120 120),(R Z7811 u64 64),Z1323⟩,⟨Z2069,Z5275,Z2069,Z2069⟩,⟨Z2801,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2801,Z2801⟩⟩,⟨⟨(R u76 Z496 76),Z3884,(R (R Z6868 u64 64) u108 108),(R u76 Z496 76)⟩,⟨(R u93 Z1493 93),(R Z4804 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2240 u108 108),Z5488,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,Z6014,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4238 u56 56) u120 120),(R Z7319 u64 64),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1712,(R (R Z4877 u8 8) u103 103),Z1712,Z1712⟩,⟨(R u45 Z2397 45),(R (R Z5594 u56 56) u120 120),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3207,Z6216,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,(R Z6544 u108 108),(R u1 Z102 1)⟩,⟨Z1128,Z4547,(R (R Z7705 u92 92) u108 108),Z1128⟩,⟨(R u109 Z1906 109),Z5192,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),(R (R Z5739 u56 56) u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z318,Z3760,Z6696,Z318⟩,⟨Z1363,(R (R Z4695 u56 56) u120 120),Z1363,Z1363⟩,⟨(R u109 Z2122 109),Z5301,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),(R (R Z5849 u56 56) u120 120),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4002 u8 8),(R Z7000 u64 64),(R Z533 u12 12)⟩,⟨(R u29 Z1509 29),(R Z4823 u8 8),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2298 45),Z5508,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3042,Z6050,Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4343,Z7499,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,(R (R (R Z4900 u8 8) u56 56) u120 120),Z1762,Z1762⟩,⟨(R (R Z2461 u16 16) u64 64),Z5622,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3291,(R Z6360 u92 92),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R Z6408 u92 92),(R u1 Z9 1)⟩,⟨Z981,Z4413,Z7535,Z981⟩,⟨Z1820,Z5099,Z1820,Z1820⟩,⟨(R u49 Z2502 49),Z5661,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z180,Z3620,Z6584,Z180⟩,⟨Z1193,Z4583,(R Z7740 u64 64),Z1193⟩,⟨Z1967,(R Z5239 u103 103),Z1967,Z1967⟩,⟨(R u49 Z2687 49),(R Z5765 u103 103),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u80 Z388 80),Z3821,(R Z6817 u64 64),(R u80 Z388 80)⟩,⟨Z1414,(R Z4755 u8 8),Z1414,Z1414⟩,⟨Z2182,(R Z5446 u103 103),Z2182,Z2182⟩,⟨Z2978,Z5958,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4048 u8 8),(R Z7130 u108 108),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1567 29),(R Z4846 u8 8),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2330 45),Z5545,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3072,(R Z6098 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,Z6444,(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z4476,(R Z7560 u64 64),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1836,(R Z5140 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2521 113),(R (R Z5702 u56 56) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z264,Z3668,Z6624,Z264⟩,⟨Z1278,(R (R (R Z4634 u56 56) u103 103) u120 120),(R Z7779 u108 108),Z1278⟩,⟨Z1996,Z5257,Z1996,Z1996⟩,⟨Z2770,(R Z5793 u103 103),Z2770,Z2770⟩⟩,⟨⟨Z459,Z3861,(R Z6849 u108 108),Z459⟩,⟨(R u29 Z1476 29),(R Z4774 u8 8),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2205,(R (R Z5469 u56 56) u120 120),Z2205,Z2205⟩,⟨Z2996,Z5996,Z2996,Z2996⟩⟩,⟨⟨Z714,Z4188,(R Z7265 u108 108),Z714⟩,⟨(R u80 Z1642 80),(R (R (R Z4864 u8 8) u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2363 109),(R (R Z5573 u56 56) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6154,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R Z6522 u92 92),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),(R Z4523 u103 103),(R Z7614 u108 108),(R u93 Z1077 93)⟩,⟨Z1867,(R (R Z5174 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2557 113),Z5723,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3724,Z6660,Z292⟩,⟨Z1330,Z4668,Z7844,Z1330⟩,⟨(R Z2078 u103 103),(R Z5285 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2828,(R (R (R Z5832 u56 56) u103 103) u120 120),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z500 76),Z3922,(R Z6882 u64 64),(R u76 Z500 76)⟩,⟨(R u93 Z1497 93),(R Z4810 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2245,Z5493,Z2245,Z2245⟩,⟨Z3026,Z6022,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4248,(R Z7355 u108 108),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1735,(R (R Z4882 u8 8) u103 103),Z1735,Z1735⟩,⟨(R u109 Z2420 109),Z5601,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3232 u64 64),Z6242,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3551,Z6552,(R u65 Z116 65)⟩,⟨Z1141,Z4553,(R (R Z7711 u64 64) u92 92),Z1141⟩,⟨Z1927,(R Z5214 u103 103),Z1927,Z1927⟩,⟨(R u113 Z2615 113),(R (R Z5743 u56 56) u120 120),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z329,Z3764,(R Z6772 u108 108),Z329⟩,⟨Z1370,(R (R Z4714 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2140,(R (R Z5308 u56 56) u120 120),Z2140,Z2140⟩,⟨(R u113 Z2939 113),Z5856,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4016 u8 8),Z7039,(R u76 Z539 76)⟩,⟨(R u93 Z1529 93),(R Z4827 u8 8),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2313 109),(R Z5524 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3046,Z6064,Z3046,Z3046⟩⟩,⟨⟨(R u20 Z894 20),Z4357,(R Z7514 u92 92),(R u20 Z894 20)⟩,⟨Z1784,Z5058,Z1784,Z1784⟩,⟨(R u80 Z2476 80),(R Z5630 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3297,Z6366,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,Z6416,(R u1 Z16 1)⟩,⟨(R Z986 u84 84),Z4432,(R Z7539 u108 108),(R Z986 u84 84)⟩,⟨Z1824,Z5104,Z1824,Z1824⟩,⟨(R u113 Z2507 113),(R (R Z5668 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3637,(R Z6598 u64 64),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),(R Z4590 u103 103),(R Z7747 u64 64),(R Z1198 u88 88)⟩,⟨Z1973,(R (R Z5243 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u113 Z2713 113),(R (R Z5770 u56 56) u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3830,(R (R Z6832 u92 92) u108 108),(R u80 Z397 80)⟩,⟨Z1420,(R Z4759 u8 8),Z1420,Z1420⟩,⟨(R Z2186 u108 108),Z5452,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2984,Z5966,Z2984,Z2984⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4144,Z7165,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),(R Z4850 u8 8),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2334 45),Z5552,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3080,Z6118,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R Z6498 u92 92),(R u1 Z36 1)⟩,⟨(R u20 Z1005 20),(R (R Z4497 u56 56) u120 120),(R Z7578 u92 92),(R u20 Z1005 20)⟩,⟨Z1845,Z5145,Z1845,Z1845⟩,⟨(R u49 Z2527 49),(R Z5709 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z276,Z3684,(R Z6634 u108 108),Z276⟩,⟨(R u93 Z1292 93),(R Z4643 u103 103),(R Z7797 u108 108),(R u93 Z1292 93)⟩,⟨Z2003,Z5262,Z2003,Z2003⟩,⟨Z2780,Z5800,Z2780,Z2780⟩⟩,⟨⟨Z477,Z3874,(R Z6855 u64 64),Z477⟩,⟨(R u93 Z1485 93),(R Z4778 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2212,(R (R Z5477 u56 56) u120 120),Z2212,Z2212⟩,⟨Z3000,(R Z6002 u108 108),Z3000,Z3000⟩⟩,⟨⟨(R Z747 u16 16),Z4204,(R Z7309 u92 92),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4868 u8 8) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,(R (R Z5581 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3175,Z6182,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,(R (R Z6530 u64 64) u92 92),(R u65 Z71 65)⟩,⟨(R u24 Z1096 24),Z4531,(R Z7629 u64 64),(R u24 Z1096 24)⟩,⟨Z1871,(R (R Z5179 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u49 Z2578 49),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z296,Z3732,(R Z6671 u64 64),Z296⟩,⟨Z1353,(R (R Z4680 u56 56) u120 120),Z1353,Z1353⟩,⟨(R Z2082 u120 120),(R Z5290 u103 103),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z5839 u56 56) u120 120),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z504,(R Z3989 u8 8),(R Z6948 u92 92),Z504⟩,⟨(R u29 Z1501 29),(R Z4814 u8 8),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2254,Z5498,Z2254,Z2254⟩,⟨Z3031,(R Z6027 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4321,(R Z7490 u92 92),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1750,(R Z4887 u8 8),Z1750,Z1750⟩,⟨Z2435,Z5605,Z2435,Z2435⟩,⟨Z3245,Z6255,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,Z6563,(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),(R Z4560 u103 103),(R (R (R Z7717 u64 64) u92 92) u108 108),(R Z1145 u88 88)⟩,⟨Z1937,Z5219,Z1937,Z1937⟩,⟨Z2628,(R (R Z5749 u56 56) u120 120),Z2628,Z2628⟩⟩,⟨⟨Z343,Z3771,(R Z6799 u108 108),Z343⟩,⟨Z1382,(R (R Z4718 u56 56) u120 120),Z1382,Z1382⟩,⟨Z2150,Z5419,Z2150,Z2150⟩,⟨Z2953,Z5860,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z544 76),(R Z4027 u8 8),Z7085,(R u76 Z544 76)⟩,⟨(R u93 Z1533 93),(R Z4831 u8 8),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2317 109),(R (R Z5528 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3050,(R Z6076 u108 108),Z3050,Z3050⟩⟩,⟨⟨Z927,Z4377,(R Z7519 u92 92),Z927⟩,⟨Z1791,Z5066,Z1791,Z1791⟩,⟨(R u49 Z2490 49),(R (R Z5643 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3306,(R Z6376 u108 108),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R Z6424 u108 108),(R u65 Z21 65)⟩,⟨(R u20 Z992 20),Z4452,(R Z7546 u108 108),(R u20 Z992 20)⟩,⟨Z1828,(R (R Z5111 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2511 113),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,(R Z6604 u108 108),(R u65 Z221 65)⟩,⟨(R u24 Z1203 24),Z4604,(R (R Z7753 u64 64) u108 108),(R u24 Z1203 24)⟩,⟨Z1981,Z5247,Z1981,Z1981⟩,⟨Z2734,Z5777,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z414 1),Z3847,(R (R Z6838 u64 64) u92 92),(R u1 Z414 1)⟩,⟨(R u20 Z1428 20),(R Z4765 u8 8),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2191,Z5458,Z2191,Z2191⟩,⟨Z2988,Z5980,Z2988,Z2988⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4164,(R Z7204 u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),(R Z4856 u8 8),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2338 45),(R Z5560 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3100 u92 92),Z6130,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3390,(R (R Z6506 u92 92) u108 108),(R u1 Z42 1)⟩,⟨(R u20 Z1009 20),Z4504,(R Z7582 u92 92),(R u20 Z1009 20)⟩,⟨Z1851,(R (R Z5153 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u113 Z2549 113),Z5714,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z283,Z3703,(R Z6644 u108 108),Z283⟩,⟨Z1310,Z4651,(R (R Z7802 u64 64) u108 108),Z1310⟩,⟨Z2035,Z5267,Z2035,Z2035⟩,⟨(R Z2784 u120 120),(R (R Z5812 u56 56) u120 120),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z486 76),Z3880,(R Z6863 u108 108),(R u76 Z486 76)⟩,⟨(R u93 Z1489 93),(R Z4783 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2236 u108 108),(R Z5482 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3011,Z6007,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z758 80),(R Z4224 u103 103),(R Z7313 u108 108),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4873 u8 8),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2386 45),Z5587,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3196,(R Z6208 u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,Z6536,(R u1 Z92 1)⟩,⟨(R u24 Z1107 24),(R (R Z4539 u56 56) u120 120),(R Z7694 u92 92),(R u24 Z1107 24)⟩,⟨(R u45 Z1885 45),(R (R Z5187 u56 56) u120 120),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2591 49),(R (R Z5734 u56 56) u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z3741,Z6680,Z300⟩,⟨(R Z1357 u92 92),Z4688,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2110 109),Z5296,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),(R (R Z5843 u56 56) u120 120),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z524,(R Z3996 u8 8),Z6953,Z524⟩,⟨(R u29 Z1505 29),(R (R Z4818 u8 8) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2266 u12 12),(R (R Z5504 u56 56) u120 120),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3035,Z6034,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4334,(R Z7494 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R (R (R Z4894 u8 8) u56 56) u120 120),Z1756,Z1756⟩,⟨(R Z2457 u16 16),(R Z5609 u103 103),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3259,Z6274,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R Z6568 u64 64),(R u65 Z130 65)⟩,⟨(R u24 Z1149 24),Z4565,(R (R Z7726 u64 64) u92 92),(R u24 Z1149 24)⟩,⟨Z1946,(R Z5227 u103 103),Z1946,Z1946⟩,⟨Z2668,(R Z5753 u103 103),Z2668,Z2668⟩⟩,⟨⟨(R Z350 u103 103),Z3795,(R Z6805 u64 64),(R Z350 u103 103)⟩,⟨Z1404,Z4727,Z1404,Z1404⟩,⟨Z2156,Z5429,Z2156,Z2156⟩,⟨Z2964,(R (R Z5865 u56 56) u120 120),Z2964,Z2964⟩⟩,⟨⟨(R u76 Z548 76),(R (R (R Z4034 u8 8) u56 56) u120 120),Z7089,(R u76 Z548 76)⟩,⟨Z1553,(R Z4837 u8 8),Z1553,Z1553⟩,⟨(R u109 Z2321 109),Z5535,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3055,Z6084,Z3055,Z3055⟩⟩,⟨⟨(R Z933 u84 84),Z4388,Z7523,(R Z933 u84 84)⟩,⟨Z1811,Z5072,Z1811,Z1811⟩,⟨(R u49 Z2494 49),(R (R Z5649 u56 56) u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3313,Z6384,Z3313,Z3313⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,(R Z6399 u64 64),(R u1 Z4 1)⟩,⟨Z962,(R (R Z4406 u56 56) u120 120),(R Z7532 u108 108),Z962⟩,⟨(R Z1817 u103 103),Z5095,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2499 49),Z5658,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z174,Z3615,Z6578,Z174⟩,⟨Z1167,Z4579,Z7735,Z1167⟩,⟨Z1963,Z5234,Z1963,Z1963⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z5762 u103 103),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z383,Z3816,Z6812,Z383⟩,⟨(R Z1410 u92 92),(R Z4751 u8 8),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2171,Z5438,Z2171,Z2171⟩,⟨Z2973,Z5919,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4041 u8 8),(R Z7106 u64 64),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1564 29),(R Z4842 u8 8),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2326 109),Z5541,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3066,Z6094,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3353,Z6434,(R u65 Z26 65)⟩,⟨(R u20 Z997 20),Z4467,Z7555,(R u20 Z997 20)⟩,⟨Z1833,Z5135,Z1833,Z1833⟩,⟨(R u113 Z2516 113),(R (R Z5698 u56 56) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3656,Z6614,Z247⟩,⟨(R u29 Z1255 29),Z4620,(R Z7775 u64 64),(R u29 Z1255 29)⟩,⟨Z1989,(R (R Z5254 u56 56) u120 120),Z1989,Z1989⟩,⟨(R Z2757 u56 56),Z5788,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3856,Z6846,(R u65 Z447 65)⟩,⟨(R u29 Z1472 29),(R Z4771 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2199,Z5464,Z2199,Z2199⟩,⟨Z2993,Z5992,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4176 u56 56) u120 120),Z7248,(R u80 Z708 80)⟩,⟨Z1604,(R Z4861 u8 8),Z1604,Z1604⟩,⟨(R u109 Z2360 109),(R (R Z5568 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6146,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3424,(R Z6516 u92 92),(R u65 Z64 65)⟩,⟨Z1065,Z4519,(R Z7590 u108 108),Z1065⟩,⟨Z1863,(R Z5165 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z5719,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,Z3715,Z6654,Z289⟩,⟨Z1327,(R (R Z4660 u56 56) u120 120),(R Z7825 u108 108),Z1327⟩,⟨Z2071,(R (R Z5281 u56 56) u120 120),Z2071,Z2071⟩,⟨Z2802,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2802,Z2802⟩⟩,⟨⟨(R u76 Z497 76),Z3885,(R Z6873 u64 64),(R u76 Z497 76)⟩,⟨(R u93 Z1494 93),(R (R Z4805 u8 8) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2241,(R (R Z5490 u56 56) u120 120),Z2241,Z2241⟩,⟨Z3020,Z6016,Z3020,Z3020⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4239 u56 56) u120 120),(R Z7321 u92 92),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1723,(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),Z1723,Z1723⟩,⟨(R u45 Z2398 45),Z5598,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3208,Z6224,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,Z6546,(R u1 Z103 1)⟩,⟨Z1138,Z4548,(R Z7706 u92 92),Z1138⟩,⟨(R u109 Z1917 109),Z5210,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2612 113),Z5740,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z320,Z3761,(R Z6707 u64 64),Z320⟩,⟨Z1366,(R (R Z4696 u56 56) u120 120),Z1366,Z1366⟩,⟨Z2133,(R (R Z5303 u56 56) u120 120),Z2133,Z2133⟩,⟨(R u113 Z2928 113),Z5851,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4004 u8 8),(R Z7009 u108 108),(R Z534 u12 12)⟩,⟨(R u29 Z1510 29),(R Z4824 u8 8),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2302 45),Z5516,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3043,Z6052,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4353 u56 56) u120 120),(R Z7500 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,(R Z4901 u8 8),Z1763,Z1763⟩,⟨Z2469,Z5623,Z2469,Z2469⟩,⟨Z3293,Z6362,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3323,Z6410,(R u1 Z11 1)⟩,⟨(R Z983 u84 84),Z4423,Z7536,(R Z983 u84 84)⟩,⟨Z1821,Z5100,Z1821,Z1821⟩,⟨(R u49 Z2504 49),Z5662,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3632,Z6588,(R u76 Z182 76)⟩,⟨(R Z1195 u88 88),Z4584,(R Z7741 u108 108),(R Z1195 u88 88)⟩,⟨Z1969,Z5240,Z1969,Z1969⟩,⟨(R u49 Z2693 49),(R Z5766 u103 103),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3823,(R Z6829 u92 92),(R u80 Z390 80)⟩,⟨(R u20 Z1415 20),(R Z4756 u8 8),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2183 u108 108),Z5447,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2979,Z5960,Z2979,Z2979⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4124,(R Z7138 u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1568 29),(R Z4847 u8 8),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2331 45),(R (R Z5547 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3075 u64 64),Z6113,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,(R Z6447 u64 64),(R u65 Z30 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z4487,Z7561,(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1838,Z5141,Z1838,Z1838⟩,⟨Z2522,(R (R Z5703 u56 56) u120 120),Z2522,Z2522⟩⟩,⟨⟨Z265,Z3672,(R Z6627 u64 64),Z265⟩,⟨(R u93 Z1281 93),(R (R (R Z4636 u56 56) u103 103) u120 120),(R (R Z7781 u64 64) u108 108),(R u93 Z1281 93)⟩,⟨Z1998,Z5259,Z1998,Z1998⟩,⟨Z2777,(R Z5794 u103 103),Z2777,Z2777⟩⟩,⟨⟨Z465,Z3866,Z6850,Z465⟩,⟨(R u29 Z1479 29),(R Z4775 u8 8),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2209,Z5470,Z2209,Z2209⟩,⟨Z2997,Z5998,Z2997,Z2997⟩⟩,⟨⟨Z722,Z4194,(R Z7271 u64 64),Z722⟩,⟨(R u80 Z1648 80),(R Z4865 u8 8),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u109 Z2364 109),(R (R Z5577 u56 56) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6156,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,(R Z6524 u92 92),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z4527,(R (R Z7617 u64 64) u108 108),(R u93 Z1082 93)⟩,⟨(R Z1868 u108 108),Z5175,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2558 113),Z5724,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,Z3726,Z6664,Z293⟩,⟨Z1341,Z4671,Z1341,Z1341⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5286 u103 103),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2831,(R (R (R Z5833 u56 56) u103 103) u120 120),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z501 76),Z3946,Z6887,(R u76 Z501 76)⟩,⟨(R u93 Z1498 93),(R Z4811 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2247,(R (R Z5495 u56 56) u120 120),Z2247,Z2247⟩,⟨Z3028,Z6023,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4252,(R Z7370 u108 108),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1736,(R Z4883 u8 8),Z1736,Z1736⟩,⟨(R u109 Z2421 109),Z5602,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3234 u64 64),Z6244,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,Z6554,(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),Z4556,(R (R Z7712 u92 92) u108 108),(R Z1142 u88 88)⟩,⟨Z1931,Z5215,Z1931,Z1931⟩,⟨(R u113 Z2616 113),Z5746,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z332,Z3765,(R Z6795 u92 92),Z332⟩,⟨Z1376,(R (R Z4715 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2144,(R (R Z5309 u56 56) u120 120),Z2144,Z2144⟩,⟨Z2942,(R (R Z5857 u56 56) u120 120),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4020 u8 8) u103 103),Z7054,(R u76 Z541 76)⟩,⟨(R u93 Z1530 93),(R Z4828 u8 8),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2314 109),Z5525,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3047,Z6066,Z3047,Z3047⟩⟩,⟨⟨(R u20 Z897 20),Z4361,(R (R Z7515 u92 92) u108 108),(R u20 Z897 20)⟩,⟨Z1787,Z5059,Z1787,Z1787⟩,⟨(R u80 Z2477 80),(R (R Z5634 u56 56) u120 120),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3300,Z6367,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3331,Z6418,(R u1 Z18 1)⟩,⟨Z988,Z4443,Z7540,Z988⟩,⟨Z1825,Z5106,Z1825,Z1825⟩,⟨(R u113 Z2508 113),Z5669,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3639,(R Z6599 u64 64),(R u1 Z201 1)⟩,⟨(R Z1199 u88 88),(R Z4592 u103 103),(R Z7748 u108 108),(R Z1199 u88 88)⟩,⟨Z1974,Z5244,Z1974,Z1974⟩,⟨(R u113 Z2714 113),Z5772,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3842,(R Z6833 u92 92),(R Z402 u88 88)⟩,⟨(R u20 Z1422 20),(R (R Z4760 u8 8) u103 103),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2187,Z5455,Z2187,Z2187⟩,⟨Z2985,Z5974,Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4152,(R Z7169 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1582 93),(R (R Z4851 u8 8) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2335 45),(R (R Z5555 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3083,Z6120,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R Z6500 u92 92),(R u1 Z38 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R (R Z4498 u56 56) u120 120),(R Z7579 u92 92),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1847,Z5146,Z1847,Z1847⟩,⟨(R u49 Z2528 49),Z5710,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z277,Z3689,(R Z6636 u108 108),Z277⟩,⟨(R u93 Z1293 93),(R Z4644 u103 103),(R Z7799 u108 108),(R u93 Z1293 93)⟩,⟨Z2030,(R (R Z5264 u56 56) u120 120),Z2030,Z2030⟩,⟨(R Z2781 u120 120),(R (R Z5803 u56 56) u120 120),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z478,Z3875,(R Z6856 u108 108),Z478⟩,⟨(R u93 Z1486 93),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2229,Z5478,Z2229,Z2229⟩,⟨Z3005,(R Z6003 u108 108),Z3005,Z3005⟩⟩,⟨⟨(R Z748 u16 16),Z4211,Z7310,(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4869 u8 8),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2383 45),(R (R Z5582 u56 56) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3181 u64 64),(R Z6190 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3458,(R (R Z6531 u64 64) u92 92),Z87⟩,⟨(R u24 Z1098 24),Z4536,(R Z7632 u64 64),(R u24 Z1098 24)⟩,⟨(R u45 Z1873 45),Z5180,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2586 49),(R Z5730 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z297,Z3733,Z6674,Z297⟩,⟨(R Z1354 u92 92),Z4683,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2083,Z5292,Z2083,Z2083⟩,⟨(R (R Z2837 u103 103) u120 120),Z5840,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z505,(R Z3990 u8 8),Z6950,Z505⟩,⟨(R u29 Z1502 29),(R Z4815 u8 8),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2259,(R (R Z5499 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3032,(R Z6028 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4328,Z7491,(R u80 (R u76 Z822 76) 80)⟩,⟨Z1752,(R Z4888 u8 8),Z1752,Z1752⟩,⟨Z2440,Z5606,Z2440,Z2440⟩,⟨Z3246,Z6256,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,Z6564,(R u65 Z127 65)⟩,⟨Z1146,Z4561,(R (R Z7722 u64 64) u92 92),Z1146⟩,⟨Z1940,Z5220,Z1940,Z1940⟩,⟨(R u20 Z2648 20),Z5750,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z347,Z3773,Z6800,Z347⟩,⟨Z1383,(R (R Z4719 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2151,Z5422,Z2151,Z2151⟩,⟨Z2958,Z5861,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z545 76),(R Z4028 u8 8),Z7086,(R u76 Z545 76)⟩,⟨(R u93 Z1534 93),(R (R (R Z4834 u8 8) u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2318 109),Z5532,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,Z6078,Z3051,Z3051⟩⟩,⟨⟨(R Z930 u84 84),Z4382,(R Z7520 u92 92),(R Z930 u84 84)⟩,⟨Z1799,(R (R Z5069 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2491 49),Z5646,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3309,Z6378,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,Z6426,(R u65 Z22 65)⟩,⟨(R u20 Z993 20),(R (R Z4455 u56 56) u120 120),(R Z7549 u108 108),(R u20 Z993 20)⟩,⟨Z1829,(R (R Z5123 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u113 Z2512 113),(R (R Z5689 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,Z6606,(R u65 Z227 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R Z4608 u56 56) u120 120),(R Z7758 u64 64),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1983,Z5249,Z1983,Z1983⟩,⟨Z2742,(R (R Z5779 u56 56) u120 120),Z2742,Z2742⟩⟩,⟨⟨(R u1 Z415 1),Z3849,Z6839,(R u1 Z415 1)⟩,⟨(R u20 Z1431 20),(R Z4766 u8 8),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2192,(R (R Z5460 u56 56) u120 120),Z2192,Z2192⟩,⟨Z2989,(R Z5986 u92 92),Z2989,Z2989⟩⟩,⟨⟨Z671,Z4168,Z7206,Z671⟩,⟨(R u93 Z1592 93),(R Z4857 u8 8),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2339 45),(R Z5561 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6132,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3412,(R (R Z6508 u92 92) u108 108),(R u1 Z44 1)⟩,⟨Z1042,Z4507,(R Z7583 u92 92),Z1042⟩,⟨Z1854,Z5155,Z1854,Z1854⟩,⟨(R u113 Z2550 113),Z5715,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,Z3704,(R Z6648 u108 108),Z285⟩,⟨Z1317,Z4652,Z7805,Z1317⟩,⟨Z2041,(R Z5269 u103 103),Z2041,Z2041⟩,⟨Z2785,(R (R Z5813 u56 56) u120 120),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z488 76),Z3881,(R Z6865 u108 108),(R u76 Z488 76)⟩,⟨(R u93 Z1490 93),(R Z4801 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2237 u108 108),(R (R (R Z5484 u56 56) u103 103) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3012,Z6008,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z759 80),Z4228,Z7314,(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4874 u8 8),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2394 45),Z5588,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3198,Z6210,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3464,Z6538,(R u1 Z99 1)⟩,⟨(R u24 Z1108 24),(R (R Z4540 u56 56) u120 120),(R (R Z7696 u64 64) u92 92),(R u24 Z1108 24)⟩,⟨(R u45 Z1886 45),(R (R Z5188 u56 56) u120 120),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2602 113),Z5735,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z314,Z3756,Z6682,Z314⟩,⟨Z1358,Z4691,Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z5297,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2901 49),Z5846,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z525,(R Z3998 u8 8),(R Z6958 u64 64),Z525⟩,⟨(R u29 Z1506 29),(R Z4819 u8 8),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2267 u12 12),(R (R Z5505 u56 56) u120 120),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3037,Z6036,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4336,Z7495,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1759,(R Z4895 u8 8),Z1759,Z1759⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5613 u56 56) u120 120),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3260,Z6288,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z139,Z3595,Z6570,Z139⟩,⟨(R u24 Z1154 24),Z4567,(R (R Z7729 u64 64) u92 92),(R u24 Z1154 24)⟩,⟨Z1956,Z5228,Z1956,Z1956⟩,⟨(R Z2675 u120 120),Z5755,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z351 u103 103),Z3799,(R Z6807 u92 92),(R Z351 u103 103)⟩,⟨Z1406,Z4728,Z1406,Z1406⟩,⟨Z2157,Z5432,Z2157,Z2157⟩,⟨Z2965,(R (R Z5869 u56 56) u120 120),Z2965,Z2965⟩⟩,⟨⟨Z554,(R (R (R Z4035 u8 8) u56 56) u120 120),Z7091,Z554⟩,⟨(R u29 Z1554 29),(R Z4838 u8 8),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2322 109),Z5536,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3056,Z6086,Z3056,Z3056⟩⟩,⟨⟨Z934,(R Z4390 u103 103),(R Z7524 u108 108),Z934⟩,⟨(R Z1812 u103 103),Z5090,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2495 49),Z5652,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3314 u120 120),Z6386,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R Z6400 u64 64),(R u1 Z5 1)⟩,⟨Z979,(R (R Z4408 u56 56) u120 120),Z7533,Z979⟩,⟨Z1818,Z5096,Z1818,Z1818⟩,⟨(R u49 Z2500 49),(R (R Z5659 u56 56) u120 120),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3618,Z6580,(R u76 Z176 76)⟩,⟨Z1186,Z4580,Z7737,Z1186⟩,⟨Z1964,Z5235,Z1964,Z1964⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z5763 u103 103),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u80 Z384 80),Z3817,Z6813,(R u80 Z384 80)⟩,⟨(R Z1411 u92 92),(R Z4753 u8 8),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2179,(R (R Z5439 u56 56) u120 120),Z2179,Z2179⟩,⟨Z2975,Z5954,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z593 76),(R Z4044 u8 8),(R (R Z7127 u64 64) u92 92),(R u76 Z593 76)⟩,⟨(R u29 Z1565 29),(R Z4843 u8 8),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2328 109),Z5542,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3067,Z6095,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,Z6436,(R u65 Z27 65)⟩,⟨(R u20 Z998 20),Z4469,(R Z7556 u64 64),(R u20 Z998 20)⟩,⟨Z1834,Z5136,Z1834,Z1834⟩,⟨(R u113 Z2517 113),Z5699,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z255,Z3661,Z6616,Z255⟩,⟨(R u29 Z1260 29),(R Z4624 u103 103),(R Z7776 u108 108),(R u29 Z1260 29)⟩,⟨Z1990,Z5255,Z1990,Z1990⟩,⟨Z2768,(R Z5790 u103 103),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z452 65),Z3857,(R Z6847 u64 64),(R u65 Z452 65)⟩,⟨(R u29 Z1473 29),(R Z4772 u8 8),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2203,(R Z5465 u103 103),Z2203,Z2203⟩,⟨Z2994,Z5994,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z711 80),Z4180,Z7249,(R u80 Z711 80)⟩,⟨Z1606,(R Z4862 u8 8),Z1606,Z1606⟩,⟨(R u109 Z2361 109),Z5570,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6148,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,(R Z6518 u92 92),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z4520,(R Z7605 u108 108),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),(R (R (R Z5168 u56 56) u103 103) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2555 113),(R (R Z5721 u56 56) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,Z3716,Z6656,Z290⟩,⟨Z1328,Z4663,(R (R Z7831 u64 64) u108 108),Z1328⟩,⟨Z2074,Z5282,Z2074,Z2074⟩,⟨Z2807,(R Z5829 u103 103),Z2807,Z2807⟩⟩,⟨⟨(R u76 Z498 76),Z3886,Z6876,(R u76 Z498 76)⟩,⟨(R u93 Z1495 93),(R Z4806 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2243,Z5491,Z2243,Z2243⟩,⟨Z3021,Z6018,Z3021,Z3021⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4240 u56 56) u120 120),(R (R Z7352 u64 64) u92 92),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1733,(R (R Z4880 u8 8) u103 103),Z1733,Z1733⟩,⟨(R u109 Z2409 109),Z5599,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3209,Z6238,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,Z6548,(R u1 Z104 1)⟩,⟨Z1139,Z4549,(R Z7709 u92 92),Z1139⟩,⟨(R Z1920 u103 103),Z5211,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z5741,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3762,Z6722,(R Z321 u8 8)⟩,⟨Z1368,(R (R Z4711 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2136,Z5306,Z2136,Z2136⟩,⟨(R u113 Z2933 113),Z5852,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4012 u8 8),(R (R Z7021 u64 64) u108 108),(R Z536 u12 12)⟩,⟨(R u93 Z1527 93),(R Z4825 u8 8),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2303 45),(R (R Z5517 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3044,(R Z6058 u92 92),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4354 u56 56) u120 120),(R Z7512 u92 92),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R Z4902 u8 8),Z1765,Z1765⟩,⟨(R u80 Z2470 80),(R Z5627 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3294,Z6364,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3324,Z6412,(R u1 Z14 1)⟩,⟨(R Z984 u84 84),Z4427,Z7537,(R Z984 u84 84)⟩,⟨Z1822,Z5101,Z1822,Z1822⟩,⟨(R u49 Z2505 49),(R Z5664 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3633,Z6595,(R u76 Z185 76)⟩,⟨(R Z1196 u88 88),Z4587,Z7742,(R Z1196 u88 88)⟩,⟨Z1971,Z5241,Z1971,Z1971⟩,⟨(R u49 Z2694 49),(R Z5767 u103 103),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z392,Z3824,(R Z6830 u92 92),Z392⟩,⟨Z1417,(R Z4757 u8 8),Z1417,Z1417⟩,⟨(R Z2184 u108 108),(R (R Z5450 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2982,Z5962,Z2982,Z2982⟩⟩,⟨⟨Z618,Z4134,(R Z7145 u108 108),Z618⟩,⟨(R u29 Z1569 29),(R Z4848 u8 8),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2332 45),Z5549,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3078 u64 64),Z6114,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,(R Z6494 u92 92),(R u65 Z34 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z4491,Z7564,(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1839,Z5142,Z1839,Z1839⟩,⟨(R u49 Z2523 49),Z5707,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z3675,(R Z6630 u108 108),Z267⟩,⟨(R u93 Z1286 93),(R Z4640 u103 103),(R Z7786 u64 64),(R u93 Z1286 93)⟩,⟨Z1999,(R Z5260 u103 103),Z1999,Z1999⟩,⟨Z2778,(R (R Z5798 u56 56) u120 120),Z2778,Z2778⟩⟩,⟨⟨Z466,Z3868,Z6851,Z466⟩,⟨(R u29 Z1483 29),(R (R Z4776 u8 8) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2210,(R Z5473 u103 103),Z2210,Z2210⟩,⟨Z2998,Z6000,Z2998,Z2998⟩⟩,⟨⟨Z724,Z4196,Z7285,Z724⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z4866 u8 8),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u109 Z2365 109),Z5578,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6160,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R Z6526 u92 92),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z4528,(R Z7622 u64 64),(R u93 Z1083 93)⟩,⟨(R Z1869 u108 108),Z5176,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2575,(R Z5725 u103 103),Z2575,Z2575⟩⟩,⟨⟨Z294,Z3729,Z6667,Z294⟩,⟨Z1342,Z4676,Z1342,Z1342⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z5288 u56 56) u103 103) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R Z5834 u56 56) u103 103) u120 120),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z502,(R Z3980 u8 8),Z6918,Z502⟩,⟨(R u93 Z1499 93),(R Z4812 u8 8),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2248,Z5496,Z2248,Z2248⟩,⟨Z3029,Z6024,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4314,(R Z7376 u64 64),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1737,(R (R (R Z4885 u8 8) u56 56) u120 120),Z1737,Z1737⟩,⟨(R u109 Z2424 109),Z5603,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3235 u64 64),(R Z6250 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3559,Z6556,(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),(R Z4557 u103 103),(R (R Z7714 u92 92) u108 108),(R Z1143 u88 88)⟩,⟨Z1934,Z5216,Z1934,Z1934⟩,⟨(R u113 Z2617 113),(R (R Z5747 u56 56) u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z334,Z3767,Z6796,Z334⟩,⟨Z1380,(R (R Z4716 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2145,Z5310,Z2145,Z2145⟩,⟨Z2946,(R (R Z5858 u56 56) u120 120),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z542 76),(R Z4023 u8 8),Z7082,(R u76 Z542 76)⟩,⟨(R u93 Z1531 93),(R Z4829 u8 8),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),Z5526,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3048,Z6070,Z3048,Z3048⟩⟩,⟨⟨Z908,Z4365,(R Z7516 u92 92),Z908⟩,⟨Z1788,Z5061,Z1788,Z1788⟩,⟨(R u80 Z2481 80),Z5638,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3302,Z6368,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3333,Z6420,(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z990 20) 24),Z4447,Z7544,(R u24 (R u20 Z990 20) 24)⟩,⟨Z1826,(R Z5107 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2509 113),(R (R Z5676 u56 56) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,(R Z6600 u64 64),(R u1 Z206 1)⟩,⟨Z1200,Z4596,(R Z7750 u108 108),Z1200⟩,⟨Z1975,Z5245,Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R (R Z5775 u56 56) u120 120),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,Z3843,(R Z6834 u92 92),Z406⟩,⟨(R u20 Z1424 20),(R Z4761 u8 8),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2188 u108 108),(R Z5456 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2986,Z5976,Z2986,Z2986⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4156,Z7174,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),(R Z4852 u8 8),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2336 45),Z5558,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3089,(R Z6126 u92 92),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,(R Z6502 u92 92),(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R (R Z4499 u56 56) u120 120),(R Z7580 u92 92),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1848,Z5147,Z1848,Z1848⟩,⟨(R u49 Z2530 49),Z5711,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z281,Z3690,(R Z6640 u108 108),Z281⟩,⟨Z1304,(R Z4648 u103 103),(R Z7800 u108 108),Z1304⟩,⟨Z2031,Z5265,Z2031,Z2031⟩,⟨(R Z2782 u120 120),(R (R Z5807 u56 56) u120 120),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z481 u12 12),Z3878,Z6857,(R Z481 u12 12)⟩,⟨(R u93 Z1487 93),(R Z4781 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2232,Z5479,Z2232,Z2232⟩,⟨Z3006,(R Z6004 u108 108),Z3006,Z3006⟩⟩,⟨⟨Z750,Z4216,Z7311,Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4870 u8 8),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2384 45),(R (R Z5583 u56 56) u120 120),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3182 u64 64),(R Z6192 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3460,(R (R Z6532 u64 64) u92 92),Z88⟩,⟨(R u24 Z1099 24),(R (R Z4537 u56 56) u120 120),(R Z7688 u92 92),(R u24 Z1099 24)⟩,⟨(R u45 Z1879 45),(R (R Z5183 u56 56) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2587 49),(R Z5731 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z298,Z3735,Z6676,Z298⟩,⟨(R Z1355 u92 92),Z4684,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2084 45),(R (R Z5294 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2838 u103 103) u120 120),Z5841,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z510,(R Z3992 u8 8),Z6951,Z510⟩,⟨(R u29 Z1503 29),(R Z4816 u8 8),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2263,Z5502,Z2263,Z2263⟩,⟨Z3033,Z6030,Z3033,Z3033⟩⟩,⟨⟨(R u80 Z827 80),Z4331,Z7492,(R u80 Z827 80)⟩,⟨Z1753,(R (R (R Z4890 u8 8) u56 56) u120 120),Z1753,Z1753⟩,⟨Z2446,Z5607,Z2446,Z2446⟩,⟨Z3255,Z6260,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R Z6566 u64 64),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),Z4563,(R Z7724 u92 92),(R Z1147 u88 88)⟩,⟨Z1943,Z5223,Z1943,Z1943⟩,⟨(R Z2649 u56 56),Z5751,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z348 u103 103),Z3774,Z6801,(R Z348 u103 103)⟩,⟨Z1401,(R (R Z4720 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2152,(R Z5423 u103 103),Z2152,Z2152⟩,⟨Z2959,(R (R Z5863 u56 56) u120 120),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z546 76),(R Z4032 u8 8),Z7087,(R u76 Z546 76)⟩,⟨(R u93 Z1535 93),(R Z4835 u8 8),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2319 109),Z5533,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,Z6080,Z3052,Z3052⟩⟩,⟨⟨(R Z931 u84 84),Z4384,(R (R Z7521 u64 64) u92 92),(R Z931 u84 84)⟩,⟨Z1800,Z5070,Z1800,Z1800⟩,⟨(R u49 Z2492 49),(R (R Z5647 u56 56) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3311 u120 120),Z6380,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,Z6428,(R u65 Z23 65)⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R Z4456 u56 56) u120 120),(R Z7550 u108 108),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1830,Z5127,Z1830,Z1830⟩,⟨(R u113 Z2513 113),Z5690,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,Z6608,(R u65 Z232 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z4612,Z7761,(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1984,(R Z5250 u103 103),Z1984,Z1984⟩,⟨Z2751,(R (R Z5783 u56 56) u120 120),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z420 1),Z3852,Z6840,(R u1 Z420 1)⟩,⟨(R u29 Z1468 29),(R Z4767 u8 8),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2193,Z5461,Z2193,Z2193⟩,⟨Z2990,(R Z5988 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R Z693 u16 16),Z4172,Z7207,(R Z693 u16 16)⟩,⟨(R u93 Z1593 93),(R Z4858 u8 8),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6134,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3413,(R Z6510 u92 92),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z4508,(R Z7585 u92 92),(R u29 Z1044 29)⟩,⟨Z1856,Z5158,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z5716,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z286,Z3706,(R (R Z6650 u64 64) u108 108),Z286⟩,⟨Z1321,Z4656,Z7806,Z1321⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5273 u56 56) u120 120),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2786 u120 120),(R (R (R Z5819 u56 56) u103 103) u120 120),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u76 Z489 76),Z3882,(R Z6866 u108 108),(R u76 Z489 76)⟩,⟨(R u93 Z1491 93),(R Z4802 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2238 u108 108),(R Z5485 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3016,Z6010,Z3016,Z3016⟩⟩,⟨⟨Z776,Z4232,Z7317,Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4875 u8 8),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2395 45),Z5592,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3205,Z6212,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,Z6540,(R u1 Z100 1)⟩,⟨(R u24 Z1111 24),Z4543,(R Z7702 u92 92),(R u24 Z1111 24)⟩,⟨Z1894,(R (R Z5189 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u113 Z2603 113),Z5736,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z315,Z3758,Z6684,Z315⟩,⟨(R Z1359 u92 92),Z4692,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2116 109),(R (R Z5299 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2907 49),(R (R Z5847 u56 56) u120 120),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z530,(R Z4000 u8 8),(R Z6989 u92 92),Z530⟩,⟨(R u29 Z1507 29),(R Z4820 u8 8),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2268 u12 12),Z5506,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3038,Z6046,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4338 u103 103),Z7496,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1760,(R (R (R Z4898 u8 8) u56 56) u120 120),Z1760,Z1760⟩,⟨(R (R Z2459 u16 16) u64 64),Z5614,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3261,Z6350,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z141,Z3596,Z6572,Z141⟩,⟨(R u24 Z1155 24),Z4568,(R (R Z7731 u64 64) u92 92),(R u24 Z1155 24)⟩,⟨Z1957,Z5229,Z1957,Z1957⟩,⟨(R (R Z2676 u84 84) u120 120),(R (R Z5757 u56 56) u120 120),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z3810,Z6808,(R Z352 u103 103)⟩,⟨(R Z1407 u92 92),Z4729,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2158,Z5433,Z2158,Z2158⟩,⟨Z2967,(R (R Z5870 u56 56) u120 120),Z2967,Z2967⟩⟩,⟨⟨Z557,(R (R (R Z4036 u8 8) u56 56) u120 120),Z7092,Z557⟩,⟨(R u29 Z1555 29),(R Z4839 u8 8),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2323 109),(R (R Z5538 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3060,Z6088,Z3060,Z3060⟩⟩,⟨⟨Z936,(R Z4392 u103 103),Z7525,Z936⟩,⟨(R Z1813 u103 103),Z5091,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2496 49),Z5653,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3315 u120 120),Z6391,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3320,(R Z6406 u92 92),(R u1 Z7 1)⟩,⟨Z980,Z4412,Z7534,Z980⟩,⟨Z1819,(R (R Z5098 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2501 49),Z5660,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3619,Z6582,(R u76 Z178 76)⟩,⟨Z1187,Z4581,Z7738,Z1187⟩,⟨Z1966,Z5238,Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z386,Z3818,Z6815,Z386⟩,⟨Z1412,(R Z4754 u8 8),Z1412,Z1412⟩,⟨Z2180,Z5443,Z2180,Z2180⟩,⟨Z2976,Z5956,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4047 u8 8),Z7128,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1566 29),(R (R (R Z4845 u8 8) u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2329,(R Z5543 u103 103),Z2329,Z2329⟩,⟨Z3068,Z6096,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,Z6440,(R u65 Z28 65)⟩,⟨(R u20 Z999 20),Z4471,Z7559,(R u20 Z999 20)⟩,⟨Z1835,Z5137,Z1835,Z1835⟩,⟨(R u113 Z2518 113),Z5701,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z256,Z3665,Z6623,Z256⟩,⟨(R u29 Z1261 29),(R Z4628 u103 103),(R Z7778 u108 108),(R u29 Z1261 29)⟩,⟨Z1993,Z5256,Z1993,Z1993⟩,⟨Z2769,(R (R (R Z5792 u56 56) u103 103) u120 120),Z2769,Z2769⟩⟩,⟨⟨Z455,Z3860,Z6848,Z455⟩,⟨(R u29 Z1475 29),(R Z4773 u8 8),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2204,Z5467,Z2204,Z2204⟩,⟨Z2995,Z5995,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z712 80),Z4184,(R Z7258 u108 108),(R u80 Z712 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4863 u8 8),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2362 109),Z5572,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6150,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3430,(R Z6520 u92 92),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),(R Z4521 u103 103),(R Z7611 u64 64),(R u93 Z1076 93)⟩,⟨(R Z1866 u108 108),Z5172,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2556 113),Z5722,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,Z3719,Z6658,Z291⟩,⟨Z1329,Z4664,Z7835,Z1329⟩,⟨(R (R Z2077 u103 103) u120 120),Z5283,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2810 u56 56),(R Z5831 u103 103),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u76 Z499 76),Z3914,(R Z6877 u64 64),(R u76 Z499 76)⟩,⟨(R u93 Z1496 93),(R (R (R Z4809 u8 8) u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2244,Z5492,Z2244,Z2244⟩,⟨Z3023,Z6020,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z811 80),Z4244,Z7354,(R u80 Z811 80)⟩,⟨Z1734,(R (R Z4881 u8 8) u103 103),Z1734,Z1734⟩,⟨(R u109 Z2411 109),(R Z5600 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3211,Z6240,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,Z6550,(R u65 Z115 65)⟩,⟨Z1140,Z4551,(R Z7710 u92 92),Z1140⟩,⟨Z1924,Z5213,Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z5742,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3763,(R Z6757 u108 108),(R Z323 u8 8)⟩,⟨Z1369,(R (R Z4712 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2139,(R (R Z5307 u56 56) u120 120),Z2139,Z2139⟩,⟨(R u113 Z2934 113),(R (R Z5853 u56 56) u120 120),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z538,(R Z4015 u8 8),Z7029,Z538⟩,⟨(R u93 Z1528 93),(R Z4826 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2312 45),Z5521,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3045,Z6062,Z3045,Z3045⟩⟩,⟨⟨Z883,(R (R Z4356 u56 56) u120 120),(R Z7513 u92 92),Z883⟩,⟨Z1770,(R Z4903 u8 8),Z1770,Z1770⟩,⟨(R u80 Z2471 80),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3296,Z6365,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3325,Z6414,(R u1 Z15 1)⟩,⟨(R Z985 u84 84),Z4428,(R Z7538 u64 64),(R Z985 u84 84)⟩,⟨Z1823,Z5103,Z1823,Z1823⟩,⟨(R u113 Z2506 113),Z5666,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3635,Z6596,(R Z190 u84 84)⟩,⟨(R Z1197 u88 88),Z4588,Z7745,(R Z1197 u88 88)⟩,⟨Z1972,Z5242,Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z5768,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3825,(R Z6831 u92 92),(R u80 Z394 80)⟩,⟨(R u20 Z1418 20),(R Z4758 u8 8),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2185 u108 108),Z5451,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2983,Z5964,Z2983,Z2983⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4140,(R Z7151 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1580 93),(R Z4849 u8 8),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2333 45),(R Z5551 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3079,Z6115,Z3079,Z3079⟩⟩⟩,⟨⟨⟨Z35,Z3375,(R Z6496 u92 92),Z35⟩,⟨(R u20 Z1003 20),Z4492,(R Z7565 u64 64),(R u20 Z1003 20)⟩,⟨Z1844,(R (R Z5144 u56 56) u120 120),Z1844,Z1844⟩,⟨(R u49 Z2525 49),Z5708,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3680,(R Z6632 u108 108),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),(R Z4641 u103 103),Z7789,(R u93 Z1287 93)⟩,⟨Z2001,Z5261,Z2001,Z2001⟩,⟨Z2779,Z5799,Z2779,Z2779⟩⟩,⟨⟨Z476,Z3873,Z6853,Z476⟩,⟨(R u93 Z1484 93),(R Z4777 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2211,Z5474,Z2211,Z2211⟩,⟨Z2999,(R Z6001 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),Z4197,Z7307,(R Z746 u16 16)⟩,⟨Z1659,(R Z4867 u8 8),Z1659,Z1659⟩,⟨Z2381,Z5580,Z2381,Z2381⟩,⟨Z3158,Z6180,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3455,(R Z6528 u92 92),(R u65 Z70 65)⟩,⟨Z1095,Z4529,Z7625,Z1095⟩,⟨(R Z1870 u108 108),Z5177,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2576 49),(R Z5726 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z295,Z3730,Z6668,Z295⟩,⟨Z1343,(R (R Z4679 u56 56) u120 120),Z1343,Z1343⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5289 u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z2835 u120 120),(R Z5835 u103 103),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z503,(R Z3984 u8 8),Z6946,Z503⟩,⟨Z1500,(R Z4813 u8 8),Z1500,Z1500⟩,⟨Z2253,Z5497,Z2253,Z2253⟩,⟨Z3030,(R Z6026 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4316,Z7390,(R u80 (R u76 Z820 76) 80)⟩,⟨Z1749,(R Z4886 u8 8),Z1749,Z1749⟩,⟨(R Z2433 u103 103),(R (R Z5604 u56 56) u120 120),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3242,(R Z6252 u92 92),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,Z6560,(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),(R Z4559 u103 103),(R (R Z7715 u92 92) u108 108),(R Z1144 u88 88)⟩,⟨Z1936,(R (R Z5218 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2626,(R (R Z5748 u56 56) u120 120),Z2626,Z2626⟩⟩,⟨⟨Z340,Z3769,Z6798,Z340⟩,⟨Z1381,(R (R Z4717 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2146,Z5312,Z2146,Z2146⟩,⟨Z2952,(R (R Z5859 u56 56) u120 120),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z543 76),(R Z4024 u8 8),(R Z7084 u92 92),(R u76 Z543 76)⟩,⟨(R u93 Z1532 93),(R (R Z4830 u8 8) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2316 109),Z5527,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3049,(R Z6074 u108 108),Z3049,Z3049⟩⟩,⟨⟨Z926,Z4373,(R Z7517 u92 92),Z926⟩,⟨Z1789,Z5062,Z1789,Z1789⟩,⟨(R Z2482 u108 108),(R (R Z5639 u56 56) u120 120),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3303,(R Z6374 u108 108),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3335,(R Z6422 u108 108),(R u65 Z20 65)⟩,⟨(R u20 Z991 20),Z4448,(R Z7545 u64 64),(R u20 Z991 20)⟩,⟨Z1827,Z5108,Z1827,Z1827⟩,⟨(R u113 Z2510 113),(R Z5682 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3642,(R Z6602 u108 108),(R u1 Z207 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z4600,(R Z7752 u108 108),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1976,Z5246,Z1976,Z1976⟩,⟨Z2731,Z5776,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),Z3845,(R Z6836 u92 92),(R u1 Z408 1)⟩,⟨Z1426,(R (R (R Z4764 u8 8) u56 56) u120 120),Z1426,Z1426⟩,⟨Z2189,Z5457,Z2189,Z2189⟩,⟨Z2987,Z5978,Z2987,Z2987⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4160 u103 103),Z7202,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2337 45),(R Z5559 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3099 u108 108),(R Z6128 u92 92),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R Z6504 u92 92),(R u1 Z40 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R (R Z4500 u56 56) u120 120),(R (R Z7581 u92 92) u108 108),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1850,Z5148,Z1850,Z1850⟩,⟨(R u49 Z2532 49),(R (R Z5713 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z282,Z3691,(R Z6643 u108 108),Z282⟩,⟨Z1307,Z4650,(R Z7801 u108 108),Z1307⟩,⟨Z2032,Z5266,Z2032,Z2032⟩,⟨(R Z2783 u120 120),(R (R Z5811 u56 56) u120 120),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z483 u12 12),Z3879,(R Z6862 u64 64),(R Z483 u12 12)⟩,⟨(R u93 Z1488 93),(R Z4782 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2235,Z5480,Z2235,Z2235⟩,⟨Z3009,Z6006,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z755 80),Z4220,Z7312,(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z4872 u8 8) u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2385 45),Z5584,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3195,Z6196,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,Z6534,(R u1 Z90 1)⟩,⟨Z1105,(R (R Z4538 u56 56) u120 120),(R (R Z7690 u92 92) u108 108),Z1105⟩,⟨(R u45 Z1880 45),Z5186,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2589 49),Z5732,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z299,Z3739,Z6678,Z299⟩,⟨(R Z1356 u92 92),Z4687,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2107,Z5295,Z2107,Z2107⟩,⟨Z2893,Z5842,Z2893,Z2893⟩⟩,⟨⟨Z512,(R Z3994 u8 8),(R Z6952 u108 108),Z512⟩,⟨(R u29 Z1504 29),(R Z4817 u8 8),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2264 u12 12),(R (R Z5503 u56 56) u120 120),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3034,Z6032,Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4333,Z7493,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R Z4891 u8 8),Z1755,Z1755⟩,⟨(R Z2456 u64 64),Z5608,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3258,Z6272,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R Z6567 u64 64),(R u65 Z129 65)⟩,⟨Z1148,Z4564,(R Z7725 u92 92),Z1148⟩,⟨Z1945,Z5224,Z1945,Z1945⟩,⟨Z2662,Z5752,Z2662,Z2662⟩⟩,⟨⟨(R Z349 u103 103),Z3794,Z6803,(R Z349 u103 103)⟩,⟨Z1402,Z4724,Z1402,Z1402⟩,⟨Z2153,(R (R Z5427 u56 56) u120 120),Z2153,Z2153⟩,⟨Z2962,(R (R Z5864 u56 56) u120 120),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z547 76),(R (R (R Z4033 u8 8) u56 56) u120 120),(R Z7088 u108 108),(R u76 Z547 76)⟩,⟨(R u93 Z1536 93),(R Z4836 u8 8),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2320 109),(R Z5534 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,Z6082,Z3054,Z3054⟩⟩,⟨⟨(R Z932 u84 84),Z4386,Z7522,(R Z932 u84 84)⟩,⟨Z1801,Z5071,Z1801,Z1801⟩,⟨(R u49 Z2493 49),(R (R Z5648 u56 56) u120 120),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3312 u120 120),Z6382,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z6430,(R u65 Z24 65)⟩,⟨(R u24 (R u20 Z995 20) 24),Z4461,(R (R Z7551 u64 64) u108 108),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1831,Z5131,Z1831,Z1831⟩,⟨(R u113 Z2514 113),Z5691,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,Z6610,(R u65 Z233 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z4615,(R Z7769 u108 108),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z1986,Z5251,Z1986,Z1986⟩,⟨Z2752,(R (R Z5784 u56 56) u120 120),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R Z6841 u108 108),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),(R Z4769 u8 8),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2197,Z5462,Z2197,Z2197⟩,⟨Z2991,Z5990,Z2991,Z2991⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4174 u56 56) u120 120),(R Z7208 u108 108),(R Z694 u16 16)⟩,⟨(R u93 Z1594 93),(R Z4859 u8 8),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2357 109),Z5566,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6136,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R Z6512 u92 92),(R u65 Z62 65)⟩,⟨(R u29 Z1050 29),Z4511,(R Z7586 u92 92),(R u29 Z1050 29)⟩,⟨Z1857,(R (R Z5161 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2552 113),(R Z5717 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z287,Z3708,(R (R Z6651 u64 64) u108 108),Z287⟩,⟨Z1322,(R (R Z4657 u56 56) u120 120),Z7810,Z1322⟩,⟨Z2067,Z5274,Z2067,Z2067⟩,⟨Z2787,(R Z5823 u103 103),Z2787,Z2787⟩⟩,⟨⟨Z495,Z3883,(R Z6867 u108 108),Z495⟩,⟨(R u93 Z1492 93),(R Z4803 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2239 u108 108),(R Z5487 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3017,Z6012,Z3017,Z3017⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4236,Z7318,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4876 u8 8) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2396 45),Z5593,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3206,Z6214,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3467,(R Z6542 u108 108),(R u1 Z101 1)⟩,⟨Z1127,Z4545,(R (R Z7704 u64 64) u92 92),Z1127⟩,⟨(R u109 Z1905 109),Z5190,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),Z5737,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z317,Z3759,Z6692,Z317⟩,⟨Z1360,(R (R Z4694 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z5300,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),(R (R Z5848 u56 56) u120 120),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,(R Z4001 u8 8),(R (R Z6991 u64 64) u92 92),Z531⟩,⟨(R u29 Z1508 29),(R (R (R Z4822 u8 8) u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2297 45),Z5507,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3041,Z6048,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4340 u103 103),Z7498,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,(R (R (R Z4899 u8 8) u56 56) u120 120),Z1761,Z1761⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5621 u56 56) u120 120),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3263,(R Z6358 u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3613,(R Z6574 u108 108),(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 Z1158 24),(R (R Z4573 u56 56) u120 120),Z7733,(R u24 Z1158 24)⟩,⟨Z1960,Z5230,Z1960,Z1960⟩,⟨(R (R Z2677 u84 84) u120 120),Z5760,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z380,Z3811,Z6810,Z380⟩,⟨(R Z1408 u92 92),Z4731,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2159,Z5434,Z2159,Z2159⟩,⟨Z2968,(R (R Z5871 u56 56) u120 120),Z2968,Z2968⟩⟩,⟨⟨Z558,(R Z4039 u8 8),Z7093,Z558⟩,⟨(R u29 Z1556 29),(R Z4840 u8 8),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2324 109),Z5539,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3061,Z6090,Z3061,Z3061⟩⟩,⟨⟨(R u20 Z941 20),Z4401,(R Z7530 u64 64),(R u20 Z941 20)⟩,⟨(R Z1814 u103 103),Z5093,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2497 49),(R Z5655 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3316 u120 120),Z6392,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39424 ok39424)
