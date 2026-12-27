import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s38162 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926084087873) (lf 135253084520516) (lf 57349)) (node (lf 85837127663780156267462668) (lf 7084261376612771282968) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 116560312827956) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 882795697320525860) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3211559) (lf 8560226106682844512324) (lf 11476770955)) (node (lf 7181017131) (lf 7379409283991684235292) (lf 7181017131) (lf 7181017131)) (node (lf 127008023060679) (lf 116561655005256) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 1098987171132375110) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898509) (lf 3408225) (lf 44531361898509) (lf 44531361898509)) (node (lf 11216124835161333678096) (lf 7527082316872943042590) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130306960629957) (lf 108862053597192) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 936856480001851400) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230220957885309060) (lf 85771570872336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968320663) (lf 9371864818334892130348) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 747682760227078164) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724904574675183108148) (lf 114359142055956) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 135255768875116) (lf 2483101701)) (node (lf 999903581552459926) (lf 7822203197156533583896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 8855337975369133785142) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976450695248) (lf 1071947981182058534) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 81000833945388945089052676) (lf 3424565) (lf 9076870055333542608976) (lf 81000833945388945089052676)) (node (lf 90673421184014633310388236) (lf 95667980976156) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 4899528713) (lf 117661435084876) (lf 4899528713) (lf 4899528713)) (node (lf 13282160193960349040712) (lf 1108013062084804712) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 114358941237388) (lf 3244397) (lf 114358941237388) (lf 114358941237388)) (node (lf 64325255864357) (lf 109961766567966) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192777) (lf 1130493675819008012) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 81373255860236) (lf 1974385) (lf 1974385))) (node (node (lf 118208171548823) (lf 7084333429808762830864) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 100067235512366) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 738675561106538518) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783959) (lf 130851950936086) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1105927) (lf 3244301) (lf 1071964470836232240) (lf 1105927)) (node (lf 99517413499013) (lf 7379562404179991855128) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664571351088) (lf 9372026953419035902006) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1990885) (lf 138005084799024) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835717) (lf 3473729) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189316623) (lf 109961632350236) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044949476249747652) (lf 131955757547606) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1974505) (lf 81367081844744) (lf 1974505) (lf 1974505))) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 139648580960286) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353681) (lf 1130534357749841932) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084153393) (lf 1152998479011119116) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7896026205551422750854) (lf 7527136352371890192400) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515673) (lf 112161863598126) (lf 1515673) (lf 1515673)) (node (lf 761931) (lf 16845668388) (lf 761931) (lf 761931)) (node (lf 16577798329) (lf 9445669796933746163734) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13356032135) (lf 3440925) (lf 1153051255569743920) (lf 13356032135)) (node (lf 100617059360903) (lf 8855355973274968883224) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 139650862661696) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 1044942876092203076) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365067) (lf 3457357) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664260774) (lf 117658213859356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162573) (lf 131956428636256) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 15570108424) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136283283) (lf 7526956208386795044880) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633258007) (lf 7822239236948668891180) (lf 65424633258007) (lf 65424633258007)) (node (lf 5704933445) (lf 1130511268139532302) (lf 5704933445) (lf 5704933445)) (node (lf 1085498367919587536) (lf 114358739402766) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 101165338640532) (lf 131951059927056) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466523) (lf 100067638165556) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 16846225512) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186634747998) (lf 15570108464) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 155659) (lf 141304358904033) (lf 135253218738246) (lf 155659)) (node (lf 990878240020267148) (lf 8855148807692109463576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1062939682415673380) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624500363) (lf 3375405) (lf 9445804930211334963268) (lf 13624500363)) (node (lf 11745452171) (lf 6420241642551826022428) (lf 11745452171) (lf 11745452171)) (node (lf 126457260597382) (lf 1638472) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040927463) (lf 1153030366660919366) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175837705) (lf 3539297) (lf 26939175837705) (lf 26939175837705)) (node (lf 7717953587) (lf 9371756724247253647390) (lf 7717953587) (lf 7717953587)) (node (lf 8117504253868195217548) (lf 130852286480392) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 1153029265336860680) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238650343447) (lf 7526983229984559317008) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 139649520484396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986667591) (lf 882790749048438804) (lf 7986667591) (lf 7986667591)) (node (lf 16443547829) (lf 7674674278363839266836) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 135256305746036) (lf 4630618117)) (node (lf 29140078338053) (lf 7379508360984463310872) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292319) (lf 8855355989767643299894) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095056) (lf 138001057775664) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112709673787531) (lf 3506487) (lf 9445795942803289505896) (lf 112709673787531)) (node (lf 103915460010125) (lf 98966515908636) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120437257) (lf 8855392030659290234956) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621357445551800392) (lf 1130537662861443182) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1204243) (lf 3342703) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 9371864810638310735902) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716465226405969936) (lf 828747552983023628) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856946225) (lf 101164465455116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985488019) (lf 8855220860888101011472) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639129) (lf 105564793733166) (lf 12416639129) (lf 12416639129)) (node (lf 5839167561) (lf 882790749182656534) (lf 5839167561) (lf 5839167561)) (node (lf 16577650871) (lf 747680004737122326) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764803079) (lf 3326223) (lf 1062958370958917680) (lf 4764803079)) (node (lf 1026919682631049348) (lf 7896071238244798824472) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 140750441922748) (lf 8855337980866691924032) (lf 140750441922748) (lf 140750441922748)) (node (lf 133056612319460) (lf 1130511270958104632) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 7527046280383705464964) (lf 3178821) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049810447) (lf 112160655638556) (lf 61026049810447) (lf 61026049810447)) (node (lf 127557309112518) (lf 1835104) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040960235) (lf 891795194289242120) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 95669054717996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1080987069898653840) (lf 1130538755796418572) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 111225898279995991730552880) (lf 9445831921022773657612) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1677910037) (lf 109960827043856) (lf 1677910037) (lf 1677910037)) (node (lf 516139) (lf 131953073193006) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 1269808) (lf 1810643) (lf 1810643)) (node (lf 17248886969) (lf 11006246948) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 13745036271621) (lf 3408159) (lf 8560181064089500958776) (lf 13745036271621)) (node (lf 15637733541) (lf 117657945423896) (lf 15637733541) (lf 15637733541)) (node (lf 125908377247941) (lf 116561118134336) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1098986071620747332) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938927759) (lf 3244369) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 6641602572536254922782) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 107762542403652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 17180917768) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516071190661) (lf 8855121781696298680336) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104703966975552176150) (lf 105564659515436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 1044920335231418382) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 140747018862606) (lf 1990771) (lf 1990771))) (node (node (lf 237595) (lf 131951059927056) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 105565196386356) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 16846323828) (lf 6510321741) (lf 6510321741)) (node (lf 141304358953199) (lf 16509747248) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1204357) (lf 1157564758318907584) (lf 130855843250256) (lf 1204357)) (node (lf 1302559) (lf 7527046284777389129752) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 139650057355316) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 1107975678689460260) (lf 17114603743) (lf 17114603743))) (node (node (lf 42333143932939) (lf 3359023) (lf 9445777909713082318918) (lf 42333143932939)) (node (lf 1417261) (lf 7379472334386467536924) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 8855401035659521736776) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 1071971070926241872) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035244958226898321416) (lf 3342691) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12282388627) (lf 100066161770526) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 138005219033096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485231) (lf 1153030364848504840) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47830836371475) (lf 6420241635954756255760) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558581) (lf 131952938975276) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164807) (lf 936833944576983060) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 91269531746326) (lf 2023543) (lf 2023543)))) (node (node (node (lf 78582687194285503361908741) (lf 3211529) (lf 828753594659766310) (lf 78582687194285503361908741)) (node (lf 1315106069726666756) (lf 7084369463003828371480) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 17114325151) (lf 131953610063926) (lf 17114325151) (lf 17114325151)) (node (lf 140752589652176) (lf 138001997414448) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 86321394720901) (lf 3359035) (lf 86321394720901) (lf 86321394720901)) (node (lf 846771849111306380) (lf 7379517370382741323804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7047094345) (lf 117661435084876) (lf 7047094345) (lf 7047094345)) (node (lf 15638257865) (lf 1153059509289091182) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013707411) (lf 3195253) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 1294366) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178579145) (lf 891797947766325260) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202545) (lf 129751768203276) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 118208171532423) (lf 98965710602256) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 7527172397661583638574) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839069209) (lf 936833944711200790) (lf 5839069209) (lf 5839069209)) (node (lf 140204310323415) (lf 1062931982679670806) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2617434119) (lf 3490067) (lf 1062963868517138480) (lf 2617434119)) (node (lf 1324114368627269638) (lf 9371810764144247308312) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 46734412161093) (lf 7822338327135587500096) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1071957876786708536) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3342661) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 117658213859356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 8855401042256591503444) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1153003976569045000) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801122309) (lf 5756068777307456864272) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424645268) (lf 98967589650476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 698140415144149006) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107217) (lf 7231799294908138962958) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759285257) (lf 9371846788543219826704) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 117659421818926) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 16845832248) (lf 1827027) (lf 1827027)) (node (lf 135256306679992) (lf 11140464678) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 9740205138888510980100) (lf 3522847) (lf 9076734934150581715000) (lf 9740205138888510980100)) (node (lf 127555698213028) (lf 116558433779736) (lf 127555698213028) (lf 127555698213028)) (node (lf 1026932878649892996) (lf 123158187999296) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15369543845) (lf 1153029267149291588) (lf 15369543845) (lf 15369543845))) (node (node (lf 711647915559436422) (lf 3277145) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416622097) (lf 8855211861385427648542) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886871749) (lf 1269768) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152620) (lf 107756703318024) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108525670533) (lf 6346382602065745772560) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 109962706092076) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 1107970730014720014) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662547) (lf 9076689875064563744782) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286299) (lf 6715317487938654404632) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 7896107282434980642868) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 16846340214) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106302) (lf 114361557975096) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 80273610948740) (lf 3219847) (lf 129757942218856) (lf 80273610948740)) (node (lf 105014031999119) (lf 94568200896536) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 105565330604086) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 882796796832153638) (lf 17114587295) (lf 17114587295))) (node (node (lf 24740957888517) (lf 3211569) (lf 8781695128555888640080) (lf 24740957888517)) (node (lf 59926672416805) (lf 94568469331996) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416071) (lf 131954818023496) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 1130538760359821392) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605734408) (lf 3260777) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 698140415009931276) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080995317913796782) (lf 1071984262045827080) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615582834835) (lf 94567664025616) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405154423445291032) (lf 7822230230848925761582) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804653068439) (lf 1130538756333289492) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783987) (lf 108861718052886) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 1107986671322202160) (lf 11074183301)) (node (lf 15369347237) (lf 7896026202248525037592) (lf 15369347237) (lf 15369347237)) (node (lf 96718788228421268288241712) (lf 9371900852629469298742) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942183) (lf 138004547862576) (lf 942183) (lf 942183))) (node (node (lf 112710479126669) (lf 3350935) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 105563585773596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 117661971955796) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145189) (lf 1107962482066030600) (lf 16175145189) (lf 16175145189))) (node (node (lf 14161436819) (lf 3342711) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447589) (lf 117658348077086) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579089) (lf 1044920335097200652) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695729) (lf 140746884644876) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7895918115861830975622) (lf 7527091316375616405520) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 9371846805035894243374) (lf 12416622745) (lf 12416622745)) (node (lf 6510157849) (lf 1098963531296833558) (lf 6510157849) (lf 6510157849)) (node (lf 16577896681) (lf 7674674279463350894614) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 11208351879) (lf 3277079) (lf 1062977062656868400) (lf 11208351879)) (node (lf 15503581351) (lf 8265042148516679974936) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910847266820) (lf 116561118134336) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7852564549) (lf 1153022670079524920) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750411) (lf 3260743) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015105872015) (lf 7896161312436369653788) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 139652204838996) (lf 1679437) (lf 1679437)) (node (lf 62129722662957) (lf 12348489736) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516071190675) (lf 6641512492847125954576) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930791) (lf 9371756731943835041836) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 85221681004558) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 9076473702282449567758) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094462613) (lf 9371864802941729341456) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 139649654702126) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 16845946950) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 12348489776) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1138699) (lf 3260709) (lf 7674737355146901635140) (lf 1138699)) (node (lf 15570763940) (lf 131951596797976) (lf 15570763940) (lf 15570763940)) (node (lf 1468229559387750471) (lf 112163608428616) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7047274567) (lf 1044943975603830854) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 3490139) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62126769446957) (lf 8855220868584682405918) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323589) (lf 91269867290632) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994217999302828) (lf 891813885987192840) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7822122132367603810436) (lf 7084252365015470014480) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 112161729380396) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 10403086356) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16309182643) (lf 91269397528596) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286173) (lf 7895909108658213191704) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 112162266251316) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 90170355744804) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 108864805060676) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 90117) (lf 17249067249) (lf 140750642741316) (lf 90117)) (node (lf 103914386137229) (lf 7526983234382605828120) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 117659824472116) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 891802896575283236) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624254603) (lf 3227943) (lf 8707908145663846449220) (lf 13624254603)) (node (lf 11745468587) (lf 7526983236581629083676) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 117661166649416) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 1130537660177088582) (lf 7986798663) (lf 7986798663))) (node (node (lf 26939175854089) (lf 3473761) (lf 26939175854089) (lf 26939175854089)) (node (lf 11216124835161333661712) (lf 98966650126366) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 121509793800333) (lf 138001997414408) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 1044942872669356040) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1237015) (lf 9371648630159615164432) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 116559775957036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 85222083657748) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 127553281785876) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630585349) (lf 3326211) (lf 140753327095916) (lf 4630585349)) (node (lf 999903581552459918) (lf 95667712540696) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 109963377180726) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490641) (lf 1098969578946330662) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000834017446539126980612) (lf 3359031) (lf 9445804936808404729936) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 8855220867485170778140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 131955086458956) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621357445551800420) (lf 1130534364192292972) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 114358941237388) (lf 3309933) (lf 114358941237388) (lf 114358941237388)) (node (lf 64325255864341) (lf 112160789856286) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 747682759690207244) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 9445408582657800060940) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615582834823) (lf 7379481334988652527632) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 8855256906177794457646) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 1130493676490096662) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783927) (lf 134150485868566) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1006706695) (lf 3293453) (lf 1153029265336860720) (lf 1006706695)) (node (lf 125906229502117) (lf 7527136356769936703512) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304824) (lf 139650191573046) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 135250333057072) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3506497) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026184060967) (lf 7822320292945868685340) (lf 61026184060967) (lf 61026184060967)) (node (lf 114362699792580) (lf 1753174) (lf 114362699792580) (lf 114362699792580)) (node (lf 16175145161) (lf 1153002877057400840) (lf 16175145161) (lf 16175145161))) (node (node (lf 46731190509587) (lf 3359103) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460757) (lf 6641611587432091074604) (lf 134702859460757) (lf 134702859460757)) (node (lf 1080987069898653896) (lf 1098963530625744908) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129454063665) (lf 7674674273965792755724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 105562780467216) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 116559910174766) (lf 516157) (lf 516157)) (node (lf 778315) (lf 11141341222) (lf 778315) (lf 778315)) (node (lf 17248985321) (lf 8707908120375079010326) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 891803995751956615) (lf 3473693) (lf 1099009158747635760) (lf 891803995751956615)) (node (lf 127005875364007) (lf 112160387203096) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 7896161332227578953792) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1130533261996294212) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387275) (lf 3539277) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071952929991475342) (lf 131951865233436) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551661581) (lf 139653010145376) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 15838576648) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321931657349) (lf 83572547584016) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 100067101294636) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852433477) (lf 891797947900542990) (lf 7852433477) (lf 7852433477)) (node (lf 1153054011731837136) (lf 129751902421006) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12349284502) (lf 1179664) (lf 12349284502) (lf 12349284502)) (node (lf 2056371) (lf 9371765743541136310324) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 15838961772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186634616894) (lf 15838576688) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1161938600137375748) (lf 17248952545) (lf 140750776959046) (lf 1161938600137375748)) (node (lf 990895282651873428) (lf 86871619387416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592311) (lf 116560312827956) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1130533259848810532) (lf 6376054815) (lf 6376054815))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 9445669823322025230406) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 6641602571436743295004) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789254) (lf 139651399532616) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577798375) (lf 1153059506604736582) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361882121) (lf 3162467) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282405043) (lf 7379517371482252951582) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 134150821412872) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735783) (lf 936857579513495560) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47830836387863) (lf 86871082516496) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 116559775957036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839052823) (lf 1130511268542185492) (lf 5839052823) (lf 5839052823)) (node (lf 16443416757) (lf 8560181044298291658772) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 140753998184566) (lf 2483200005)) (node (lf 55528894341157) (lf 98966247473176) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325175) (lf 112162400469046) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668572) (lf 107762541953072) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 95118293049483) (lf 3178809) (lf 9445804950002544263272) (lf 95118293049483)) (node (lf 130304812884133) (lf 8855247889082935050268) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028805) (lf 116561923440716) (lf 7047028805) (lf 7047028805)) (node (lf 1621357445551784008) (lf 1108016360619688046) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1543675923) (lf 3375473) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 116558836432926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716473473078722576) (lf 1130504670935449612) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 70926084202601) (lf 107761535320076) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118208171532435) (lf 95667175669776) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515703) (lf 8855301942174068244526) (lf 1515703) (lf 1515703)) (node (lf 5839167513) (lf 1130511268676403222) (lf 5839167513) (lf 5839167513)) (node (lf 140204310421719) (lf 828744798566744086) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1543626759) (lf 3408145) (lf 1071965570347876400) (lf 1543626759)) (node (lf 1368103) (lf 8265006119719660945432) (lf 1368103) (lf 1368103)) (node (lf 140750441922744) (lf 109964048269376) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 891813891691561016) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980976582794) (lf 3195205) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34637770711055) (lf 8855355975473992138780) (lf 34637770711055) (lf 34637770711055)) (node (lf 127557309112516) (lf 1966192) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906726091) (lf 936831191234035720) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004465157) (lf 3473791) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 6715425585324827770924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080987069898621072) (lf 1153006726154289164) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 111225898279994892218925104) (lf 5534689832924518449166) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 31337759301641) (lf 7896107262643771342864) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558540946620442) (lf 1425454) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 1007664) (lf 1810635) (lf 1810635)) (node (lf 140753999134952) (lf 114360215797796) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 40133852274697) (lf 3440927) (lf 8560226100085774745656) (lf 40133852274697)) (node (lf 15637880999) (lf 131951596797976) (lf 15637880999) (lf 15637880999)) (node (lf 117111747289221) (lf 8265105220901695832128) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1130537660042870852) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 3195219) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416622125) (lf 7084324430306089467934) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 85221546491912) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 1153011673150554120) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235077) (lf 83572547584016) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 8855301941074556616748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319301) (lf 1071941932995690510) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 936826793187737614) (lf 7986913395) (lf 7986913395))) (node (node (lf 253979) (lf 139647641436176) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 7527172400960118521908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321693) (lf 16509747227) (lf 6510321693) (lf 6510321693)) (node (lf 141304358887647) (lf 17180917808) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 134154378182736) (lf 1138823)) (node (lf 10551960965571011592206) (lf 94568200896536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 7527136373262611120182) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 1130538757407031332) (lf 15101321375) (lf 15101321375))) (node (node (lf 24740957921293) (lf 3408175) (lf 8781713137456840015942) (lf 24740957921293)) (node (lf 26941055131685) (lf 7527046286976412385308) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528773) (lf 117661166649416) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 1130534362313244752) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389073414974177288) (lf 3178857) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16308953267) (lf 9371765731446508404766) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 140747891277832) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1044949469739221000) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 7084324422609508073488) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 9372026947921477763116) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 1044920335634071572) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260727) (lf 10066722838) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 1107976775717486630) (lf 10000375941)) (node (lf 1315106070263537668) (lf 7379517368183718068248) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1581121) (lf 1490998) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 114359611818032) (lf 843877) (lf 843877))) (node (node (lf 95117487743109) (lf 3391803) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674276) (lf 100066027552796) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436416009) (lf 131955086458956) (lf 5436416009) (lf 5436416009)) (node (lf 1908967) (lf 1108019659154571380) (lf 1908967) (lf 1908967))) (node (node (lf 14161191059) (lf 3277173) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 139648580960286) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 1130512367516958732) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856716849) (lf 130851279847436) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782210711) (lf 7822230214356251344912) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 109962840309806) (lf 12953526453) (lf 12953526453)) (node (lf 6510256201) (lf 1044920335768289302) (lf 6510256201) (lf 6510256201)) (node (lf 140204310192311) (lf 1071939182068629526) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4764917767) (lf 3178773) (lf 1071971067906097200) (lf 4764917767)) (node (lf 1324114369164140550) (lf 7527172385566955733016) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 55530505150469) (lf 8855355995265201438784) (lf 55530505150469) (lf 55530505150469)) (node (lf 7047258149) (lf 1130537659237564472) (lf 7047258149) (lf 7047258149))) (node (node (lf 17043571204107) (lf 3162439) (lf 17043571204107) (lf 17043571204107)) (node (lf 91277957943850287122169870) (lf 131951865233436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 117661971955796) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 11006148616) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980732527781374738436) (lf 5829855753602429288464) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 7822230229749414133804) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 10403037198) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074449) (lf 7305586271203111387150) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677893641) (lf 112159850332176) (lf 1677893641) (lf 1677893641)) (node (lf 1548443) (lf 123156980039726) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 13154607172) (lf 1827019) (lf 1827019)) (node (lf 140753999036600) (lf 114360350015526) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 9740205143286557491204) (lf 3178789) (lf 8707908139066776682552) (lf 9740205143286557491204)) (node (lf 15570616484) (lf 8855401009271242670104) (lf 15570616484) (lf 15570616484)) (node (lf 1026937276696404100) (lf 131954281152576) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892455) (lf 1153059506470518852) (lf 1892455) (lf 1892455))) (node (node (lf 783705509597364358) (lf 3293529) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62126769446959) (lf 94568603549726) (lf 62126769446959) (lf 62126769446959)) (node (lf 112713566560397) (lf 2056200) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 108856349163528) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136348821) (lf 6420169578360718196752) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091735) (lf 7822320301741961707564) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 1130538755930636302) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 82473304375316) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302683) (lf 7379400274593406222360) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 8855337974269622157364) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 17181139072) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099733975230) (lf 130854232637496) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1089541) (lf 3227907) (lf 130857453863016) (lf 1089541)) (node (lf 122606218043535) (lf 9371720692151699734552) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 9371810780636921724982) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465621446814) (lf 891803996086911014) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 42333143932933) (lf 3244337) (lf 9445777915210640457808) (lf 42333143932933)) (node (lf 59926672416781) (lf 9371720694350722990108) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 9372026963314640552008) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 1153035864219058256) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 3309929) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579221) (lf 7527172388865490616350) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192781) (lf 10403020812) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374702) (lf 1153049056546455560) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118207768879251) (lf 8855211853688846254096) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405158271937314840) (lf 98967723868206) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 135804116066455) (lf 1153006726691160084) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 114359276273686) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221666949) (lf 3522827) (lf 891820483057057840) (lf 13221666949)) (node (lf 12148056197) (lf 8855256894083166552088) (lf 12148056197) (lf 12148056197)) (node (lf 11806492703664705601592) (lf 8855401025763917086774) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1594336947366314084) (lf 130852286480432) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 112711552868493) (lf 3375425) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062952877763625100) (lf 7822284264148849655836) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147973) (lf 131955623329876) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 9529573384) (lf 15638241481) (lf 15638241481))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 9371909846634584522782) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 1062934733606715404) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186161) (lf 9445471633052583362572) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7896026205551489900690) (lf 100065222246416) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526425) (lf 112161863598126) (lf 12953526425) (lf 12953526425)) (node (lf 1549285556453179416) (lf 1130538756467507222) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 16577896633) (lf 8707745990788493377558) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13355835527) (lf 3326231) (lf 1071984262045827120) (lf 13355835527)) (node (lf 12282290311) (lf 109961363914776) (lf 12282290311) (lf 12282290311)) (node (lf 11953940565911115702276) (lf 117660629778496) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852564517) (lf 891820488761327684) (lf 7852564517) (lf 7852564517))) (node (node (lf 81604190059559036492267526) (lf 3293511) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458746023) (lf 8855392004271011168284) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388921869) (lf 131955757547606) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722466349) (lf 13153894408) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108257235091) (lf 6715299469142098378768) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 7084369473998944649260) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 828747553117241358) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347153) (lf 9445408583757311688718) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101165338640532) (lf 116557896908816) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564827) (lf 7379517383576880857140) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 13959913552) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 13153894448) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1006739467) (lf 3309861) (lf 8707755023276515573828) (lf 1006739467)) (node (lf 1400875) (lf 9372026936926361485336) (lf 1400875) (lf 1400875)) (node (lf 1468220762355195910) (lf 8855355999663247949896) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7047274535) (lf 1130533262130511942) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 3539291) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 95668115193886) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724033677) (lf 101165472088072) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 936849882931986440) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309074) (lf 85771570872336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 7822338316140471222316) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 16845537300) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056519836713138) (lf 9932505108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164980977407000588) (lf 85772107743256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559221) (lf 8855355988668131672116) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 137999715532836) (lf 14832803997) (lf 14832803997)) (node (lf 70927023743073) (lf 114362363281476) (lf 70927023743073) (lf 70927023743073)))))) (node (node (node (node (node (lf 90119) (lf 17249067233) (lf 114362497499206) (lf 90119)) (node (lf 121508719730829) (lf 86871619387416) (lf 121508719730829) (lf 121508719730829)) (node (lf 12684992669) (lf 131953475846196) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 1130512369127571492) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476787339) (lf 3309863) (lf 8781695121958818873412) (lf 11476787339)) (node (lf 11611234443) (lf 86871887822876) (lf 11611234443) (lf 11611234443)) (node (lf 126458200129735) (lf 123158724870216) (lf 126458200129735) (lf 126458200129735)) (node (lf 7986798631) (lf 1107994370387132486) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361898505) (lf 3490145) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421747) (lf 8855247890182446678046) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 114359611817992) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995246) (lf 1062957271447273480) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 17044108140563) (lf 6346391609265000529936) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925158) (lf 131952938975276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151175) (lf 137998641790996) (lf 5839151175) (lf 5839151175)) (node (lf 16443662517) (lf 129752305074196) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 135255903092846) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 9371729699350954491928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 112162400469046) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474257) (lf 1107976778201088038) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 86321394720907) (lf 3408183) (lf 9445831958406169002064) (lf 86321394720907)) (node (lf 90673421238059478307602444) (lf 95667980976156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436416069) (lf 1671244) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960349040712) (lf 1130537662727225452) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13959831694) (lf 3162479) (lf 13959831694) (lf 13959831694)) (node (lf 64325524299813) (lf 8855355976573503766558) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843385361) (lf 85221546786828) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926084202605) (lf 90169349013516) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 118207768879239) (lf 7527055287578597376016) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719513) (lf 100067235512366) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553853078) (lf 747682760361295894) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 135249997512726) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543577607) (lf 3162383) (lf 936857579513495600) (lf 1543577607)) (node (lf 125905692565637) (lf 105563317338136) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231151800) (lf 109964048269376) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 140747891277872) (lf 1990887) (lf 1990887))) (node (node (lf 6346382602072256233604) (lf 3522881) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026184060943) (lf 109961632350236) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747652) (lf 139652339056726) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908937) (lf 10066509832) (lf 1908937) (lf 1908937))) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 7527055302971760164908) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229187940496) (lf 1130537656284774412) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 70926083956785) (lf 9445561705045130936332) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 13745439023113) (lf 8855301925681393827856) (lf 13745439023113) (lf 13745439023113)) (node (lf 499755) (lf 117659421818926) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 16845684774) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248985273) (lf 8781695096670051434518) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 13745036271623) (lf 3490077) (lf 1108016358136594480) (lf 13745036271623)) (node (lf 1035927981531652230) (lf 9371864807339775852568) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111478853765) (lf 8265096213702441074752) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 1071964473856475204) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365063) (lf 3178833) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664260750) (lf 9372026939125384740892) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827885064449117683724) (lf 139654083887216) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 15972810760) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339658901) (lf 7822104113566684741648) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 7379562415175108132908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704818709) (lf 1130512367651176462) (lf 5704818709) (lf 5704818709)) (node (lf 1153054011731804368) (lf 130851414065166) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12349284500) (lf 139647641436176) (lf 12349284500) (lf 12349284500)) (node (lf 1400987) (lf 105565196386356) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 16846258284) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186097745982) (lf 15972810800) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1106053) (lf 17248952513) (lf 127557308317776) (lf 1106053)) (node (lf 990895282651873420) (lf 9371657641756916432920) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 117659824472116) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 1071946881670430756) (lf 8523603999) (lf 8523603999))) (node (node (lf 1155085) (lf 3457325) (lf 8707908146763358076998) (lf 1155085)) (node (lf 15771984011) (lf 6715389547731715719196) (lf 15771984011) (lf 15771984011)) (node (lf 126458200121478) (lf 7896161336625625464904) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638257863) (lf 1044949473161969744) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398541) (lf 3195235) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148170899) (lf 100066161770526) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 138005084798984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 1062958370958917640) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447000599) (lf 8855148803294062952464) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 9371900847131911159852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986667543) (lf 891797948303196180) (lf 7986667543) (lf 7986667543)) (node (lf 134705544077493) (lf 9445669795834234535956) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 1044925280483147812) (lf 4630683653)) (node (lf 55528894275589) (lf 98966247473176) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819226783) (lf 116560447045686) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942032) (lf 138001863180336) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112710479093899) (lf 3211577) (lf 9445804952201567518828) (lf 112710479093899)) (node (lf 130303739076749) (lf 98966515908636) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899512329) (lf 9371900864724097204300) (lf 4899512329) (lf 4899512329)) (node (lf 16175145191) (lf 1130538762373087342) (lf 16175145191) (lf 16175145191))) (node (node (lf 82814444134824463330082835) (lf 3457393) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337364) (lf 117658348077086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 101553901350691461164236816) (lf 882790748511567884) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856913489) (lf 114358605185036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145171) (lf 7084360451406527102992) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 105564793733166) (lf 12416639129) (lf 12416639129)) (node (lf 6510272585) (lf 891797948437413910) (lf 6510272585) (lf 6510272585)) (node (lf 140204310421687) (lf 936831191234248726) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2617368583) (lf 3457297) (lf 1153030364848504880) (lf 2617368583)) (node (lf 1324087980348203014) (lf 8855301930079440338968) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 140750441906360) (lf 9371846814931498893376) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315726437) (lf 1130512370469748792) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980775231620) (lf 3227973) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 112160655638556) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 139654083887216) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1044917583901540360) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509573) (lf 3506559) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 7084360466799689891884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8855446076609772716176) (lf 1153059502712422412) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192107241) (lf 82472901722126) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677910025) (lf 8855337954478412857360) (lf 1677910025) (lf 1677910025)) (node (lf 1564861) (lf 139649654702126) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 2056240) (lf 2056413) (lf 2056413)) (node (lf 1153056760913526968) (lf 129753378816036) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 9739988966106397196292) (lf 3473695) (lf 8707800052675719594040) (lf 9739988966106397196292)) (node (lf 15637880997) (lf 1245208) (lf 15637880997) (lf 15637880997)) (node (lf 1026937276964864197) (lf 8855401031261475225664) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443547845) (lf 1107993270875504708) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 3211609) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365777) (lf 94568603549726) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323595) (lf 85221680726024) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 1153012772662198280) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136316053) (lf 9371630615761105649680) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730988573316399126) (lf 105564659515436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 117112149942421) (lf 1130534357884059662) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896947) (lf 7674674275065304383502) (lf 7986896947) (lf 7986896947))) (node (node (lf 221203) (lf 5829873772398985314328) (lf 221203) (lf 221203)) (node (lf 1548349) (lf 109963242962996) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 16510050422) (lf 6241820749) (lf 6241820749)) (node (lf 140203773386943) (lf 107764488110136) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 135253889826896) (lf 1204359)) (node (lf 10551960982613777399830) (lf 7895981166252251250712) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 105565330604086) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1153011674963247140) (lf 17114587351) (lf 17114587351))) (node (node (lf 42333143965709) (lf 3457327) (lf 9445804931310846591046) (lf 42333143965709)) (node (lf 26941055131661) (lf 94568469331996) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259987013) (lf 123158724870216) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1098992668690514000) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750796) (lf 3211625) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16308920467) (lf 105563719991326) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 698136016963354636) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374758) (lf 1153035862406725640) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 84023517546404981246148614) (lf 7379472327789397770256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 139649520484396) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804653068487) (lf 1071941933398343700) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 101165136543766) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074117765) (lf 3260681) (lf 9445669805729839185958) (lf 11074117765)) (node (lf 12148121765) (lf 7527091320773662916632) (lf 12148121765) (lf 12148121765)) (node (lf 70922862534705) (lf 139650191573046) (lf 70922862534705) (lf 70922862534705)) (node (lf 876645) (lf 138002668585008) (lf 876645) (lf 876645))) (node (node (lf 112709673787525) (lf 3473723) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 7822239228152575868956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729796874249) (lf 9372026965513663807564) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145189) (lf 1153055655428358260) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013723795) (lf 3211639) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 116558836432926) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353741) (lf 936833944040112140) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084186217) (lf 134149814779916) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118209782145159) (lf 98965710602256) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416622745) (lf 8855337970971087274030) (lf 12416622745) (lf 12416622745)) (node (lf 6510256153) (lf 1071941933532561430) (lf 6510256153) (lf 6510256153)) (node (lf 9372058511608756486326) (lf 1107967979624464406) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4765048839) (lf 3195157) (lf 1107999865461932080) (lf 4765048839)) (node (lf 12282355879) (lf 109961363914776) (lf 12282355879) (lf 12282355879)) (node (lf 11953868503918762827780) (lf 112163071557696) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7315693637) (lf 1107986673805738040) (lf 7315693637) (lf 7315693637))) (node (node (lf 17043571204103) (lf 3211591) (lf 17043571204103) (lf 17043571204103)) (node (lf 96218744414351) (lf 1277980) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246155) (lf 131955623329876) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 11140382728) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840614172431630340) (lf 6346364587667236257808) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 8855247897879028072492) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 738675560569667598) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363537) (lf 7674521152677973508110) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825410069) (lf 8265060158517142978576) (lf 3825410069) (lf 3825410069)) (node (lf 2056381) (lf 131953073193006) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 16845930564) (lf 2056415) (lf 2056415)) (node (lf 140753864818872) (lf 130853024677926) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 9740205143287027277830) (lf 3195173) (lf 8781695115361749106744) (lf 9740205143287027277830)) (node (lf 127555698213028) (lf 117657945423896) (lf 127555698213028) (lf 127555698213028)) (node (lf 1026937276964839556) (lf 9372026958916594040896) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449944167) (lf 936857584546742342) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206245908618) (lf 3342681) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 62125695688721) (lf 9371720695450234617886) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886871693) (lf 90170355646472) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218401956012) (lf 127550328537096) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117110136283269) (lf 6641530507245635469328) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 8855337969871575646252) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 1153006726288506894) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 675621311187435540) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269907) (lf 7526974227183351070744) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 109963242962996) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 17181925504) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099197104318) (lf 135252279214136) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 872488965) (lf 3260675) (lf 135255500439656) (lf 872488965)) (node (lf 855771350710796430) (lf 7379481339386699038744) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 109963377180726) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 936839992360697894) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3309873) (lf 8781713142954398154832) (lf 42334217805837)) (node (lf 59926403915789) (lf 7084333436405832597532) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 139651399532616) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 1071984265065775208) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731948684) (lf 3342697) (lf 9731948684) (lf 9731948684)) (node (lf 64324987412517) (lf 109961766567966) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 16845471756) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144046262788341934) (lf 1153055653616320520) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 87421443301511) (lf 94567664025616) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 7084369475098456277038) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 1153059503249293332) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 127553416003606) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 1044942872669356080) (lf 13221798021)) (node (lf 15369412773) (lf 100065759117336) (lf 15369412773) (lf 15369412773)) (node (lf 11806492703664705601584) (lf 117659958689846) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1892581) (lf 138004682096688) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 3408193) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 1736788) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908965) (lf 828740400519954440) (lf 1908965) (lf 1908965))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 131951999451166) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085524113) (lf 1130533258238197772) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722499121) (lf 9445480640251838119948) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7896026202252887867526) (lf 100065222246416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581241) (lf 7896125293534955274286) (lf 1581241) (lf 1581241)) (node (lf 1549291054145536024) (lf 1153006726825377814) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 17249001705) (lf 7674737329858134196246) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 1099005860212703280) (lf 11208417415)) (node (lf 15503646887) (lf 112160387203096) (lf 15503646887) (lf 15503646887)) (node (lf 117111747322053) (lf 131954281152576) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1130512371275055172) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448974183116652550) (lf 3342663) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 116558702215196) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 9372026971011221946454) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 13288128520) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626131) (lf 7084234350616960499728) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 7527091331768779194412) (lf 65424767508519) (lf 65424767508519)) (node (lf 1089988771796639890) (lf 1130504671069667342) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419314385) (lf 91268994875406) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268885140) (lf 117657408552976) (lf 10268885140) (lf 10268885140)) (node (lf 2056383) (lf 100067638165556) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 16846028880) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 13288128560) (lf 2056427) (lf 2056427)))) (node (node (node (lf 80396297311661228071944203) (lf 3326245) (lf 8781541999571487998020) (lf 80396297311661228071944203)) (node (lf 3154485291) (lf 139648178307096) (lf 3154485291) (lf 3154485291)) (node (lf 1468229558448218118) (lf 112163608428616) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7986864231) (lf 1071965573368102982) (lf 7986864231) (lf 7986864231))) (node (node (lf 9346855575561) (lf 3318163) (lf 9346855575561) (lf 9346855575561)) (node (lf 62126769446929) (lf 9371729702649489375262) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510062301325) (lf 138001057775624) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574823) (lf 1071957873766367240) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230218758660702340) (lf 7822122127965194256400) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418967) (lf 8855355984270085161004) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 738675560972320788) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 101165002326036) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606868) (lf 9371648634557661675544) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 112162266251316) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 828752501791981604) (lf 14832738461) (lf 14832738461)) (node (lf 70927023743041) (lf 127556503011396) (lf 70927023743041) (lf 70927023743041)))))) (node (node (node (node (node (lf 155655) (lf 17249067201) (lf 127556637229126) (lf 155655)) (node (lf 846763051944411276) (lf 7895918115857467949080) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864795044384964764) (lf 1474612) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338079) (lf 1044925283906158628) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624270987) (lf 3326247) (lf 9445777908613570691140) (lf 13624270987)) (node (lf 15772000427) (lf 9371657643955939688476) (lf 15772000427) (lf 15772000427)) (node (lf 117661167575174) (lf 131954818023496) (lf 117661167575174) (lf 117661167575174)) (node (lf 6912794663) (lf 1130538759688732742) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398543) (lf 3514795) (lf 44533509398543) (lf 44533509398543)) (node (lf 3557187603) (lf 98966650126366) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132676) (lf 127553751547912) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735787) (lf 1071964470836232200) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 17044108140551) (lf 6715326490739862650896) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653869361651925142) (lf 1409068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986667603) (lf 828747553519894548) (lf 7986667603) (lf 7986667603)) (node (lf 16443547861) (lf 135249863294996) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483134469) (lf 3424517) (lf 140753461313646) (lf 2483134469)) (node (lf 1351717) (lf 7084360455804573614104) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 7822338321638029361206) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 1153012774474874918) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95117487743115) (lf 3424567) (lf 8781713156148537688168) (lf 95117487743115)) (node (lf 130303739125925) (lf 7379508363183486566428) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 139651667968076) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 1099009161364930670) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13959831692) (lf 3285391) (lf 13959831692) (lf 13959831692)) (node (lf 64324987297813) (lf 112160789856286) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192721) (lf 137998104920076) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 9395634188) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782161559) (lf 95667175669776) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526455) (lf 9371765740242601426990) (lf 12953526455) (lf 12953526455)) (node (lf 6510272597) (lf 85222217875478) (lf 6510272597) (lf 6510272597)) (node (lf 16577781943) (lf 140747555733526) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 3244303) (lf 1044943972181000240) (lf 2617319431)) (node (lf 125906229436549) (lf 7822284261949826400280) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151800) (lf 7822320312737077985344) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 882806692436803640) (lf 1990891) (lf 1990891))) (node (node (lf 7526974222789667537028) (lf 3547567) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 25841409253391) (lf 9371846795140289593372) (lf 25841409253391) (lf 25841409253391)) (node (lf 127556839325892) (lf 131956428636256) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449976939) (lf 82466593488904) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 3408255) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 8855220876281263800364) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080978823225868432) (lf 1107970729880502284) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 111225898279995991998988336) (lf 8707800028486463782924) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 31337759301653) (lf 105562780467216) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 123156980039726) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 393243) (lf 1827037) (lf 1827037)) (node (lf 16443580601) (lf 8781713111068560949270) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 40133315338247) (lf 3359007) (lf 7674737348549831868472) (lf 40133315338247)) (node (lf 12416508069) (lf 116558433779736) (lf 12416508069) (lf 12416508069)) (node (lf 125907571875973) (lf 8855392024062220468288) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 1130534361507938372) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387271) (lf 3211601) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664227982) (lf 139648446742556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114947084) (lf 10402881584) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 16509747208) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108525703317) (lf 7895891089861657165840) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 7527136367765052981292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433429) (lf 936833944174329870) (lf 7852433429) (lf 7852433429)) (node (lf 1153054011597586640) (lf 135249460641806) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1269787) (lf 116557896908816) (lf 1269787) (lf 1269787)) (node (lf 2056363) (lf 8855301945472603127860) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 15973179502) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 16375513136) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138821) (lf 17248821441) (lf 129756331606096) (lf 1138821)) (node (lf 8117414155484147122316) (lf 6641602569237720039448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 131953475846196) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1098968479434702884) (lf 15101321431) (lf 15101321431))) (node (node (lf 24740957888523) (lf 3522861) (lf 8781695123058330501190) (lf 24740957888523)) (node (lf 1053937981860438154) (lf 7084324429206577840156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1646665) (lf 116561655005256) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1130533262801600592) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398537) (lf 3309923) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308936883) (lf 8855256897381701435422) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 135250333057032) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 1071965570347876360) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 30238650327059) (lf 86871082516496) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 117659287601196) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 1130512368053829652) (lf 65426780905495) (lf 65426780905495)) (node (lf 1103514964915290292) (lf 90170020102166) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 1071946878650023972) (lf 4630814725)) (node (lf 1315079681447600132) (lf 9371756720948718764056) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 17114325167) (lf 117659958689846) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668560) (lf 108862053597232) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 112711552835723) (lf 3277113) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884109) (lf 7084369465202851627036) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259970569) (lf 8855401037858544992332) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1153052356893474926) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 131951999451166) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556937) (lf 1130511268005314572) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 127552744914956) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985488007) (lf 7527082309176361648144) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526453) (lf 9371810776238875213870) (lf 12953526453) (lf 12953526453)) (node (lf 6510272537) (lf 1130512368188047382) (lf 6510272537) (lf 6510272537)) (node (lf 135805995245751) (lf 1044917583901753366) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4764852231) (lf 3490065) (lf 1044949469739221040) (lf 4764852231)) (node (lf 1324114369164197927) (lf 105563317338136) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1613893) (lf 112163071557696) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 936849887965347896) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980976582788) (lf 3293509) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 91276186993368266130636814) (lf 116558702215196) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5167996939) (lf 2080894) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 1062931982679457800) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 3539327) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 7527082324569524437036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12470512451469814947858) (lf 698139315632504846) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 141303419363565) (lf 6124994650483552600078) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825410071) (lf 109960827043856) (lf 3825410071) (lf 3825410071)) (node (lf 1548467) (lf 116559910174766) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 12349300792) (lf 1810587) (lf 1810587)) (node (lf 140753999134904) (lf 135250937036836) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 79791760533807327459983364) (lf 3490079) (lf 8781587028970692018232) (lf 79791760533807327459983364)) (node (lf 12349391012) (lf 139648178307096) (lf 12349391012) (lf 12349391012)) (node (lf 954875284611965060) (lf 117660629778496) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443547813) (lf 1130538759554515012) (lf 16443547813) (lf 16443547813))) (node (node (lf 6420178585566483398790) (lf 3227993) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695688749) (lf 7822194193255813709854) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082829) (lf 85222083428360) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218402152652) (lf 101158828245000) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 99516339626117) (lf 5829873768000938803216) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 7527172396562072010796) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319253) (lf 1098963530759962638) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577896691) (lf 7674737325460087685134) (lf 16577896691) (lf 16577896691))) (node (node (lf 221195) (lf 6346382606463792283672) (lf 221195) (lf 221195)) (node (lf 4362575925) (lf 7822320306140008218676) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 16509788278) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099734106334) (lf 108863999754296) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1204363) (lf 3195139) (lf 140751448047696) (lf 1204363)) (node (lf 10551960982613777399822) (lf 8855211858086892765208) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341879) (lf 8855301946572114755638) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 91269867372582) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217707533) (lf 3178801) (lf 8707908152260916215888) (lf 42334217707533)) (node (lf 26941055082509) (lf 8855211860285916020764) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 9371954905720602493000) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1130537660848177232) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389090457605750792) (lf 3228009) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1089971177462849682) (lf 8855301933377975222302) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62127843418185) (lf 698139315498287116) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 1062977062656868360) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 87421443301523) (lf 7527046280379342618640) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 7379508373079091216430) (lf 35737953542169) (lf 35737953542169)) (node (lf 122609976533143) (lf 1130534358286712852) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798700558169410289718) (lf 107762206408726) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 936849882931986480) (lf 13221601413)) (node (lf 11611185285) (lf 100065759117336) (lf 11611185285) (lf 11611185285)) (node (lf 11806208975238779568176) (lf 116560447045686) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942181) (lf 127553751547952) (lf 942181) (lf 942181))) (node (node (lf 95118293082253) (lf 3506491) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763674252) (lf 100066027552796) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7047028745) (lf 139651667968076) (lf 7047028745) (lf 7047028745)) (node (lf 132506789388489) (lf 9395339272) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 8855401012569777553438) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556881) (lf 1130517865075179532) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722695761) (lf 135249326424076) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6715326495144419672198) (lf 9371756716550672252944) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515701) (lf 109962840309806) (lf 1515701) (lf 1515701)) (node (lf 5704851481) (lf 1130534358420930582) (lf 5704851481) (lf 5704851481)) (node (lf 17249001717) (lf 7305739397988488773654) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 10134610055) (lf 3162391) (lf 1153035862406725680) (lf 10134610055)) (node (lf 11745419399) (lf 7822320290746845429784) (lf 11745419399) (lf 11745419399)) (node (lf 11953940561512800755716) (lf 9371864829330008408128) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693605) (lf 1130538758749208632) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 3227975) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971407) (lf 139648446742556) (lf 131403384971407) (lf 131403384971407)) (node (lf 128656552321162) (lf 9372026969911710318676) (lf 128656552321162) (lf 128656552321162)) (node (lf 1941613) (lf 393224) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 6420151563962208682000) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508531) (lf 98967589650476) (lf 65424767508531) (lf 65424767508531)) (node (lf 16309215443) (lf 747682759824424974) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347177) (lf 8559964868217642598414) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410057) (lf 112159850332176) (lf 3825410057) (lf 3825410057)) (node (lf 1564851) (lf 9372026949020989390894) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 13288824902) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 135251071254566) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9740205143287027277828) (lf 3227941) (lf 8781713129760258621496) (lf 9740205143287027277828)) (node (lf 15570763942) (lf 9371909843336049639448) (lf 15570763942) (lf 15570763942)) (node (lf 1630279) (lf 139650862661696) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1130517868967493702) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206245908614) (lf 3391835) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416605713) (lf 95668115193886) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510062301381) (lf 137999715434504) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 130849266073608) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6641530511650192507012) (lf 6715317483540607893520) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 109962706092076) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 698140415546802196) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880243) (lf 90169885884436) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269899) (lf 85772107743256) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 9371846808334429126708) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 747687708499165220) (lf 15101304989) (lf 15101304989)) (node (lf 9408965512754617893054) (lf 140749837434936) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 140753058660456) (lf 1409359877)) (node (lf 999886538786652302) (lf 95667712540696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 8265042165009354391606) (lf 12953575607) (lf 12953575607)) (node (lf 8657838161) (lf 1044926383417786406) (lf 8657838161) (lf 8657838161))) (node (node (lf 80999653353768227677749252) (lf 3391797) (lf 9445795929609149972560) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651620) (lf 7379481341585722294300) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 116561923440716) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 1099005862830047336) (lf 1908841) (lf 1908841))) (node (node (lf 114358941237388) (lf 3195245) (lf 114358941237388) (lf 114358941237388)) (node (lf 31339638464533) (lf 8265042151815214858270) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418129) (lf 738675560435449868) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144045712696983726) (lf 78074720927756) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985504407) (lf 9371720687753653223440) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 7379517380278345973806) (lf 101717107974297) (lf 101717107974297)) (node (lf 999917328870719638) (lf 16845553686) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783975) (lf 129752439291926) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 882795696851353733) (lf 3195149) (lf 1062957271447273520) (lf 882795696851353733)) (node (lf 15369281669) (lf 9371765728147973521432) (lf 15369281669) (lf 15369281669)) (node (lf 11806492703664705568816) (lf 131953610063926) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925349) (lf 134150821412912) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093893) (lf 3440961) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026184060971) (lf 7527172387765978988572) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035269) (lf 139652204838996) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 9932275720) (lf 16175145161) (lf 16175145161))) (node (node (lf 15944596496403) (lf 3219847) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025301) (lf 9372026940224896368670) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178546321) (lf 1071941932861472780) (lf 132505178546321) (lf 132505178546321)) (node (lf 70926084153425) (lf 936825693676109836) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7896026205551489900678) (lf 7379562399781945344016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526425) (lf 8855355985369596788782) (lf 12953526425) (lf 12953526425)) (node (lf 1549291054011318296) (lf 11007123492) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 17249001657) (lf 8560181045397803286550) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 1071986461069115440) (lf 13355901063)) (node (lf 15503515783) (lf 7896125281440327368728) (lf 15503515783) (lf 15503515783)) (node (lf 125907840344261) (lf 1572928) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 936856485035114564) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448981879698046982) (lf 3391821) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 855780147877691534) (lf 9371900838335818137628) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388872717) (lf 139652339056726) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429734148748914294828) (lf 13959299080) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 117108525670547) (lf 7379382255796850196496) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 100067101294636) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 882790748645785614) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 9529851918) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101165338640532) (lf 123154966773776) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466539) (lf 8855256909476329340980) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 15570526312) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 13959299120) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597722763) (lf 3162407) (lf 9445624786226239815748) (lf 9597722763)) (node (lf 3020251147) (lf 6346391615862070296604) (lf 3020251147) (lf 3020251147)) (node (lf 12027736550504451858438) (lf 9371864833728054919240) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449927751) (lf 1130534361642156102) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175854093) (lf 3375457) (lf 26939175854093) (lf 26939175854093)) (node (lf 11216124826914795126800) (lf 7084360459103108497438) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130306155323533) (lf 107762541953032) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 891820483057057800) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230220957683957892) (lf 8855139796094808195088) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 112161729380396) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 1130493676355878932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 64328208916533) (lf 107762072190996) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10478164998020038606860) (lf 6715326495137909162008) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559197) (lf 9371864822732938641460) (lf 12953559197) (lf 12953559197)) (node (lf 1008927826794610844) (lf 1130504672546062372) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 70927023611969) (lf 129755526299716) (lf 70927023611969) (lf 70927023611969)))))))
set_option maxRecDepth 524288 in
private def p38162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17541f5504fa0a2414c391904ea3c7057c8f151f18d3209928f7c80f0c5d47b6079828500fe0ae28f5c5f30bea11d2318c3bd089518be31885c70c5d47a61b391e79292229e49d88a6a3cb19b423a85fb0aea10fa8f1c5fb087d4786338917102be11d28efc913234211f2106c1f1041947761de8442a3b7184c31451d980fe031a8ebc1f703e2031a8eac5530ef524c649f8930a3a701fc07851d18fd21c528e7c285003146ae02491aaa39b0d7412951cb8842110a8e4c68708f924ce02a847e90f321e44938932a38f0c2c1f551c587a60f9415851c3807605e28e0c6950c9146fe12991bd8e3a20ba75cc10d021e3ae28ddc07110eb21d48dcc93f106146de48b889b926e226a8dac6a5236709448d8c71d122546be49e8896a35b468447251ab88fa46a603888d391a624f441751a7802a005c07847758c921f6c3ba85e2a34b0fcc21d51a390e6468649e88d2a33f173c2f08508a33b0b7c38c51958fb646528cdc651094e115a8ccc84110ed465e38c828307d546563b885e2a3270c7c329802b0465464632884ab0d4d463e1cc887f127a22aa8c6c12f02f143760d086170449033e30c84310fe9032e065800f019d338e21490dc99c317e422e850898e31f6430a87b30fe517060f5841503120852274c621087a13964828907118508860f98220889b13942e084e8830331c467087fd19c505ee0bd80110301112e22683cd0895462e01d846ea313156400a85a10b3e1a5c2445187802e005430b80f0903320c440bc00b1032205a8c2c6cf09ad460e04184ef01913f6e02f8fdaa3031f643cc87f30ba21dea89cc6210fca3f9e86488fe9fb7166c89948ed885e1fda43ec66308d916f639786750d51001e0248109000e3f7207bc6530461001e08480451f26001c08480fb008e010c0208f5f1fa23f9416e80f6800f042408580071fbd03de897869b01ee06cc2464007821201940338047009201047e8869b22c212342448fe10b0612e433a8fdb10fa23b40038fc90abe158c7bd8fe7025e00e41a2817d0b7a069c89c517f875a1f4a2b8c42b0fe115ae2b585710bc518de3cb86370d4d23b600088eca2fb0c4c1f5517b8bf214328bcc78b0fa145de25e91758d1a122a8b9c03b02f923c68b188ac903f207c47885baa22304bc0de47f78fb21fda457c927115d16f634d810900ca019c07d804300823d7c16e9161091a3f947f085830b36194433a8fe922221364271887d0d4e3f8c7e4891904ce207c47885bd0c3a15243ad87d2a2e300f400c516f8aa2178a8b6c55f0b7545ae25d915ea2d319a42808474924b24f449251679ada35ac2f15165a2c62452467c671007a11c20a9c8fd119d001e2b280070002054a8b1c93f10e9458625e915f8d1a1222894c56514ad445e09883ea90fb19d4328800122521a9c04b891d04622096412887c811707dc04548ed8ca21a9c42ad10f08b1054e2dd911711da24fc04a885502a5457604a8097152d456e49388f0a2b3021c07851578d26455634d82e0a2a71fec5c85151a21a356289fc3350cde1dcc3c74871846e0062416c8710c4220b44844867a27e219a8a7c6fb05c945363648714a22319dc888514b8fb2099434a86990fed452634d8488a28f04d40db5145825e06da8a1c52f0c5142ee2fb90baa2831014105513f928a23fa89ec17102be006289dc15b02d6006289ccfdd225e3f42105c5fb041544de2fc8578a26b058c00c51338d2e1232898c69b091944860f89120a25f1a6c132512d87fe1122895c8cd108324dc42051298cea444288fc1f1223d248649b8920a24f24fc46551258002195436e8457124224dc4665123909e2402445c941111544862fe911f87fe083288ec8cf11fa21ea88dc3fd21d1446636284caa22f000422a85bb119624fc47650bd8bfa42f288ac1a103c5444e1de86c50fa51fc63ec87f0a223000432884570d4e443e465893f122944360f981f701e1442e36486f0a21324ac3a35019a0321ca480d510785060b82882c2830dda08e415951038c8a191c38a49438c7a18fc38a492b92862514495492d82ea11ac2c04829905224b2880c3fd088543fe1dd8442a18b0ec486242e9871a0f7c17450e985060ada5bac87f127a23224e6d0e9139a0bdc5ba50fd89a6178a871c40b21c5217e45e884f9282217a415c8c3022a20ac42750fb846a1004158422381da088a87cc32d21ef22f444fc941113d43d617e843ca1e71a4c878c05f091143be18590eaa1db0fcc56250eb850610041f550e985f20bf44ca50e78806059421f50e5841a0824201817ca1c70c141b350e18752078a86fc16d03c943760f9819f0441436e3368472921721cc38ec93d10fd1c6e38d86430e3903d607a801301ed10e64a78439118b20b44624815902a242c31d50d98346078a44ac92f112922464a28890a1af04bc00c50d583e6088a869c5510af543460f582fd081e10f410b90cf917643364a28866a1972534437c90710dd43264a28942a18f0ebc862c3fb0885430e20082b2a18310f485fc943128a22ea85ec1f1018642ee202820ca17310341f981e905d610f404988c303fe21964158864909707a404981ff0883045442f89411095082e0f88167041510fe0f8820a878711041e1843ea16f07a42f583f303f942d60f58607081e0852859c4d10a0d42c61ca840b087d42be36a83e50bc5) (ReplayFast.packedGroup 6 0x8228f0c0dd24660942872c0d9102d438e023922ca15f128c91b494583e2485a4a0c1f121c9212e1fc884a927f19ec972493d8c9a4aaa49dc67b258524de33f92ce925f011c94f492d80aa4a42488c03d23c1243e3ee90ae920f01749744905893e4ad247ec043257d23ee394928491f3011c92d48f780a24a2a479c05524fd23ae2fc892c83fb07a40fe421783d6085a0ffc1e903fd08060f4820083f707a40fd48e98722438a10ac1eb0429084e0f58212844710b411147e78fae1f9a3f1c7d70fc51f863eb87e08fcb1f5c3f248c789564bba03ec8c700f921464838850825b241c09648b9920e2412411c8b91045212645c8848907322e441c482191fa2082470c8fd11e5236e47e88da908723f442148df925e2382426c92f109900c649d8030914324ec450483b928220ea40ec941103922de4a088de9147251445148b5926e23a22a7c93f0a9d20fe49f883e902724f4409463b922218ea459c90f0c75171647d85c490a323e42e2483b91ee17122a7c8eb0a9d0f2e45b83ca904f22d41e5481d91660f2a096c851025901f641d807c8063209c018400b903a002a40dc81b0015204e409800a9043208400548239046002a982c6470de14a3e0f8928ea4ef013c93b53038bee476a92ec05524b949c62509270a3ab1f6c8ea51ff8cae47fa8e4c055239143760f990dca203108488050bb83e242ea09dc1f502751dee3ed877a8fdf1f643f747f38fb21fca3fac7d90fe9081e0f88206841307c4104420f83e2083a36ac7dd0da9087e0f9821e844b07cc112421d83e60872951c697254531c62158c70819f1f64067512f80c244ba980c4fb08e14bfe1ef83d907094bf612a81baa48f19e49238478a5f715442ce52f9832e006297bc0e10031473625591cca5bb1dbc3da43378cf64b7412942bb866e0faa15ac2b507a20aea97ac7a90fa14bce39186a0a5b712ac96d52f180f60372977c02d25b54bb63498488a4a3494423e527b8cd249ea877c42721dd4ba609792e8a5d717242ce52e9870206f2973c4d30a1946ce2de82c323654b96161872f23694b8e0de92e1802e03ca96fc61511d947360169191221e4b6a89cc6052271216e3cb91cd10b54b768d886a6a403194433c92008df317f437c52db8ca248ea96cd2ad25914b5e42f8436a263018489852d58266178a907c573241d18de33b8636a5a7199c37752d18cf211f2967d277059a4962966c0fd00e124e602e838123e118de48e89390c6d4b2e01d8018a593007c0e98072a58f141437752c58b1611fa961c7410d514b0634d92baa57f19ec92d52bd8106178a95dc05b09194ae632886750e5e1a9295bc10900e14ad63279214a5671b248e852b18d96178a957c6c90ddd481641c92050d494ab69028838a5571ce435252a9919601ca953d1bd00d949e62ca9278a54b1a342478488a547017c2cd848aa54317e42bd40098012037248fc93f123d4a7e1ae918f00ed211649e8844a50b0a6c32a84e325094a7643f82fea537005c07c48878e0a221c45c8928a5330a6c27180a29163251445883caa52f1af432452918b164a4294ac65f0d921d34379447b907222e446e847aa527191c38c52918d0e4a441ad925c8b031ea41c4457d8afa17242c05291a49e11fa46bc0dd108e235a947c5fb04114a3631f8718a35f17642e9859c90ff46bc43f4857927a215a945c63325130d6c129527b806e49ea943c379037549ae024926b00e54a1636386dca5070cfc0bd5281857a03ca93fc36324724974927d24f11b549f632f8037097649ee282847089e7140c27985e2a4f316442f152778cfe11f293ac71524e71e64324527180921a0a937c74d24d1473645c8938921b24fc486863a80ef1a148e640758d921bca000c075000201da936c02308b149ae41c88b911ba4722934c6c90e31499e0ec9110a4cb1d343448718a4c7213c43451b985160faa465d1b9119549860118562a4bf1a141b18252a4bb1a1c12951bf83960d6c8df8074a4b70b04128525991b6493c128525780664632341c6830b1211fa92ac4310c320882929c91b0d4d494689388d4a49f23f4442524d8ba6141a925c64d0d4d492641c88b911ba11f2923c6a7248b46844895243858609422b1c6590ac611622d2c6c50991168e2d185d10b4949060309148a47f15442d0523d8ede19b4324523b8aca1162493c363124d48e6341858f08fd48de90a8049246b246c41bc073071723f441b438987120f5c1c552339106211e49b8846a463004400681b6a45f00340dc522d84a246f403949278cf601441294859924e2162915c05b091148a63d087a303750d4611d8175069b0d441e7834ca44f17cc912c60f0c51488e0d086170b4148860b385fb0af5487e5f48f7d87de0fc45ab41bf83ae074c7be41bb837e00540dd45718f4615c290ed21d1efa073c7b9521d83aa07247ca521b825e05da837c53b20dd48662f986288df3005c05690e48deb1be431f86f4911b24bc4465217841204bc872488f918e223a90ac6790d4d484e13e82d2a42319c4124520f8ada178a906c07f0189482e38f8760a41310a42168264a40f109c1c1506f901618ba836c12f037141ae835906f0e4641b2902c8b91239480e8ef86aaa403477c35351ff804e0a7411851fd825e05f28fdc173069547e603f80eea3ef01fc06451f587d61dde3bb8316a3e7)) (q (ReplayFast.packedGroup 6 0x52962f99432a9470ffc223512181724482a50c27d05de0a8aa4fc611100a18aa89ac3c103c604740f2812f00ae038c89a549d90061c3c2b8549b878252663608278a92f0ed40f2549584c2481aa49c6e90dc61922a48c4110fc54d4620f9350a46f0efc91b548d81665232a47c6ff0fc952360538018a917174c28654898cd211caa43c79103060e22a42c5d90a19479e8f387e2a8e3202ca3854838176049aa40c16d0af551fe2fb90bb087e00cc0558157003151f6453886aa8f717dc21f54798e1e10bc170805905c951be202946ea8ef184431454758aaa04eaa39c0e705bd51c62a0862ea8df17dca13546d846a0d22a35c3fd287151a62a8859ea8cf02dc1035465901a50b2a31c541199551860b6834aa8bf016400c545d8dfe4422a2dc641284151662a3862e88932034224528b877a4a2aa2bc6eb01760adaa2ac7f90c61514e21288070891514602f9144a21344243f253398d224ce2a27c41f074e110aa26c61319c5512e20f9449874e111aa18c42d2861511e20e87e3288b432c10b54438d2e1212a20c14503f950fe1ef82b2a87b1844a17543b82e610faa1cc421089150de3ca87e2a86b0c1445854338c1e18aaa18c0e924fd50be2f9862aa85b0eec225542b901e18c2a14c0e905c9237e46f84e6a84f02dc106542585620a1c377542380764a7aa10c6470ddd507e0c18791070d507612a82dea8372e14651809d15a550662fb820ca82f017c2435415883e0e942235413909a21b2a08c04709421a1c03988d308fd503e32e937891e34e4419088f0a81b010c081806ca81707449bb8875000150260179391223a158a86bc05721ad501e0878000a80b04bc8b854038d0e0942a00d379021246ea9ffc38b00014ff60988316a7f701649ab529b80ae4a6c0e053f9804204248dd93caa7ef4d5c16e81b301f14fd60eb800780e6001c00053f38cf6011c9748253060a104c413c2d3112a209a9f8c67b0ca61d0c35253ef81f646aa9f6c6110fe54fae02d92eca553008c0eb92a90ac54b6e00f92c911964b6a98fc569263d4fa633d86a6a7cf01ec126888981b60b2e0c78816858f194c010867b008620c441791630e3a03dc11988fd25d2094c18283f5058e0b2c458888905454a4e3229292a7cb007c256923aa7c712d435453e1863e08ba9d7c671275d4f7e30f852ca7bb196c193806d27b721d411953d98c2e43529ebc773062d4f5621a839aa7a722bc1cc53d1806e11ba9e7c10323554f362cb848ca797194c9bc53c98ce200f423a53c7810646129e2d36b00014f0e038936b87164daa9e0c679094600849dfc65327594ef600e91aaa7771b4414753b9804601ca9dbc1330ab94ed62519214a767194c33a872f0d424de2966c01d00864b329d8c12f067605f29d7c03d08e54eb69028070a75713ac2f152538716494a9d4c1d700014e9e25c9300a40719d43969202a74b197491d53a38cba115c11884d9052247da9d0c663097e4c0286dc03b21b54c0601b9300a73f198c9c052438d02490a9cec29701454e6e030916aa7331a0447c539186424e429cbc05f22bd4e5626c93938cba115a9c1c68d27054e1e340801d01fa4e1a9c8c65b04654bbe32e92eea71f19fc00e810b23554e3626886d4a7170c2c1c348f191e20e629b1c56526c54e263408047020a4e1e166938580e246f41285383897a48aa9c0c4bb08e14dfe021927711a601ba9bec74309361a929bdc8b50a51478602691e0a6f3009c14b8230a6ef00b49bac31f04654a260289288a3c301ec07f91e0a6e70c2c2138386a36f0bfc8db86a8a6e3171c2d0536f880243a29b6c19b02751a868b186a0a6d7246c35453698ba218a29b3c02f0cba48ec18f88d1104a08ca9b2c78b0af94d8e32e8231223a11629b0c3fd08860f6415b481fa58a162c40f88d8a6bf13642a3535d82ca100c2fe843ea6b7207445283668a23011c964450b8a16172c28852598d0e01541619258a5031a1c02a871d250209429acc6eb0ec14d5e16e869504c94d5609792f720d94d4e2148386a6774cec23c52c580a64b129a8c3a50885235e0279277058a235a817c7430e5a40ba9a7c30b068d4d3618991d4a6970a2c32446a1922a1a829a4c57508e94d1e16289a6a68b190c37740818da2020414753438f7a18ba9a0c423089144ae32a807b00520a6c051912b08ad4cfe21583eaa67b2cb40c48c2ea677456c46c5339a2061ed299bc3d104194cd632786a0a6671a4c2465331875606ea355d2bf0e861c74355532f88624cb630c90d4a65717d428353298d9248f2993d127122a4642992c16102754c8e32786a6a58700a496153218e861aa298fc65908b14c760c6847e923b212448e531b8ca224fa40dc81b01b94c663318470a3c30b048f0531787fe10fa98ac42304394c4e186813a90ab159442a48478f8e15ea40dc84710354c462bc85d90a114c3e2e98628919b22d446646ab92261aa635586330d514c36309821ea1b715d486d530b8c320892984c4d3011538167018e050bc50ba621382e8a60f0f7c1c652ef89be115a42ad2e50ca200b442a52bf809a4afa974c67b04a14b9632886a4a59f0a5418d881ca587137c8cd52ab8faa1dbc3e95259a4b2472294fc66908e14a463bd8648a51720342255285814a006293fc61321a948de407844aa46717dc201820ca45b201431752178bee) (q (ReplayFast.packedGroup 6 0x21ec1c5829b142e36440e98007281a12845b5cd6727d639d250bc4d910fa0f4c1ed87530f861f1c3c5844516ae285c72c873b1721285e50b831f1b352d0e271829b07a60f6ca9587530f861f1c2228e711c8e285e39d86c7886a2daa03bc45b02120a6ca92801b07a60f9415b85e103ea173c0fb86c7142e45c401c823b04da143c5a18d3b09c6391c70c8d8903a2011c036882f0e3a01dc3dc8e6c9a7707c45498b4f0b9e177469d814f0af22dea69dcd890d8a12b45b74b438b9e17842878b7f09c6391c7348d8906462d5a50bc29b07a60f9415b85cf0bba09bc3e38a1709b2138c70086c5007615ec43e4a178bc2173c5a1875316fe143c01d8d7d07821f2470a81d30e76285a5a1c5e10b9e14345bf492388ae247e46580708d8f116c13486c711f707dc0f9881585ba03e2363c81508b6042414d952500363554363807b0ea6247c418883f0146138c70084bf11f5247e00d951e91f7136408e8546902b09a41358dfc8ed3138c89546c787a60f9415b85e10b9e14340908fcb09c2265a22dc3e507b6116c17282bd2a4a07dc0f986c7102a34243b48cea913b458c44c47698e520a6c17f8899123e458c47d91ff19fe00f467a46c787ca0f6c22d82e105ca0af4a92801b0d8e34ec3b48657046221dc44d889d05fe1ce4394873d1d3a34fc74893831cfa01242509400913b0f941ed952105c91b1e1f283db08b60b84172952503ee07cc363881581f603c2363c03903ee07d48b882bd003607cc36388150e52248c5a1829b05fe226444e891f071623ec0368d89038607140e88da91c8e38261ba9230968734b424b8b4292471ca40fb81f522e201c44188833224e226c4914815857a34fc732829b04d23a7439c84af236d1b1e0fb81f522e2001440a86c7000220c44199127107e226c7048d3f25323992704c72912470bfc14d8d2d1a2e19549f246c783ee07d48b8892304ce075c39486c71a52391c14d84e32249248e6ca81d104ce394240ac049091e2d0c49188151cf92d0e24788151a61248e394829b05fe226448f88fb1cb6205634d922a8ed3006c2f085d70b9e177469d8d1f1c1a0424394876905fe226444e891f071623ec700803b1afa243c003806d091e012440a490f83ea07cc0e181d1038a37f46d0866186ea06da22dc45b0cc236fa40ad22b1c091da6339869b0d1e380c70380490c9a128c9d646dda55a01c2330c66108b6379c69d872923fe21dc44d892303ee07cc07c8d528cc30f4c1f282b72a4a116c6f38d3b0b9e175c2f085dd121e006c68f8ceb0cae08c4439871d0cc2348c35cc0472485198636387291a3e195c00d823110ee248436e9163122a21ec1c5887307a60f847048d390d1e09ac1328d29168654aca9188150ed2192433086b91a860d241908b54aa4719fc69893831a2a547e0eb940c968734a468f83d307c200ec3318d17068e192418f87691686205433e87031a8e1eb45ac4e098cea12dc3524923858a03fc17f488781f2459a43fc1471421116e6f385cf0bc207dc0fa91710a1e54941e983e5056e1ca401c81f703ea45c400d823b110e0a6c22d8cff1b1204244918e1905861a0402382ff10fe0942491c1f703ea45c413382691c8e39840e88675096e24f4956800688b70a6c0f884e30caa23ec5a28a93169e248c161815308ae116c0a78d8119de09a42578d92910f1ca436381f703ea45c46968ceb0caa221c69182691a7219d4a8f488785861a04023888704a134ee70495231a75382614b829b1c1154d6a9a82c505823882a9ac5e10bae173c2ee8d570586459aa99c1f703e603e2a98c1f703e603e488682bd01f64e12a97d1bd00e154b6207843aaa5754ac27084dd1a5954ae69a84e31cbd54a63e187f2a4a7494c03846a18d4203daa93d163122a1a8aa92c1f503ee0062a91c2991a3d548607d910caa3f07dc0fa91711a5a006c01c8ceb1a2e12bc352891b071654740e882671a5154760fb81f30002503407d80f11a29546e12b82590919546604e81feaa2f09541d48276aa2b05b4a89c3b503c11b9e37086e70c91544633486670aed543e30b87a903661682a86c7dd0d9e178aa85c5fb010e01fc2f183d5041954262f59440a6cb05d49b255078a6211842655505835606c400c483b8c0a1f5c0f485eb1075540e2a88578aa030d14a6f54ff85120b92a7ec4290c2e06cc11054fb8996130c346848ca9f317aca7354f78852067c10e54f58c2e068410f54f38c2e068411054f1885206bc10e54ef8bd6539ca76d1230c4153ae3578481098153a605f820e854b17642e985a085430a941e282a0a9cf0fe404981fe80eb1d4403a54e5811a538e0688122a9c31b2c26b547387a20f3412b9472a9bf19bc12454dd8d821f4aa6dc25704dd536621782e78f4218543f942e385ce0f6417154d782ce4a3aa58c4032961535612a838890132024a64c70f299152de3d994b6a9a70954a68d2ff05c1533e0d281e2a99b199412454cb8c222014a64c42f0fe9531e2fb90e6a98b02e410454c382360b92a60c559027552fe21090fea97b10841ff83bf101e111aa51c3bf294552ee1fd83b1088d52e637f94b4a96f069c1c354b5883a18343f254b38c2218aaa58c165040d442628d9108a18b108486254af86ea01748a2545d85de5172a56c3fb088d453e068914ea9570ecc22354a98f461fcaa53c7d71939) (ReplayFast.packedGroup 6 0x33b422d84d90ded474625b8004a323464425784b51cbd464668284a719fd452600284b7229145562f085d70b9e177470291551cf945268a48dc919d6342467a91558e5e19d432995272795452600281f503ee45c425b84ab19fd44ae1f283db03ee07cc07c9155245536e63348db8a24b45241394eb5803a3aaa759c37504f13abe72d8e591c013aae33c91aa8dbb1b749724ea7821e042469a4e818212346a72cc0492781395603880491bad343e02a893e8cc301ec07f88d6807f1fcc38a40059b9207d40fb803f000a33ac67f917119ea4f2c9d991631a1224540fb81f522e233d432986a9242a1d0c68086611a0900166e98dc900ee0f940fa83d303e207dc8b882b1000a347c32980211a1e245448d9163071608cca8e8319038607340e98d191a2e373e01d921a9a1f07dc0fa91711a3e194c35485bd242a1d0c69f8d311a6a198625c92ec800b19a433093cb1a1e458c00289150e821aa2330c10903ee07d48b886690cc20e2c48d86a90b7a1d0c7068fcb1b7313e403a4661803a07d40f9800700e2070c0eb81cd008e37f46d086611bed343e32993cb22ca2daa002c109003a0a5c9e593f9276621dc43d9163000a012402388410716245405186a909b21c843798d0f0d9239f201fcdc9007e01da687cdcf0d261a5c7554377809211fa01fc03f10620e2c893891b0d523a9c8c8403f9a1e008c7578651007e449c48a86a9257246445b592150e421d04339867b1b72373c6988e7d1d0a386c966837727f6358a6e7c5d70bba07dc2468dcf1c4a16847558d4727ee4b346b84dcf9fb6373c9598d3f1d0236d26e7cdbd1d02352a6dcce511caa4acc72c403f8046194422788c708b2158c2af8dcf1d6604240038071038600fc02381f11c464a0c6c0403f9d66001c0e681c303ea07dc1338db9007e00626dcc1f103e636e2759c1f11a2e350c19f817b0386076403980451a3136e6a57817b067e36e2687ceaf19d633ec75986730cea19dc33d8d091a1e33e41bb826527f6099c15e8ced19ea03fc14b93cb236e21ec0a98ea69d6700a432881f503e21a9c8e6891519de449c8b184590ac6503c2af8d0b19ea0cfc01c817e9d5f19440fa81f11d5e1a9c8e689151236449c8b1838b1d6633ac6778029281e11642b18cf50abe342c01c834502fd3abe33986750cee3ad441889151d5e3acc35486c91a1e1c843a091d11a253ad60fa81f7224e458c4638ea70d52246c1c58eb319d633bca078cf500720062759c02303ae001ca8e4eaf9a1234fc01193f49d4f19ec33b86750ce6194439087411d4e342468792b31a253a9e011926108ae13647578ea71d664acc75a4eaf8cce3abc9578eaa9d5f199c3b787b71d5e389c74ac6c923812d3e3348b4e9d0307340034d9b8ca2194c715803d1bf12dae33b86a696a709041584b4f89f211c250bc0491243075c03948998f3254a43bd487f85c203e2036c87500d91b7e36f91fe80ef372403b8de2902b01140e2806c8ed30f4c0f883e115262dec0a78769169e0ed41a3476990fe2a4a22dc07b01fe028a03bc07719e1027e24786a880ef01dc68d40918d0e54c203bc45b2a4a006c1e983e5056e042403b8091102a012404f813f1ad254cc15e82dd1c3e1a1c12895311102125c8b18e6123fe00f4703413f80921ce432684a30cf24eb204fc04902120a6c00d807b11321da4730803d0076381c6c991ff10e621dc43d881310820e2c04f813f00d91da608484970ed1226639c864d094619e490292cc902b006c40a8109053639e439c89211062220444c82ff057a285c01d8d8d2a66358c95f940d1c3607140e8869504ca36b41ba8e4a942f17842e7850f1cb6138c257899716fa14fc5b749218c9a17840fa85d70b9e17740fb912722c647fc70291711cb6138c2578456902b042414d85e10b9e07dc0f986930912123c25c850f1242285c07c910d05ba14fc40a84e316fa1ce46ef48159cc2205470c4a178536357c6b484e30e72265c29f8b7c924304243b48e610e724dac966409180ee042414d952500360f4c1f282b70bc2173c286809109c254ac746803d0e723f2c9e5887310ee21ec44d838b05fe0af4a9981211ace010c6cd940c812317842e7850d02120a6c1e983e5056e024240ac0470cf654c236fc87b0716001a048c127132d01de084829b08b6549400d83d307ca0adc2f081f10b9e0f8403b82270cae4de4439887b0716285c40a850d0dbe0124a00806d092e127472f8e9500760d3c6c8832715162d3c048813f10251b7e2f085cf0a1a195c9bc887b071621dc420892110e6042414d801b07a60f9415b8b53091e2dac0368d9b02424fac73a873d09c21b7a6cdc01b03e2265c4b884e12a56024401d8813027e36425b5c0050086028c2708b6a96a7195c9bc887b071621dc420810905365004966800501461384a958d671cea12ec9f5481580ee195c9bc887b0716116ca92801b03ee07cc8b08b5328024b3402480471ac6205470d4b53942e12845a94d3b86422d5a5a9c3d305360f9415b8e81044e0f4c2e783e10bba12b472d803b069e36342bd83270ace2d4a50bc65726f221ec1c588771082042414d801b142e028c002807b280201b424787c70942075c72593eb1ab52d0e25084b31ce9285e32b801b07a60f9415b84e1168600ec50b848f097e12eca0080491ce9285e270865726f2)))) (q (q (ReplayFast.packedGroup 6 0xfc67d8455132b0f941e9888704d20ac243fc03f19f608bc73a8d051b92001422a807707ca07d41e981f7092e221c72f917105610c0e34391aa845f0c0c117851783ea07dc94191710ad108be1818cfb0a2e34c424e8dc9007e3a9c11784d900ee001422a865f235619fc69f87698d921d3437745179b92001401f8cfb08aa08bc26f851710fe0c0c72d849d00ee26543a68768932b00fc67d84c3190d21fe26c80770cbe37243908733255e399228bc303003a372401f8ea7045e13640028cfb08aa01dc1f281f507a607c40fb917105624a5443f941b0e66145c7068e7d0092466243fc1f703ea45c42f085d70b9e17744ca8e05052e2d0c43f499583ee07d48b8849d10fe0a5c8d4487f8d7e2dc2181c22f03ea07dc67584df19fe45c467a801900760c0c677422f807e33ec2f081f50b9e07dc117887f19ea45c42848d0103ee07d48b88cff0922130c63c487f87a60f9411382b1045e33ac6e48297007e0c0c67781f503ee2de4965919e86070f4c1f28227056233ac6e48297004e043467d8005007e115403b83db03ee07cc09e89951a121ccc4cc830310fe04824cac3d307ca089c1588dc900ee001401f8cfb08aa221e32f9274845f00fc67d8b431b9200fc753800519f611541178d31009207d40fb88871a3e45c42b48d2d119701c4418912723c1221e02480770cbe37241f283d3044e00841588071106622d46c992751a7d08be6e48005007e33ec22a80770bc20f941e985cf003a221c11389a9056208bc2848e5b252a1da69c78e64845f00fc4658dc9110e0f4c1f2822705623a9c67d81f1045e2a4c4cb952516de048401d846516f61da49028d8c845f07d40fb801907a60f9411382b11b92007401f8ea719f607c401d846108d626545488b73024248146c68147029e000443a822ea40b00740fb81f300924e3ca0080710c6620c48b1822f01f254c40a78d811b2a09549ab48879b9200fc0028cfb08aa01dc2f083e507a6175c2e785dd110e0ac470291a98cbe4e3c94c4887919600746e4803f1d4e01dc0028cfb08aa17840fa85cf03ee45c428491a904d2386c0238071106220bc41f871d08b6490c44351a98092178401f85cf03ee07d48b88509119600746e48ea7000a33ec22a807700e24e3c418883f08b6221e13481f503ee221c4389294910f17841f285d707b6173c2ee81f703e60b844434d938e6614a2465c8cb105e1c744188dc9052e0a4401f8ea700ee001467d84550cbe364c8d4938f240a4a6670692758d921d343785205a71e449c148801d0bc207d42e781f722e2142494a8e6523c33a0422b51a9852e0a442f081f50b9e07dc70191710a124a5473e924304d2386a6c9cdc9007e001467d8d9308a9232e6e48297007e001467d84551196364e02480471c3609a470148cb9b92007401f8ea700e111562f081f503e2173c0fb8d391a0e3a3473c801d1d4e127402491a911960a5c70391710a1213147308abf011e006401c8d9308aa20c40384455a24e205c0a18454919734e46838e8d1cf23a9c8d48049093a00742f081f503e2173c0fb91e11c0e45c428484c51cc22afc5b78019007209046c98beb028a053c03788cb08a947868d48049093a00740fb81f3271e01c4a008e9d106218cc41f845b1ad254c407c82dd1c3d46a6024849d003a07d40fb84df1cc245c47039199a8023a0631991aa99f7001467d8dde935312a44d44d87895a12cc72f4cfb8d8a457a5aac1d71c8d21de0eb8d86860733bc1e983e104d633ec1a393e1063e21dc5aa889b0eae0c0c21a8d129a7701c48de924299f300ec6c84ced9b2207447274b65808e4a9c92149a9a81e4474977403f800a00fc6ef49a19a46388470d86611aad00fe1e983e5007e0ac40fa81f710e11b1e17095328ad300740118d2c807f01dc6e486c70ad23a0401f80770d8e15a436287591b920f941ed89a105c20b941349383250609ac4d48ced252233e46df8d1b1be60a5c21a8b6499db1ef467649a987a60f6c22149a193420f4c1ed91dc934354cc03b87591b9204744c8c9911336264c17789c493370bac179899a932326444d482f91341342e33f91aa99f334a47258e471bfa012432e940099db4e0c9488ced139a2d9462482fb137d33b607d8ded2352375a363c75909f21bd22b4c03f1a1233ac6e483e507b615a467c82e10d0254cc8f08cec8ad3372401f80770eb233ac0fb81f5003215a4684826b19d637241348cf5052e1f0c3634b99a332028a2b4c56904d609a467d8d0b07a60f8467a8349052e34ea2b4ccff1a16196468483e507a60f6c2e783e10bba33e417082c32a6633b40268b99007209b4677857f069615a467d4b9999f233d49bc890b248515a62b4832317311b1e67d83d307b6344c22287310d8d00fe03b86c90ea200fc93a9204a52312842568e5aa507008400e8d1ea4eb197c3785205800a377a8e8c0392a0100fe002803f1bbd46a602491a924e145262c18376807f1a2403b86c90ea2175c1ed9149007e177434483d307ca0ac403b866b0d920f843e19290a29301dc364875107a60f94158866b0d1249d2002c07707ca07d41e981f7000a45248e8920522e20ac46dc5205891e4bb425b8d01092a33fa8e8c07722921b24002848f1b920f940fa83d303ee46443349171056247446758cf51a0a0a5c01393cb093621dc680884127d6) (q (ReplayFast.packedGroup 6 0x356447991ab1a1f008c0108e2b1bf234262828cff855a0332479c047001a006ca9846618a2e379c33d80472365145e12f8de303e207dc70b8e1b1c4201243978e591bee19ac156803504ee0924066833d09fe388c70e864f2405097e6f180051352010428b825f00b2015c33088f319fe34246918e1b1b4a007433c8071105e46849624d09800a097c02c86611bc6145c4798cff00ae01044d4867b1a1200746928d311a3236e469f8d0f237e193c69487bb1a85342633d8005008226a4038882f0e3a4ba468482c3235638ba684c67b135246ac73e4cff800a01044d48e371a72387c74e801d1a75198628b8de30cc223ce67f84a11b4e39e2330c25f0cc2378c364800500ae016428b8041135223cc6848d311c3636b400e8071105e1c749748927057a4fd47424d0993520014020851704be016402b8de30d9219844798eb51a3523ce73c8d391c3e36cc00e868711e601c4750882f271e4fd2330cde30d92001412f805700b2145c02089a90e421d447038e610cc2342415e84a113520014020851704be016402b87210cc23a7c69c8d231b7219e4974876f0e3a350c48993349d3f001402089a9003a01c4417871d000a097c02c80411bbe4ba46e14e61800a097c02c8de30c9219ac1394e079bc61d4439086911c0e39e46988e1b1b5a39d4742801d096a54bc4934e079b72007470384a11c3e36cc4798ea09c0f128c9e14db99a7234646918d47094623ca684c25f1bc61d440f98d088cc339e46988e75003a12d49e1425f8a2e001402089a91bc6097c3308e791c5e358c698807b1b4e4b34417838b0e3a211448d92bf1c36037415e82c51cfa1a5493487511c5e4c8473a4da7896a39d424784af22da396a330c005008226a433084a30cf24ef433c84a31a2a49246d34d698ca2115a330c005008226a471b8d391ad200742508071105e1c743308db300ba387c363c68711f119866f18e371ad234e400284a10cc23a7436489a900820074038882f2342097c3358517030648e40318ea10d2a470436382bd0f321c7a363c4a100820074038882f108a4bc212fc517000a01044d48de3250633fc038883122c6097c73c8e2f0d8e03dc701425f93524a0c6f1851719fe3aac002827304be01744d480412506378c28b8cff00e220bc8d0883122c638dc7038d391ad236cca0794010cc248e4730865b1d3a3a849948e9e99ff471467f84a11cf234c425a84af1cea396c6dc9154a70f355493b8e0ca6af33fc7178e371c7619d48d54517800a018428b8272a63712e45a752c39c6e12bc7154d6f8d02490c12882cd1ab1145e1ed800500b60f9403082df0082378c28b8e3f1c8635bc71d8e2b1c2e356471b8d25095e4e1a6b7cd6f258635ac6b48d572636357a961cda7105e0e2c38e891b247a23f49cc8e9ca47b387c71092b91c31390e25c916c9c7f1b243498db18ea21c626b7cde3091e45b425b873f895a398228bc00500c20f6c02d83e505be26a4090873f0a2e12dc2598e8c8a2f016c02f8061008235bc69c8db31ad2387c28b93569adf0104030805f00b6036c6b78cee81b7359c6d88d351c3a369c00e807b0582036a6b7cde30d9219ac349864900b6017c03080410e8638fc6ab8d511a2a19ec00e8071105e0e2c38e891b124e1a946b8864f0ede35ba71fc0611b4e20bc38e92bf1b85369e9668d1a8e7f0f6c002805b07ca018416f805f1bc6385c6ac8e371a4a369c719867b003a12d49c492cd1c7620c4417838b0d921a4c893871d12364b0c4938e2b1c8648f471f864f0d4a1c8439f87170fd239128b6c4f9119d26864d08e169b430e841dc81ba801300240ca48d98cd212dc2f081f50bae173c2ee81f700764a6400c8e0500ba19e46d081cd0b164b1446c915b22da522423a84f9099154063968c86a837069c0ef53f789fe475a9fac6910e314f062478070a71f0af49c753b383a642ba9c7c71d04a14d5e00e92cd00f6036e06d882ea5df0b040e5835b281a46f412652cb806e13ec8eb52a787ca0f4c0f881f7018e032c01a82b2a53b125c23e529983ea07dc0308018a377197401791bb046149d60e58000a4cb011c03840db908a1c7412680db031e204a902c4b50cf64efa4d2c2c1134947863068216a353016ca995199801a03e2466c8cd08ad3a9e32686a48dbb464436e8e5e9a5b38cc74892431c39347e867843a9a13049c07a4d018a7e03d267fce37094638ba67dc8bd086d33e644688c099eb266404e89d299df54d44d34ceda796227644e82fe99d74ab449e4b7b886a352a5b9c2c3253a490a5b7c4f9056d24b6250892c952307342c594109353372468d810919e1265e017865d281e447422b487f875a069c3d483868d8f17842eb85cf0bba34c414b8e048a2f35a41608e1e88ab37dc1608d54845f1b2493240779bee4afc703403f87ca0f6c36340059b920f941ed81f703e600fc1178d051d4e01dc748800505c2387407c82c3012304844d34005807e08bc6828cfb1cea012428b8dc91d4e34d4002845503ea07dc0488fcb052e09ac72789970032012443f803b092e397a4cbce4f1b2233b4036c06d27c121fe14b8071280220c432e91631cbe4f8467c40919b9200fc0028cfb04d2115203bc87f00ee1b246e48005007e33ec22a874d0d121c641178d051cea012428b83e507b6265c16f80911c39265e03b8dc9000a) (ReplayFast.packedGroup 6 0xb7c47984ff1c7e4fdc06680fb05220ab403891bb1bf2115441248f39c6623f470e46618cc2387402388f28cc30f941ed8e3f0cc20b7a479c90f0cf623cca9888fd9ace040ca9788fc91e7378c1f283db11e5243e6f183e507b6385c71980470cf623ce71f953105bd236628b825f2a4a00d413948c7820601c2412c82f07161c7448d92e924791b76023893e898b034488684c501f6046c33a872f1c3a011c36e451788fe000c12f8061253200cc28b80fb1b92040c412910d1a9d209641280610206131433a872f10a9209694c80350066018447d86ab104a38cc43bc1031acd209607d8de303e213fc0658291104a010c96d4825a6c63552355cd830206353a28bc25f00064a6401a803300c2194423f8de310ee145c6c18d7d1b224ae427f8d9511f61d446a7804323760a4437a45178a2e20c489388c680eb03dc333829100e9145e0e98000898b17842eb85cf0bba459c3308e9088ff097c23f84c5001a00dc01980350a2e1aac6e48743104a23ec46a86510d5221de00681f3122a246c8939163071611640388001008a070c46c8d771c1221da46cc8d9121d23560f98e011b12194c73286750d4a245448d91630716464c00088151c8e070c7048da8904b1d0c00680370d5600d40198de311aa38046c48d5f0ca6010c03888310716458c48d82330d4a0c9c33b86751cd239b44128e6491ab1d0c00686ab006a00cc2898de303e223cc8cd84d9024a032c148893710620e2c8b1891b01ee4ae49728d7d0cee4c7c46a493780e2010c6a948f383e623448938839122a01c400092e5008601140e186771aa235c41c0923091b3052411948d59c1a384470788258d921dbc33391c08d5707cc07d810f020a474c6ac4517898a003428b80fb021e04148a8451784be1314019847f0a2e01c4000804703a6360228bc25f098a00d4019803708fe000c046838b1236145c41280470d5520961c5891b1062449c6f18e171c3248f46c087430d921a4c98f92e51c4619dc3338e250ede1922355c6531062458c11980f707ea0e2c48d882f0e3a079c9f8920525d2339c396827d058e4fca28bce011bf237dc32887430cf61a92262c47f0006097c6f181f503ee4a6426284d90a0a145c355882500e220c441791270e3a24dc8cd8e1911fa006402d8d0e904b07d40fb804100311aae0019299044e09ca28bcde303e207dc07d810f018a23cc88e8936898b000c94c825f1bc607c40fb80cd055a09ca23fc00304be378c0f881f70036008c010801f104a4a64087874300ee14140668291055a37dc35591b71a1e0af48d440779c02362433582ad04920cec13b400384be378c00184c508fe006c0118021003e342403b85130a2e1bce2828dd28a2f07c40fb80cd055a1bcc70040779bc607c40fb88d71a4a03341568e011afa19a423a857511b2383c03b91b1120911fe6f181f103ee11fc46a8d3b01f6031c9fb80c51a860a4415688d10a2e3f2a69dc8d508fe3aac69d4d4389b235a446b4d3b9bc607c40fb8e7509fe4fdc08d80cd1ac60a4415680431c0601c443a80f691ab11fc08788d51062395246ac10f1bc617840f885d70b9e17740fb912722c623546e9919b09b2033414882ad01ee3aac70248d58a26378c379c4c924f511fe6f186c9001a00dc019803511aa1bcc26c80b508fe449c6b48e5b11ae380469cc10f0e86396246ac0350066003414880b308fe458c07b8dbe88ff34e40fa81f31062235403880730206070c6eb867908fe160c88681b91a9e07146a84d3983ee07cc02480470086386c6b182dd01dd1bce01a8033006e07c40f980cb01f61bcc41880710002012402380450386396c6c68e031c3636b4328940b1c12392a379cde322c634e46c48eaf1c021c8432982330de60c9c3338e689a73449c75588c71b1913166f181f103ee38bc02484c5104a01c4418838b224e458c48d88f3126e03346cd9214926f136427f85051c66466c71548f39bc60a4415680f71bf120960f881f711e513160248de303e207dc07d84c50036008c06385051c55131607d8de303e207dc26280c727ee031426c85051c660a441568e2b233637e44688517904a03da262c0fb0cf207c401a8df9126e00dc7158d9b0cf2136492884568007097c6f1800301f6145c7178e3b0092131400d8d38898b38ec0f881f7018e4fdc06285051c66131437595009a7319e46f181f1006a366c6fc92031c6613fc49bc0cb052234e228bc0fb1bc617842eb85cf0bba040c0878517126e459c74893f7001a443269cc0f7234611f249bc6791bc607c4397893711ae475c065801b006e00d41488e010ca61a8249bc6790092477c95c45179bc607c473e8e7509fe4fdc96580cb003600d472d82911c064ae48b280f68007097c0fa81f103e6145c49b80031d5639f433a872f1a724ae432889151236449c1c5845900e200042af8041008a070c6d681b706ea392c0e892571b1934e66f181f503ee396c01b80191a1201049df4d2591ae07c40fb8d0f018e033408d8d1b855a3f2a46bc4ff0a0a397a001cde303ea07dc00d80030046008468d8d0911ae517c6874d098bc207c42eb85cf0bba07dc7028d091cb5346e0f881f71cca34247064d0f83e207dc6af8d091aa924de12f8de303e207dc9ab88f38036343a330c11b2219145e12f8de303e207dc28b80470cf619847178e3b126e))) (q (ReplayFast.packedGroup 6 0x17c02d938105be04842b48071106209b41638d231a3234549778d28858f0f841ed838303e60b1c70c8da51aae137c03d8989059626e2163c565058e36a42628d508acb391c6ad84c589be2692163c3db07c20e3c1ad92ef0706357c26f89b881b7010473a929900be016c06d41e789b200144d48dc9007e378c001865f07ca0f6c2b282c70d1a4a6402d82df0242268ca9a86c90e9a1c5c0f38648858f001402089a9073637240018de31a620b1c00e8071106622d42624565a33e1364002804113520e6c6e480031bc612ec698801d00e220bc419871d116a13143a686890dba016402b8e1b1b5a159474492b324be3a122b2c74527bd13166c98e7c8737372401f80031bc607d40f88049098a007400f85170cc226a42b492831a2e34d41368d2903ae00044178833106a468445a88af0d06351c3458565279205fc26c83191b2634fc3a692b316f60e6a2b2c0030cc2131400e804913524a0c1368d2903ae000441791a10d06351c345883522b61c746f1803f0a2e34d40028dc90abe16ec2df858b0c3e34646a5805700ba1d5c95985648cc313140108dbf1bc600fc262802303e207dc15686f30199145e010802303e207dc03b85691c0213fc67f44c5809200fc0018de303e207dc262873f0a2e01dc27f93f70236033407d8291055a01c441791a1270e46ec6af92771cc9145e39f84c50092372401f80030cc209a4412887700e220bc8d09387009201c441891271bc607c40fb91ab0a2e19fc14880cd09b214149c98e64904b07d40fb945e8cc30f941ed81f305c2198441293ef01e92096330887723551cfe2628dc91bc6000c32f86c90e9a1bbc37884d909fe141414882ad104a378c27f86890e9a1b2438c82bd106e0b7439f8877821e21da41bcde30a0a13fc26c8049106e043c70e88d728062dd49c94837809201c48dd882f1c321c74a01482580923f2c700810f11951dbe6e991bb1b7d1cfe02480711062458c7408230898b00146f18003098a1b7402b80590cbe1a2436486490e9a01244d48071105e468438e87190e2a0af4a018da524721e6471246dd8d121b243a683e507b626548ce46ab80f62222262c049135201c441791a10e3a372400184c50aca46ac319867f1a7e50041349386898b26a400280590989198633f86871c41159623b89a12a6a500a262c303235619fc71042c78cbe1b243a686890c921c540f3c5d707b60f842ee889880ef12fc5a7403f9b9200340028035006600dc00d80031bc601dc01f84c503ce0b1c135856500921b7435581d10e7e01cc330882f23424e1a39fce651abe040c9bf46ab801a0014019801b1b2a1aac68546dd9ca2356c33f93ce8cc311540e8883710f5159672d8d8d1c06358c725865d0206502a28bc831105e458c8d0847d0c6619fc1188e0c858f378c0018077098a079c006801b221a03ec6eb8d0b1bcd079e0068005006e123c163875909fe079c37a44c58006003400285171bc500fe2b28077001a00146f180030cbe13140068005006e386470d84970036388401f867f279e355a2b2c00d000a00dc03b92911bc6000c32f84c50496006c006803f0aca358c92c8d6a8acb011c0818071105e1c748d09243239239f20f3c0b303cd0b1e1638497095239d2163ce5b093a397a0f3c75909fe151a03bc00d000a000c03b824b03ce011c3468035006600dc00d800d1bc6197c6c382c70aca35f46c8810f00e246ec418882f0522449c38e93932486136494a8d948acb00dc6c38047259220c441791270e3a490c9f280351bc6197470685178cbe1316364874d0dde030437842c79b0e011c6f18d891c02397c0e9810f25922d949ee882f1cca39a438e86c90c921dbc736868511f254c46af4077800600348b0807684bf074c89440779b8601dc001800d000a00d40198037058e043c135825e858f000c0068005006a01dc6e1803700360b1c13581d3000220c441a912722c622bc2628e47274a37f2262c00d000a00dc019803504be17742e78579003613147008565263e383c3e183d30bae0f6c2e784450c4e385421a861f18c9131618f8455272239a43e193d51ce111fe32e940a88ab19749bb444f889e25640a38974889f053c0a48950858f003400280331af1097e72f8d911f964d9c72741e7801a001401a81f50bae17740f9917704de0f043e083ab036e168203bc00d254a000e6f1825f0006123c93d92c300ee128c25a84af2322235c72d81e7001a00d489241e79bc607c40fb929927ee033470c811b05220ab433d8d5f1c0223e4010890b01ed01de001825f1bc6123c93d873e80eb00d400c40039bbe097c6f181f103ee000c23f80750036008c010801f2532235c03b80cd08aa346a03ac47f0006097c6f1844f03ce0b1c33081e71bc6235c94c88fb006e00cc01a8d5f1cbe38ac6c48e010086040c03881d310624f748b180751cd10b1e12f800308fe113c0f382c7253200dc01980351c56399439788d501f6040c8868d5e858f097c001847f089e079c6f181f503ee0b1c8b884551f963a447198e1d0ca61b72163ce2b1c3213140238e2b1abe040c163807088ab19a49d342c79c5654d441241e79bc6235c04681e703e207dc006804100c2016c06691d711e60ab407d931b1c0201c46748e19058e357a227c47f0006097c6f183e503e20f6c0fb844f0a2e2364006804100b6) (q (ReplayFast.packedGroup 6 0x62361c6c31ab13a2642f843c9d0b17e46e44e81a19e10f26d3c6c31b4d39f622e850a9cf3100c8fd4e75a19e085a738d3c904f139b6a8282209cd3134c6fc4e65a29601649964e618c7a4a326efc8370f46377a72fc45f0995396e1ef83d10691396607580189cab056400c4e51899213e42634e4f8616391a725c30f0ef5391e12a83849c771b143e84e37861e1e148c04e33846a0d32717c7a125bd38ae18680189c4b43ac18786489b0717e422e8d830aed388e2fe820e9c4305b46b84e1f84ae03b4171428f89a2134c1474e1d806e132a70ac43f1c2a083270dd34b07d5386601a920c9c2f016c2634e1580660322708c20d087e00cc8fb4e0f90be0f0a706d47d06d138260858f269c0f0c3c1f54e0381ae085a6b5cd6b069d36e62008db89c03090c15a4dfd9a3e17026fcc22121aa37de02b80f29bcf433c21b4de3806e11d26efc619086220dc11090d50f42015c9714dd7802e06f26e9c549202d372622e85069b8720dc9fa80ce9b7f090415a4db985660cbe19783ea9b6b186421887f69b6705cc1074dad8e2619226d4c32f057126962fd89a49b4f095413b4da5850e4e326cdc8c50875365630582169b27101406182b69b231c449c64d8d8e1e1d7a6c4c18303bd33be2018cee9b0f064c30582149b0717642834d8182da15f26bec23d04f135e66a9875e9aef0a0c8614d7188ba15f26b7c6491ac6098c1c24d6b87be0ae26b3c3330571358e3ce87a70c91357e18593529ab7100c21f4d59846a09e26abc4010486355614182b29aa71c2438686489aa3106ca2e4d4f8fae44e21b5c49506d5097e256825e9a8f011c9774d438cf63a9a69fc1f12a1524860238920942f128450b46df804e1b7a69dc67926f934d624a92008df3003c37c4d318836523a31ac0610c69159633a85649a5b193c5b5439b8cb60e6a4cdc2f1133534a6024929c9a4b10aca5b4815803e2052691c60d288d346e1fb9440800f00740034d19880251b2288c4b70a2107be01593e0805b00b491d41ed809a496a096c1ed025901f60f7807c9a2f0fe45a749958c1a2652492c4171249345601793929a1f12b49304d098d264f3267fc1d9295d33c6202942699df17eca1d4ce9884649fa111c1f30445339e1ff820a8cc319ac33045698cda15a25dac03d24212dd620e90cd21922dd25bdc42329e52dd63068995042a1e440c185a096cb10bc3898259220d2d562f4851b0c412d3e2f895189687184c31549b98be210ec42f95189353233c93d82b0934b10fc106807f2279268e12d8272934305c41074995883a1f8a49bc255240d24963049436923f184421587f2921f17d429a86269217183486690c9042a0d7c3f1473f8be21cfa47ec40528fd23ee47986490fb60c3c87548f9816e52c2479c2590e1a441a46cc0b929ad1aae36086aa91af062485a48d58f460e1a465c70f1133200c06748898c16062c10a48779fce1f8a42ac427283920de30c84310fe520d63c5948089cb1394310482588020edc11a943f28d91dbe1ec83cd0dd60ada3b4c7a10f9d1d5e01d920f29111d162fe820c8e7f02540ff4717885e1c3c3f846f38f3e49ca36ec4310c32033c3f9870b24e51aae11a83b704f11a0e218930a8cc300d415682488cb313c428085e2878f199c74a436b8046194485786790ca2485401189151226449c8d084590b560dda1b4c36b078e0da231ac69b091a185c30fd209044117860108653215d16fe02392e88ad300ec9a445658c9a4bca28bc1f503ee01d2262c6930e290e6e1938232858f003424441e788ba132a06dc4f90ddd024602b80f880ef12ac42a4003800633c201fc02f0cba08c2001cde3000600fc06d8091252201dc5a140919b9200fc0018de307ca0f6c94c81e7000a26a402d82df058e54d4048803f2532378c00180db00ee0e6c2568e188737000c6e480db007e4a640f389a9000a017c02d8de307b60f9416f82c700ee145c346848f0bae17741cd87c10b4212121cdc4ad1cca2d545b242cb80b600620f3c0db091e378c93d84ad1ba5036e6e4803f1bc6000c1f281f503e20f6c0fb80db0eb201dc28b81e7253212f49c182df1c7e54d45da80190082017c16584ff27ee033407d8291055a1dba165c3db07ca0b7ca9a83e1135201c4418882f0e3a21141658d6f0e62348c6ab8da51c4e1aac3e48383173d0b2e2f085d70b9e177469f8e2122ce4f9c6da40db81b6079e1cd8dd681b700fc0fb81f50032036c0018de324fa00fc94c8dc907ca07c41ed81f70082017c02d887705be0b1ca9a81e7055a09b406684d9098a008c0388831105e449c38e892508ae34b416586330f8609447138e210c6a1d1438244c59b5238647328e470d0246fa165c02308ae18cc32c82511c450b1e346926e83cf21dc16381e71cbe34b4011952e858f07c40fb8e0d1cca00848dd8071052220c406691272729079e0f881f70e66079c14880cd09b20b1c921937b11050b1e6fb8e190042247c9c941e796e637dc8dd8e1881b70e6c6e4803f1bc6000c1f283db000a26a406d81e705964a6402d82c705be04848e2929519dd0b2e01f8dc9073600144d480db03ce01046f180030cbe34c400e8071105e1c7416580591c36490c3b48e7c859726a41f283db1ac6048436e8e7d05ca4d1a163c03f1b920e6c00289a901b6079c0208de30006197c1f283db2532) (ReplayFast.packedGroup 6 0x388a4d0c5fb080a02f44d055778c2e48faa85c4272a1555d61318388aae700e41585571817e0822ab7c311126d55b677a849f1de555ae3cd87a529254a7634b87749cd3174c73445198a320462435c86b114e4a72ab4c27d07ea20726c9c6eb1b254a761828393253924de1d58936865b04f419651bf801e005c0be4385884e095420e860d126e46fc1c2534187fe4d02707c3971c1e346aaa5c2372a95559e1c88de6aacb1becaa1556384720ac2ab0c1370bc5554e11c82b48a1f17e428795530a19557e3958fe084e308e4138555d8782556e3608276aab30ac4364866b0ddd555e00b801501e555563d0923eaaa711742a5555187260d9aa29c3fd28a550d62099434aa9f1ecc91f554d806605daaa5c0c1056155263fc946aa86f1074a1b554786260e12aa2c255084e432aaa1c2552a83109c8834d9b8822366a96ec7d325ba1f52a9fc5790af61e1c238553d8a96405a18ac7db062a0faaa9dc0170022031aa9cc017018d453e86690c9229d54de37d87e0aa6b1b140f3553388424772903c3f3240d0cae1828391065554c61cb93531a3554be11b8278aa5708e43c75529846e030415a50ff884643faa92c42323bb0ff48ee551986220e1aa68d519117523a63ca88e8905720ac1e154a187560e12871c4a10d0e438a939c42b24e52d3e1e78386911b52844468b4e8fcf09541744445883a1834210825507465494a68886f0ff2253422283cf07a20e143f382e0aa4f1b1413b54d1884e09541d1952510de25344ca94b50f221beca6855258746107430691e1042a03440c1952390aa0f7c49b552190064b0aa8fc311126d4eee1f582d785ae4eea168c24b05a147a620b879523d22492a8ec26105bd47563c191d4aa3343348f0550ba19a43248d883df229d540633282b49cfb14c473e54e9a816176467054b78f0e1e0c6d654af8f0e1f52a54c3f70bde053c0fe5495881610ea8a7c41d229d361e20a8d86a91f1544911548b832e0c5a450c68b0f69218643088a1065151f60c9860b06ce51f410a50f788421112195c43721ee0caaa44c7870c9152060828ed6853f0fc414f4dad8e2236b2a3fc00d02f151b61a580390691517e17282e100b2474aa2ec013001a0322485c41712162172a23c60d083a0852a22c41d1215478620e91e0a88311ac0ba9136a87f17e428785d90afd50ee8a2843ea86f10ec8679290a84f1204264541f851202b4984541d8df6034417154138aa2502e22e9136835f06bca4a54038cce1bc29fbc16f048f091c1a653f580ba0b8a6cdcd9b0fc94fcea5a841d0c1a51129f8c25905c54fbe18587890f0a35ba8dcc7dd23714f9e2a893e58bf211742bb427ba19209ec37d94b484f71f5c20a81eb219a43248f0836101a222c413d82e4a7c306bc0d48018a7bf17e48694361882e18344ca83610429381e3ed8e06a7bb00cc01a834ca40b00cc902516f8bf245ba9eac4311d554f3e00680f2a77702149dd4fe78bfa100c7f353cd8ab2178a9dfc3f108794a9621492a4a7331e2c2fd9398a363183420e90cd219246c29dec42b29514e961a3866f06954e660b990d2851f0a3c1f54111a82604429cac41108794e4e44682a2a71f015c0db53898d1e09929c3c61704494e06212880729754df635f87d4a6f7137468a42d388361bfc169537788464352432c8651299206640c8072a6cf1b043b353638e161fc2370c7070dc14d5e2ed85cd0af14d4e42f843aa65b17bc99651f9a3f200348ec53498d5e1d8299ac5ef07e64cb60a381fca653068ca4a531f88ea4f2401b82b0a637100412092b2888f108c22351bf8f22060c8df530b8ba602ac0454e4b8aae1e6c3c28e4aa367107430691b32969432e20e90ca87070c2c1c152f98442015c86a52f3880205bc05e8206859b3f447af82cd1fc94bc61619024a5df251c49252e981ae062c7ad52e58aba178a971c86f129a265296fc60b083a24940c991b29c071064701433386660faa451c8a310b94b6e18587a30709432e14182df220e034437d90cb23c13a7e30c8e9ea59b108486352cb891e1a9a701c6ff1c06432e86594b4a5871e8c41b4d578dd2355a959c0bd05614a963d481b3070d4a760c483669b6717ec6d952918c1a170292dc30b22ca43bc3ed925aa51b102c1ca843aa50749f40de487990f21e02732c6190862399293ec30d025e0d1a939c7b30fed496e18590ef084e1f746b746e18dc24e3292bc78b02da0d323f3c7910df61f9a928c08d247b08d415a523b8d7e132291cc789047a0d32908c6eb05691b7606787070db9481e744873ea40b08ec1a34441812a1102901c3f30e7d480601b8578a3f7015c0ee51d78d8a1f526cdcd9b129d47160d284830b4546fe4ca91b3a19608528d8c995283e08528d4d3af234717242ec850ea33f213c17b919aa33b1b043af519b917a10f28c9c70f019d453ea5a914f23c146466f98df521dd45de2e3948aa2cf1f7414383eaa2cb100412187890691380e3068e02a2ab1afc3e85151833a4be2711c0c31c45452e4018f68a273090c3c4834ca253200c2b85125832e51d288ec5512441443620c8216a18707d418690ea9cb303b472c50af848205a41a64fe782de53a275ac0d708323652446c88d10c53abe12091d89d57435403f8df89d4f1004374824305713a8630c8ce29d3f0fac86a8e9d810a37e2748c15d02de))))) (q (q (q (ReplayFast.packedGroup 6 0x16547c648ab9a9a1ef43dc888311e222b424792a31b7a24cc35e868b1dd64ebc467855f0c720c8c7618595890a1e6c2ca8d750c9118e61ad8399115618e438e88f691e342942598f1c915b24cc3de8883091e4a8c6de835b0d7a0c8432d88f108e6157c31c81cf073118e645688ab12621c7431c4dbd9f8212cc7684d7589a2483a478c01b0076595c4784d4d8d7a1a2c6a548838d7a1a2c4418d4b8fb61f7432448839a96220c9c1848f254624cc3de8d4d1b7a35d49cd8e271a2600746a38e449a9b123c44196551106123c34582c69a97220c9d087bd1a964e6c79e4d4ba7421ef4499848f11064a8c79181cf1a961ee47a48d4d06b6595400d803d11e23ceab2ad6590d7a1ee4345847308e213dc275920f2ca959662ca94429107220c3de84a12015220e3de8ee8908307b422d88411105463e8c7925ca117596425084b32115596678a84991e21595e0eb81d51d8559568698484a56f007495b5653804201c27fbc04500e524ce3de87c11fed1e0634389328c731e0431c92889f130c9c7c456519d1242dab27c5f5286556cead99490ac9b3bc42498ef2ac9717642e58576ac93183ca3456478ba2189a43bc60510ed59162fc8576a8ff0054a3f56438bee083ab20c5f321a535ae20082351ad536a620083df1b5158fe1df880d26f958f6007800d2b394ac6a8886ef0fba4ac2b1dd2630429222668d926311115346a6883c2ac730be49df546186160e7ca305637885a186499796358442065c72c5633885e1fc2b18c68d090958be35884c0ac5b17ac4bd562b87ee07f296dc3a125b558a61e091d69b4f0ea46d3512ba7d644aa50bc021142d1be60f886f8ac370fccb0d551f8752547a223c3ff088d44960ad91249b230a2c6c856278be62d0a1cdc02b073554261fb95089a13017c684562587ca000c36b83d3056d492602a9248a74700bc9d1535580ae4d52623c4031d2238ac1a74a4788ca4c9400c4a41948e311c2da8a40948f16e42d98a46ac47105c5ce561587e6585218ac1f5062932362d785b90b6a3232b10c411081a102c5d3561fa1b60d1ab0ec3f903fd586e1fc8b6cac33586464985a7191d58662d685b319a5495e1dc9256ac2f004c00680cc96b7345c5ad5615a6a607fa9b6c15926d92cee30286070c062ceab09c66d08e958462078888a34b103c8d2510d81ae4432062c013001a0312433c8670c41575634d8648ab1731a42d38c6e9e3f2ce475dc5a716693ade303885d109e43344808217020e18826f1d58b1d6e3aec0848f1e939700dc23849678a0a378a36ac96712be16bc4e543398672575475d810f1ec10a3614686d4ac1f1814274560d87e613a2b05c05f043d58262ec85cb0af5581e951821eac0b0fe40fe55b3ab66253243bc8770c41580e0b281e4ac03005c00880c8abff138c79655fd826605e2757c40105663abc15b55fb8822353aafcd3dd23b1259e2dc8966abef02141f555f58bd62b126d9c4031b6557ce2ba8508a64b155499249b987f226e2af8ce91087d57be1f981feabdb4ebc28549d193b214544e855eba7ba47da4b3c5ad12cd4db62ac936c953b2a7454782f115112a7617b82ed153957a634d86e6abcf198c23955e58bce31a28f3c3f115e50db620b91e706d92b7e56f85b513f9318eaf28a470b5e318aaf2c5b50b4e2922af0d5e114e2578e2d78cd2abc316d4aefc5a714e957762da8cd8ab7f107c210912e9c1356fc70452e5861a0f8c18792e4a1bf100c7158e910695262649c859c930b0ed486f496f930a25bc68b898894ff025453f55db8c0e20b410955d9816a0062992c30d26494db6186936cabaf103c21e55d58672040c0838edeaba71e341a455d18bd617a456655cf8bd2275aae6cdb508624a8c11055cb8bd6179c56e55c9879a1fda72ac0331ca9571e0668126ab8b213c68b55c38cd211b26f1c6691bc51eb621587ad2a8d3ade08180ff1d6d57061f983f115315206a4095c11e5a03f476f55c18202041475b486790ce0852a40cf611e3e042c75d43399ebe52047ef432f86720cba99fc7d906164cfaadfd5bf1e5a042476f55bf821a043c75b4e099fbe382476b55bd871e078a1c1c05700b20e0aaddc5e9164d56e62f48c54ab6f100c0f895b59c560faa7eac2c505823f52ad9c8b90c4156c602b81e08e8b02e43a255af8a3a2dfaad6c607081e56ae3108867042d0d962058364ab53347c10b4bb18a4614745d855a78bd2179c65555a587e226726ebc0131bad568e2fd8cf0ab2b0eb43599594ab430054006817ea9131e0ca44559f9a2e217c9df488d813a1b6c446559da2760792430c14f10c252a2196c77d0659566e1829568ab33068c1308388a8930ffca24559782ce083aacac25d04ed21ae20a886aab2701cc43a8230875f17ec10643a387460ebc18b52ff8756095497f8854ab230174132558f976a09243358506a71f0df41f540ef81de4e3a8fac2d723e948e61db9238a56708dc959558d817a058c103558188624b0c17381bc86fb0df4ac0558b9e4e3b5c07e8f5ea79f003c9e75589801e003407840ef802e005407755878cda1e3aac2c4c70a95560e124803903c9560609a8776904f0d54413547d860a1054a3e557f8782078aabec6670f1d55c62fe81632ae1547e0cc951e887310e4492557b8f165182abcc19323d152b61d794ac9cdb185c7364e23880a) (q (ReplayFast.packedGroup 6 0x24ee3298d3a88b300bc22c4927874245e246dc12713c1207e33d810f0e8634ca3c0c2c30b7d158e08480472709138e9938562805300a4271469d839e207a332c049003e0744039433d99161bfc64340db867a036c24792410f01036e3c080db19e60cf4134869b0cca19ac3378de1124e1a7446d8e388d3b1c843ee87d90d39249e6f490350d51236e3ee87d90e421c8c38a8e3c8d3b1ce439787151d45036e6ea80db0d3a0cf23c0c0db1bb11a763388dd90ccb1f743ed95d481b733cc06d833d04d2378206dc33d0fba1f6c33c84a30cca19c48e0869d0fba492c35487210f02236c2de8e9301b63a8a46dc7dd1c72036c71a47818e861cb471e469d894619e402491de8ccb128c024833d04ce199434e8e291c92394c3c0823b046a35d401189151236449c1c58d6900e2136407d8109020634ac8fb8d5c8d3b012469a869c8f0319bc3ed878f0abe35d48878d408d3b075c3328e6b1c5a128c33c80490f021a741bb478191ba236c41c891b00e6001c49e801f1a5e398c6c58345868a198234ec583067a162c6d5838124e239ba1c0c7db0fb21a641c087b48ccb128c33c80492369144601c93b0867b0cf46e244c58cc2049a19eccf327a6199434e88810e3a449c489833d1a6e4f4c19e8f1d27a61a7438e8913276a131219ed3d3098a128c34e871d122622141c58665067a144495a8e408a2319949e9869d110a0e2c38e8913098a128c19e8047256e595c4828d451b5e1984752433d8ce21f6c19e44c58d3a1c7448988850716220489393d30cf619943ed84c51a8619c43c0833d867a1e3c69685750f8a12dc288893b1b391e0679d89270c9e1e0472084b5264113162628d439a6e3c7425b93e89a6f1f6c19e866f0f1e157c3e28d411a6e38b26a0c651095e49b269bce73096e24ea262c5131a6e1e0469687c5098a12dc3544d378cf634dc69687c5098a1a8a69bc67b1a8634dc6a084b91c61350e965916c9a8334dc24784b92cae39ea69bc67107ce0f542e685db275e4c042bd82b72b25249e49384b50d4a1d0c7a449279c6a39dc3498e930e5e1a8a34ed3d3096e1a72262c7210e823ac42628e8a8f0319343278ea51d2e390c741469da7a6199434e8dcd124e1f1469b8781127639ca69bc0231a6d249e9e9869d1a821e046a18de88f03011c33293d30d3a373448d838b256e244c8d09243257e19ec12983530b7e0af47338d611a5e01fc6a489271b56015c6b28e5d0f024a042c180fb24ce01c400f8d8a9acb1f743ec8f8c9a93399c3ee87d91e7a39ba6a1d3d30d3a350448a912724c1350678e93e89a6f19443ed833d0cde1e3c2af8459221e4fa234ec69d1b9934b633887db067a1e3c2ba85111b091a7602393d30cf6199413692431bee34b47498743021e1a7419e833b1d52365c327801f1a671a9495692648d3b011c92192bf1ada19c433d82530fba177c1f485d50b9a1a74756929d1cfe4dac95b80011a8219847518d43122646843c0818d1b6e015c699469d808e490c95f8d6d1e761e44493869d1b6e016c6998d4126d64ada699c0470cc201fc75191711a8604bc48d8d970716007c0384d2d9bee4f4c95f8f3b0b7e0af433d804704a619943488d331aca4adc6a48d732cae34b46d78dbb0cc24c8469b4dbba6423a3a6d7c6710fba0cf411a8ea51a8a141437b4d73a7a6199433d804704a64afc6fb8f3b0d2234cc2df82bd1aca0d4c48991a12cb1352602392b706a635cc74c8d490e86043c0388001003e070c6cc833b0cc240846a1891323421e042c1818d1b76015c8884d658fb20e2c48d8f229a673cec3488693257e35947438e77124e1d0c0878daf26d6015c02392b700e234cc00f807f280a363a6fbc04724864f4c95f8f3b0b7e0af433d96551226246c1c592b7274e1a4c348965b1aca3a1c6998927023601fc6fb8daeacb73cec9e9867b257e011c92196551226246c1c592b7274e1a448d0825306a61994b2cc7810b0619ec962851124e236ec6cc8d7300ae499a9d3d1a10ce235b46a093a7023601fc73f9281258a015c6db5655808e490c79d867127a6199413687dd0bbe0fa42ea85cd2caa1a4494e8e7f120a1eec7545655acae011c9218f3b2cb21a4cb2a56599e761a747218ea2acaf1ce46a156559e7616fc15e87d91e461a72ac9c33b17694f4e332826d1bc14ee68e887d0a5a31a7c13b51b5a3be4c8a87bd3d312312a4600f8a9089c7138c22b44c58fba1f6426250a5895e4ee281ac915224e343a332c2770d6609dc3328d4a9d631d043978eb09f1b1a4c38f4f498e5a38c43498e3c9e7b1a4438f4f3b8fba1f6c33886489e471aa4390871a9e3b19443278e6a9ddb4ebc29793c8919b137432a88cd0a593bae14c82309da3004c26b4931809a0b044984ec3809e4b4230fc3750c3d3a6e6eb8df89c8b1ffca484e27901a0ecc87b4dbd93d21b6c4eb4d758ca2125490a4d4d87fe081a689c6890d2a09ca498c67b236923c637f8d4e915b14e437587629157103c30384e89107184c21182208d170a64ac94595880243ac8b3871886471ef419190030f7a12b477443238f7a220c1918595211612cc9cd8eec8b2b40d49cd908a8647220c3de90170f7a0c8c24c900a8647220c3de83231d3612cc68943238f7a1ee44418d4d11e222b424792a31b7a24cc35e868b039e22ac2598fcb275e233c2af86390646) (ReplayFast.packedGroup 6 0x21263ff8e448cd70a0c16f90e90cd60ac2382c8490e09217e1f9885f1a89373e2bd8dcf0aed3a1e0c18e83a19a42d273dc6150fdd395e309927f21ae0882726c5f729650a9e15382ab07d538e6308871a86bf0d7c1ad903286bb3ed41ae8fa89c631ea40d385a29b1701646c54923804612a402389229c270a6c0514e05895a4ea26ffd0d51adf0f34106491f8c860e8418586450c7a35ba463c7a3123d1bde36486f686ef010c46341c5838a0dda6d1c05b090d366695f91bd2819363e8ca856b0f1d041680a8f67020a3b9a6bfc7a322fd344623080bf0a11343630792fa9a0706640d18d2a99fb046c8fb4cf78d96020c26b4bf1893a501a5edc4a926f5192e244864309ad11e630a87a10fdd116608291aa87c71d0c08793c487030e0476e84931db50e0625684a11ff10d1ea8e9241068d0dde0108ff6868f1164ac9951d1c721a7c23c80db0fba177c3ed85d50b9a176c1a38e050cf20e041f1831917b61a64324864b242a244c8d0837719ed2f6e2ed85df01b617542e68e05070237fc3ed87d10cda436c3c78d7f0abe075499d85ba87c754741a385db0bbe036c2ea85cd1c0a0e0423c8e3908b2564c34f83d507c62f6c3c8859d17e2587c3e84bdbaa3a0d1c2ed85df01b617542e68e05070238e4ac987dd0fb6384c34c86490c96491a1c0c0db0b0616242c58e130702368a1a3c4791c72547422c959301b61f743ed83d50baa1f641f185db0ca633f433690db0c920d1c33986990d4e167448a91631a062fdc5f8823304ba00ac5ed87951b31340e71c865308f25474ac987db0fba116467e866d0c92436c34c8d032852393418f8d8e9a07491472b4cfd88f238e4329959319fa4a5c90a891b071637441908a171a1933f606d83e307aa11e41a4959317e91166ac98e3908f237d4afd95d91baa1164726836b19f9116632994091a060dac7418e87005e194c3ed912722c6116401f82330abe0c643c786671cf60a647184d038baa176c6818d0d0f6e1674688858919253a1e48a8b6b0f6e3a1aafdd2412a39564e71c951d096e127c9208d02aa3b38e434f847901b609d2a1bc39129294a5e74183211c9949c65fe8b570db6303a871c1d721c538e66f087db0fba49c26fdc7dd0cbe1bba693c395286d348606d8d211bf6349c14e8e38a4e31acc94b524581b6384c18f8d9888f311e4afd4dc1808e594a23cc4792a3a564a23ccdf501b61efc9208dc119ee344468186530cee57fc90a89130b12468423c4dc1a48212dc6fa87bf01b637046f88dd90ca649c49228b6aabff127c68155fbaa3a3782705d569117934f633c8d429a43036c69e8d211c1534f614c82971a79129e2538c88abb3036c6e055d580fe00cc86b559381b609ca350c7390caa00bc14c86a0aa3b1f246fa4d2185363482a62ccc5178a1bfc6604bb3867a2ecaa14c589248d4a1607f8cec9d6f103c1f985eb03fe213c75b919a9d530e5c754522f8aa215da902c2fd0a4e13a2438c2b7056601fc4384383884e0a0c18590ef218607dcb12920500320e0ca8e4d3387be0f441a34ced852e33b2695c0a92bb1318e05892849497318c525466b8cd63a5228bc517000931ae008922e98cb34ac6998c7a971b136428a8d33190d292e6328c6b0b56292a50dcb8d0b6a286aa02c39f26e54f661c7950aa7a70bdc9df53a785064e9a9ddc0e929ed4ed617e874a9c8b0fbc9da4e29a19a432485a8e291c894ed61cb843aa7630e848d853a7885a50a29c2c7a91d494dae30b8d64a64318443f74d4587e63512316c5cd0baa18b27eac0d11fa923c63fd88f0a5b71fec96d531d8c0a34c296dc41b11e14b2e1fe94be9fab3f5416652b5816e0ac2956c53f24c937de3028df6a53b203435f87d2a4cb1afc3b2526184aa0b8a925c3ff26a1354636d8d50a3bf20349a04f3b87ce3cea8dac80d1a6d463e3ff95fa8fc318143f05171849209e26b2c0e91ac9444626f84dd1e61443e2079638a1eb42f42a45035811a04827c6c40d08793d267fd95ff201d3cee06d82b2911b0fe44464f23a00a162c7cd4f1d87fe110a775c40f07e643d2758c0e9265d3ab617e81169d535844867952c9d4b0eaca6a4ea38bd60fcc4554dbb9b76033a74bc4251d2d3a66403942c9d2f201ca514e63885e398a749d5c512013a3e29f81249d17171c2bf4e7f88620b9a73bc7c70af9212e2f5884a9ce710644444e6f8852067c9c54d818f163602735c3172775399e93194a89cc71c3c1724e5d8bfa02e41074e538d8a131a724c43129e539062fe94c491ab0c2c21588d49c7b125c770485f90be07f271ac423295538ce35f87669c5b0edc7194e2983061e442d14e2788564b6a6fbc51d0c4137163028e449b771ef46da4db78c1e16726d7c78f0fa924a621193d8909324a442480dc9b57184c6cec5f70c55365e14c803e9b170b740794d858f6e033a6bac42d29e535ce2e3843e9adb0d748c748678c0e10544334d65885a43526b0c3fb1c4d357621682209a930bf43a44d45882210ea260c6c5098113862708ffe8d17195c34540778cee01da69dc0451a75094e38e91a1263a094a6a1c6530d4934ee01081cb00e534de1ff9438932f137c4cb40298caa00a269acd351f3216348044d358b1616247d24d338a3631e2697c6571dd534b61d681de9a5714542908ca2927b24f4806849f200924f62588499200d))) (q (ReplayFast.packedGroup 6 0x4a47eb81ed1fd207bc7738253821e12cc0e9895f04d607920f7cf8703da3fa4015848f09763b9c804810f03a601245f88d0b0d1620c4812902122c60b743a6826b03ca3fd44ab896905de07ba0f6c5131fd200ac33180fb03da123c25d8ee7024e40240e980491a161a2c81290210d921d3496341ed9fd23b9c07d8513005612cc0e98127000249ec418902122c634ba094cfe9009b3b9c0269001095a0a4c80e804d20021974010804703da40240138f3704a63d9c9c19015021e04a449191bb204a136426e8291252a4082129c10304a50a4e02690010cba008402381ed201219ec25786a10bda24fc40f9021057a409471f9014809b008402381ed2012013480e86530cf60a4c92192bf204a3d9c9f5848f0972207c80a42938042220438e916305264f2c697848f05833cdc93d9020809b008402381ed201212ec02685611ece0b041bb8831105e458c38e8d2f04a24084319927b26f23cda2b0c1ed20124e0c9f5901502524092026c227049612cc80a804d04dd094e160865d04a634bc01f9021052215842f685c5203917b6023867b095e16fc38e82928b8b4a5481284ad0d71158626c84ff12464052129c87b071612b41bb404d83da40249c18f67097a1a3433193a11dce378c79b811d00420a5c026902522c21d4c00687c90a961214a528472809b01343408b7310821c849af41ed83da128477341ed9dce094c34380550042158480a81ed1e6e009c08485630cae1ae415e9021045e40922b0c02104a61a1c02a9259021e40946e08689106220bc8b1871d1a5e094481082bd24dd07b601082532742400432e81ed10e6232469782311a2a408414884d92d1907b634380550e3a490c12881ed204a0af47b387530e36046c03f80f52502015c92a425380aa407432985611dce008440f802704a640522b0c49f2039094e79b868700aa3b9c01082930e3a1b1c2df8f67057a046c03f80f300ae3e94129924900e50a4e0108653105e21cc489807104620bec3524129821e1ae203ec0211ece01fc0468deb1bde016400c913d2baa04a409989671f4a400402284a90cba01c48dd8d0b10620a4c8049127102e49b468a84cf00fa564c2f685a10c0215842e246b99b8246f435c568d8eb21bd29d6c72f0cea043c25a93ad0d4a011448d8fa50716575400081d31f0d5a2e0e981cd1f0e57547d256899fea3fa4815844b086a31223cec79d06260e1aa57c6bd295d48d63e783230fa935be10f821d0b8e35ba5b5c045039a48d45b552a9895a4aa2b43c011001a06f2b42c1f5291a5892b41c7ff149d5a0614188548ae31c2c2b854018c2a5002b3fc80322520eb43d187070e1652243e755f187e622ec45e90cd109e42d40e481fcaa9f109c1ef8313280d0cae1f7832aa7df0e849f74dc98bf23722932c80b24c90a9e06d82a69a2317f46884ea988423c72632c3ef1d512e365c68c649c6b0fec71a52b7808e4adaa00c1a72a9d3ed62f98fb4a45f1fec98e4cfb875a33ea819c61720651fde21787f6a25717cc91748d587422352288c1d90a213b0e24d8ec299ef016c89548c7900a231a27ac4f519ed3cee1ea8f3a9b4b1b946d248fb9aae23ea195c40b06554fbe21393eea5cb100caf843e187c24b9292dc3a124b5009e0139400ab9b1864ae6432f81b60cbaa24c41f289155ee1dc957a8dbb200c36e567d8c2a33a43f9567b86261deab3cc1671c4559de20793d2aceb109440382e6ace73aaca6b4d938506364a908c0bb242133b60868ceca56b10bc1f54fd5880a4ad22b3c5672a593d768f082c529692e660138b9904610b367ea82cd1eca0b0c7ae56718be25852b37c40f2ace361a73ac3f3081e181c751843d020239d2b07c3f32ca13c9e2088f269f930fdc39f4f278ffe583a46fc6db11bd393e30887f488831104901438d884e0e32478c52711e1243e1ce8e4e90f306347c9480982360ad23b5c6111011159e45d90cd219250721cdc80b121d0c9e32d876b0ace0c9c43c839a9e4b213ca84429d9f923cc414e8f2505323c9ab36c2eb086d4d4e1f99353266950768f0941d296959ae30385eb0876585445d88c3011a433445c82172073188406890318a2604827dac60f0c4d0d7e30287e486bb3ed41af835d1f550d7e1b1835f20613ed681c835f1f690afe86488b1057e1f92b34c607221937262988dc8accf14f490c56658a7a47bab31d1830bc559860789480acbf0f040f252658a764992b2ec8051cfd596e1d58e3aacb3060ca234cfb834e160240ec81d19f554c61fb9530aaab1854aaa56558a5e18bab29c52f26053f360e78ec49f930a747e682971fc50a7614e829b1f9155461829550ac3f0e44a3e55ff846e09ba3fbc70f0fed57ee72c932eab271a3495d49c993925476291852113c152ce04b8095153536f66de899ca85329ac2938962a81329ac28d8a5ca80f0b9474a82dea78b396417253a9802600340634d1f9a3e08526c0cd81119e495a8cfc013001a467a9bdc40d05d6567a740c40f05e23a04886533b885a49fa5d1c411081a31047588ba2a5f717a428e88aaa52f10b4074821ca48f1e7c3899632a48b10b472b51ab900a39328cfc61322a2039410f488387fe17dca0c8883087d45fe86a92f913493c761de8f1ca06715640d585a099d31ec43d586489107220caea8ce89fef024c9c994f89f530fcc049919f2c39) (q (ReplayFast.packedGroup 6 0x11409f845d00e220bc38e85bf057a01b400f803b02523f3c19d8bb51fd242f4a4192bf02fe56849708f66827f01c41c5891b008a123c00f85692052193c9f4407180e204a47e740f7825e00ec22e84fb09ee25048c64071808a123c7f492b71e6e007c036833b0cc240843268045091e3fa439c89311ece57547d296571226468433d968b258a0a4a036cfe91fea1a7c0388f3704ee0074022848f009e402402493f91f9e01bc02c805d1ece3e940e5806c80e34b44038804f80c2013a04fcfa52baa3d9a038cff500e201bc02c809e80e31a7c13c406f9fd2013c80480490cf20114247801f1bda37c433882671fea01bc81280f71e6e0074084813f00e240841c58e9512364c8c814856923a21dcc3b88659054e1bac3f682db0e3503de8048679008a123c34f80f71f4a132427d869d0abe4f2207bc01f2baa027e7b38103201219e4022848f0d3e007c0eb84c9000213ec1c5856912364c8c814406f8cf20114247801f03ae16f4489891b23420e2c9629277000e3e940378f66809f013c7f4406fabaa3cda027c04509724054027869b091e0f8c00f803b03ae07347fa8fa5025e33fc1ba80192412099472c94fe809f011425c90150d36123c00f804f1fea3fa41f181cd1f4a33fc1ba8d0924124fec86a404f808a12e480a848f03ae0f8c7f44045808a0e3c34f801f21b61f42022c01f21b640a43278ff5008a3f3c9d7855f04ce3fa47738fd7096e011c9f4893f1226246448d90250e3a456c1c592bf256e3d9c79b93eb2baa5a2c69a85ba808b3fd40378fd71dce00847f4804f003e027c7d28045039a4fe434582c0813f00ec0978cff03b201741ba81bd0032185c04f856d2482167204fc03b23161be48c6406f809e007c86d90290c9e37ac6f7867b1dce008402393e9066e2454489891b22c61c741c580f704660944039831d064a104c13e81cd26b5013e25b8ee6803f007c7f4404da4823f5a021c0f3043257da015d1c91fad007e0158fcf00863d9c027901d1f0e3b9c00f804d00de402425b8fd71dce40740f681c5013e1a4c81241ed9dce3f5c02381ed203901be773804d1fae011c027901d1f0e007c251806f03db40543a1810f278501be027901d094601bc7c3801f009e4ecc80e406f809e40740218f6700563f3c7c3801f009a3f5c04f90250ce219340379020813f19ec023803d058624fc2b1864d1e6e408428282ad19f90136027901d1f0e027c810864d0e7207b48128675009a4024251804925b21a92026c04f203a07b48128675013e408439c864d00563f3c0218f671f0e1a6c14b81c50d4a405448d838b009907b604f9021009e40740158fcf00863d9c7c3869504ce3fd40e881ed20120a5c0e2825283db128c33c8ceb0cc9071625c922a813f00ac7e780431ece013c80e8f87013e409416e86950d92099c7fa81d11b62405425a83e2813f013c80e802b1f9e1cbc0e2838b1236027c9f19014813f027c8b641c5809e40740158fcf1f0e013480a8e4322da402424780492591013625a810f000207441338ff48057010c7b3804f203a3e1c01586531dce07148108669009a24548b193cb01ee3cdc14880370a0a33f437b9015275a4092026cee7009a3f5c80e829b2012128c49d804903da40549fc872f1e6e409403f811b1b150a6e0268fd7203a089c34d829706061a6c02c93fb05ba1b2413c8371091a49a438f874f2cf90716773804d1fae407401582270e7234bc43d9163071624540f690090d360a5c6a181c50cea3e948128eb327f50a5e247922a83db128c69e40439dce0a5c24781ed1f9e013c80e8f870056010c1bb93f9053620c41c58f372042458c48d86690a0a03dc14886f70607409433a872f1a850a5e0f68fcf009a3f5c027901d1f0e00ac14b90210e7234bc8b18915009e407418186530cf21a8a14dc04f203a07b47e78f87005634bc43d838b096e0dda14bc1ed1f9e01347eb804f203a3e1c015829b058a409434a82bd0ca619a493d8f3701fe01ec9e58297173221ec26c838b08e200341328ee704f220541ba8fa485373b9c021810308b2408493d8f37250a4fe414d872f0946003481292ed2011116639c8d2f05322272181d24120110a6e32980ff00f64a1414b8b990e72136494f902083db3e1c0f6801f1dcd07b6773804f203a3e1c0e9806d80da123c0f68293a01212e4129c3e3202907b6036848f281a20bc8d081030ce204fc9bf8ec32042409480a806f8d9213e43a886ee80db503441791a11b323f5c08188cf2482402409f8ec3204213e480a404f9f0e07b47b38fe9009e4024773801f27363f5c0268fcf22d6017c7d28d4704da3fd2027cfe903da3d9c7c3804f202a4e8425f8f37004a01bc7eb8253119e01b47e7425380de3f5c9d08f3700f603fc26c84f92042384c421887b04d247fc7e7406fa7423cdc25f8687009a3f3c8b688cf2042136414d8840809f3e1c7f481ed1ece013c083806f1dce007c24e83031fae07b428981251dce3fa41298f8680df123c773801f0606074c7eb806f106220bc8b191a108fa18cc13582691fea4dd47e741ef893a11620f6cf8703da015c02d80591f4a3b9c8048a911fad07b68b5900903da3f3c77382691fae3e1c0e9801f094249aa0f6cf8702523f5c7f481ed202a4e849c18f37201201b614b802b1dce0424024826b1fea075c03641ed9f0e) (ReplayFast.packedGroup 6 0x7440f689f3029e295a0f6c14502922b0a0e8caa71452051c5f741cb8cce1b2c324405180a2497a0e2c16d027f37242ec940a825b07240e98ec682530fbc793411b8f4236d2085c533024d0416201874481ef09f416940c987de59ba051c3db0bae1fd2050d1111e55027e7a4911109c101f6307839a80f3106c4784071a19243343068071042901ce2178e4e80e3521c4ca406f84723552036d4890099013e65b873f15cd01362fd913d21a500fe3b286c90ecd00b64059432805703b4075801927c255ba014c37f06f60faa013c12b0096204a00ec04b00f6206a003c01d203a001c80084ab1fd2001c013801d099600ac7eb8ee7000e4004011803f12360e2c1bb8f6700b2007480e8915224e35a426c91631bda37c401680291b2e3cdc7e7807f0236474c01a80f3085a39648ec80c905aa10141f58135026201166b98220805b00ac7eb8ee7000e4004011803f12360e2c1bb8f6700b2007480e8915224e244c8d080270ca24084026853f0ea2409433a8d29201200b47c3804502123cdc8e995d50c6901360158fd71dce001c8008023007e246c1c583771ece016400e901d122a449c6b484d90ca200b47c3804501f604242a48f3700fe474c019924501e5011601f8915000e4004773802312360e2c1bb8f6722c600ac7eb80011c0a5a2c7fa8f3704ce503c7e7403f803a407400390012572409401f90210e721aa201fc01d000e009c26584c700563f5c8008ee7004640743a886c91c7e0b747b383771062449c6878d6920521364969402b800e400400e901d0ca24fa477380072002007480e80471226246c38e838b257e429495b8f672d163cda013c0271fd2246c1c589130e3a00ac804800720023b9c011801d203a0ddc7b393eb2456409434d87811fad00ae00390011dce00741b5901c804f001c800801d203a194490a86a72012007480e867b0099007e18894c0803b3b9c00e8ff5004e09b47e7401d803a3f5c00390010046007c015888507162482015c01d1fae001c800802300560114468402b804e3f3c00e8fd7008e001c8008023005640240278fa500be45846879015205201b4319865504a200fc810406d800e400422b802d09ba137c7c39021068a3cda027c02b201200747eb8047000e4004011835b251223dc126868108ae0af4812822f2042137480a93831fd2351c7b3402b803a3f5c0039001004600ac46e804590722482021c057008603ba015c01d005500fe15e801d1fae08bc9788fe8804f0074037401f800e12b4800401d800e400477384ad009e3e1c003900104d23f3c32e8ee7004609ac7fa8fe9003a402402480271e6e01b4418912722c63454697803f003e13648108291008a4a54685902480db001c800802306ee34ec04f401f800e40041348fcf0cba3fa4773801d201201240138f37004634bc01f9021052213fcb46401d800e4004773802304d63fd47f482691f9e01b44188833224e458c44d8d151a5e00fc9c884d920420a4481487c3252a40ac8128731086a007c25e801d2d11007e7f482691f9e001c800940f1e6e013c7c38ee7202a011400f82c5060101b60278f87000e4004773802304d63fd47f482691f9e0ddc69d8f671f4a4e0caea9015132e3cda027c00720023b9c011826b1fea3fa41348fcf03a2115443d838b281a3d9c02790092706405402284a908fd013e24b8664808b4054773810f1fd1007e00390010046197411882910952115c26c8bdb20424a5481280331ece4e8c03f8fe901f601f4066401d800e40043ac8fe91b2e4082003cee7008a40740368fa5000e402402f916a800f007c022901d009e3f3c1368ff51bda00ec0368fa504d23f5c023812f03ae04f46f58df11bde12840388f6700ae575486b8f3700f2021c00e80071032438ca088831105e160c2c2883f0e3a49741a9835906aa0704096821b241e4ebc9e484bf09b2405408580a101460fe413e83ca80e3013c7e78045203a09a47eb84a104da3fd40eb8fe90d8e040c9ff888480db011480e804f1f9e09b47fa806d201224b41348fd680db007c022901d009e3f3c136818303c63fd40eb8663007612ec8b5939b273e436c23980151fae40a42af863906322ed485e8176809f011480e804f20124e6c037404f8942012423b8021009e3e9469a81cd08f601ca027c1291fae007c022901d0942012403684d9004200ec097826b00ba3fd400c8a17009e01e4418882f106640a441f9163108a22d486d84bf202a01c47b3810503de037429486331fd20bbc1184071abaa3fa479b8eb9273901b6036806f82523f5a036c01f008a407401d939f201215a4814804f04d63fd2027c65b0042285c19093da808b007c022848f00da3f5c02790090cf201c42b4902900de3f3c2f0890503ae07344898ff51f4a468402e83752292499a037c071008a01b47eb804f201219e4247806f04ce4f2402e8ff50abe1a747d2407180da3f5c0279009008a123c038901501ee3f3c037826700b201747fa8f67020a3e9476188d324e903de0368fd7009e402469c8fe880e30114247801f09f613e479b902100e23f3c36f81c3039a03dc7d2407189ee13ec022845d00da3f5c00f803b00de099c00a805d03c625040bc406d808a123c00f867b00da01c4418882f22c6468409f845d038a12e427d84f920123cdc81092c523fe3e942888fce838b)))) (q (q (ReplayFast.packedGroup 6 0x2c645938b410a3a17a46fb8909118a2c1c2088d4f0df60fbc31c83912a862c42709c51d1645381658c8b270a3a17a457d82f116823c9c1f78b06906b15442fc883499fb192438d8da48f6300648e287bf1b611eae1418615085e1c3c3fb87ab0f6233f26fec70f1c5d37c60cd80189bdf2d043fd8b3c9bdb120c2614deb8336055c0ef4da9a5e636a26e0d1cf07d536c6a6780189b5305949b694b1015600640d295129b3327ac3fd89e89b2f29f43fd8a789b1f2dec30b8423044206ac494842325f210140798eab001e05dc6a64d8da45e29aa0b8c4050bf609340b8843e9b1702ac04585cb0499334605592e4923b0684abf482d8c0e20b4b3448e381ea3d8242cc7912a6e0b8a410c015001a05f2088d66901ae04423bfca730b6a334236cc2550752551a1c6cd530ec50e2e131838c826b04d416f40c59cfa372409f80c507150a6e1f9829a8c773694324422b8de658ca0a8c3ef082210f445d90c9132a4334a2388bd113e05443bf822b06550ca605e801882a34324a5a867d0f26063c194863b02a2208a1b0c6d904560a82194c3f5219252d433e90cd0f2651141b0818f06521bf6114822b10411a9e0ca88590015037e06f86fd123a1a9a447c7991b590a8e1f885270bd2025c36d8d8b16aa170c27388e3118a223c1514d8b87e22404484888b118a0a8e15183c92c710a8e04b86db054535ce1d093729adf2d94387842f0d82200c6c687f10f32524a6b4c6990f69351e12b955c9a871b041e0952e9a7f1c1c3af492b87821b0449587d5255654ac13c4d3d885a0a0c20288b3008a19d472c915126164352022c19702ae011269dc80d294534e61fb81fe9a5319049824d258bea188c29785609a2b0ff487f43018dfe0c02685c16b03bd33f6a49945f21d133ae0cf87a31d4922ce202958c904320844594ce98e1e10bc141945f26dd3256360955d12721f4a5f8c60716592fbe93194f897b71f6c8be44e18bee13825cccda90b290b4e20282d296e70feca1c4b6b87fa227204fc09f1e912d3e21681f30dd610041418d5726de381c79d80c11aa6430c9e2451980d61462548c1cd1f4d295e9e8918b242d28a637580c31cf9285e72c941e934b0bdc1294997a18643bc0de495f8d8245e24abc4111f5125061ca8dfc927f3adc73a80ff021a56b249dc80d28d524c62128807295524b6216963526750b4e2fb9419087e00cc21482d300fe49fa03ad49300e924ae3608d5890d721ac2e04923877244e2490c41105e64304698491990162d0a09ac13511ed242e179840d09d123de02e81bc91e303d47b448dd883a1f5c0f590cd21920d84458438586160e741c248d38506109c87790cb1c0e3cec131949291a33a4c5aa48c98be21074b38890b2bdd228e1ec91b0913b2034a2548858bf234ac235931090671a5c419435d86a639941ae4881846a526a439c1832aa9210e336846c90831e2c9f3483f8d6e1d9a419c48d1fb620c602d8682905f1f3435a967b0c91207e1dc878b103b1b043ea481b8f4a1e6c32448198cf64352305c3f30326182c68f46df8aa218642d046c7834255521e5c40d0795080e21186170d8e24a20b8c20302e21b7caea89a500b60dfa40ac6172a0a0892409c78b1c411fb622e83028f0317442aa816b1cb2435238ccce92cfa39ec21786930e3102fe05680bf00311dce22e85332c9614223acc20b079a53ca22cc5fb0362541489e84588e9f17142ce46898416535c1e783cd0162029434446559c8202e42fe957102ae19523a6c16526da52c463181a503b91bde30b8cef0aa217ec0f886f721a610fc2bc82090f0e0f341ea84651b1e088404195048def185c2a8815f02e21b7c69f95050032120c1bf46df8c2e15442fd81f1043e43546ff950507ba4af2364c40528cd1b1eaea82208d7306840b295128d4315640d5815d26251a7638584788d17076c0cc81a318c51a26892867b22a20872340c67b1add195610683cd0cf608746ff819d0caa454233dc0e525ed19e60b3820b2ae2535c1e780ad224a454400c83cd23f6087233ac42d1cb20872332c0e529e119762de932e8caf44f494746558ba602822dec0e50b79193e1ff842322fd18e63ff843a8c67060c5a745ed8a6e476a2f0c4b716d5175e26886488b8b4cbc9f595cc8b7b038489e8e408b0b183c91f4567a276006423585788ac716344ca4561868e178a282c485090e18f4006847089ff1a5c91544e1880a42ec055843f017a491226fc547260512d6911859f0f4a48aa24ec805019d11fe1f9839725ae346a23dc2fd240d11de1ca935288b31194a81445786164a9222ac30b073e349221ac53d24590f8e2fb862887970bc490343af8bea450a1cdc13d03c10e2e269913a86ff185ca34437b9792035c59743779cb208921b8c4110fae09f41f8881c80eb0a0c1e78311056601d4874436b884e0954170856707be0e3c1c2435ba19a43247ae435985e62004751435589d64b548b9434585260cde8918fc8864b346c4519550863b109ca6943038d7e14c426543018e9224aca5a40a198c64cdc045409f813e0282169c61327c20882161c4f92b850b060cf94f703b60384072913a85373a240ff429785e213a2149c5e91bed094e1f88f26846308c464e4177803205dc0be80ab075d0936202820c84631fec64a4219900a4c820f7d447191507b629394ee83a3) (q (ReplayFast.packedGroup 6 0x2404178884f143a2a7c68d8b9692cb58844b28a3f13fa10ec1f98ae693fb22f442785b914ca28bc7e489fc99a32c8449f8ac498ff480c5934c4d8342488c88687d10aae561c2834bb9a1361c8c84f474f8aa220443d0874e8947128c5dc84951c792ee680384af1db9128e7fc8ffd09463b6a538c1f5279926ce3d0881092fb155c3764965989a2ee463f83cb158d23b63d090f4815f3f3c057801883a33e040b881d0889f113c4be8965028a26ca3d9c5230a23149c64c41718b6616e45384077880a05c428880770bf626840b3820f01560e14aaa47ab93c21b0e28d89d286c70ed4361424d8fb20a0c95a40778a2205c403b81a719f6096c126407782e214443d5807710061e8420291c50d7e09343e9819b03b20d8a3d5c5111b5214440b887a11c9218543ec840503e201dc8e2824d03360ca485e88b3239e0e146c580f5085e23b438887ab0dde43a203bc077227114460b885110f6528ce31e84748fe7192435a87890f951aee26184c90d7611d23d9c077224d1eae31e86410c7e0c5c8cb475180ae451203bc171080a01dc2fd89a12aaa14440b383850156083a288d5550f4218542a8859d00be17ec9cc89a1080a13040af81768983101421f43318c0e56aa12fc549214a405a03bc171080a187403b8331034a097a1b1c329040d0cc60b887a100ee168c126805b0662187419c90bd0a890cc60b887a1080a18748e2824d04bf066c194820703360ca4724840502c60e148e790bd1b1603d43d585491c1109363d08615221a16842ac911080ef05c43d084050c3a0cc485e80771f4a15141b1824d040e3e049e88ffb04be3b7a126c615049a017c9769273228909362ce85c9049a575419c43638f42001c85e8615221a16842d18f9b049a290c92093d111aa3f4c7fd83631dbe07342568a3280ef05c43d08615080a334403b84c1040e10fc2e4859d00be474c19c44c18c2a1e8466890bd025e13048b9803b0a2211d48a286bb09061322260c6150f42334409784c100be06dc194851102fa003cb30451187421eca03bc6150f42334400390bd080a18742a4872110061afc3fb8d0118e239ec3f987cb0fa6407c7b492310ea20f648f28feb0566400c081851100ee3afa668c5a119a2290a198c1710f4218546da833121ea2f8c0d892ed1d4d43d68bf85a2866305c4202925517c6081c0b887a11b6a1854218861d24aa468434990f51cfe200c81987d903e242f488c856922e600ec9cf87d1066216528d0cbe31d4f3a9c2ce50f59cfe200c87a517f9b6a4fac341517d810e135a8b6c2752792131a57cc2fd05e22be28b5d66917511ece21587b3080a07c4979933f27160a140da81ad0031456e15a82b704ce4c1a629c5270a3a314a718ce31248233ea8a4c41111fe2424a229143918a18e289cc9e70b66273a22bc3a108ad05c60b889e2a24f25ac891c5b513cd33462d1910d09063344126511186520932886c5c926e13a9e2e4824c9acf0f7c6b34e5b8486396c75346ed8dda1b943244fcf9f9e0062871cd9301e9434e2088848a197134c89e47578a9614243ab850ca14b149c28e8ca2a0571edc3df834aa0531f2c19f87d28667036c1994f678822106cb114be381563d9a51fcbe3147e0e445174fc19e2a07347e050258a46147463f4245848a0ad280ec6b10d7619221bbc42d06ed40562ab85a097c70e541cb8be2a013192c2f150018c7a1e3a7fac5e719793fa6a868da49faf1544a44881b08d259127e7d1cf26113e96291851d18f13e1e30282930c42149c6514f67817a54127aec5cb01153b0e1418ec29e9349049f591069e6f0eac1374ee78aae1dea761c40525650ba614190fb1c0a4c6c1744eb9834e5012702c3b5046a536a6f8c293164528b61f79436870b06946f8432981560ca2174c0ab003105c66678e0502e242f420282e9070a17ec67791e3134210fc51681769d6717a46524a2d883a181c5368eb3145a38a2759c8bb11fe21241498bf8945b187402d84830a8a0ce21c2c1711c0a0ba451690bd2b4e29b4652851d1bee56b447f80d7219a4a442da8bcf070a30da516d0bd1459290e20285c90ab2093421f80bd02f928b65368e892b4e10743038621121223144248c0685d338140b890bd080a290c2fd8cef23c6268421f81772b723acc5168e3f288e060c8f080d1083a181c6a786210df623fc8648995148a2ea43c881890b46305403082e89d67181c516910c948738140b890bd148623fc86694472cd22eb452781892a8a3062702ce05199d335e66b85b319353a4e28e8ca69c0b05c47028c5e9d1314746524e05a17a36a465290bd080a082cad3841d1bee23fc48490cd118a42d40c18c0707de56f421d4a2da19a23fc1498c549443147452e41719c0a2cc46678c5f02e2101474480bd25e6081c01c8a2d217a101473a8a209d13317c7218e891d2528b65168e958b6a302a749d0bd02e2390ca7e8e931d2a230c45c8293193d3a565368e95179d3a4e85e8e93217a187428e8eb31022374a759c6ab180d3a5617890b118653a260b890bd1443569c7448c9f07de104428e8df71e4e242417888c51c8a2882744ce891d2716d452e4e8987de104428e8df71e4e242417888c51c8a288a73ac2830561393e1ec92f9239d390e30b842d21aa08840d58e5894870a4c62885b5148538fe28e8c4e9c0b42f46d4891d1c0a) (ReplayFast.packedGroup 6 0x38bc2ce90a50a9236b402f8a1d1bb6090c231925b24ae45142be402981821e2c2a884010c3a20d49f392a111d62e7c1a381611366204430a95550b3a017c8e78019228a07dc0148e2688cb0dfc03b846510924294ae88acb07e624fc57c8f2688cb01dc1bf80ff2aaa57440c18aa72ba2429454295db01ae2a921bfc0ff0182100403b861706fe33ec141842d1c864354757936508ca26a21bfc61703e61e2c2a893e7254217e4b2288eb068e483c7f4837e99f72b541f98cfb153e2f2a680cac91bee2b5a5cfc0c10f1618749f385112a792b2eae88acb15ce18145cf862098ff24fc6808901109e31fa680c5eb127e34045914b138822102c5894d019bee2cca668c40b16191d3e5928cd1165103fe3a785eb127e2cc4060840100ee03fc6808283169e355c98f842d050610040f98e071aae354c1708b4f05ca3abca49868f0d3637e625184c71911362e2088d67881a2f32680c0ff0e9e0fcc06084570f66588468087b308ae58846b386eb0bd622f442792512bdd35ae1788bcc9acf0fcc67d8d01887a0bc45e54cfb917a213c9018ca499a3149c626c2fd1e4d03fe07f80c1197a16d46268a6c977f149c66549238cbe09ca19ad50524a903fe0608457066a58843a783f301fe10f40bcc2fd02030bc45e440ff81820cd40bc861d1022392c3a788bd1182213c42690b7027a1c6c6d280ff07720684491881b0c921f4c34685a281ff17acaf783f3177e29b407f8101265a3c9c65f433581824cbc19a88ed993e32f219ac7a11b6a10c43ec81f30802068447685a3238a1a4c079859524d201fc6b38d6b066a47b264fc5b514d92f5e1ca8c30977f0fcc5df852728524cb465d4bbfa16e0fcc536932d03a63ab465d41798e9e0fcc060845702f258845eb89011212213c4629203087a0bf41788bbe97af030422b81792c421d3c2f58bd7240e3e1c6534bd785fa0bc45df8df717ad05e63a7861d00ee4cbc8528549279e555c8ec8e491e5a05e404a8f81193e051c52e4c4d885a4db41dc81a121ba39640b481e0973f23fc8648b9f15c52fae47f90cd2cd22a125d8c61d15962b4c2a482fd1fbd2b2e293851d15952e7e573931d15492e5e28e8ac8818303044f14abf827a504a060c0c118bd2a7e1788f8c8183030403b8a9f157e2b54603851d0a4e144c5cf8ca5172e332a5cfccbd29523294665885d109e1afc3d986eb219222f46678dc5145a35143c88c33071e0e5c0d98a6d054a31325cbc6eb0c2e07cc2a88d8308ba17e47f494eb29112a7e03b8a9f157f2b542f58aa7927e2cc254fcc0701821d3c2f58a9f0c0a0d143108901109e42dca54813d197a504c6524a9f8bd62a7c66785512a1e1ecc3638aa705fa383c5364aa7986229ac2059530953f333c2f583ef0f6632f4665814f05fa5944707840b081a29b46198ceb17951d3e03b8ad4818303044f141718bd624fa060c1710e9e187403b80c1143a317c51f8a2f199e181431088ff219a432454f96691c524904a0e8bca953f18143108909118a24044278b21150a16e485b8d45141604f4583838f0722506c5884a538bd62af251fc5eb15a928be2a886150f4255544018e7b21e6167250ec5510a96405c40886150f4255542ce939700be40349768e2f202203d47b0837b0e5e3f7a4dfc49520151d3e03b80c10e9e2874ae58cd089fb13f464e474f937e312a272c0d7175104a62d0859d034a4bb2060c34703e6185c3a781290aa203042898fa50bf21bac7f48a2f0bc60dfe26995050647294cabb40c180ee04a42a8861703e60dfc094874f09ca154430b81f3018210b486a8f490b3a28fc30e854518960c8c49e44e5825215443a7861703e601dc272837f834212d4911837f0f4a1224009800d147e18742a280c7290113962a8950f0f66185c0f98077018210b486a8f490b3a55ac2728a3f8bf23fa452944e58c3a1514ae890170f7e1ef47f88761147e1bec8c740c180ee1ecc2a8861703e60d1c27285f91fd2178c2698df9079a0f6452995772a0a11ac06095730af1294e3d28fd6945f11ac060850a9257304466c94a915cd074630295b2825304a40b8c523191104a603b874f025218742a2817103a224aa27ec5b3197d07460d086eb0c2e0d1c51784fd03a128be0d086172446167c3d287bf091256840f044fd89de030427e8a7113fb05fc1e081e082e31d3c30e81290a8a01dc52086eb0f6605c4a948e4283a346a415a417182e2572c64e90ed13f904a662f807703a201dc3a787b3025228762d98cbc82530684ae58c9d21da18142088129231e188417886fb11fe242486488c50fc618e43c885a3248233ec50e842d220d28765cf8391172d1ece4018e7e896b068430b84b48e9f144430e854b0c2e1ecc3a79016937f16cc63447b38a2218742a580770f66204480b4511aa3a14423d9ce490f6607460bd81d0936f1e3c3e541299e4e04a41f98aa692cb14744164849aba22b9c49f8b2907962bf2272c5512a1e212427289bf0b722572272d5d12c42259430289cf136e0fcc50e953112b625841c8851509ca18e250ec5b912b126de2dc895092cb25b44c19531136d21262a8950f1092312c2dc8a4e90935884ae889650c0a287429186211202242442788c51092480c1f98f2705e22f02424c9fb10922ab250ed5d121da27f428e8bb1157e294c5f582f108fd27f630286211e4e))) (q (ReplayFast.packedGroup 6 0x3cf653592db14dd38ce3fc8e7e866b02cc05383349bff1b6c6ff4b478a7e38ca350c6170d422d1c05880a50cf63ab6a82821e968f185c350816f0d02541433d8b469c53523415b416f880605bc1034dff85de1d1a4d3c9e1134e1bfc4f24b6996d20bb417d8baa9b831bfc62e4b47a1aa0f647ae8dfe89ab392c3c48648851b1354146499b85fa266c17b8b4696df042476c47f3ab821fcc90f49a9ac3607fa4c4cbb5098d20963df85a28c631efc2d04075850601d2021c0292a66010a223c0031c525892021c8250052203402142cd8eee3702077d12f1311010e0148631008600a41fe83bd0886108c07a404380520ff4a278043135200a4077912f07fa0ef434784430992131c1ec84fb16dd03be01480ef07fa0b34212844708850b3638d82cd134d26a6223802901de0ff422184250c3a27242a5871b134e40447b082c51fbd05de4f4898f297227aa021c04301ea05da1d1c8cf13520aca0bbc447005203bc1fe861d0a921eac2218f611fbe109438d93472021010ea7e802908460ff422181770052108c30b81f301de0ff430e822125f206ac02188710a921eac7558ddd2ac60faca1083a28087185c014842304422dec0bb83df07fa07cc1f380429d4f23cc141826704ae39d46aa8329062a524a1a7c667069d399e2cd81e086430c847c44517877609da03ac26100ea145c1f54e3d8506552c141910504ae36b418a80ae9c531b5c95340758626098c03a4e0f8cbe54026fbc5c72499379e1ef813b239d376e30a92729b5f0adc3b082871e7936a67b6903702063bea6d2d1e30651363e9fd82769a6734cc87d47af8f5e192249cc9390b3d007e0d6801e9ab309cc689826498ff48c49d48c7e9a9b08e41394d0181ae2f2a67ec0170022555c40a4cfb89f21682077c0ef104b209401442318c3a08c464c4c7faa7206da5f5c7db0dda3cea57cc1e50ad2131a27cd3970b39016602c827681df03bca998028837f06fc75f81d51db105de494802881df05dc014861d01de2dec07a86c5077a09e411c82771ab254bc406967507fa1c6c27c8483225e56fc3d481a710fe596c3ce81e106221e3c2ba80af0a92446227cc4c70992152427d8da509f2206c15b85a3238a066c8e740ef82ee2fac01483fd077a03bc362827700b2513c57c4beb82ee00a430e8bea98b318f49a24beb87fa513c36283bd04ee44bc362880d098e13242a484fb1bc52f8e0e78ec681df110ca27842301dd2f067f881d71dbd2e7e5cf904e82ef00a41de910102ed2ec60cd81e0973f1dec84b872f21391dee3948739213105de0bb8029173e1dec5bd80f48ef70ef4406967507fa2ec43e187bd0d7a1acc67e85570ef60f5c2214bb1877a0ff413b80590886513c21180ef15f12e860fa9116973f00a4406861d0a960ce2377d4250569153636586ee82ef00a430e81770a992be689791f10b451536406854d2a4a0ce48fc8e0891c717a45314849943e035c5024177805205dc40688258896111e1de802887674aac6d74177a17a20943fc802902ee0ecc22392cd2cea1874852854901ea1c6c80889291ec20dec3fd88e317b1209685e861d0a9242940bb93992b4e00a496696750e360ecc1fe8da9289e110c21180f51092287c4128af69597172488694510b39290e2a88a4282ef42f40bb4aa7a5b62cba50ecbdb0dd926fe18a86ec82ef00a47548176836b09840da858082ef05dc01496750c3a42942a4871b01ea3d84808837b1796238e06b88e293670064194808a927f17a45e048258c0e188447f90cd104921268528849165e0bd482988e38dfe2cca424c0d7105a3dac2f482f5196520962e08ba08d1f44bc3de868f2b22168a0bbc02907fa185c2118b7b04424be45f181ab1a9a05dc01c8e751b1e00a601489e28fe70fdc55e474f989e2f947e48ab884e31b041e08270805300a462f447b896e12ac78040ff881e11ea014c02901fe1c663ff8cce81ff00a407f87f90e31090ea4482428e3311e438382e708121e8473f869d18e21854a6487191c961fca38ccb31180e30cc3a78bca88f70bc441240ff805203fc4e3880113d103fe01480ff08cb212440087ff19c903fe47180290ff218543d082e707b603fc2a885f91fd2167449f871881ff1e8430e80290ff239fc47190bd29b2257c232847b0a9626cc07f84e4936731a458c8be9157a399c8b5495f9002332a49fc7870d7a1f2a471c02911c6429430e8549109211ee01487f91cfe536423d48e380521ffc4008ccd0052200430e8549214a1fe473f94d906f6238a424cc770ff631ca412cde72cd11d3e178966907de559a39fc9bf203d139662c85b5148911ee07a84631ec103fe724936d238a03d407f44658a4e3172231c4e5162900a60148c5e87971854a64437f8f121ad43ea40ff877202bc0b481e481830edc4af40298052278a03bc5510b3a017c91f402981fe154406080770f16392c1bf80290796355c6a984630dd659146d2936f0c9213ec356876088c71e2c12195d118fe2b521e5c0ff01821e2c01483cb0dd620921e5c0ff018200a403b837f2ba2118c49f8b2707962bea231c78b048657446808beb1549090e3d088030f961afc51740298c3a01dc1bf80ff018200a423295d1048620446f9925b17620fcc49f874f16261cfc23d884f167e24046fb42438c3a03040148e4b0f16154430a95550f42) (q (ReplayFast.packedGroup 6 0x2404ae2841e974710842f4914f10ba346c6034b4b91fe43342e08c3096272d8c4688c3e95bf346c68b8ae8954f181c8a788ff16aa2b4a543c3a72361107e47f8901219a213c2e08d1b16b2107c5a54a7f8a362cba511c6db15c5286e68b809d272527263c891129367263c94889bc81df035c59840298052515407748d78a2a3222446c41b0fae566a162c7a9058903be0778ca48c670e9ca2587a90c65193e37d92ac85db14744f142c5874e4a72077cb1311ae2f2c16280ef0bd200a417689b3105a59d44e48a7d19ca2d04446861715ce193caee49c9acea010c5ca49b385da59d44f542ed808617a43ef860525b627a44168b3d0c2e3d242f4862112062134176809713910b165e582c5005259d4667493f94363ce2162c5e90836353c077802913c60a4c406804313664d04065893f13360b147a04a1b812e29fa4d9c5e9105a2cc249fc903109a240442789b3133604541768b8681df286c0778bc30b6a288a077ca87005224fc50d80ef15ed286e0148a1b154e108c78e4aa7805259d449f8ba3154d286e0149675127e2e8c2f48aa70846347c69292db15be22348ee8a1a9a4b0b4479e4d1f950e00a45d1893f2cea2a9c077c4230c2e0884a7e855101de0ef4a934c718c4230263028b32927f2f2c2f486070c4223fc8668ba30052106419882152cea1c6c49f85c1039e07346048c3525b630c2604c3a71dde0b1477e4ba380522a1c29f8ba28cc319843b04ba3901a405a543c0290c3a59d4543928b0a861c6c8088bb30b72287a20fc41f074e512c1e791b0950f00a4b3a928b0bd22a1c5cdca6f0b72322a5b4c0b721f52c4e9458028954f17a45538b408f1b1ba47004313870e0e241ef83110626097412d94931c511b4e36984d6848f1e340ba824695fb585c08e4af58db62bca543c41b1a9e2ecc2dc8f3c927324e42ce46af8d5e1d924e8caf51a2e2a1a4e4c11501a24dda4d9c97b1a2e26624cdc095012e2a524b4d4b3130602744cf46d38da60faa49fc5e91e7a287a49ac51b0a3a25a2498c3f116fd248681289d0923f473c4d941d18ffe0742487c7f91a4918e62088638921b1ff4490460b882a182a3b9c5f90ee522fe2f595f090a32da407d899a8ef71cf43bd47ab880a3692121c69d0485144628889c8868342943d5433386820cca36cc4270db103de17780f6903f200c40f418188ca060240bc40f16251fbe0218cc28d3b200c34e479787f624c23b6c427121d1aae213891e8a9f103c68f44e39e7636e226dc3f91fed0e0e200838288a712ac271422d881a10442078afc8063102c5d14029994a00a428a8c89194a317c01485130a3600c43ff8ccb0fde333a018ca6d18be1aac01485131662235c35f87ef1ed62f2c667803107de0fcc603939915a900c63eb855f081e181c0f585e90b06349c61987a9124e301c1cb8e451b36347c45d88bf11861c0c3808187030a07340e490cd2192085c6e280d9059222c43b68797126a243440b854f08a608b442884db00611fbe35f86150f42200c3f78c710d3a1c1c12184c9090644649e48d5891af146c66546ab8d563292448c3f315991bde74989e48d5700a428e89e30052317c44886ab0dee23b2448c7f90ffe39fc66746ab94da2b5428d8ccb0a2617a43d98d8b2a620fcc35f8bcb180e333c9bd8e4b08ae18145c38c3308020e549a98d9b197a1bec35587610902524a355c5510f66185ca34859d035606c4ab5948d1b5d16062da8bce805300a462f87ff199e20043fc8a6d08f2332c34e870704863daa19ac39707de59b2168c5b5197500a65e58eb318be103453682d1066a00a430281d125b618843c888ff1212433486488c51eba39142c0882d06b6170410a8ea30786060c1c78891180e1aac7b04891986205dc5c88ae3181e4e2c11a8e328b0318143108909118a391459e8b030d562bb2014cc5f081a29b4168833500522ccc3038621121223147ae8e4518121aac5c44029881a2d04303862111fe240448490cd109e23142e082151eba071c5738f491c8a30442018029016e339417983c318860e3c185823522ca1bba0e3c3f3216e071ca96401f803e318a168cc5f1f0e181c20782d1127e188447f8909219a231410a81831446235c7228ba511aa2e6a168cca518be3e1c20786070bd2188447f8909219a23147ae87a114da235c72282d110061a746388e7b05ce2d7c5ee870707ae0edc26a8d1885a3181c2f48621121223142078e4511fe433446b821503061854619927311aa1bec31088ff1122303c179890b07560f1416885809f0f0cd45984f6d830623526ffc6072b72188447f90cd149e2d6e2e08c18955f2d6c557433598be0cd43ff8dff199d38ce1ec8fd49bff38cc19acca518be0cd46ff8bcb0bd23d866678f61170d37fe5e5833518be2e1c7ae88c10f66046c4148ccb0df637fa19acc5f066a00a4ad188ec9ed716d465e4b99a6f62e1a19ac335179629b456a840d0bd20fcca988ccf180e181422b8621186624241ca9142866b0cd45e58b870e934dec56a4335979600a419a8a6d15aa1ecc20685e907e654c47b588bd1182213c4149335180e1ecc665811b0df61e843d984310fb2185c0f982f30e8e1d2465e86d70d3e15448bc859d0d262e627b5c40d087610f41ca82f31862115c6024f5d881a3d727b0c3f105d63c9a7aec2eb277d3d265c292db1711) (ReplayFast.packedGroup 6 0x6cc4f595a50bd218143108909118a18e41ca89bc8367010cad285e90366279430281d10c421e4448488c50c720e3ca6a44cf889a133c1a084e68c6f06cc9c244e7899e113402180290c3a1bd427386331d52204463986db0b87152484f44e7899e113402186f50bd2032c2738633012e18dca778d170b86181443188df19c918de04b8a231e6118ce226851980862e1a273c99d09ce18144f544e793d223444c044cf889a0bb400f84cf23be317a267c44d0086032c26785e90052317c4068d610a3218cc48084e70c4118ce4278d17155a260455b8393012e0ef47a24519805211346678d61008617a430286211202213c5438a9889cf181466744cfa9fa007a1d3c3a7113a0f3c952444d803e185c6b2802885f70fc4acf83c91435071e17b83f125f501961f99148803f29b400f87f9005253640328aa7003d04563ff8c5e81bf1c349f84065a8aa007a017d1531729007e017801f008600a430e80df00ca14746fe85490dea403c57a8b3c81bf00bc00f80430bd2181c032851d0c4223fc86685c101be04540e38b870bd2181c28e86211212231448188292cee1b6c17d87470df6376c60a41c78bd2181c28e8621121223145c2967718b904566fe802881bf59d40174065805e007c01480651bfa0d02032c02f003e010c014861d1bfa1524319402f838e007c01780650a3614744c64065805e071c5a08029003e263c2f486050c42240c414884d120222dc44582bd167a113404b86db05f60a8408c851909ce04543a3874b0ca6019426780de889b007c0218aec84631044b1c402f838e007c1a081c7003e00bc014804313d617a430382310c4100be30385e90c4223fc86685c11212231486481c7003e010c0149447132a060c3c8874f005e11343b6910f1d4a3052226cea516bd00be2f486070c4223fc86691e101a64324a238185030e26542e089031052213448088b71116160c40b809712761b6c17d844d0e960a8428c8637005e208a49dc4451695205e02185e90c0e188447f90cd0b8211145af476d9d4a2d2a3a7c61d003e071c2a480430c671bd4168cdbd201d08c628e88ff219a181c2e08ccd186a240c414884d1712025c36d82fb022a1d1c06886fb24c1071e00f85e904621d3c11881c7003e010c0148909118a263c8da8b4105a22c6420893d285a324244628aeb0c661ea41684231803e17a430382310c0e071c00f8043005223fc48490cd118a17048da876d0a3a24ec6ff881727a62d8a49dc93b172a59dc63b493b8f522aaa3b6d0cd13d6271cad28639071e542c4d9441f884e471a0e3c01f0bd2071c20f874f98e214744c7441f838e007c02180cb005224044e8884f163225bc406893e838f007c2f48607038e08c61768620838f00a400f8043046223fc48488c51202213c0e3896913d631dc75b8ae6838f181c86685c12192010c20e8995288e1e4420f95c1038e54b421e838f2a1626f417b8a8c883f511c0c186070b82010c55789c71ae61d3a118c60711fe43342e085e91ac2203420f844b074e2ada00fc029003e1fe4a6c801f04622a9a357c70d0d5d18ce48488c516220e548f39494803f007c59842d19682434c3b68ae884c3038c0738018803f24ec1188607003e09843198b551862170420a90cd1176317472282d127323012319c261003e181c49d802911fe242486688c50b8230c4319840f221e39145af860711fe43342e08283016e43ec5ee463384c208c4303863311fd098600f8607005209845aa85b91626321a130c261005223fc8668adf21692c4e1d582552a4d2aae555944684c308c462f401f927608c40148c5f003e16d465e8607081e4e64603826118652bbe86686071625007e2da801f1bfa333a00fc01f197901d606d8074803f103c9cc801f117639146034aab83063a92130c3ef1281007e21385fb219a43248a7941d07a20a24130913d003e083a49dc93b04622aaa56fc18327092aae01487f929b22a9e38c8c5e927708c449d8b3093a337f42f488ff1202432442789d11b8a1e4454293351a2e2b7c0608aee9277317c0ea8ad4917f0e841c141d587e6075445f952d10ba073c7414633a19a2d6a0ead0b707e622fc0ea952c88932a2c8878aaa846300a475480292cea112449d8def2cea08c457387fb15c508c630384210ff252b4b3a8633182254242dc885d046243342e08c430f52444a319c6070ff252b43fd8c0f2a12217486685c1288e18cc61f493b966200a422487f92cea24ec5738607084252b4b3a8c112a12217486685c118861ea41d3889d079e391a49dc02908921fe449d8607084252b45568aa7156e21ac2dc8791158a14fc35f92ad007e1f2c38694890b6a2b72553c5b9058a2b1249dc6070052108422487f9295a17a4553893b150e21745d1d0cd16271704619493b927600a2553cb6b0f520e9c44e83cf070e060ca238869109e2a1e68d8d1716ad1126b3a802908922a1c5998a87150a181459e8b55259a24047928b06950f59d45438ae70c0e17a46728b5512024b344278d1b18212a1e2108b13154e0f7c3038ae316aa23fc8668a870b822ada589c60708422e8c866914f0b820f7c1418a8716252e8e30385e910ba23fc68d8b55259a303a224cb312cea00a42248ae71ac2181cb3a8c112a12217486685c1188616e41628c9c889300a456a8d6108422e8c1e88448883f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x572c56a90b9170d05ce3c581731c592abe11a8aae9fd31e2c9ef4fd78b5e330c2da939919793f5653684e7180e3f3e2d78cc31f1b16e47c64fa5908233627c6c5b5197a21046444f898a721bac9b347ada52e03a4092811d032e34ac2a186c515f21f4218ec25507561e8c3d6831d1b5a1af413b4e338c2a38bc3d094b71c653e1e3fc92c303010b5e0f987d90862033c41b932f05ae495228bc3bb0a2e09bc35e9582824714e405c81228baf1b9c2eb4f8590061c3c3b24f758a723dce05c81269ec314fc2654f498a7e13222b3c5f90acd3d16934863d22153d0e0cc95189e83117467084d10a16500c3b94f3d8a6644622ebc50b22f611a42eb413b879e04ea792c011001a070278ed3fd02ce2f0a781d4892cb52f0e20383ea85af0b5c9c7447b9e0611ec5e14f03894a12c42598f029e273b8c0e98f849dfb3dcc0e68ebe9ddf00ec2384ec180be06e272ad2931cc21e3a6f3c00f23311fc63fa87f10ba2171c3dd857a9b7f04bc8e1412d825a3dd40e68ec0850b02cc6df4241856a0adc12083d9050a4544110821d0ba203946ff8de6914753d49b6867a8bdf45442e485c70442087c1eb80e50cf6395409d425b87f209f47ae88bb11ba17ba038d0cd114601c48f0825b01a234ac98480188bdf17bc1fc88bb117a433442791e1288e57bc0fe804b0132023c3534eb7ac2e033489d92009d5b038ca7f4e9d8622056ca3a4e9b8c2e3ab2722cd2b1c893a4e29981249d230eb42f847a78f4e55d2741cda50c910a5614a88b09cf73f6c3e84e738a661174a7d4e458a16143423584d3003138ce9f381288d4f050c3534cf9a06a07fa14fc27d1eba33e414f4437872e43e421b44b5896a53d2714c3df061e501a48fc6c12a2d0ea689d81dc85830ea41604227844e526a340c0b70cf61a040ce891e9c4f101445980b7040e04740ab8260915f058c104400b915e002a21cc4110871385618283912af117c60d381e2853717c414d48a387be228a705c6bd047209e2345d4d702ce1a2a700d29701d2065c0ce948d02391b6612a951f2d020ea4700423f875a1e8cacc92ff04aa547c13786d9063a038c11f80189c03039c07195ff003137fe0ac8169003137be1d495229a6708d41da8d32946f064c51b4ddf80fe03e2016c5f70059376e12080189b73184c92a8431118e597474d4daf90064ef26d2c42704aa0eac6b195469b3317cc2bd48d38802234a6c5c6b50dd21d9a6bec92519850d6e208885d109e0d6c8cd4d7387a20a2470a49ef93de12126accd1710ba10449ec89b89a4b1e54b0f4d1f881a0e441828e0b14350dc61758391060a0dc2674cce90e62557a674cfe50e82406a643c2eb019131c63778f388c170e443054bd78be257ba5e1d081095a3c4a50fd22b024927be6d189ee92a31c6c8138951143d27be349924105c52556265868d0985254637f8a6e8ddf1bbc04b809513dd1bbe4a8809d12a90d3e37783df069d2d6e40294d896971e8410c4aeb94ea29f496f8a3c95d31ad456fc3b71af92abe30c843124aa4be4941489d88061f642188619113a495497c932f1bae5a1c71595b71d220b5c067902b1b692aae401883682df4954332932f0352318c0b7867a8edb07c43b6824c950f5804a2e81b88b2b1e8c6da8e270d2a0c2c0f9842b0fb21652511cb7f29ce275a21bc39707de10da23fc2eb08fd286e1f8840d2cd91fee66587fb199d284606b89e293a352243e549c997ca39cc5d449b38cf604724c9c78b0fa9264637d831c931b278c17e8cca930f0bcc17889e892f328b4588496f831a2c42455c51b05f222aa428c8511321227620280b7113925a61798a96927f10c409a868291ef10c40f987d90506430c07490ef0d0623dc16f493b90c633a2494c5b91905240e30c84311d3a4cba46fc8031196377a45fc0f5229522de0c6818b130d08fe11f8dac913b4954997968726aa081a431c7d9085e430c14184011cc651e40719685291a2d4cada485981a25a02411c289083d205e72c94068f6728b461a422d845a39123b6c3111d863964b40474f87560954aad474b9326345c4bc47479d8600acb404653901a3ce231bc5af198518ce12a885925fd14662d78cda89cf16bc267c01f198511362d78c5a8797381c6a943a78c063312192d25b07d222fa0dac7a9084e07c420183a10d560c2c7258d73036a46e432481ad27de4e949fb801906920a2419941b3881e2502089c7ff196d00be7928946803f007c652402994222584a7789f4803f00a400f802f0c2e3594176402f83661fe400f8113005e0c9473f83a710021fec52843a794f61ffc52643258366044c01796751b2d00be30e801f0366044c01782fb8ff239fc0c0402f82261874014801f0c2e35942a481b31d5259d430b8d651b32010c01780970dea1fe421680cb1e8e1b6c31b83bd295a30fc7a18393181d04562cd87ca822729b401481b30ff20f2c66781b3022a06cc01481130ff20f2c66741138c66113400f81b300521fe49a08ad50ff235841d385e90b7224a40688d1710c6213404e89e305f6073408942fb98663224603841713920c920d9c1b314d90a8e36d82f905f506ce0d9844d05d906ce0d9801f2cea133c2268c5f0a324cbc06894fd13c6025c17b82a317ae20aa267c1b30f66007a0d9c44d05da333c0d984cf0bd2269431941b3899e113400f80290086) (ReplayFast.packedGroup 6 0x22ec86690b50306249e56a839b2c1d0cf630e892710221c6c64f8cbd1082254481385b90679249e3b788ec90ff0e644e3476f8c2a1e84aaa88410aa23fa403b859d228a457c49343998a4e20b20e2c4e7149106461f981c481370fc4740400b87e617ac207860716aa146c47f8901121256b4866884f118a42d46c38bd70876012c0c8839900f6026c0054313817614e41e086c12aba1dbc9ac812127f61ea40d3887f079e0c4a81bc183027a0e3c0ed46a780961a9a815c52715113f3e152910d0b46143424086ec9d131afc7a48e7da25e5572737c7a329b9397e35f8f488ed30ee434e876908f21c1c26a4e5b827a583a727cdff03c92d8630390cd288a42d410b961510be063c5b046a787f2587404781fd004a1a9a671c6151b5d2d86012801c80e310740384aa390a22d82544c19310cd16f654482f91545047e2de811e859b07cc4598405008a338c97c93d51c9e0b3410383eb1b6a4ff432086dd25251de63bc83169b931bfc6024105820a301a41fc833266636d235bc6b71cbd08f611e95d28bff14c441f43e18bfe0f82624d3fb0ec11466177851893b7169c4ed4b998b4e32ea409c81318912e463c58d7095a321045604aaf803e080e2fe931704060832147c5df051d24a64208c6e820b041462f8423218d22b66e48e7d0ba63aaa44ec5af14d9221629194ee8d9319ec348c40705ad1a063648cf11166055c2e586808cf714e4a41459581ca0384892913b110a19ea28cc6050dfe1b6c884447789ce28aa082c105180d115e05d86eb2bda4842219c4010f9d04160828bca85f7180c6604241973232920e2c605121904160e28241020a4cbc07084310c324be46ff9496820b22b408282fb003e165420083b7155d0bee08288ad217a2b5405d843105f610cc3fc80cf106e38dc34886ed247910ce22b8a7905e610ccaf04457881a1464179960f0866051caf14433881a583c09e89290a6653a217dc5950c321f640f987a102362b44536861d08660bec206816f05e6583c0a38cbc82df30fc23b8cd4820b22b4082801f02de115c27386a1900229e222bc4e71cb627da0b7c16f11390416219861d020a200417d851914f1041608284570d4227ec2d78ae08d43115c3508ad492d30bac4b4445788ae1034574960f027a57843c58d71125329b42d7892895d30bac1798b9088af07cc3ec86190f42046c5688457081a30cc65e847714d92b468b7884100ee4bb48d748ad95d21b72451c60314d11c7e0d493248bdf2b442d38ace848307142198e8904821fe43ff84650bde220453e45ef88021bac29c9457115a1d9c14386ad0e3d090674481c51f9e333c12085ef15aa17bcae888a31cde251c42790b72bde04f40468d329cdf37143c88e6e848310cc30e82411022333c38d9025a04e404637f8cca848302ec20086eb048129f62738a7c9f9f3f3c667500f8f163fde2aa816125413f3e0e28fcf15aa04147ea4fcf9d1207147e78fd589ce29b27e7c60507e6243405d8ccb0dd648f2744c7191d113e962dc85af0b6a32747d28cde9d1307147448fcf0bdf439ca5880b1014a17ba7e7cfcf170d228e45181691f0d3f3e7448ccf1eba0bac2068ad5117643246e287912c1e04f47c38e6f998624941dc8e6f18653e1e0d081dc9d13071474486a1080633bc3a284e72bbe299a744cad51c5a139c72dca1326f62972716cfcf14d938864288fea984f149c5694a618a4e14745304b499c5a2e1a4abc79510ed0d762f587ff12ad07160e28fd5180e0d743f783b9184e278c35c860316922a945d28dc7881611525a4c603081a2b5422ac8010bd60fcc902435d90021c8421988511b8e372c22a89ab16922a94293835d29dd11564f18721086621446e38dcb08aa0d761ae86031985372e1dc960288ab149c40095c1147e242a1aec3b908aa06843d0835d1865371e390843310a2200430e8b60904f2b9c5ca94f913d507160e28bca8d7310041dc81f308520c2c737916522ce358a0e2cc07038a1ae44f447cf87721e2cabd94610faa1f3c18788a08d7307147ea86b90fde16b41b189ce838b3f5435c81c51996209c38c41c59faa1ae41dc8c270fde071466588278c320ee436e878927aa396a0e2c1c505e20ee42068ce515c6209c903878b196616b47108c98984f0594a5880bd015645440ed41c585e210340e28c2715ce481c65b4c27aba20ee4413878b1b0245543c88e8903a107163758c270b5a169c64e81c519b1309e1dc88270f163884449c5ad1911209e2d38add07e62a7c45d90c91b8a24943c88e6f186d1ae64f18c0705e210347ea84330c3a0ee435c8893184e1fe47c380cf1cca30fc5c886fb07e209f49978dcb1b8e3f647e880d1104d309e1dc96031126570454f88bd109e2e14a7c8ad291270ee4178840d0dba22643c486fb265e03446138b872426224c4278e2da9f22b52613d35d2bd652c235ccfd505e210cc30e86b908ca2d864088fea8d73333c1dc86b919862d8471684030416439cad385c719c6309c5b187952b5e0742613c7ff1eba269445d851d0b4e43244928c269c5b1ffc30282f1081a5704ae88a9f09d222ec28e90c9124a37143c88e6f18552d863ff83b926ba570454f88bb219224946e285a70f2239bc71680c116c138b654f88bd109e53e49ae8ad48d731ffc30b81a10d72570454f88bb219237143c8923f0ffe)) (q (ReplayFast.packedGroup 6 0x56d499280db24f90306216821d026a3462014c3b70b8a06bc1a584e711c6007c18c881b11961e2c30e80c101d257ac66181b1144236cc53e86210052292c2ff88ff0dde15143ad875d0eaa43247988f2f1e52123c799892521ee1592060c0c10632206c3a781ae81830d2c0d785c5069a007c18c881b11961e2c21683510d82037c11285d10b8e03042bb87b508e214fc0b0d5272262132206fc319103606bc06f86c10b8a1e2c1a8834b069a33bc267860309ce238c00f88cb085a375c09a8247019a0b7c172805d0df61c240de81612472192409091d50a261e443f0434d835e0c6440d874f0632206c216821d0632206c0d785c50696037c360801f1986180c273878b085a04d41238e7905ca1f54510875514950d2e1db834c848f1e2c1e88dd30696091c8ea434d8632206c2e2878b06a20d347fb8e58869b0c6440d842d043a0c6440d85c50f160d446b681af0d8210b486a85d101824a84123c90704ed08f62f585e913e906be7ea83b7035d06c630283a6835f0c6440d85c511d606c4074878b085a187412381af069a1a0c49f8dd7047a033c71b94af1b5908f6216878b01d2091c11e900f003108f6a398e1f047a36b43f491d4869b10b43c580e9048e06bc0d892cd10220d341ef830d026a0b7c11282570ba60064695808a869b10b43c580e9048e06bc0d8857f02c20d341a583d105be0b9413487cc8aff03a438f94730afd1c7e21681f323720d2c1a483330512323400c41af81d20c2c38f81af0aff31c400c42478bf211ac0ba8247139a35a42bf8553280d06c661381b091d723ac7ea47cda6721f32475ca15076e0c6440d85c50c3a23ac4c98811201e57ea4c9c8150d8a264a6b6c78b085a07cc30b88411fee0d1c72c908122dd23ae3c588ea9ad311ac0ba93dd287d323670f88910e2929063c48a409497139c7f347e18c4223fc86487e114f923ee37188fa8b8b17147ea4a41948236b40674a158632206c21690c69123096435982768bff007c661860309ce17fa3bfd157257517162e2877f076e1b0413c8277275e490440bc4a319111dfe18c881b0b8a1b04298877f076e549ca8d84c88eff1afca838e428d5f1724a4245c5876e17146fa8e350632206c357842d03e60a0c20082352a9644148618e07102e3552357c61d0d5e03a49b58e931fd6292c448877f191a0be450a46af902a5784362842d0c2e390c3578220902b18742a58511202d06c6074842d270e06c40d5881518e334ac6c749cd87be0f44a3649979ad21f4a357c461098e166c3e945c5876e0c6440d89cd265e3ac430e86af0f7a1b1435e8dbb000e17142a5851105ba36b47f88fd3200a392c6468d6c8d5f273418c881b0c32495456f87d91d62088c4cb932f0f2e09e413b823b05ba390c6da8f8d0de61abc6c84997885a07cc021899694831e243c287b72135273618c881b0c3a4b3440846af8c3a39442a58511127a3f7c4e68a408bff28840658c7100510f2e21681f30506355c20083cb274d0e3629886af0dce17fc1c64fe7819600a43778f2c944328844b14dd387be08f49a543f987f217ac0fe4a618682374a4b0d1311fce0b8a49ac93514c2258249fc3df061624fa09ac3df0269426e6d68db4a103134c40a4fe785be440c4a1869326953f3e141840116a53e3602f883e9b1f0a249844c278aa251023dac6410c7a1ed2424c84912c51bc62f589fa8d9b1b343784a5199b24b7c61b4a35987e149c4de493994624b7c52849318d8a09e2448c5832bc1206e44e80ac8ff7312c2908c728d431a845274719946a4b7c53240ad815a330a1d8c81b042902b638c80ad076251943fc94bb084a1fea1d8c3b10e32519405643b1815a1c6484d8bcb2cea332c1d88ccf0dfe46cc40dc18303c51d964bd8c2710591d8e536818918651d36a5c8cba8e33007c7c68a6c850f0a1c59946adabaa078a2fec7630eca1ab4373433d8dce42ca03cc5eb00f10a1e37f8b2e815b02b4661411389ce297a056c0ad067a2f2c082909718be1c6462f8113003e2cc444085fd003e206c47c82868bfb17a44b2801f0e9a278a089d097189e044c6278b23003e224447c85fd11020a1a47cc3b90f1636040b686bf0a7e07848aa859b0991224630385fd112223e22fec607003e1d342fe893111f33a044e9481b8bd225944bd937b13311e3689789388bfb23e43f740ad815a330a26ac6bf09921f4c7ed81e0815b0cf40568c5f0ffe1fe426a8cce850b363c3b2420f9432075454c40ad815a317c725833d21362f2c107936d106a0a14143c1c3212e32f456a8b8704b6333a107c33d015a317c5e5909b083242044768fe9027a2b54b0782eb170d02b67f385fd2732100c47683b902ca083c056838503c10a1620087ef0dd6515c05d82850f1a473c29c8287034a427440d8fce89ab392c26a50a587b20f34a2b87eea13f02ec0858456a13b115c3f7509b820a2cc284cc6e726cd425e725880309ab1e8434e84790e0e135432486b50f951da64018768a10319ec3f7433d867a413e665880118bd29ce2738a72940f139c503433d99860cf4665437b86f6278219ecbcb020a317c19e8b31209e0bcc8298ea315a9414e28d8ca4a09f007c3a6939916620d047fa882d13c5254628d8b22867b2cc4179840d067a20d47fa83990772278c3a68ad507e6254264fc3b913c61d34ae08951887a) (q (ReplayFast.packedGroup 6 0x180c2c18649103e54540c18215219a22ec47f8f5d0afe1882324c4190c92562a335c31900164e041fdc56507f62b5418c8159015a2f2c20c800b0772180c62f864985d63d74b0788bb027a43346c4821487f719241fd944e8c930c640ac80ad0b4e002c4c28a508acb0c640ac80ad001626142b245ff97de3ad22bfc51318e61fec468953518a911366c38c32879716b46b895f482b30c64005898502b10dfe06d934e84772c445a089251671071640194c882b30c64005815907720c64b01800a82ab179c5c540dd8bd605c42078b60811f05c42f5840f0c0e0be4b1c960f117622f4866884f216a085cb0e804b02560264047815501ba21144294159970e056456a8cbd089a15fc0e295cb057a0c6400585a70b6617fc324840f06fe324c64e936d0796308c5b0885d1a2e31f40458d47293608ec00c437f8632002c35f8f4906fe0ee46a38891091919266b08c5e8bff358418c800b07720af44e389eb13ba103c1e589bd16c22174b0285c5827a07921bfc6bf1e923d841dc936d090639c40459507003107162bf844d0632002c3ec842f0e1e0ee44018dfd1c6e1c5c1bf80a32c321e7c9a5937d038a13544f385a713b9135629f84d48aff11342bf8319001632f42d38ccb18be103c17c8c9f198515fe18c90c5001511362268b868acb169c5c1444d95aa05642268d610c0e133e5df94ee889b05c462f43cb8f523ae20acc15916610e86a23801d23c10d2e0c9854e86870c2c994823d1bfd0aee02b93f4856f181c604423d83ee208a0acc319001618740f9842d02b253cc75893bb252e06741dc8891091a07946ff82891d5a0ccca4d93390f5905660ac823d265d091e3c28a40847b0c6400583b902d303ac0768e4e82b30c64005842d259a0ee40f9861d03ca078c0ac816922a2396414490d5066617540e2823d0faa58a43608814847b526440841c586860aea060d0d5051247ca054c6c503c639ec72840658e962702014c9bd146a53bc5b1400b903602a40ba813500164b34350886301bd002e054831910360c9409a80a90632206c005886300520a0c2009457003e05d4060400b81520c6440d813502ea00a400581b5003e238ca0488a30c4223fc866801f056e29d2005c24701520c6440d813502ea0a0c0148e2d16d2007c11e8065038a044c1a5800b03264b7c433851b14f50716032823d140628245068a0113fe146c208895680cb007c59d8a0714be071451c8a7314ee27e40328b54848f0c64966881a826b04d40ba80a90632206caa486a11ade037a09ac0a90632206c19281750152091c18c881b1ade010c09a424781521fbc30181750052091c49a88e30c4223fc86682b79416361c51e400b93e2002c51d42478632206c05492cd0fde180c0ba8029217a1bc412382b7146225748158a4c856f25ac0b889fa848f2824500895313fe371c4f641b58fb210bc8618401017606d4b12824c836b100414180bb01163f3c15b9563048e00620bac5af0632206c05484e705061fbc05d90fa826b00a4060caeb141502a67ea8a6d01520c6440d80c10ff216bc2da85b91ac204d40da87ed02e904d66b087f9026a1c3c23c8cc2826b04d463441b5885e1c3c38b8e370f3e1b9c6c886f30d6a1d7a060c319103616bc2da83a1018233bc1e58607081e2e2c66983f1036a250461b40c1874216e42da85af01520c6440d95c10796181c0ea840f128203045688cc281832b0c55a80c115b10f2e2dc85b50b5e00a459a8b2110822ce21d0c3cb0b5e16d42dc844c81831afc1d080c125e91136625892918d111166218dfd18790f2e05483191ac2206a1d3c4e70d42133c30188e314f2282c50c8a4f14c60fc417c840f0a3613a2054c0a91fa90d462738a0a869b149c4f140a994da3f5c054420f8a4e14844e740a98632206c05487f916e6413a054c0a914f202a41a8820f15c60754639420f80522cba054ca6d069a083c1a883a7157a2b840548a98874f0d440ea844c869b083c01485af1671083e1a68607074e0f2c10795c103aa103c4a0910f15ce2adc45d8e8711a90f2e1a8802909ca1dbc63b43a7869a181c1a88319103610741d38abd153257044a0910f156e22ec213830b27610e9e1a6835103aa317a1a8c79714da18dc1a88f6b0f164f9c2dc8b7686a30d347d28319103611147b5878b27ce3fa409e8aef10ba0fe42dc8ac4869b00a4598411389ce007c38c8112869724e452440a9ac22433c887408b8512038c26980a901150cbe2998ce0848f039c71441bd8c062fc20bacc4b0ffe3272014c0290632206c9668175037a232c112c4e701bd06f696681af89ce1a820bac319103605d401487f9035e14e40de83b7103906f63c487851aa617f20d7d2cd1d6211920bac029142a2a9c46f80290ff20c6440d842d08ca033c38887131c6e192435e8ade826b1ffc66c40dfad0629ba060c6ab0f121e149f7934b0dce354c9c640298632206c2e280290696007c21681f308020a0c70380c101d223dc1e593a705be19ac34a80b3014e037c8a684e281bf0a0c21682df0f16346412b8e2a8183007c0f9925b08020a0c3c5842d018203ac07680df065e0ac409a89a1188d04d68ec81752d0e00dc11085d11d15037e07680eb01be268486f40df88020a0cafc8b5301bd03061db801f03e6496c3c580c081bf1004141842d03e6030407580ed1cb2) (ReplayFast.packedGroup 6 0x314a328028818b03b40628ad506ba317a062c02901da0c842918ad718ee17ac14a813b1f520bdc1e484db0dae031464e4321805203b40ac8321074a04ec30194ef052a2af4208871f27a62adc45d819f08520eb4864879d1b8a1e442d685890b1a0e245628531018a57a47de43a58c0653bc57343218c0653bc556431f852a266212fc9c70e3e26f2129c3f50fae104412992cf0c7103b614a89e280530a5409d861d005203b4673881104be03b409d8ce70c3a2044014829513c20a546de86f50c3a274c28d85c2843b05645b38345169903b60148295068218742a480cb0c062b5407694ef1e5a02545bf40ed852a00a41a0861d0a921bd40658dbd1e8e33d456a4029827619e401440a98a4e17ac1f98c4c805303b401483a5033e078a014cad50152180c14a802881db2b540548603052a03b401442018d2e4aea076c19f052a04ec30e83ad2c7a0db455140c188ba17e46b887810aed02a61a9813b02b203041df963d01da02a4a6f820108ba086e3628275225e131a100c0a9052a030421180ed1cd2041430e813b077e58f456a85eb0bf205642a58511043a080498a81df241a57ca100c3bf2c7a537c2a58fcb068e1e1c1fb858322a2505c10d808d040250b418f87b720e21624833421b8bf207cc2ca8509043615aa054cad501da041414a80c1084604ec1df85eb015208840ef85d1027a591422e8511043a58aa054c0ed020a0a5406084231cd2187409d83bf2c7a2b542fc915121fe0f54190845d0aee174475580a90a1d0c861fb85eb0bf207cc0ac861d0a961444ac78fcb043a195410d807f0eae0c848094655a1aa17449509645027a11a4100808d0b2908762f5860329d903b609d80c1077e58f4211815906da065c8a88e591b1e435404685d101da537ca1687c304f103b609d8ad50bd6180c14a92a12c8a04f422e85110caa43fa060c2950c3a2044710813b085a030410e80ed01d60ea2060c159027619ac203835301820f04b1e466b852a18744089629102919561f694ed0401165628786cd26110db633a815b03bd030621681f3032e454472c93d701810d9e0b5846b0af90a5614a932f01c210c430c92f902760f04ace42c18a260492151d4f501ca038489d8f86852b0a5409d861d06ce1bbc2ca836d0cd60a8c61582c10e26106c28c8c3f28ca3062160d36b05810a8e1b3866b052a0a8c32a466b8dde2d8a32ac13b06ce1bc22cac6ef06ce2d7c14a83670b2a1c340f4858302761bbc30e82a3058204146158ba50836146461f94650cd50b063778689085a359407485d10b8e19541608c1485471bbc1518ba526f63092151c13b0dde1a242168d6501d217442e3865518560a8c61f470d82761bc634486ef156d16561b3836d8dde310a1b3c367199e16543e686f106da0e443a58b8e8de304ec3448a948b2b0a541b38ccf0c0a0db420b813b0b2a07a4378870d0e2622344a387e30f22523c3ae471397a22dec5d6470d86a60a5409d86890c3a10b49b58d6501d217442e386550582316a378c5eb03d2105c30283910e960dc4b0a89b903fe02345de862101d240c22cac13b0d122b521b6c10526d61c4a1b3cb8702761a241b38413057a04141828ccf124a251c3eb956903d22b521b3c59517961bc418289251292229c3ca84170276180c216929701d2060c0ce836706da0e3c125959d05120b7a378c925129e23144a3884f082e0d4c2c182950276056430e8105085a359407480a10ba2171c32a82c116a22aa45f296391a2e2fea2cac5830b2a1bc43778ba68de34eec61a459597b20a5409d842d1aca03a405085d10b8e19542ca8b888cab049408e8eb71d5a1c3438487550ea60f04a4487d48b2b028456b83530c3a0b046308ca705463332160d297033a03a421683bf21fe2584092811d07a21eb499c94c2852b04ec160865502761dbc0828789052a519429c859518be58843788cdf15c230f45c781e906e11656a7994f507ae1652378c6f10e3e30ca378cae7172a310c0f485eb05d60e44b0a8d1f2c1e16b404694a7027a53a214ac13b0f121dbc08286550f161e5c14a86050d56251c37881e90f9a223461e8b7b18311f365c78b7b16d91bc63788abc852b0a54662479782b23df4b108ae9199e181486086aa8f1704ec3b78789020a19546678c33124a251c56a81e9111a2e1a3c4c76f179510e61f784388edf359494b808b0ba206740cb85668eb70564603413b997a24743ad4045aae201140cb8a1722a1011621686750442055c02285d102751d7663787198e3232c21abc24b2ab902866b2929701d2171c2e9819d032e318c05088af00310a565bd8c6083ff10443eb83f303d223fc48089092192213c4628dc503fe35149df835705291d6e2d38cc28e9706842f5885f027a077238fc925217e28b221cc39108711c665e88b8f0836519428c8cda8e27056460146f196f62b82377c19f21c11aae6988cca8d2b4a4c735466b982a316c44692ee8c932ed4a4d45bd92d216f22bfcb3d16321b6c17c90608acb145459143fb92a22cf20b6c543024905660b6831902b202b4082800b130a3aea1e5cc7725be30620b6c3190016372c18c8159001602b41fd95cb2ba205b43c583ca87f70c640ac8bcb0832002c05686030aca0fec33585a70afe2b74a8a8183042a433445d8f5d157915fe18c8159015a2f2c20c800b0772)))) (q (q (ReplayFast.packedGroup 6 0x60caaa8cae86070cdc15e837718620f24181848f1c610f266578d5919b90dde2078391029a26e465a414b82b216b40a5860b06ee3262181c30306ef2c4c618430398f6326c6ac8c2082972fec5f98d1710ba43345898d8717bd02d6047801d051e02740a580b50606330205ac08b066e182c44985331e8230fc05a835d8f4602020a5c08b02960d741838cda86bb052c19b82bd199a053466d8e311861052e2d68c990283117479e408f95a60076147809d15aa070c15e8b870bd6103c303855f01f6023c17c910f2c1e22ec45e814b0282433442790b5042e0074af7430788ba14cca0984c3090644ea181c5511c65096e2f585e91505009e22d8027107907fe6bf8e7c8287433486480dd8ac6511a04ecc5f051e0d7404e8b8680130fcc20786072952053c42e835b2c1e433406e90b5042e169c17f804b0012225a04ecad5028602720a6ca2d01ba22ea0a1ccbd07e61c84207860701f6070ca54814f10ba213cb0790cd117a0bac85a8217145a169c0ca814317b22f446718ba48287050c48f8c3482875274222409d95aa05640a18c0b038605642d985a7029a07fc12d85eb0c0e18843908bcb060602746ac88c917b90c0e28983f30bd603ec0e18306829b05640a68bcb26f62fe20a6c40f02b20ddc5ff8bf713721afc1c78279176a3d820a1cad502b2300426c8721081e181c07d85b306063d7417588bb1d46583c29490cd0286053447390b5042e012c872430382b2169c2d9853909b20fcc2f587210c0e03ec0e18bcb06ee0c0c0ff8621060f0c1c42e8cf8860f433406e830683ff17ac207860711fe24040ff90cd109e42d4353821686ef1c3c7178c0c860705641818bf686970e441a54195a192012c0f587d70fca1f8c33e83771162065446e830910b50dde13f82810e090c1e2078607216a0ddc10b419583d61f5c46e88b1060e0652181d49b176a0c0a1d2c6c11f090d765c3828f15aa1d6c1ae8cbb07e617ac88782f9117a3a8c427851319f10d761f9840f2952053c42e884f2c1e22f417582f92a5a28b41c7835d17aa0c7461f4377809614a44728009908a215c004435d97920d74a858c3086bb335c5898c40866f0564602432387e617ac47f89011212433442788c5216a07f481b952c85a3243456b4295881a2bda147c029166109765528f5d152907460148a848277526c360866081e740d4af740cb82b22c1a042c17f03ea4b52040c3ad2b32109c7a18018805300a409d808501020efc12e40818052021414a80810c3a15241a08807202d021601484310c320a5409d82d12ce60b4401484310c321f6414a813b03e60564065932f034250042a8859f19fa1b7c02d877701e602145e140cb82b20a540408029019604ec20382d103a2555c147834081970a540148cc302b2101c168813b01960744aab828f851e2aaa065c159080e020414a80cb05a200a421887d903e618742a486f510a2414482b8f3f1b7a4cbc068955706460cdc3f4869520aa067c2c68fac866f36ec5cf432395a645744258b7c85a300a409d82d102ce58dca6b803706450b4601488cb01020a541a0861d0a920b42191c57d01830304a5b8db485a3020414a86f50196382416841d1a65e00a2040c0291d3204ec14a80290c3210c40e886c701010746a6b80451d550306a5b8d84810300a414a813b02b2101c04080c106460cdc0e886832aae0a3a19bc13b052a00a404080c111960c8e289851108ba132c6dd87b9110e360a060c081005220dc401813b052a00a40608db50a2610c42888f451cd23a12060cdb5086218643fb94b701821442190d1a3226d0a3e21887d903e659fc8fa889884bb1b7440194ae83a30a5401484310fb207cc0ac825c81030744014808102b2101c14a925508621f640f9825d86fa3a7a0e8c029010220cc30c81c503a108762fc857b0afa1554235837683a305642038295005210c430c87d90276187492a85f903e606740cb837d01da46e41f585d9051244ec8a8846b0afa1ee4a0195850a0d020614a8029198604ec0ac861d106e08744018db5080e10c43ec81f31e8a21449498081051e1a0c0e89557279e0c5c90683ad0712143c12e84d11e050a3e0cf948a81030fac14780810a1d08760148db5027652dc1b3963683a345fc2a5904520aa163c7d640ed8bf2178c2698566805300a4190813b0052330c30b81a1247e1d6410e8ccf01da074428e8e3f172e0d745bc41d1aba21e443d481d110ee105c60a432196f6330a10ec13b0052330c2fc81f30c2e06842a8859f247e0c8c3ee84d124f100a610e8028863f0c141c891e8843b04ec062c1672cbd01960b385fb244215e43c389ca8053031403280292b5e0c7a014c065052a03140658029043a0c8419b80930a3a0d743298c4e866f019414a80c505da0a544e9432180ca0a5406286f6843b03140328b97064101960149465074a019406280290c060a5419b85eb052a05645ab83f7133a08741a2871f1e4e2d74178874f16890cde2f58159133e2e045ac83370c410e9603280c500522a4c54d85e9052a25c4a32815915162a3c1f7871f1e4e2a343a78a9c80cb00a4a328603074a53bc2f581e9018a0a540ac83c90c422404484884f118a019468b83f92c3a094c4ec43c9a9de17ac4d789ad013a53b45eb43a58052519406283212ba22af44d28ae686430a544bd40c5970e) (q (ReplayFast.packedGroup 6 0x2c400e8159077e03540ccc5b3191105560148b2b005216cc59080b1003a05641df80d583ca03540cd817f007224c2058c1550eb60fd400e802902b2572c2f78607077e02c40f281e3027a060c0cc817f006607f442e884f219a240481c821282ab00a478f40d3964e2d0430280d281ab0efc0f140d389b22d041fd8b3d1aa22bea058c3bf03ca56840f1812f0381027635f8f60803b007462f4081830655fa00ecb8701020a3c0e389e3013a00740ac828f180e181c1f883c12afe37ac2f88183034a42d42a78c63219a0e4489a88bb1eba2e9204eccc3051e02040e38607003a027405883f102b2035406980ddacfe037206ac3f10c0e0354603834b186503761bb89b481a7071c2f483f1115627a2040c081194902c61d08cc2813b0274014808101620fc417b92fb194902c65a0841127a6230c45c8df0813b02c4661809d07e20204ae789eb01a622ac4f480dd02aa26ac2d68da7139d03760ac825f1369034e04089d6816302c400e820b079a0fc40ac80d501a607ac06e8cc5181a30f45168371117609ec5e840dd81a600a400e80d504160f441e68b3b0102056406e83f10b5a08ec96f815518462e9429f923b0efe049211dcc110696310a06ec3f102b2187440886f5204649c406e823b0bd222aa11dcc311a4a339206eccb725be050c61488bb221d034e00e80810052056430e80dd10221bd406940b1803a020411d96190a7e1afc91d8e8f024e3d8495d80b1146505560aa8f5c854b169c655423b851e0fc404095a7047632c44558cda8477569c1f8823b11562e6211dc5a7195232b40c7d10f02ab050c45d40dd81aa2d0459c8b0704762c444a4830507221e54453835706c903561d6868a81a715fc593408198be2e1c14783f1003a0554b3b88bb219a020485a818301a655546618d8702ce34b461940d38c0e3a0420783a119863fd45e592051bfa332a040c0dd198605541478607081e59dc45d90cd042e035406990b521920bdc1f8801d02b202040b39413223a333c6038e310efa37141af8c33065619f446e818f0f260a0437e408181ba330c1478155003a0564303840f2cee22ec866821701aa034c06890b5030643241f88e8105ee333c6038ff5197a2f2c6e289a50b66507c3c8851319120a94688808106d630ca06ec28f02aa59dc45d83a1219a42d40c190c9003a059c6c380dd1a5a310a1d0c5a719790dde1a589bc82ab05544f1436b91ba0a040a84359885e1e8c723430389f615e20aacc5f003a02e446c828f081e0c0c0aa811d01a20cc419bc513024d0c0e72081572ae202e47ba840f0c0e0c0c08e80d1042e433445d910f1eba2f52181c261023909761438af684b7107420c8bae803b007462f4253825e05fa120c5e912c9032eaae82dd019508fe42790b7029b04f4b2f401d851e0534303801d01a2103c10b90cd11764694434884f216e08ae1c785c483a3066474e414d803a03440ac822b03a2181c2078217219a21bc45d894d047e09044b88a8b07de28b421e8a8d153a0534a4e8a9a84830fc4b3b8f5d2a5a25d44b9839112ee0534a4e8982847f103c10b90cd117611241f7843d047e25c48688a96847f0bdc17c897e845700740e8822b0c0e03442078217219a22ec12e80d10c0e103c10b90cd117605645568a2d123e2ada115c607003a0344207821710de253486688bb02b211241f78a2d087a16f41158241221e08fc5464241847e30c2115c40f087a16f4559814d1536443c572414da96a1bec1b5413b900614e438787170f3217f2065c13b024d007600e8c5e813b00a44c7401d803a0274147817113c502760e88a9512f659dc45e884f1691007662f80cb003a02741208bca813b00740658ac915421d2454a401d803a02740a68e63051606520e2c51517d9065638781c5100617442e3822b0d6a54443af414d803a3a3c06581950c0e2b542f5825b029a2de412986210a2a2dc2129c8ff1212433446290b5145a060c6f78b62829b17ac303825318f20af42d68ca7029a30947188ca084b705645a885eb0c0e05645fe82539a2e235ca7641958052056412d81d1160e2bb460481950347159459041958c42240448488c5109e57bc85b81e91a2e094c59440cb803a027406587ed032a2b540d18a2f2cfe0b44641860b18390b462d68cc2834705645178bed0b5a300a0cac7ed005203ce5178b210b5a2ce2065c01d032a032c56a83f30bd614e46678bcb06b603ca065c029032a032c04e801d03a207a43f682d116821f5c5968e3115da2bdc68f8b0c832b007404e830315aa1fb430385390346213c42e90cd216a22f43908159066e0fcc20790cd042e432415e80fb0386301c51683591c622d7c0ca8c3486b333143198c2e866f43242d6858d1b8a322a181c539005205640e881a3109e22f43f682d116062cb45168e3116190b462d68b20834717ac079409991fe4334a238901109e17ac1fc961d0132068a00ec01d18bd068e095814ba19a0e8205ac3ad0346078200ecccb003a2e1a047c3591795007604e828f003a023c20782f9221e583c45d813d219a42d40c181dc811f2a5488788bb219a42d40c183f10b7a181c04780b52aaa2b8205ac2d11541023e88788bb219a361c55b90b50306103c1d68926803b0a3c04e801d016a023c5c2814b066e0c0c1bb8c3f280233021bbc3f3081e181c1c8854f1372) (ReplayFast.packedGroup 6 0x44c472f88cf08f6235c63c41a391ae32920c8c607014e17ac191862081c311743b9832f0a1625543c181ca81ab370463040858dd602ec29c86d92aba1b0462481208037006c04c8e011661006e0d1808500362cc2018c951038d006e04c932f24aa39247508e6501c203947c6819722a2523462f81270036029c289809901aa0fdc2f581c30062064417981c71fa23f7476b86032821064605385eb032218843018bc48323029c1fb822b08162e92018c0a7013203541fb82fb006208ac1d44085810a2c5404282b70346029c1f98af71666243459740858132064405d81a3014e07e430e80d50632042c1a3808510221c6c11f90268323068c053809903220c6406a8b1507e60a1a0c8c1a3014e02640d8819107ee2c54143c2b70bd62bdc1438b33121a463c53f8b24832306445e541b198be1bbc053809901aa0fdcb10822b075218140d88bcd199a3e1c1798e5a8457029c4808909109e231485b822b087508fe5d985ad2989068e04c823f10063e2404c88810345027604e937c834708fc1e48e89047e0f2404c80cb162a026406580a70bd6068c1f68b068347068c31081bd163a28bc18d43ed921223144bc43c98132032c401967f1b5e0eb43d191290ae21744383882f0792027604e856909a90f26590831b8b662cd211fc31b047e317a1ddcf67175e104c60d4383988a16b462d4085896a53cca7a861705463e1c2e485d90ab20f341ec80e5010a5234ab9423f9d122cc4b10809901aa029c11f83830752181427e43a9814e17ac04c86210a26049409380e1011a02cc8a895bd2c290e0e4808909109e2314a548a2d186d08fe04c80a70bd60a8c0d883830a26188411f89008707049409380e101ca02cc8a883a8834f397c04e955d293644c40d387a92cb64f242ba8d2c86371bbc59842bf86360afa19bc08d066d0cc62898a7f024e02ec59142ef9b822ea20c8c0d5160a2bfc0c88b08814f026417780a7016e33c47138127023a171c2f2851301a20e0c1dd83310832105420e928b18c236bc5ce41298f4204a423c43838132029c34080b7024e144c08e80d119e21794ad68b30857f106c3eb82be848b0e7c1c140a781320bbc053880307920274747853f0d7e13249568b47007e049c02d870b2666259cab589d081971b74997925501ca0384374819722a2523412240a781320bbc06583c9013a3a3c29f86bf1cbe049c02d80bb0166029ca4680f9032e07740ad847512ce18f431f920a81970bbc04c83c91d1e14fc44080ca87930264177955d1a860f0470586c10cf6490423884a315810bbe1e480990c3a0fb456a9121016e049c2a180b7023a448417783bf26c2078c62c805704ca549a1f6c09925960f2662f8ad5013202dc67885e5217a0eec6658ca50a3656b4068811c87772b5404c868116610dde02d84c286870e7c1a143718d7e541a14fc2eb053d0dae41a88f886cb17e4722435f87ee21821acc4050ed90d5e1d5835886ab14e422b432b877e079218bc3ff155d0c1e3208da484b7103c12d430181663f3a101c3ff04050bbe1fe9350803b0a4400e4175838605d2168c3191035002e18c800a815b0c64056413982721de2160c1c309cd0a3e16e8e3c84f713dc1aa420b87e659aa0e3c801121506662028ea682ef171c565416d9002481206ace010209029655f962a813300745c3402988ba0c1c26195930995007600e946504160a3c0cc80290c0e133c4f14029851e066400e83bf014a00a430381e503c603540ad841d013232dc4688ce4813314cc22e8f410986017c6954029991200a41478607033222142f5816d014a00741df880d246a1e0c36087d304ee1e4434c9489007e144c31088ff1202432442789951a2e288c4f586e71a7d00a614786070332221400e81c7051e06642f5860702da27a410786211202213c47f90c9003a02946738029104e05dc04c4199803a066405241c7acea0b420cccce715a905b600e9465003a3a6400e828f0c0e0294014815903320fb4abf965f030604f40b685eb03fa217442790cd1202084c31080d1058105b6052801d077618740ac85172afe0174ace965f02b605ac1478ce71582071c13c869f02da2b4c673852115ce2a941778300838f2ed40e382692546128a10dc98904f1082e74c801c82db0984045816c838f09a49dc4199a97e50b41dd944f0a2e55fcb2f805d02d6056c0e082650d1e18f48b841558a3a53b2052cb87197a05540cc801d02b20efcb1f880d0d7e0ecc336866f014a0ffc69b9415043502960cc8155003a58fc4068159077e1afc1d98667253a1e440528029038e2cc430387670a2653bc56a41c7931e26044da94a90b4e21744ee90c92cea26544f5415582aa0a3c0528ccb13c6007474b83bf0c0e179c29383990c4223fc8668ea903c659645ec4155851e055430384cf15a9055605289e281a70c5c70d40a5803a519405240b18d5a0792052c0a5197600a400e80b11d2e02941df912107fe472c0698155197d0296058801d077e07940b1815707fe472c0ac80a50162007489085a707fe0efc8e58719003a0efc0f2816302ae0ffc8e58159038e02966d88e91014a447c2e485c70f1a145a0e3c01d1d2e33120aac41d195614645e740d58c0e07940f1813d030658ec1fc40b181aa0554058801d077e59d456781e503c604f40c183f910ba4334a238cd881ab))) (q (ReplayFast.packedGroup 6 0x14343738e370c91032e9c5879d0f1e1b9c3368df680f7032c00d813b0a7228fc22690cd117621a44278ad5170e2f2c4d48a1b011a0e3c03d40cb8276032a03dc6c1050a048200dc53900f5002605085830ff2002438792ad2c321c3c05187170f3252746b7842f0fb2207c0ca8407051646e478e837d0fe2076a004c7f90296006c00488928037052c40f967f01be069c00d85ad0369069e00d8583070503a607483890f3a0e1c1e383cf07be44fc159414b8ff2069c0a540df8fb202843fc80df085e464c38b870f1ade52743cc80a31d76207c0ca8407051646e478e837d03b9002629f86bf255a362c00441af890e064602d811c81bf1fe405080cb9662041406583190d21028605080df032244842d786a08323037c05081910582365a0c8c0a101be06bc3fc84252259037e05087f901be50b423240df9d2e413c050c0a101be448455340df81420b040c8928b01bd0646a328aa7014306443fc80a10a7202e40d888ec836b308c5bb8bf5190e2eda0d8c745079e0f341e881b10dc252248c085d683631e7c9b141919faa028605087f90322069e29f86bf03fe13220c8c0c50297160cb0c40e98e0e174441740a182962004665814b01d202840c881a38ff21c5c3c8813b293a0b0451e8a0b2c3e002c23b419181d21fe4a6485c70e2e1e440a580a121ce2cc4603949d2c3e30ca0a7c2c11489052e3fc8d3718bd019603294d681d31fe469b8aa681431fe469b861d01423ac41128eb10ff234dc07481808117022c3a280b928e6195a095c175180d047e05c811e824716bc05d40ed900644a46d787a30ae21c1c8bb9489269a1b9a074c0e9024503960ac8a2a81c3053c53340bb804a29b2053c3ef121902760128a4e811f146c0e3403f8582298a014c0251fa9009e0728124804b026400083fd077e110c20490ff1d32029c2f582b7004a0cac0f1813d0306085443490cd109e23fc0fd83370c41009604c80011d320ff4a3294bf21fe0efc2218409014e17ac12e83311a9e2d0200ecc670b4e31b200dc3c10109002601f870b0de62742000cc5f0036029c04c80010052136405d801d1ade06d40138513004a21a442790b7027a144c0b094e900110096207860729c6085a00ec01d014e006c000802909b2026401285130176103c1f98607011e427c09080d1042e21a4866884f117642dc21e8bcb05e604f466a814f1a66303a047c01b003a029c000802909b202640128513017601ec070816080f71bac40193668053026403d8d6f0322144c5c681b10d8a2d94a93802904ae132424687a11c5e52dc3e8407b8322144c0d8807b0346023c042c803013901ee0c88513036201ec5c686c52a4e13248989401225d01ee0c885130362200c04e881f2cfe064407681c48013301c0a78cbc8003006c20780a707e6181c1088099003a070c07d861d000201ec09584d90176021440880250a2606c40a5812101a2085c43490cd10de213c45d894d216e10f409e81e1001202ec09080e72c4a022c141840106024dbc1588019070a036c09b861b0cb253ea004c1f9125652d43998cd50012303a0a5c099003a029c26c8025010a02ec28981b1014e0fcc30384fd0a26103c09080d101ce085c69190cd10de1e4445d894d0fa610f4a5a915f0e66422c64c40258c0e17ac012412b8132000400d840f0c0e029c2f5812b04160e3c0a586210a2600a20a5c8ff1202433442790b5216e060c1cd412b8256006a03dc001003602640a5807b0a26069c0e5814b00f6144c04c80bb081e181c09080d1042e21bc4a68bcb0d56333a0e5c0bb0dd61afc72f81210ec2016c1899332834f006c000814b00f602641aa816199121484665407b89b2009e05386070bd60074012d5ad1d46188447f8901219a213c85a95ef216e01ec0128026829702640c88513036200a4095408f83222e342898099036200a67058931223208dc23a400180360264014808f000202ec0c885130362022c2a8812101ce159c89d8bb08003023c014801b0c3a064428981b1000220445c696290d8a44642b484c91cce1f4a000c161057a160c2af801d038603ec0a5848f0d7e16ec47788f511c2226c41c891b05fe00043548ef482970dac0c881c51c6203b628981b1081e029c04c80ed0415023e014801b0132052c189808f1995052e00d808f003600a4095848f0b06157c0e180fb0c3a16ec47a88e11072246c0a5881100021aa43628f1a8297064428981b11cbe549c0d3912e8257068c0c840ed8722382c6a186c108e211ec60e40298036026430e80ed0e42204421981610176023c045812b0a2614840148c888257026415e80a707e6181c2f580fb2b5a188406888ff1202433442790b52bde42dc095802502965a0411d8cde811f02640b080bb014e023c289852101c232220b0d053032103b600d861d0132058405d80ed0116021440881910a26072c014c0290241072e04c81910a2602144f786d92116326c64892df184103b604c81610176006c0c8851301da11747398377024103b600d861d0422186c0b08099017658940c885130362103c30380a7068e0484068821710d2213c85b813d03c256c4048929b002e565407683650aa61bb20e2c1c517f106c620780a707e6181c2f5838f2b525394b0a416180360644289840f014e06c45c6820b071e1b140b041b18322144caae86c12936) (q (ReplayFast.packedGroup 6 0x2840de8031020a0394056801d162902b60fc8a4e803b02bc056858300622f2c0de8009044e0e645268be70b5a204c00e40af806204145e581bd001256e443f821a815b00c40de8009015a1fbc04c8a268063002401880c12a12213c45e8211145a02bc18e8c32815f030401880090bd60844a98840d179500c6536811b0012026401886dd2a42232c73282708063046c1088ccb026a030467585eb001206f400080990fde180c30c8031069a18844808909109e2314a54962b145a04f44de8c37015e071209acccb018217ac0048099037a00041f787ef0c060d340e389ab08aa102c7508ba4818300c456a40af818208741b3819d032e3964057411b801202ec08d8803042200c410581351bfa35bca4e8cc303b6066a105c803001202646b780f51ed2082c07742259c26262a077c98f01de2bea105c009100602646b780f51ed204ee680813a8237046c0fdc0090175076e30183ef00120d2c4f8817112b5046e0de80310422002406e80990236180c3f7411b801202645988009023605c456a411bac5a08fc4f440f38012187453040dd83b627ea036ca85131e115459e4031801200c4014821100da037432e822b03f503767b5806d801202ec018c0310c3207c43ec80dd05823dac2d78cc30f4245bc08d807709a2134c8d7869300d90376018822514d9023e8a08098806300c404782110012037404c820b14160b043f680f28417002404c820a81bb00c4047821107de002485e8d6f0fde07fc30180dd2b76263c5938afb0a3a0a5a06ec60300120b041f7831901ba3a045e540dd81ba25aa074c2f705fa2bc2018c1bd011e00c40748009013207c43ec8243141616bc2dc8cc3164218543d0916f282601dc865424384220024105c60714da0fbc1cb8c650a9e21cc66140e9801202641d34031811e10140218cc30c0642f416089a104220fbc0748b3d2b76282c4c7803102da048457d820b01560d72074cccb1d6608fa047c08f0086002404c88ec811f0844004808f013200240fd8a6c811f08440478cc3217a180cad38d6f07de002406581ff0c4213a447f8909219a2314516843b071e03a44c782f115f503a64018c33042a10ac3d191291b5e15c40c180e8847f0d3420783ef02da071c11f89aa811f002404780992bc1023e66190bd00120b040d3821106820fbc04786032b4e2cc411fc0090c4224244628a2d2b5a2164619408fab4e180c00481ff011e2cf44f48e8117a9023e0b689d7011e26aa115c7a10c2a07c43ec855122de167426884d300ee01b489e86932b923972113c1bd13850896218861906321f6400480991a7a0b3210dc009138a2c5c5d58c531059085e00490bd013108460de8c5e840f0cbc2698206803f002400f80430131082e2078cd0840f504c22e8ded227907fe207829483f72cc46328cc283f356e4af2967914a5076e0048a4f12d605c450540e58012026407241d990d630c20e5c28307fa446cb128a1c837b06f4b3a8636838b2adc7e48c2a837b514c0d841b58012278c56a85eb07322cc20d1c009034506c600481a7813229b209ac0090269068e89080288337002404c8a04826b21244784085a15e58da004c00912be515462f4009a8aa2a9c0048085026a1da4661881f074102160428c06832b0e343c193e6810b0214a2a8aa6829f0eb46b187d282974f9c22e94eb0f060cf4a44413b942226aa090c5fb2b2d02160908085209d048609087f928590486b3a889d198503fe293851d164903b628e8c24810b515404240e18fa61f5433786f2810b021400488df18be00244f1808501da527407040ed810a1fe407694d90e2e06f43c88a6d166221ac61940ed810a03861f78a6d16622f2c1cb80fe810b18743fc8009063202141e086c101c235bc38b870f248e46746a387990dce12341d2821b0a8902163fc83c10d82038404295211cca5572070c7a10fa5021662f87f9010a002466189e317960bc459880c91865037e29886b681970bb46524085875a39ba004d4550011006e0a280e08013413c55387f900360024a6c8cc28037021400480ad0ff2032c5e5801b181a181c00f8ce31f122f945368be116ae0e5407640cb810a1fe4065801f1cfe1e8434e8ce308f20b9c7c4870707ae102412184e501be181c5368397024203b42c041218b6a2e2a076ca1b174622ea06fc3ef0ff2007c7c4853914162bcc57d8b11166a0bac1828149086e1df47739098810b00240568c07010a1fe462f80cb19c611e4383824315aa30cc65e83050722089c1af40cb8012330a042c0090ff202143a283cd05ce330a042ccc32afe0b9c1e6861503360694631820d040e17240ec8085025102860ba8be880135154004407b9e4a094a004d04f28aa2a9c00480a100f6084400587f90196103c0d1814b0a723e243f98a6d2c2221a4866884f1176037c2f58889265a26a45e58b571816023450d80ed072a2f8206fcaa5155a0cd454c40cb8016294c0a7813b15722724522407b8196002405087f900f60b4400d81210bd6052c7c4840701be282c57d8af3081a11fa0a5c0091fa904864fd8a850d920b02065c0a1001201ec16887f901963e242038b1501bf3e2416b40cb8012053a03dc7f9232604ec1a8401b820a2c1a004c0090a7202843fc801b18be01ec1d6842b2cfe44a46d787a30ae21c1c2e885c70ba620bc0658d030a12) (ReplayFast.packedGroup 6 0x44c5678c81170607a4a8483f7058a09f442e94351859007e0568027003e01e6017807100360b04101863680e301c403c801b058200fe3f6803e80e33dac00d402780360b040178105015a023c4f18539004e0024091841b0c0a01c4a84885d21921f8c3c88cc3206634ac093407195aa023c00d82c1005e027403889e2813b023c00d82c1038600bc004912302461d1437c83cd0b6a16e465c8c8106e239b2047c01b015a181401781050012023c56a950910ba4324355408f805e01e400d82c1040644842d789dc80f3000438d80ad001218744089024803f332c03c8ad4803729b4004809900363454017401b803e02b420d8605005e041418c8009011e027452289f705e203042f583451f525834b078a5d1426148c09e801b0dd604fc52a409d98be002407d80990fde00bc08280e5118622e42d680ad0526181420d88bb21921f8c3f288bd109e0bc4000809d194a2b542f5960d2c1e34e42c38513027a023441d94e9099a2ecc375917a813b03ec1d087ee811f007c04e8a6d005e0414056808f0012009404c87ef0c0a0fbc48689e90dd602942d6825f139e10a445640a593b61fba047c009004a58b4302897b011e032c310409d948a002401289c2811f07a41f7841b11fe2404484884f118a58ac21e82bf0875007e047809d003e29b401780a5198602b4004860519ce029c47f90c9084634ec355401f803e023e10b8a6c803f027453680fb003e330c0568009005e041404780a7121223140728c5e814f002414982a4814b2dec18b409d801202ec4f140718a72047a018c00118ed00be5988bcb001200c401282d100e202b401781fb03aa317c603950910ba43242dc880d296a193c644402f8012181c01282d1013a0294355802f180d029605380090bd60094168802914d229ac6c68a2b25b614844a38a55109e0292053c00902450276004802505a2027474a80092a1221742da90c90e9902766c68a2b14ce2194a54407195aa106430381eb001200c401282d1005200040d180b9015a1f5c088809d0a72048c62f81fb1986301c2a883ef045a0e5c69388bb0a9e366cad48c330306061c0c287030e02036416488b1061201c45c386fd053e1b5c8bb8b7480e3002486489950f22048c01480b90dd6101471189a1214a057c8ad8070813b044400480ad0c0e00c401282d10052027406e811b014e02d409083ef121a332a090c5b917d9029e66080a71805046e004802505a231940c58dc92365027600481a30052027408d8121016a16e462241218346316a08dc09d0012068c0c58dc1236504460188f6b03f503760048607004a030653580a71455027600481a3013902d605c8533040d00c60188b30811f002404740319796278c018966910d2213c05a87ef169102d600480c1006202d44f180ad25be04442d785ff01ba28f45b58a18822300c456a40b5979602d400480990fde00c409a80c1048216b405692df0012026408881138fda3222088c00918562b345b5817118a902d65e580310182026cb16800901321fbc96f8981137a2dac4e383f306b605340fe4031979604d4060800900621fbc6618099003e1fb4536803f8b723222018c135018200c44f1803f0fda16bc00485ad0132296a01fc0090482026401f40318b0604d40608001001200c46738b6b101a06ec05a824101ae044c87192e9146e3d6a05ac0c100622dac09a8ce70b0602d451486d4816b0024160811b25be256a018c135001242f4160803112c60904531403180120b0420284190c0e048404681732cd2090406b803110da348c96f8895016a0bc474094d102220f141f7892f059d02d6202812102ce02d460941738136002496f84050242059c4de80b583a202d41944135997a00242d385b50fde069a08dc009058200045328a25048225b2060c0c1166103ce0008b4081cb0fbc54f40c19796278c00480ad1c06332a057c001199902b60008cce8143000456b409b80022792042c3ef02d900c60048241003b32dc000c01d00620214004809b02b206f400580010fde010c00e87d9015a10bc38790c31276355c141910701421bac3719479088e44c471281c10d3234d2056c0ad003a026c0048159037a002c0008043103e3c7a056c0ad037a002404d800b000200745e580d7117d02b600481bd0136002c00089e2810b232c082401d803a026c00481590016021400e809b001600240ac81bd0002010c14184010fb210bc861861d046a381417490fb1aaa02b492b91d328be1b5c27a82df0fd6000c14783e121d502b600481bd0136002c000801d02b20a0c200842f1c0a43eca2f91d301e60a3c16f40858772091c04240a188020e7c11e834306164d3c9948dda803b002400e802505a2026e0188c06803b00c4082809b02ea2c0c0de8031013605d45e5801d0012181c050921f1d0226d204dc031020a2cc40188bcb003a0414004809b0fde028405681710482169c05790bd036a2b8a057c00902e22b340b98caa815b27a40188bcb003a026c05080af217a58b43f7840d015a0bccb16840d00121d94107960f0b4e04f45c889e6815f02843f78bcb003a27a4ae7840d0d8602b630380090c4223fc8668d87042a3db44de40a1803a00c45e58009136205c41208aad217a2ff204dc6070012056404c8a0f0136256200ec031037a002400e802505a22f9200ec031037a))))) (q (q (q (ReplayFast.packedGroup 6 0x43ea018c029001600240ac8025007e1ae44dd4001801200a40ac800b004a010c00f801b218a100400e80010c3a169c40887cf15b9009e017802900120564005801b007e1ae400f90c5004e17ac0188c7301423062018c0290012002c00d8025218a271a013c0290016006c8628026805f00a4005801f0c0600240128001005e17ac01883f300da102c027406d805200240ac800b007e1ae4042404f93d605b467240318052002c00d90c5006100fe01f800900520564005801b218a0094021801f009e17ac036807500f22c644c7808f0a4614745908b270fda3c7a03cc00900520564192801a80eb00a4005801f001200940ac801b218a4b7c03a8c1902e226f203ac8d307d20912036c03f001200a4005801b218a0074012801f0c0601d403c8b111632105c0364079801200a4005801b218a009403a804f007e007c00092df18620f2c05489bc80eb006c004802902b20a0c00590c50802000430e88111be637d420f404f807e00740278a85001200a40ac801b0016007c00e92df00ea1bac79d8245156d01d600480290016007c96f81590036009400e844711a62ada027c01d150a00fc004802902b2002c00d90c5003a187400f800125be20448c88ab6807f00bc00480290016009400d90c5000227ac5a0817118ed00a66038075007e013c0fd85b91ed601e46448009005217e429c814a80f3002409180290282324a027c5eb001207ec2d785b52a12213c4808cbd015a181431081612a12213c45e80ad21a621740048029003614cc22e8cc327ce317c210936b009e1e1c3c1934b229e2cc2027c4812c5d00fe01f80ad009e01d4302801b13c601e43f78cc3011606c42da85b92a12213c45e90d3191232f462f880d0329022e2f58009011654244278901177e1882045c009143207b453c407993c6160c2d785ad2bc2296c03c87ed14f101e62f58605001207b405485271432293c31083fd11fe4324492944f1479013e056803f009e00241608a63068a25aa027c2c1013900fe0048099007e0efc045403f80ea013c03c89e300120264021801f0b5a169c004801b007e026c38f81710226002404c8c8f186e3c7c35f8531084e0eb40cf935901be1e746a9409bab161fb4625403f803e169c004801b01361c7c0b880a9167a335401f8c3e813717ac00f860300360024ac58c730a4e188447f90c90286249458c803f183101e602780750012026400d92cb003e16b4004801b13c60d1462a8c7d0e3e02a46158da71965013e027807507ee17ac00f85ad0b4e180c00d800901320a0c0008cd9193a27ac22e87ed19ca149c31088ff12022424866884f118a34e4b15808d027a35c4a05832126ae1e1c3c185dd0dca407404d8421077e0ff487f83eb00f204e204dc0010c3a20440a7809a809f01d41fb85eb003e180c00e8001001232dc4f58155009d00fe1d6803e8143105c3ca852710ed027600e89f68137000400487b318ed022e880801a80f3006c88d83fd0506558c21382b12c4a0a9caa780d1003a00045a089eb009e084c0e581830f4d01d600e8ad4807f067c685836c805f0074050402795720076013812b0039009e00e8027058200fc04d402780360074160809b0116026c03c802f00ea2cc400d801d0582027400480270c0a434c45d90c929221e442dc957708b2322204ec0eb283d01d6017809b0002007403c802701e63334021855107de0e5c0008009013a0f0c45e889f2a1e000416081c31736310c1828074805f00bc661409d85fa0be44cf409b9ed6007203cc009004e00741cb83ef2a5a22ec864860700f252443c88d9b0df6103cad480d10a9e060c0d9801b0fce30ca03cc009003a009c1cb83ef0c0e153c0c181b318ca00046618c35270a006a013c02718bd01d6a09832d27cd00be2d7801c804f3aa400d401d94da009c00e8075042e00bc00d8009013234f400f95bb013601e404e808f0a3a148c58083631635023e2088009011d0276add8411001203fc047c8770f2a2c4203cc09b005e104400d8009013234f4add8283080a01e4580851d011d01e60f88078813700bc00f801b0012026469e95bb0e3e2c44208801b01f60024112808faaca353a03cc165073e4d3c06d841e805f006c00480991a7a00bc58c40758002007400d8009013234f4599401d842e007c004802700ea17a400e92df1856009c047801d80ea17a400e4075803e180c004807500f2026c00f807500124b7c076409b80ea023e00d80092a8a026203cc621028623fa03ac01b0012026400f80fb000201d403c808f013602140c988670a3a24841b18bfe8137006c004809900ea023c00f860300020c641f7823a811f002407d80010dee2164ad640718506109c5ed8d5300e101e600f800900f202140c988670a4e02ba042c001188501e603a801b0012026420281f1000201e4608816521de0e7c1bf40798002103c00f8603010a339203ac00100ea492c6304075803e002404c801b259600040048c571836147454440718506109c5ed910704c601d4a4982b2805f00249658098804f002405d89630036002404c8d3d131e007c004809b25be006c0f880992596009c4da925b1379009e004801b013234f404d898f003e002404c801b2a8a097a00fc009013200943f7401b979600bc08280ad0fae006c160802701f601c400f80790b5e16d42dc87ef1986) (q (ReplayFast.packedGroup 6 0xd402c9543014e0f3c05a8c5906ae453205ad6812a8600d405482b5119e4fac04f893d18f902beaa1803500b208dc15a8255255e197c1d5827680e301c47c08f830e863dea054c059006a550c12a80af046e02a415a40af80b2550c2a386d914da00d40538405079e0a0c87d83ab126e486c0df4059806a550c21388f30e12016474140719e423dec7bb8f8119da3e0a02cc6e92aa500d6b40807f006a07c42028059015e01bc0384059806a02d43a383ab016e00c4536968104aa474c02b80591d4a549c3de8547289202e4317818081731ef449981cf1f4d02d62138405050607c45ed80b72a865a046d6835923a608e4037865f134500d612a803505523cda056ca911dd100d6b40807f2a860a0c21380ad015e0acc03780351aa6031c18a8260815f1b5c374800300e102b6aa1968104aa0a0c21380ad01ce5a14a468311049a0fac4a192af1e7502b69d4953b23b221c411b80a992464aba053c2832ab243a2013c5f721ce009a052c60f075d028632f92ae8137201404d809d885e4fb204dc88f299502667ec8b6f1e51025e07d8030811f3b647ca81e30117073453640758d8a151a036c5f71ab501960008cc68097012c402949f0be6173c46387d928e201d4a18843124aa20dc0678dc3032e1ddc36883eb00da101a025cccf00960194661808b0ffa0be4603843916621bbc619408b8ffa063a025c04b19850216a0b84872b42077203dd2e3288d012e0258cce80db50c48cf86ef2cbe55fc1e0806d032e05fcaff93892a5d012e0328ad500f6301c3778c330ffa012a03dcb8716621ff430492df00f61b64619407b87e624345e54075acbe01ecabf406da33e597cabf812f02d652344d94065a8e2332a027c5f50bd9012e040831e808b016c999402798be0024661801b0c1e17dc3158031004e53d40d094f31aea555c1e694191c2202fc02d8825299d009e0048cc3003617dc912802700960114598404b8aa20192022c031170e006c8d580091986183c01383af1c6200c42fb862b1efa1fe4b3b88bb219a0bdc6038cbd1866333c46e944723c209fc140804b02a1009e01880091986006c30785f70c56202c3fc92250a2646ac5988b87081e0bdc9df88bb219a2304414884d117a222c8648ca5199e332c6038097288e265436d802706c204649da82290bc1010e0008c84807f36a4083810f1d7900c60048cc3217a22cc00d860f0bee489447e862b0026005440587b10a8d007e4c389aa8013000400494c719910026603801b003e52f400d91ab0b060024405803107821b0413b92ab132d00c6004891f003d002600d91ab0bee00c40048b43008642f462f803f008a013a032c5f702ce0c0ca6b40458ffa01946184043818a006c018800928b2007c2c183c100e9002600d8009217a007c02287f9006246ac0218c5f009f01b40478c32808700fc63040098782006c3fc80310b06002404284df0116295c021804f0dea01b40478c3118462d8c6158c370db611447ff408f9a4a03a421c408b82ce535ca2e808a8087006c04280312356010a045d21703be58040e0403f93d62e5417b803e8087295c00f858303ca078c0b1815700f2070402f8042810b006c00f80310b06031403a40798c2624b203ad65f0d8a058c0ab81e300ea070472c933a80eb017402f916c80cb349459e403f988603245a04009803623f40f1805f00ba015c0c19141007e295c2fb801f050613843fc8031235609dc16f82bb0d3e102437d806500ea144c314860100121f944a488a711d230c44de852523662c2a03ac0430c121f944a4894b114e20a44748c311a9226f2036c9bd1c2a263a032d141009f312c2d48c68807f006c47e81e300ba549a018c01b007e55c485e83ad003e109c8d5951f04aa436400c82890061010e1c08c9c806300c4170403f80360eb400f944d2356436447e85f71ae60954213885505c25624018c943049209ba017c3c11039009e04b86db0541007e00d94c7180e007c0138031289a220c2fb8b43235624640178ba5175a1fe45ec8851087100c60008bc7004f009c00f801b289a220c2fb8b4323561fe462f82f1199e10e4619402f91fa0674abf40279356007c00585f71232009c00585f7003e51345a191ab137a261c3fc843913d5009e00f800b1106271a00fc027003e00bc405906f1b3a18bc5db85d10a6a01942d48bce805f00045e9801f804e006c00f880b20de36743178b210ba214d403285a91669007e00f802f05e2035c07a8f5e805f006c013880b20de367431789cf0ba214d403285a913cd009e5e5801f03fe0fbc4c3801b004e00a4304802f167a1bfc3fe87e50872252c5888895075a436447e8af301de03da017c0d71d021fe46ce8e3901ea40447b24029803646ac6674027803e006c4c3898f13d246ac4f586ff0ffa52d421c894b137a22541d690d911fa267409d80f6804b203c00d401f98be007691b801b80023322005c00113bd002666689e50a4a322a000c03f03e6006c2168029001205640008283169e007400580250802381c6ab8d5305ca23ec7574001805e009c20880290016007c00480010bd60fcc0188043124a1e544a3894f10ee213c46295ef021a10f2021c001005e009c01880a9005200240ac800b007e1ae46184031804e00042f5802f005200240ac800b00360a0c00f8031124a251c42795ef011a) (ReplayFast.packedGroup 6 0x2a0c9d21d03c229b20c0c26702e9030e1cb8393182d025e133857302e900fe92084b91c1200fc07d803d25321a6c030867101b6060403f8019012e030c70c819309e6461c24641938ab2156c022863a818700f401f8181012e140c030807f01864b945da409781f629b48fb809723b1061e5cf872d0e6e417a0c2c69b00c2183c2464181a48212e419c403fa48212e41338187030206140c7803f1fb106160c092410972099c0898185021e07347d5418fabaa06fa0c0d24109720ce40eb8181030f490425c8e088303099c0df81cf030106161338ed883035754762417d890e505c0f1947e82eb07940df8a6c826704cc09b817082e751fc038417183ba01c20b6c4f509ae021c08e416b8e7a1ccc0e78fc682d3075c5f1416183ae05820b3c25d031653120b2c0b1024d058e23d84cb191105860e78eca82b3322439f9002829b05643a0814c82b33ecc3958fae82af008c32884af24a5054689892bb05bd038636280e1126105067b98474827f121c999934909190486264811f927a322207ed431003503ae04382ca819f33ec3e940c7aa765532053c5512561028617e80951945027e2e4964680e3041453640598ba618aa021c3c102a209ac1ba805d0086099402c84cb00e2352c334845f08ce3cec04f8e43036e469cb0094811a42267204fc26b00b2132c02180711a96119c0a8837500ba0994721826b00b2132c02180711a96117c233866907aa17341ba805d228a06dc00b843f1e76571a038c09f02a209ac02c84c90b2e01c41f180fb06ea017405381b7002e451491880a10b36132c247804304ce099415e9225075e049c913812522d229b4066961327f60b6416a84e305221d8406380eb023e033c5cf813f064e0502063cf7b017246dc7c14071808609ac02c84c902a2029c1ba805d036e469c04f8597075e48942fb8c7f2902099c913914504ca0af41db8070814f0dd4135805902a2010c02e8265014e387472140a782a2016413584cb0992165c2c983750142027c053805d0086099413380c728624c0c26582bd1c86489c01d906f1c121bd40908071889e01c2063c15100b209ac26584c90b2e164c1ba80a1013e029c02e804304ca50c413382b5267638249fd876113c236f405c8fe2814f11842fa84f30cb24b9ca82409f86ea09ac02c84c9014205442c98597099601740218265013e118427980a70356541472c8d8e814f0dd402e81b70216469c06340a183e648c494c409f86ea017405080a701fa48c40db8017013d03f6005826b00b20544021837500ba09947218e1d1c11029e050826b00b20544265837500ba010c13280a71c863874704800a814f099c1ba805d036e469c05380c7a902002a053d601080a1eac4b38d548143054413580590992165c021837500ba09940aa80a71aca451c0db8127024a4fec16c82d507d608141ff8a7109ea0282053c12702a209ac02c84c90b2e010c1ba805d04ca055470e8d6504d60dd402e9147036e005c0668283024a4fec16c83eb07fa0abc050c76100ca20440c080fc80b309ac02c92411279027e00580c71c110166920801b02a2027c30b8059020e167202cc09f02a2185c02c824b03060e3c3c880a106d222944278a550c52179468d83b717e902861ba8c22813f0dd402e815502a2092c0c181570f22308c1c78369115221bc0f78b2080b30dd402e815502a2092c0c1838f02b2055c3c8859900b2027c5408ac713e60584558409f8bee1efc31340598142016404f80a702c3183470685c082b3006c9818ac080870544135837500ba509c34d8699127a055c30b859d0b92185c314804282af06dc09b859d0c1e010a0aad22d00350546898826b09923224135893c823714f408d414fa4aa015c997408981120faa067d021019e1ca43939054829b1cc47e2414b831625ba0a1d42f02f50506817902c827f417439690628237046c0588124827b4164393905a81d730140a280ea81fb03f45dc87270e5a42a209cd2eb0c5504d609a8fb7039a3be209ac1cf03ae3b22095cc51012a2aea091c6c508ba131a090c401056a0d3c158411f901202e208dc53d024d0466835811920ee1cdc83a4119a0d60464396907282331c9c83541139f72073477d411188020c3c3c2834881ff03fc651410d9dca07347d041078b924da2047c08f039e075c76241059dfa074c0e48ec4802b457c9cb8015001a078c0ee83b902fd03fe65386ff177503f685690ab0e6e428a06ac2ef01aa2eba07bc5cb261d03ce886922481db2014a1e40eb980a052456d40e982d24cea073c5510ab205f2072c065101e31ca06cc3b70fa5035e8498739211d012e00d942b01b2013c02580c905e6467c64480d722be21f406fd64d095a128481d404b8d120a8c6c0804a81af035c64440ddaada128425b904681b350ac62f40d7a33e5134a1883c12cbe445402784870946233c13a856923e21f42067d0650e7a4282065c6132ccd0326a188bca818b3b8c79880fd1ec503065ca8ce50db632da05fcaf5164d02ee0c5818d161d02e63bd8b9f0e661d0c85340018952000205bc58b200d02d644180268003000446640af800214b2054c0010a55029e0008c1e8143000458f409f8002296202cc001192d00d658980350152550c02c80b5014202bc7078471014e0f3c12a842729421ef4000809f1c12049c31789d4816b))) (q (ReplayFast.packedGroup 6 0x41340b09042844b150400d402b805600d210ec12712ce058a044c56f276d021e0448086843717dc1ee83d51cae10fa10cc4eb0076483caf34217830a3b5a0d1c251249e068a109c02127810846821815b2099083e81f815b2091020e041819f030a3fe2105d04b02b64102103c207030a067c83f42079e22056c7844205840a3c040c29078840b067c0ad8f0a8407183c2c881ff1b3a2bf20ffc7f90c4a158204ed321013a39820a0c663028106ae65286db170d004e31e81ab002612220fecc5f03f71ff466741f9a94a006a0fad471003507be02f906d037d07b63fe8b4081db03b400d41eb902e4a7c0c041e9a0fa0614783418183d2060409e8f0c83d33c5c0c2908c838f1f240b141c5838a3c140cd8f16838b067c09e9082835b06b478681811e2d022604485e2837b06b4786815b1e0906b60cf818520f5013e027801a835718fc23484d6828b2b740a281479816051c556419783023b7204cc0991dc105de0de8625038e07120a8c19702ee3ff40a8900682ef129c0bb8ff8819f171c2e480ce83433e34418883e832f40147fd8161201905a60fa95608273413482387352091044e275920e80570eacb40811304aa00aca9482770d661bb2088c18502b63bc2087c1ad0213066c0d540ebac520f043e981e31fb62be2074c3c104f103962aa857a81a714ec00d4001821e1cf400040a98cfe1ccc05440b5816a16342c48f52816b3dc42c58f5881633dbc2c58f548133066c76d40839dba056c76d40098012330a03ac08303d1019e1e080750036019c4058c9503c501d600d8613016a019c07d801d10a20264661807508624cbc92a8197279e3aac48190fb2cbe03b40bf40998c2607cca7981a129ea4f3caab83dd222a0ed44fe80798be61544a3480eb0bc501d6033817900ea01e417a80e480f3019c00e8bac80eb160c033801d01f6214400d944d078201d45a1862f046a04442fa8079114209e203acb430bea18bcb13944d078202643da8075076502661e08b430bea18bc03cc0750fa5019e00d8169085a07cc07d8613267601e4a7980d3050608dc09c8cc30782382c498889103ca02c401d8e09056a151c37284ed0dda17d48ca877500ce001c2c48edc80cf042403380991e6a4aa479540d3a46e10b40b4807900224ceca2680b503e60f04074889103ca02c4203803904f21af46a580d31a520a745c282fd16d905a600d842d29e651343b5880b0d820f0444892dc813302647f7803702d23fb20f4c4ef09ad02a605481a283c31c7448981a6815346b405441c5838a3ff20efcda30249076e30785f30c5659043e2817483ab337c63787fd19b5074676c81cd1f29072e886943283931efc31541c7833604ec7fd41c5821640320ded0030336407a0dbc58d1f3906d6307859f104a172431541b38be654fa0d8c8050f76086404e8e5480b3172c02c41ada07a056c82341ab830240ea05bc0b71f39069e24786a4815f123c05740a9891e02a20d1c48f08f9067e2568c88833b12bc644419b89563222033c067191106562598c88830f16c46444185894232220c0c49f191105de24d8c8882d712646444169892e32220b0c4951911056e2498c8882a31244644413d896e322209dc4b1191104e68ab815081d30ed40744023a022333a000c023000104a63fe8230816702cc09340b581f602d2013c0fb004d0466b1083ba8227191c18340c98192006a077d63102c5037e3318eee81bb322406f887d01b9027e09d80ee80c3006c5ad8b4b100a027c3d094a5286648b4030910d00be4bb48b087cb20de3952085c4a51911030e0b08112818348fc2a884f8813f006c30a87a1100a231cb2e80c320521b140608627013e04a40bb40c18f4220140619029212e1b14060964f0a8d030e1db817481832d2c40287a12866018421a90f3221902fe2db8c8880f71e6c80a403d818201ec01e40878da6178a035c12f036e1ea48364065898e0484297856880c3183c09c403f80d6322201ec0bf1679002e030803f248212e401e81250015018692084b904d2030c16e80870ec202e4032803d8ce200f4030924109721a6c04b848c817302e45cf81870279025e8f59224810f1a6c95d80972792140406182d505b200fc06d803d2532099c338869b02b6042c2e880870232092415589be82330c3419994c082171404278803d01b6178c538855704c21bb45da8333243a07844b140c3812e4f2401f826701b600f494c92410d3619c48978119018605a427892c124f2042c30b8d5f0bc625f4124410b812e05a407a89672482042c9e441698ce2490401f80972792046406184b90d364aec897869b02d21abc8bb850d0b4213443d7416980c201fc31a80f8818717d428180c2823344bc34d8119035a4aea08cc03d2532025c9e4803f01b6490425c869b00c2006403f811925ce4aec0adc5930b2e196208cc5f50187042c0054097807e036c01e9299248212e404b81810ada030c0ca90d6818706042b6809701b600f494c9241007e12e4133867104d2066c16e82d905aa09541998249010e056c0618a6c810f4a64030801904c2021c00581850bc5030e19980db02622e8415382a907fa1d84061811911b5030e0b0816902d6030c602419b8d36018406d803d2532025c0c0856d091a490401f84b904ce44bc0ca801901f20c44952419580fe021c2f18185024e) (q (ReplayFast.packedGroup 6 0x4e520fbc10303ee43f2053c243014d08461f995d6801709dc0058278814f08ec053417f8f9205b2042c08502fe090c09985a081d337e446780e883833c940e0846f026606ca107c1810e721ca484781851e31082e105820f0e4a0842157c1ad0e761ce4848815b210d006e9a1801a8407080c00d41ff83fe006a04ec09d00350ab6919801a82ef05dc00d41db83b6006a0dac1b50035072e0e5801a836706cc00d407980f2006a155c2d300350196032801a814b029400d407d80fa006a154d32b00350a9e6cc801a836306c400d405980b2006a0a1c1430035046e08d801a81e703cc00d42a587c6006a04bc09700350a8e24e801a820f041c00d40f781ee006a065c0cb003501b6036801a804f009c00d42a19b72006a14fcd9d00350a76990801a852f161400d4295875e006a149d3ed003501ce039801a85233ed400d428facca006a145c8c700350a26726801a850f343400d4285acaa006a141d33b00350a06b29801a84ff36ac00d427da256006a13ad219003509c68f7801a84d7489400d4269a832006a133d4330035098ea17801a84bf527c00d425da8c6006a12cd46f0035095e986801a84ab485c00d4253a606006a128d227003509368f5801a849741bc00d42438c1e006a11dc5f3003508ce308801a8453202c00d421b8c26006a106c53d0035081629b801a839314d400d419b8a5e006a0ccc805003505b6317801a82cf18ac00d415f8c52006a0abc6250035054e311801a821717dc00d41038bea006a072c10b0409036e09e819b1de1031e365816c808b01140924093a57644c417140319b6e006a016c01b0baa173431585df07d2176c48781ff01a614f401680931c2200c440788511b9900c600d83dd0bbe0fa42ed85d50b9a18ac0ff80d30fba0f9c3ed87d905be0b944a191c0805b031c0498031076e00b2018c01b0b9a024c21f820d006602ac10d85df07d2176c2ea862b03fe14f401880c701a6006c2ea85cd0c561efc5368033076e0eac06d91fd228a01dc0dd40db803617542e6862b0fb21c6c2ed8631021a059c6cf409381260f04063c01b0baa0fa42ef85db0b9a18ac0ff80db1261024e0498a6d0036040c6bd83190baa0fa42ef85db0b9a18ac0ff8cf304520cfc6f495d90cb60084119887b22c6054c48a8d0f1baa12fc25c8de1120a3762049c01b0bbe0fa42ed85d50b9a18ac4878a6d03fe14f406980db07ce03940818d7b018e05ec95882b901263472081c1d319e5039600d85df07d2176c2ea85cd0c56243c53681ff0a7a034c07281bf0f8a35ec2bd844e81cb036c1f383e90baa17342ed80c702f64ac415c8dbd1bc901be69a8cc280c7006c1a387f90c5900d6194823e805b1014031802d006a006c40586c12ad61e6c0378d788137006c3079145049900b600d802d00c6138412a946f006206ec6c98a6d04b2095c2028283011e066413582db24ca0e8c11d4063803642ec0168063006a006ca37803114da095c19484e104aa06ec12c84050bee023c133826b0f76355411d896702be0392031c035005a096412b8ec3080a0a0c3cd809b00c6040c87495630dda1532081c01b1d8600b412b80350136018c12a946f0062101427085f709ea3554133943b003651bc01880e7811e29b204dc2591e762fac6fd801b01b6183c2fb81c904f1018e00d860f28de00c420285f703e2178c53880e70652590a01ac035047e006c307802d04ae0954a378031080a13842fb83290ab250ec2d040358036018c270802d04aa51bc01881bb04ae101414190bd14da487404d80350d8a45d4121409b874615a471d4063805a095c202826704d639d46aa87ab12ce00d68988df8805b006c12580630c1e00b401a946f0062101427085f7041a10fc31580bd011e45148fe80770f7a09da031c01b28de00c4661802d14da549c0c3402d803610142fb843f003617dc016947728de00c401a840509c242f4106862f244a29b4055880b0f9204840b1827312220ab402d810305c500b600d946f006254cc01a838f080a13842fb802d0d8a14ec2978d4d04e629b404d80db041a02ac0ab8eed122215b425c80630ea259246618d35016e1e4499c87bf021a02b40f6872b186251f46024063803651bc01884e10bee07c403182e303764f1c1284157803651bc01880350d8a09cc20285f7041a0ab406d8d4d013629b427081f102ae094c17193c70206094630785e28207330c0dd825102064ce400342539c2e474a128c8b713c23e4c7ce87391f3d055e00d946f00621b1413984050bee08341568a6d0ba204cc521862b0652330c0dd87bf0082385c003823d020622dc4f082511f2606dc0ab87391f7509467678ec70e723b32081c1030b1a3b12126c0e70b4100b600d946f080a0a0c85e83a30a8e006c01686c113de37e2125c01b28de00c4536424780361014a3d42438b4609060c38cc283db2c640f68b3c847f42ec00d423d8cee06da11dc23b0916205a11dc48d098d08e6349819183221222088c239022240ea11cc111033e3bca11bc4c504e508d63468a1e8463003498c422d806e579a01ad0bd006908ae137827700725332081c1cd1e9a040c7c9422983ae37420bcc1d703a1007e0bc801e832b5684244410b832a05ac0858efe827704ec746813d1a0904ee0ca813b1a0d03ae36280ea806f00dc093409393362de40498ac8844f) (ReplayFast.packedGroup 6 0xbc11483c10fa61f54a2182b71bf101f6072816303c6017c8ba402f848608a4131822900fa092c0518843005d028e114824b04ce029c05181e2814f1b046fc82290496069405340b384521b043e98fdb1bf2233c13c40a789124a8c322863d019e0ee44db40a38772090c14f8263036a072c0ee87a50329027628982b500eb332c652851f13c5016605d8c3b03122cda01cc03903a9012e21480b3044100e6536818b03d900860a383190292051200bc0851dc100560108d2f10ea084a008c21901bd003e2a895fc801b000c092800f000600dc0938011001a048498c822d020e05b43e487c302ca4a8453695d5026a05ac06140118476040c9e8400f800603940018235000605440b68177001b000c0af824303bd0016002800d212a1cbc826400d8e821cac8254005a11e411c39890908007097400a8205041a047404e8005001a044403a80030265003601c8015040a083407981af19ee190c8be80e6800b027412e820d000a18f4331866901e6005a002c09d00720974102820d1dde11c4007800d000a192ca7080592c121f0c00b4005802a08341028471001a0014777803904ba039c0ba81710022012c1d681c0802308141068eef00720054238800d000a05d400880e70a0a028c0b8823b0372086c3e48166814708140b8809d007208ec12e820d01b606e410d81670006005e00b80e90301027601c8205041a027405186bd2cbe05d40638e76814705cc00a811d040a08340518173002a04741028225041a39846fc88cf08e2344c006813b1bcd02761028173044a083404e80a71cc23bbc6fc40a782e6027400a811d040a0834051c2dd04e6233c6fc409d82e6081410680df010500e612e8015040a0894106809d08da029c08480a32afe0f04b2f8173022204bc08e80d7025a0664137871b00720982051c0dd014e05cc00a82ad04aa0964106822501460274084820508da097408e812d04561f240ac412da7f60b74145871a81bb083405380dd28fe4bb4096415981ae0442096c20d040a0274236808281bb29b4096820d0146081404e846d01b904b60538173041a028c04e8109040a11b412e81750f92035a06ec111272e04b2053c225040a029c62c80f3041a03741068225040a029c12e809d08da000c62c80f300eb01d410340a78146029c1068205013a11b412e8159026706f4394813282b3083406ec2171fb9035e0de873b040d029e00a93830239028e1068205013a11b405380dd01ae028c12e8173203103761068205013a11b440b40d7813a042412e8ce9014608341028003203d028e1068205013a11b412e822501ae1b5c0018c590212037407982270e5e028a084c205044a4aba06bc20d01ae071412e8739041a05cc08440d784ba08340ac87230e72035a0acc20d0389043e920827281bb1d04395905f0586035e820819d1ded028e844816121290276112809d128618f412e8205041a1af4051800301e603740d6810f0e521ce406b815b2109028e112809d12860974102820d0146056406ec2c301b9056635e80a3044a02744a18158814718f4079409d844a06140cc809d0146005411987f507b20f34ab18197041a1af412e82050dea06420acc25d041a33a40ac41978c7e18f4102820d2456510c2448ed10405064606e82af0415037643e820f01b906160b98185041a1af440b4185844a398407e8233002a0814106887d231611bc007800d230a0014976818503fe027406d922902e10616106820508de004432080610ab905ce00a820d0471055e0eb818503a6073409e90691f1633fc7df413b843609cc13c861f04c903ce00a820d0321039e121823b0aa203ca063c46d1dde11c40b8817503b6031a03ac7310265005603a820d01ce042c11d80830132457c9cb801502e504ce15c815b03d1039e099813b00ea083413380830f924e5c0f180e6827704cc03a820d2c62020a099c075041a0262079c1ff02cd01d6106820500ea02141068205274201d4077cee1030a401a03ad3010c7e01d431e927b119e4f442448505048607e42a881ff03e20f4c1f282b32c2d03a637d820f0e46411c0c28ef481b7081410680e8816710a40d48818800708a400140a781b640f40cf8ef48007316405381752846000c0b180e50f7a12149cb80f28007000c2a340a780061f242a3812102c603bcae14099813204f40cf8ffc810b04f40cb40038dae1fe41a380b302ae021409980a700061f2407481eb018f0eacb434017a03604f47724003a8b602cc36b800302a6031c0ff8133002e029c2ae87f9068e055c04281750ada020a053c0b30dae000c3fc834702ae021405395c30105005e0a98017026e53840ff41338ff20d1c0598157010a054c36b800328b6031c0ff8133027615740b881b30ada197c6fc41b382e23bbc041413b8ff20d1c0598157010a1b5c00180a70b46570c3de8df8810b1b5c00186f504b231642428489018e029c006805f24f205cc0f181dd07720212059cc59143e04ec0598150827700dc94f40b38dea197c059847101c9004e009823122bd004e15f850505221fe41a38551048608ec09d85e3002611c4777800d03650afe43e846d08de18f4163812081df094428280ee85771ff462f42b983d2067c78742b7a1b6079206bc0d70e5e1ca484641778ff205da15ac22902d906ce11d81b30276003c80442b1ab82)))) (q (q (ReplayFast.packedGroup 6 0xdc121821b037631ac02085a502a6066c00d96130f960de43ea40418062394c01b403b8002090c10d8a86806f090c10d8c6b0106579c04240318486031c10d8243037629b401883ab037d00c6000824b024601d4121821b037629b41d58bc102a61b1403291d6803712fc43e401380020f0453680130186000c125807519863f0400ac7bf000e16347cd40138002000c1258013014a01d2009c01301e605b2009c0c3048603bc7d3808b1e29002e00080f48007000c005808480070f0406380030016004c08d800380020f041db80170a8e000c3df87c50ff20d1c00a81030756090c00d805f0b26122431e803109d611cc2f181f3246100c60058098803700041e08003076e005c2a387bf0f8a1fe41a38015003605ec1e080708037000c1e0800b0002005c2a387f9068e090c0898098802b040c1218551052e01dc0fb804d1b9d003e000812d13c1003666c8cd50ffa31a2005c3c1018e1f240b68003823a01ea000c00f0002013c01b82bd0016005400d800d01a6000c07d81251dbe3b9477095931dba02a402a80531daa4bf4762400f8016003c053803080031a7c000803180060482000c00b002a000c00780011dbd003e00180448003002c898869f006e0004006800305c6016c07180410062003c01d4041801644c401b82e30402001c0498673009e1d0c00a8001001a3b5476d8651034e244c38e800f00a23b1201bc0150002003400180fb024a3b5c76f803700b6010476e80a91dca08bc09040378036000c0928ddf024d00c6001821c80170004007800302da09ac88687bf001500560188037002a000c093812500fe0004006812102c6016c4b3803b948e08da01bc0010062000c093800d0242058c70e91310cd2025a018c01501a6000c536816d0f9205e200ac001001f000c09281272baa05b4007825102ea259c0e3400f8006041c0b68125024e015caea800d29f6259c08481748003013c006800301f604f40078031039a05e47cf800102423e641368049002a3e3a000c00f027a00c40e6804f01463e7c0008f970e7a04140018127024a01fc00d800d00b612ec07c8f9d057a193401b913125763e4433981e10b7d00de019800d01a6000c12180a504a20a94066817b279235da018c003024e04f400781050066028c092807f009e006c00680d31dc63b1439e81cf1db200c402d80f9003204c401b8243014a094415280cd02f60cec6bb403780b6006c001813f257644cc1c58058806304f40078ec5039e00ec76c400f8062010c0074031827a00c40018127024a5754789803703a6013c051873d01ee012c15481f51945010e001813d0062010c09381252baa3c4c01b81d31daa034c00d813b000e1a1402780a30e7a01fc04882bd001a03ec25d8ee10c9a1a8c48989170e3a226c45a824f05fe02bc1a9829909b206ec7698251279100de0018125024e01fc00d80910086015caea80a3009e03dc00680d301f635ec75f8f790002011c7bf8015006e3ddc33880970376050c09a8d092a820e7412440a38006049c0928edf027a07340e98f9b2baa3e02027c04f014e3f82027c00d01a6000c34f8125024e3b5c03f8e1d14da043c0e990d71ef5012e77184dd1db5006e00d800302aa00340b687f9009e012c051824b019203f405c82f300463f9205cc00302aa0034147824b01a629b406a800d0006002c362810d00860edc11b80b88147034c536800d04960a3c07e8119019631740b78ad2809f000c0068155049602ea025c00d0006199402594fd014500c60018125031e049a00dc00304a5003e00180e5001a003c091812108c2006c0018140803700ec069800d14da000c072800f024636fc0df400f800604940698a6d0036000c072800f037e000c07281210cc6013c069803118d6093402b81b9026e006c007800d108e1aea018c0310037000c00d8120809f000c072800d0196013c01b86ba828731ac0dc824d02d100ee001817f0241003e069800300764d5412182a5001d01563438055034500c60018107006104f60698a6c8277166c943413584da0482099c5ab198504b65c982f718e9002e00686c50006058c0058120822707c427d826904aa100c089827a823b040c133404b8436012a08dc10304d5039626180e4822b045439d87411f8504567d887351f5d04461d588791861043e0e68f9281a70f0406941098f8a0a9a079c1e3048603be083863081d30fcc1089395167d039e805858b1f4d037e00e80dd805e0aec66540db80ea040c0af40d98356332a042c08501dd034e08d800c819f052c99e40b38452005c0b64095833615a40c9407b802e000c2a3401781a6072400b807b005e29b41db80b302f101ee067821b00f6034c0178a6d002e00fc001822904c6050c227813d0d823e0a00bc01700f7033c114827e80f3329404a8ad4802f034c01780c70d8201e4069801680f308a4067821b04c6034c03d80db00f204543af92a301b255f203cc02d019e086c0f980d3005e000c12b8d5d231213fc9e780790b4257f40b840db819e086c06993eb2c164bb2016c3d50059035e9cb938304ad033e06980cf0d820262067c6c101a600bc0e488cf14da09cc087808502ae3b82063c24114d9004e0b18013024101ee32290f100f5030e3fc816c817703f438d400f801e00c2053c6c5001900be125802e814700dca7d402f8d82) (q (ReplayFast.packedGroup 6 0x36841b9836f104215b4043401980be0064123812f00690066006800900be042c0af800300f612e40088167003a013401680190f8a008c012906d008a0952012c00d0012000400e81f1021609f42c996630081008e006801d075648c200cc009001a000405980030dea017c7ed810b02be01ec25e801d14da004412f81f1009a00b40df87d1025e41b424085930bc6456402580190066378a00cc00d00120004085815f003a00648c1828d29120102001c00d0012042c0af801d009a00b414a811314da000c04c93970105000e006803f00063f340274011801a0074536801b18be0044014804d0166003401180390dea00c417e8fe2804708fc05e82ab011a02ac018800d05fa30cc8588395117620ac86480d1124a3a6c6614011801a0024085815f003a013401682810226011a007c01b004a008c0078c61001a006c12f80ed00c249540a780270206330c0338a6d007616ac095400f80460094007801115ae009e0cc8fea80230034059806705fa29b457280ed00c204cc56d400f801a00240598023004a006c1f98011052a01240e1802705fa02846519203109e22f494680511aba088c01d800f0056310201dc001033200eca9d8f3880a300041508052804f00240068011052a0134013404980120034012802300220a540268a6d00ce009e7f58199004e0a0c0688441196d009e059871b00a203fc7f240118006009c5368009222a01240f9804d005a01640f280850106040c008815e804f0034004800303e6013401f806300f6040c02d825f1db2061c05f83951f9a330ca7e8027018230e2011c0010166008c4c6805480c7003401f8ede80472b54012801b0046317a02dc0090206059c14a87bd00b613fcb03405b80120a540424059801229b403d911504ea0afc03e4023801a002405983f3272a230442688bb2192104490387df009a329414a800300b629b401f811701a24354141842917961c6c619802300b1016e37791151afa30ca02cc3951fe5013605980010012144c06d402595aa01340128b310102003400d9447219a22ec0188eeb18bd015600d8c5e809b0094667825f02aa0664081804c804b00c4536800900aa0a540128ad51662006c1208c5f0012003477583f3117622f45ba884f0aa24cb465e4055804a2b54006801b1662317c03c8ca5083a0bf414d402594da333c0cc80610516330c0dd80248093002402440278012040c0af8027010a02642c993aa80a735ac00640519ace00349038ae6809f003401f8ed8809b005403d404b81661b3c38a40499b46505c10f40478132035c041404580022a1a010c02114d9010e0cc80e08083042c4a2403b8332560201cc0b301b100de0598cba806302cc665402f8ee20222016c02d1bb9009e0168062803b0074013401b877a006a012c14b1f4d006e012844a802f000404f40138012098a006c00113c5002600681530012112c1de8008801b09c4004c00904362cc2004c0010062006c119801704b6090c0068009005e330c10d801306f6365486688bb006e2b4c9f980d5020203a201bc00d01be006a009c0010062006c006802f0466005c38d821b01ea00dc3fe8463002500de00080310036005c121800d0012086c3008e0317522a841f9809f21a100c6000801b0466005c006802f138627844d387fd010246ca00dc233199d005e1198ccf0002090c0068009005e330c00b89c313c21ff496f801b117604a40188a952a8a25da018c001003622ec00b89c3001a00bc4f087fd083a18046a2838f006226544a6886f076100c600080171386003401789e10ffa006c45d8d45071e090c66192df0f2200c4437894d296a26444dd4031801a107430080368037003420e86010071005e20e800d0c02005c00d8c5f006200ec77540318002006c62f82fd002e090c66192df083a00340048601156600c401dc8bb0073433401bc081042900c6000824300121754aeb82b107de0914554401b801a00bc665401781ba003200ac28501d5004e06a8f64801b090c10d801b2662003400a80170036000c53685c70ba2004c25c857702a602b4006801b0006005400b80130972092c2af82431986086c11987bb000e08f401c81b71d8a3e5c9938d408027000c0f38012803700345368243043607bc0474017802a003453682430b8e17443469631097612342bb805f0f8e023a00ac015002e006c0068a6d048600c40df817d28fe123489986b10fa100c61db8014803700345368243043601b40ae8ec1076e023a00bc015001a29b4121821b002e01b40ae833f1d82023a00bc01514da090c10d801718d636848c681be802f041419f808e802b29b400d817b020a0054006824300be005a00dc01514da171c00d84c1041206fc08280030f8a0a1401d401b802a00341218821002f12343229000802b0004059800d14da090c661821b002e20848df906d091a4ccc899848701e21ac43e887cb02a6001c0868015036e1cb419c89e0802f29b4082800d0486086c0dd8fdb2cb6505a006c01b0486330c01b815301ce005c018800d14d900de00d8243198605b469a87bd024100c600d8243198600c400085d1016634d4791816d0f6e1ef403a93e5023d00c600d8a6d011e090c661801b1a6a1e440a980e7002e29b410d82330c021f0405b83b703da0eac99c810d0e560764602400d8b5608cc006401b8062) (ReplayFast.packedGroup 4 0xce01686c5000e0004014858300061fe414e82a30f76002c00b8033226202c404a8df88067000c3fc829d0f76549c0164031829600a2016c00700f6030c001400780061fe408180068057000c0fd8030805300c400d8003198601840fe402780c20a2c0dd402581660442000c0010139008e05981b0803f0004059801e803b000415040098012543200cc0b324d100460598c66801b0bf4006400f85ea0032003c00902cd000e006800f003a29b400c8025011e002400080b3001a00740018a6d0032042c0af807b020a12e425e80230022059c3e287bf000e009c24186310ab200d437a83b70136562401980390189009e0068cc3019e06dc7628fa31f2e08f40348452804b002400780190216059c01287bf104a01ba012c00d001e008c00c801d14da004400d8025162a2c341ca81d0804b0034007801d14da00640bc8ec5001a008c00e87628047003400e8a6d00320eac0474019801202cc0068001003a000c536810b02be01ec008825f0032008c37a802500723c4c3a8914528ba0312012c0b30002003437a818314da1b141d58df9037e15a4b2d879100d600f4a2e80570189008e004800d00320074001810b02be01ec00881f1080a091c097803500ba549c004812f02ce013401687c90f7e37e40118287076e45ca011c0090376))) (q (ReplayFast.packedGroup 3 0x1fe40009629000e00a400187f9005a0004b148a6d0b561b143e5879f0516006c0028009003e004c008400980520034007800b031a2e72002c0030ff200b4000962914da1b143e5879f0faa00a42c180250016162c00481a10009002e001811500320532002c0030ff2001400c8138801329b414580308003000c3fc802d002a0004003c01d004d000692a8033005a1b1414580290b06000c3fc800b002e000400380c30f760f041db8023052602d4536823b07b612e4349803113a23d647ab8f511e9e002434291cd005e3d2a003c02d0d8a002c00b8277000300b43628007000200a42c19131016a02c46fc87bb0129) (q (ReplayFast.packedGroup 1 0x317a000c0030ff20a2400187f90026000401483c114da16ac00d83b702f600846348f7b001a00da000c0030ff200040398711008600b2000c02d0006) (ReplayFast.packedGroup 0 0x801b0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38162 : (runProg 6 (evenMask 217) (s38162,get4 s38162 0) p38162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h62 h68 h80 h84 h88 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have good : Claims4 f s38162 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3284,(R (R Z7451 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z696,Z4926,Z696,Z696⟩,⟨(R u93 Z1531 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6362,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z226 65),Z3500,Z7742,(R u65 Z226 65)⟩,⟨(R u29 Z1051 29),Z5063,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1799,(R (R Z5761 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z6590,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z357,Z3759,Z357,Z357⟩,⟨(R Z1226 u20 20),Z5238,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1967,(R Z5994 u68 68),Z1967,Z1967⟩,⟨Z2802,(R Z6840 u68 68),Z2802,Z2802⟩⟩,⟨⟨Z511,(R (R Z4766 u62 62) u126 126),Z511,Z511⟩,⟨Z1406,Z5480,Z1406,Z1406⟩,⟨(R Z2188 u108 108),Z6182,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2970 u60 60),(R (R Z7194 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,(R (R Z7481 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z773 u80 80),Z4972,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z5668,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2459 u16 16),Z6434,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z269,Z3566,Z7813,Z269⟩,⟨Z1118,(R (R Z5107 u39 39) u103 103),Z1118,Z1118⟩,⟨(R u44 Z1827 44),(R (R Z5790 u39 39) u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2649 u60 60),Z6666,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3813,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1322,(R (R Z5275 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2047,Z6048,Z2047,Z2047⟩,⟨Z2840,(R (R Z6902 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z545,Z4815,Z545,Z545⟩,⟨(R u124 Z1443 124),(R (R Z5524 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2238 u108 108),Z6238,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3031 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R Z7648 u88 88),Z88⟩,⟨Z926,Z5002,Z926,Z926⟩,⟨(R Z1632 u16 16),Z5704,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2508 113),(R Z6484 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z292,Z3617,Z292,Z292⟩,⟨Z1154,(R (R Z5149 u39 39) u103 103),Z1154,Z1154⟩,⟨(R Z1865 u108 108),(R (R Z5824 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z6752 u68 68) u88 88),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z465,Z3875,Z465,Z465⟩,⟨Z1350,(R (R Z5312 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2076,Z6088,Z2076,Z2076⟩,⟨Z2858,(R Z6981 u88 88),Z2858,Z2858⟩⟩,⟨⟨Z564,Z4850,Z564,Z564⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5557 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2299 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3087 124),Z7376,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3454,(R Z7681 u88 88),(R u65 Z130 65)⟩,⟨Z979,Z5025,Z979,Z979⟩,⟨Z1751,(R (R Z5731 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z6546,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z328,Z3675,Z328,Z328⟩,⟨(R Z1196 u88 88),(R (R Z5181 u62 62) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1940,(R (R Z5864 u62 62) u126 126),Z1940,Z1940⟩,⟨Z2763,(R (R (R Z6787 u16 16) u68 68) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z495,Z4742,Z495,Z495⟩,⟨Z1376,Z5447,Z1376,Z1376⟩,⟨(R u44 Z2138 44),Z6132,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2889 u88 88),(R (R Z7074 u16 16) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4879 u39 39) u103 103),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1494 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3232,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3298,(R (R Z7459 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z719 u80 80),Z4933,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,(R (R Z5631 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z6382,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3527,Z7765,(R u65 Z239 65)⟩,⟨(R u93 Z1082 93),Z5088,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2602 113),Z6598,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z365,Z3764,Z365,Z365⟩,⟨(R u29 Z1261 29),Z5246,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1972,(R Z6014 u68 68),Z1972,Z1972⟩,⟨Z2817,(R Z6847 u68 68),Z2817,Z2817⟩⟩,⟨⟨Z518,Z4775,Z518,Z518⟩,⟨Z1410,(R (R Z5487 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u44 Z2197 44),Z6194,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z2987 124),Z7240,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3335,(R (R Z7486 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z900,Z4981,Z900,Z900⟩,⟨(R u93 Z1591 93),Z5676,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6452 u88 88),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z277,Z3578,Z7836,Z277⟩,⟨Z1138,(R (R Z5119 u39 39) u103 103),Z1138,Z1138⟩,⟨Z1831,Z5798,Z1831,Z1831⟩,⟨(R (R Z2653 u20 20) u60 60),Z6692,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z406,Z3825,Z406,Z406⟩,⟨Z1328,Z5284,Z1328,Z1328⟩,⟨(R Z2053 u39 39),Z6058,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2844,(R (R Z6935 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z550,Z4822,Z550,Z550⟩,⟨(R u84 Z1447 84),(R (R Z5534 u39 39) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u44 Z2244 44),Z6254,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3035 124),(R Z7320 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3390,(R Z7655 u88 88),(R u1 Z92 1)⟩,⟨(R Z934 u81 81),Z5006,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5713,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6496,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z296,Z3632,Z296,Z296⟩,⟨Z1164,(R (R Z5157 u39 39) u103 103),Z1164,Z1164⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2708 113),(R Z6770 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z475,Z3883,Z475,Z475⟩,⟨Z1355,(R (R Z5429 u62 62) u126 126),Z1355,Z1355⟩,⟨(R Z2080 u103 103),Z6096,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2865,Z7035,Z2865,Z2865⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4860 u39 39) u103 103),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1474 29),(R (R Z5562 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3096 124),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨Z152,Z3462,Z7699,Z152⟩,⟨(R u84 Z1019 84),(R (R Z5030 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1755,(R (R Z5736 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z6558,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z334,Z3691,Z334,Z334⟩,⟨Z1200,Z5209,Z1200,Z1200⟩,⟨Z1950,Z5915,Z1950,Z1950⟩,⟨Z2773,(R (R (R Z6792 u16 16) u68 68) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z499,Z4747,Z499,Z499⟩,⟨Z1384,(R (R Z5456 u39 39) u103 103),Z1384,Z1384⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨Z2893,(R (R Z7081 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4899 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3242,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3314 u126 126),(R (R Z7464 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z724,Z4957,Z724,Z724⟩,⟨(R u29 Z1557 29),(R (R Z5652 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),Z6394,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z256,Z3536,Z7786,Z256⟩,⟨Z1095,Z5092,Z1095,Z1095⟩,⟨Z1819,Z5775,Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z6614,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3774,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1292 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R Z6024 u68 68),Z1976,Z1976⟩,⟨Z2828,(R Z6855 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z525,Z4799,Z525,Z525⟩,⟨Z1414,(R (R Z5504 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2229,Z6202,Z2229,Z2229⟩,⟨Z2999,(R (R Z7294 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z61,Z3352,(R Z7567 u88 88),Z61⟩,⟨(R (R Z906 u17 17) u20 20),Z4991,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1595 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6460 u88 88),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z284,Z3589,Z284,Z284⟩,⟨(R Z1142 u88 88),Z5128,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u44 Z1835 44),(R (R Z5805 u62 62) u126 126),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 Z2662 124),Z6700,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3843,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),Z1336,Z1336⟩,⟨Z2068,Z6066,Z2068,Z2068⟩,⟨Z2849,(R (R Z6941 u16 16) u80 80),Z2849,Z2849⟩⟩,⟨⟨Z556,(R (R Z4830 u39 39) u103 103),Z556,Z556⟩,⟨Z1451,Z5542,Z1451,Z1451⟩,⟨(R u44 Z2251 44),Z6262,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3042,(R Z7338 u88 88),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3408,(R Z7662 u88 88),(R u1 Z102 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z5011,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1723,Z5718,Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6518,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3641,Z300,Z300⟩,⟨Z1170,(R (R Z5166 u39 39) u103 103),Z1170,Z1170⟩,⟨(R u109 Z1905 109),Z5839,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),(R Z6778 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z479,Z4733,Z479,Z479⟩,⟨Z1359,(R (R Z5435 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u109 Z2110 109),Z6106,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2869,Z7058,Z2869,Z2869⟩⟩,⟨⟨Z579,Z4867,Z579,Z579⟩,⟨(R u93 Z1486 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3467,Z7710,(R Z164 u20 20)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5040 u62 62) u126 126),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1761 u97 97),(R (R Z5745 u62 62) u126 126),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2558 113),Z6566,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3729,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1209,Z5218,Z1209,Z1209⟩,⟨Z1956,(R (R (R Z5970 u16 16) u68 68) u80 80),Z1956,Z1956⟩,⟨(R Z2782 u126 126),(R (R Z6819 u68 68) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z503,Z4753,Z503,Z503⟩,⟨Z1391,(R (R Z5465 u39 39) u103 103),Z1391,Z1391⟩,⟨Z2179,Z6162,Z2179,Z2179⟩,⟨(R u113 Z2927 113),Z7143,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4909,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z5611,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3259,(R (R Z7436 u16 16) u80 80),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3320,(R (R Z7474 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z767,(R (R Z4964 u62 62) u126 126),Z767,Z767⟩,⟨(R u29 Z1567 29),(R (R Z5661 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z6410,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z264,Z3546,Z7804,Z264⟩,⟨Z1108,(R (R Z5100 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u44 Z1823 44),(R (R Z5784 u62 62) u126 126),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2616 113),Z6624,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3797,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1307,(R (R Z5266 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2043,Z6038,Z2043,Z2043⟩,⟨(R Z2836 u103 103),(R Z6870 u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z541,(R (R Z4805 u39 39) u103 103),Z541,Z541⟩,⟨(R (R Z1437 u20 20) u60 60),Z5514,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2234,Z6228,Z2234,Z2234⟩,⟨(R u124 Z3026 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,(R Z7641 u88 88),(R u65 Z69 65)⟩,⟨(R u84 Z922 84),Z4996,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1628,Z5692,Z1628,Z1628⟩,⟨(R u49 Z2496 49),(R Z6476 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z288,Z3613,Z288,Z288⟩,⟨Z1146,(R (R Z5140 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1845,(R (R Z5817 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u84 Z2667 84),(R Z6729 u68 68),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z452 65),Z3857,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1344,(R (R Z5301 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2072,Z6078,Z2072,Z2072⟩,⟨Z2853,(R (R Z6945 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z560,Z4840,Z560,Z560⟩,⟨(R u124 Z1455 124),Z5550,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2260 44),Z6282,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3080 124),Z7345,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3427,(R Z7673 u88 88),(R u65 Z126 65)⟩,⟨(R u84 Z969 84),Z5016,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1736 u33 33),(R (R Z5725 u39 39) u103 103),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2530 49),Z6530,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z314,Z3647,Z314,Z314⟩,⟨Z1191,Z5172,Z1191,Z1191⟩,⟨Z1924,(R (R Z5852 u62 62) u126 126),Z1924,Z1924⟩,⟨Z2747,(R (R (R Z6782 u16 16) u68 68) u80 80),Z2747,Z2747⟩⟩,⟨⟨Z488,Z4738,Z488,Z488⟩,⟨Z1365,Z5442,Z1365,Z1365⟩,⟨(R u109 Z2122 109),(R Z6122 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2878,Z7066,Z2878,Z2878⟩⟩,⟨⟨Z594,Z4875,Z594,Z594⟩,⟨(R u93 Z1490 93),(R (R Z5586 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z194,Z3493,Z7733,Z194⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R Z5052 u62 62) u126 126),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z5753 u39 39) u103 103),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2578 49),Z6578,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3739,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1216,Z5231,Z1216,Z1216⟩,⟨Z1962,(R Z5978 u68 68),Z1962,Z1962⟩,⟨(R Z2786 u126 126),(R Z6830 u68 68),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z507,Z4757,Z507,Z507⟩,⟨Z1396,(R (R Z5473 u39 39) u103 103),Z1396,Z1396⟩,⟨(R Z2184 u108 108),(R (R Z6174 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2939 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z671,Z4915,Z671,Z671⟩,⟨(R u29 Z1508 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),(R Z6354 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3264,(R (R Z7444 u16 16) u80 80),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3295 124),(R (R Z7452 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z714,Z4928,Z714,Z714⟩,⟨(R u93 Z1532 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),Z6366,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3501,Z7754,(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z5064,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,(R (R Z5762 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z6592,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z359,Z3761,Z359,Z359⟩,⟨(R Z1227 u20 20),(R (R Z5239 u39 39) u103 103),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1968,(R Z5996 u68 68),Z1968,Z1968⟩,⟨Z2805,(R Z6842 u68 68),Z2805,Z2805⟩⟩,⟨⟨Z512,Z4767,Z512,Z512⟩,⟨Z1407,(R (R Z5481 u39 39) u103 103),Z1407,Z1407⟩,⟨Z2189,(R Z6186 u88 88),Z2189,Z2189⟩,⟨(R u124 Z2975 124),(R (R Z7196 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3327,(R (R Z7482 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z774 u80 80),(R (R Z4977 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5670 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2469,Z6438,Z2469,Z2469⟩⟩,⟨⟨Z270,Z3572,Z7814,Z270⟩,⟨Z1119,Z5111,Z1119,Z1119⟩,⟨Z1828,(R (R Z5792 u39 39) u103 103),Z1828,Z1828⟩,⟨(R (R Z2650 u20 20) u60 60),Z6676,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3816,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1323,(R (R Z5277 u39 39) u103 103),Z1323,Z1323⟩,⟨Z2048,Z6050,Z2048,Z2048⟩,⟨Z2841,Z6931,Z2841,Z2841⟩⟩,⟨⟨Z546,Z4816,Z546,Z546⟩,⟨(R u84 Z1444 84),Z5528,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2239 u108 108),Z6240,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3032 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3378,(R Z7651 u88 88),(R u1 Z89 1)⟩,⟨Z927,Z5003,Z927,Z927⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5707 u62 62) u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R Z6486 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3618,Z293,Z293⟩,⟨Z1155,Z5150,Z1155,Z1155⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u84 Z2673 84),(R Z6763 u68 68),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z466,Z3880,Z466,Z466⟩,⟨Z1352,Z5418,Z1352,Z1352⟩,⟨(R Z2077 u103 103),Z6090,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2859,Z6984,Z2859,Z2859⟩⟩,⟨⟨Z565,(R (R Z4851 u39 39) u103 103),Z565,Z565⟩,⟨(R u29 Z1468 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3089 124),Z7383,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3455,(R Z7682 u88 88),(R Z139 u68 68)⟩,⟨Z980,(R (R Z5027 u62 62) u126 126),Z980,Z980⟩,⟨Z1752,Z5732,Z1752,Z1752⟩,⟨(R u113 Z2551 113),Z6552,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z329,Z3679,Z329,Z329⟩,⟨(R Z1197 u88 88),(R (R Z5188 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,(R (R Z5868 u62 62) u126 126),Z1943,Z1943⟩,⟨Z2764,(R (R (R Z6788 u16 16) u68 68) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z496,(R (R Z4743 u39 39) u103 103),Z496,Z496⟩,⟨Z1380,(R (R Z5452 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u44 Z2150 44),Z6134,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2890 u88 88),(R (R Z7077 u16 16) u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z5597,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3234,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u124 Z3307 124),(R (R Z7460 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z720 u80 80),(R (R Z4935 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5636 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6384,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z244,Z3528,Z7775,Z244⟩,⟨(R u93 Z1083 93),Z5089,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1815 u97 97),(R (R Z5767 u39 39) u103 103),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2603 113),Z6600,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z366,Z3765,Z366,Z366⟩,⟨(R u93 Z1281 93),Z5248,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,(R Z6018 u68 68),Z1973,Z1973⟩,⟨Z2818,(R Z6848 u68 68),Z2818,Z2818⟩⟩,⟨⟨Z519,(R (R Z4776 u39 39) u103 103),Z519,Z519⟩,⟨Z1411,(R (R Z5492 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u44 Z2198 44),Z6196,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z2988 124),Z7259,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R (R Z7488 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z901,(R (R Z4983 u39 39) u103 103),Z901,Z901⟩,⟨(R u93 Z1592 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6454 u88 88),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z281,Z3581,Z7839,Z281⟩,⟨Z1139,Z5123,Z1139,Z1139⟩,⟨(R u44 Z1832 44),(R (R Z5800 u62 62) u126 126),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6694,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3826,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,(R (R Z5285 u39 39) u103 103),Z1329,Z1329⟩,⟨(R Z2055 u39 39),Z6060,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2845,(R (R Z6936 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z551,(R (R Z4824 u62 62) u126 126),Z551,Z551⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5538,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u44 Z2246 44),Z6256,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3037,(R Z7332 u88 88),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3393,(R Z7656 u88 88),(R u1 Z99 1)⟩,⟨Z936,Z5007,Z936,Z936⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5715 u62 62) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2522,Z6498,Z2522,Z2522⟩⟩,⟨⟨Z297,Z3633,Z297,Z297⟩,⟨Z1165,Z5161,Z1165,Z1165⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2713 113),(R Z6771 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z476,Z3884,Z476,Z476⟩,⟨Z1356,Z5431,Z1356,Z1356⟩,⟨(R Z2081 u103 103),Z6098,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2866,Z7037,Z2866,Z2866⟩⟩,⟨⟨Z573,Z4862,Z573,Z573⟩,⟨(R u29 Z1483 29),(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7403 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z159,Z3463,Z7706,Z159⟩,⟨(R u84 Z1024 84),(R (R Z5032 u39 39) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1756,Z5738,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6560,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z3699,Z340,Z340⟩,⟨Z1203,Z5211,Z1203,Z1203⟩,⟨Z1951,(R Z5954 u68 68),Z1951,Z1951⟩,⟨Z2776,(R Z6805 u68 68),Z2776,Z2776⟩⟩,⟨⟨Z500,(R (R Z4749 u62 62) u126 126),Z500,Z500⟩,⟨Z1385,Z5460,Z1385,Z1385⟩,⟨Z2170,Z6154,Z2170,Z2170⟩,⟨(R u49 Z2895 49),(R Z7110 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4903 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z5608,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2333 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3245,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R (R Z7465 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),(R (R Z4958 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),Z5654,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z6396,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z261,Z3538,Z7787,Z261⟩,⟨Z1096,Z5093,Z1096,Z1096⟩,⟨(R u44 Z1820 44),(R (R Z5777 u62 62) u126 126),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2613 113),Z6616,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3793,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1293 93),Z5257,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,(R Z6026 u68 68),Z2030,Z2030⟩,⟨Z2831,(R Z6857 u68 68),Z2831,Z2831⟩⟩,⟨⟨Z531,Z4802,Z531,Z531⟩,⟨Z1416,Z5505,Z1416,Z1416⟩,⟨Z2230,Z6210,Z2230,Z2230⟩,⟨Z3012,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,(R Z7576 u88 88),(R u65 Z66 65)⟩,⟨(R (R Z907 u17 17) u20 20),Z4992,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1606,(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),Z1606,Z1606⟩,⟨(R u49 Z2490 49),(R Z6462 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z285,Z3591,Z285,Z285⟩,⟨(R Z1143 u88 88),(R (R Z5130 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z1836 44),(R (R Z5812 u62 62) u126 126),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6702,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R (R Z5291 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2069,Z6068,Z2069,Z2069⟩,⟨Z2850,(R (R Z6942 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z557,Z4831,Z557,Z557⟩,⟨(R u124 Z1452 124),(R (R Z5543 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2253 44),Z6270,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3044,(R Z7339 u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3412,(R Z7663 u88 88),(R u1 Z103 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z5012,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1731,Z5721,Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z6524,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z302,Z3642,Z302,Z302⟩,⟨Z1172,(R (R Z5168 u39 39) u103 103),Z1172,Z1172⟩,⟨(R u109 Z1906 109),(R (R Z5841 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2726 113),(R (R (R Z6779 u16 16) u68 68) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z481,Z4734,Z481,Z481⟩,⟨Z1360,Z5436,Z1360,Z1360⟩,⟨(R u109 Z2115 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2872,Z7059,Z2872,Z2872⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4868 u39 39) u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1487 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7415 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3488,Z7718,(R Z165 u20 20)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z5043,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R Z1762 u97 97),(R (R Z5748 u62 62) u126 126),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2575,Z6568,Z2575,Z2575⟩⟩,⟨⟨(R Z349 u103 103),Z3730,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1210,(R (R Z5220 u62 62) u126 126),Z1210,Z1210⟩,⟨Z1957,(R (R (R Z5972 u16 16) u68 68) u80 80),Z1957,Z1957⟩,⟨Z2783,(R (R Z6820 u68 68) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z504,Z4754,Z504,Z504⟩,⟨Z1392,Z5466,Z1392,Z1392⟩,⟨Z2180,Z6164,Z2180,Z2180⟩,⟨(R u113 Z2928 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4911,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),Z5613,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3260,(R (R Z7440 u16 16) u80 80),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3321,(R (R Z7475 u16 16) u80 80),Z35⟩,⟨Z768,Z4965,Z768,Z768⟩,⟨(R u29 Z1568 29),Z5662,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2433 u103 103),Z6414,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z265,Z3547,Z7807,Z265⟩,⟨Z1111,Z5101,Z1111,Z1111⟩,⟨Z1824,Z5785,Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z6626,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z383,Z3799,Z383,Z383⟩,⟨Z1310,Z5268,Z1310,Z1310⟩,⟨Z2044,(R (R Z6042 u16 16) u80 80),Z2044,Z2044⟩,⟨(R Z2837 u103 103),(R Z6873 u68 68),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z542,Z4809,Z542,Z542⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5519 u62 62) u126 126),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2235,Z6230,Z2235,Z2235⟩,⟨(R u124 Z3028 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3370,(R Z7643 u88 88),(R u65 Z70 65)⟩,⟨(R u84 Z923 84),Z4998,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1629 u16 16),Z5694,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6478 u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z289,Z3614,Z289,Z289⟩,⟨(R Z1147 u88 88),Z5141,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1847,(R (R Z5819 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u124 Z2668 124),(R (R (R Z6733 u16 16) u68 68) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨Z1347,Z5302,Z1347,Z1347⟩,⟨Z2073,Z6082,Z2073,Z2073⟩,⟨Z2855,Z6958,Z2855,Z2855⟩⟩,⟨⟨Z561,(R (R Z4841 u39 39) u103 103),Z561,Z561⟩,⟨(R u84 Z1456 84),(R (R Z5551 u39 39) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6288,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z3082 124),Z7357,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3430,(R Z7674 u88 88),(R u65 Z127 65)⟩,⟨(R u84 Z970 84),(R (R Z5019 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1737 u33 33),(R (R Z5726 u39 39) u103 103),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2531 49),Z6534,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z321,Z3649,Z321,Z321⟩,⟨Z1192,Z5174,Z1192,Z1192⟩,⟨Z1928,(R (R Z5858 u62 62) u126 126),Z1928,Z1928⟩,⟨Z2750,(R (R (R Z6783 u16 16) u68 68) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z489,Z4739,Z489,Z489⟩,⟨Z1368,Z5443,Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z6126,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2880,Z7067,Z2880,Z2880⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4876 u39 39) u103 103),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1491 93),Z5588,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3495,Z7736,(R u1 Z195 1)⟩,⟨Z1042,Z5053,Z1042,Z1042⟩,⟨(R (R Z1787 u33 33) u39 39),Z5757,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2579 49),Z6584,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z353,Z3741,Z353,Z353⟩,⟨Z1217,(R (R Z5233 u62 62) u126 126),Z1217,Z1217⟩,⟨Z1963,(R Z5986 u68 68),Z1963,Z1963⟩,⟨Z2787,(R Z6831 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z508,(R (R Z4760 u39 39) u103 103),Z508,Z508⟩,⟨Z1400,Z5474,Z1400,Z1400⟩,⟨(R Z2185 u108 108),(R (R Z6176 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2942,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4919 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1527 93),Z5621,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),(R Z6356 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3272,(R (R Z7445 u16 16) u80 80),Z3272,Z3272⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3296 124),(R (R Z7453 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z717,(R (R Z4929 u39 39) u103 103),Z717,Z717⟩,⟨(R u93 Z1534 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z6368,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3505,Z7755,(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),(R (R Z5071 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5763 u39 39) u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2590 49),Z6594,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z360,Z3762,Z360,Z360⟩,⟨(R u29 Z1255 29),Z5243,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,(R Z5998 u68 68),Z1969,Z1969⟩,⟨(R Z2810 u39 39),(R Z6843 u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z513,Z4769,Z513,Z513⟩,⟨Z1408,(R (R Z5484 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u44 Z2191 44),(R Z6188 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z2976 124),(R (R Z7197 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,(R (R Z7484 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z776,Z4978,Z776,Z776⟩,⟨(R u93 Z1583 93),(R (R Z5672 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2475,Z6442,Z2475,Z2475⟩⟩,⟨⟨Z275,Z3574,Z7816,Z275⟩,⟨Z1121,(R (R Z5113 u62 62) u126 126),Z1121,Z1121⟩,⟨(R u44 Z1829 44),(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2651 u20 20),Z6680,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),Z3818,(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1325,Z5281,Z1325,Z1325⟩,⟨Z2049,(R Z6054 u88 88),Z2049,Z2049⟩,⟨Z2842,(R (R Z6932 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z547,Z4817,Z547,Z547⟩,⟨Z1445,(R (R Z5530 u62 62) u126 126),Z1445,Z1445⟩,⟨(R Z2240 u108 108),Z6242,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3033 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3382,(R Z7652 u88 88),(R u1 Z90 1)⟩,⟨Z928,(R (R Z5004 u39 39) u103 103),Z928,Z928⟩,⟨(R Z1654 u88 88),(R (R Z5709 u39 39) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),(R Z6490 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z294,Z3619,Z294,Z294⟩,⟨Z1158,(R (R Z5155 u62 62) u126 126),Z1158,Z1158⟩,⟨(R Z1867 u68 68),(R (R Z5827 u39 39) u103 103),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R (R Z6764 u16 16) u68 68) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z471,Z3881,Z471,Z471⟩,⟨Z1353,Z5422,Z1353,Z1353⟩,⟨(R Z2078 u103 103),Z6092,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2860,Z6991,Z2860,Z2860⟩⟩,⟨⟨Z567,Z4855,Z567,Z567⟩,⟨(R u29 Z1470 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3091 124),Z7384,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨Z146,Z3456,(R Z7683 u88 88),Z146⟩,⟨(R Z988 u81 81),Z5028,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1753,Z5733,Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z6554,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z331,Z3689,Z331,Z331⟩,⟨(R Z1198 u88 88),Z5189,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1947,(R (R Z5871 u62 62) u126 126),Z1947,Z1947⟩,⟨Z2770,(R (R (R Z6789 u16 16) u68 68) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z497,Z4744,Z497,Z497⟩,⟨Z1382,Z5454,Z1382,Z1382⟩,⟨(R u44 Z2151 44),Z6136,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2891 u88 88),(R (R Z7078 u16 16) u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z4882 u39 39) u103 103),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1496 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,(R (R Z6332 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3235,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3308 124),(R (R Z7462 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z721 u80 80),Z4936,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5641 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z6386,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z247,Z3531,Z7782,Z247⟩,⟨(R u93 Z1088 93),Z5090,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5768,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2604 113),Z6606,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z369,Z3767,Z369,Z369⟩,⟨(R u93 Z1286 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,(R Z6020 u68 68),Z1974,Z1974⟩,⟨Z2820,(R Z6851 u68 68),Z2820,Z2820⟩⟩,⟨⟨Z522,Z4780,Z522,Z522⟩,⟨Z1412,Z5493,Z1412,Z1412⟩,⟨(R u44 Z2199 44),Z6198,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2992,Z7271,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,(R Z7506 u88 88),(R u1 Z44 1)⟩,⟨Z903,(R (R Z4989 u62 62) u126 126),Z903,Z903⟩,⟨(R u93 Z1593 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2485 u80 80),(R Z6456 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z282,Z3582,Z7845,Z282⟩,⟨Z1140,(R (R Z5125 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u44 Z1833 44),Z5801,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u124 Z2659 124),Z6696,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z429,Z3829,Z429,Z429⟩,⟨Z1330,(R (R Z5286 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2056,Z6062,Z2056,Z2056⟩,⟨Z2846,(R (R Z6938 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z554,Z4827,Z554,Z554⟩,⟨(R u124 Z1449 124),(R (R Z5540 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 Z2247 44),Z6258,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3038,(R Z7335 u88 88),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,(R Z7659 u88 88),(R u1 Z100 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z5008,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5716,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6500,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z298,Z3635,Z298,Z298⟩,⟨Z1167,(R (R Z5163 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1871,(R (R Z5834 u39 39) u103 103),Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z6773 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z477,Z3885,Z477,Z477⟩,⟨Z1357,Z5432,Z1357,Z1357⟩,⟨Z2082,Z6100,Z2082,Z2082⟩,⟨Z2867,(R (R Z7053 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u44 Z574 44),Z4864,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1484 93),(R (R Z5565 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3100 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3464,Z7707,(R Z162 u20 20)⟩,⟨(R u84 Z1030 84),(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1759 u97 97),Z5739,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2556 113),Z6562,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z3726,Z343,Z343⟩,⟨Z1204,(R (R Z5214 u39 39) u103 103),Z1204,Z1204⟩,⟨Z1953,(R Z5958 u68 68),Z1953,Z1953⟩,⟨Z2779,(R Z6817 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z501,Z4750,Z501,Z501⟩,⟨Z1386,(R (R Z5462 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2171,Z6156,Z2171,Z2171⟩,⟨(R u49 Z2908 49),Z7120,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4904,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1500,(R (R Z5609 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2334 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3257,(R (R Z7434 u16 16) u80 80),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R (R Z7466 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z4960,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),Z6398,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z262,Z3540,Z7793,Z262⟩,⟨Z1098,(R (R Z5094 u39 39) u103 103),Z1098,Z1098⟩,⟨Z1821,(R (R Z5781 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6618,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3794,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1299 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,Z6030,Z2041,Z2041⟩,⟨(R Z2834 u103 103),(R Z6862 u68 68),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z536,Z4803,Z536,Z536⟩,⟨Z1419,(R (R Z5508 u62 62) u126 126),Z1419,Z1419⟩,⟨Z2232,Z6218,Z2232,Z2232⟩,⟨Z3018,(R (R Z7296 u16 16) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3355,Z7611,(R u65 Z67 65)⟩,⟨(R u84 Z920 84),Z4993,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1624,(R (R Z5686 u39 39) u103 103),Z1624,Z1624⟩,⟨(R u49 Z2491 49),(R Z6464 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z286,Z3594,Z286,Z286⟩,⟨(R Z1144 u88 88),Z5131,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1837,Z5813,Z1837,Z1837⟩,⟨(R u124 Z2665 124),Z6706,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3852,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,(R (R Z5296 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2070,Z6070,Z2070,Z2070⟩,⟨Z2851,(R (R Z6943 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z558,(R (R Z4836 u62 62) u126 126),Z558,Z558⟩,⟨(R u84 Z1453 84),Z5547,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u44 Z2255 44),Z6278,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3051,(R Z7341 u88 88),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3413,(R Z7665 u88 88),(R u1 Z104 1)⟩,⟨(R u84 Z967 84),(R (R Z5013 u39 39) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1734 u33 33),(R (R Z5723 u62 62) u126 126),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2528 49),Z6526,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z305,Z3644,Z305,Z305⟩,⟨Z1186,(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),Z1186,Z1186⟩,⟨(R u109 Z1917 109),(R (R Z5848 u62 62) u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,(R (R (R Z6780 u16 16) u68 68) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z483,Z4736,Z483,Z483⟩,⟨Z1362,Z5439,Z1362,Z1362⟩,⟨(R u109 Z2116 109),Z6114,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2874,Z7060,Z2874,Z2874⟩⟩,⟨⟨(R u44 Z581 44),Z4871,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1488 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7419 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3489,Z7719,(R Z166 u20 20)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R (R Z5045 u62 62) u126 126),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R Z1763 u97 97),Z5749,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2576 49),Z6570,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3732,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1211,Z5221,Z1211,Z1211⟩,⟨Z1960,(R Z5974 u68 68),Z1960,Z1960⟩,⟨(R Z2784 u126 126),(R (R Z6823 u68 68) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z505,Z4755,Z505,Z505⟩,⟨Z1394,Z5469,Z1394,Z1394⟩,⟨Z2182,Z6166,Z2182,Z2182⟩,⟨(R u113 Z2933 113),(R Z7176 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4912,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5615 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3261,(R (R Z7442 u16 16) u80 80),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3323,(R (R Z7477 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z771 u80 80),Z4969,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,Z6418,Z2435,Z2435⟩⟩,⟨⟨Z267,Z3550,Z7808,Z267⟩,⟨Z1114,Z5104,Z1114,Z1114⟩,⟨Z1825,(R (R Z5788 u62 62) u126 126),Z1825,Z1825⟩,⟨Z2626,Z6658,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z3800,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1316,(R (R Z5269 u39 39) u103 103),Z1316,Z1316⟩,⟨Z2045,(R (R Z6044 u16 16) u80 80),Z2045,Z2045⟩,⟨(R Z2838 u103 103),(R Z6882 u68 68),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z543,(R (R Z4811 u62 62) u126 126),Z543,Z543⟩,⟨(R u84 Z1441 84),Z5521,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2236 u108 108),Z6232,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3029 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R Z7646 u88 88),(R u65 Z71 65)⟩,⟨(R u84 Z924 84),(R (R Z5000 u62 62) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1630 u16 16),(R (R Z5696 u62 62) u126 126),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2506 113),(R Z6480 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z290,Z3615,Z290,Z290⟩,⟨Z1148,(R (R Z5146 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1850,(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),Z1850,Z1850⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6737 u68 68),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨Z1348,(R (R Z5308 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2074,Z6084,Z2074,Z2074⟩,⟨Z2856,Z6970,Z2856,Z2856⟩⟩,⟨⟨Z562,(R (R Z4847 u62 62) u126 126),Z562,Z562⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5553,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6290,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z3083 124),Z7362,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,(R Z7675 u88 88),(R u65 Z128 65)⟩,⟨(R u84 Z971 84),(R (R Z5021 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1749,(R (R Z5728 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z6536,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3651,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1193,(R (R Z5176 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1936,Z5859,Z1936,Z1936⟩,⟨Z2757,(R (R (R Z6784 u16 16) u68 68) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z491,Z4740,Z491,Z491⟩,⟨Z1369,Z5445,Z1369,Z1369⟩,⟨(R Z2133 u97 97),Z6128,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2883,(R (R Z7069 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z4877 u39 39) u103 103),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1492 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z218,Z3496,Z7737,Z218⟩,⟨(R u29 Z1044 29),(R (R Z5056 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5759 u62 62) u126 126),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2586 49),Z6586,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z354,Z3756,Z354,Z354⟩,⟨Z1221,Z5234,Z1221,Z1221⟩,⟨Z1965,(R Z5988 u68 68),Z1965,Z1965⟩,⟨Z2792,(R Z6835 u68 68),Z2792,Z2792⟩⟩,⟨⟨Z509,Z4761,Z509,Z509⟩,⟨Z1402,Z5477,Z1402,Z1402⟩,⟨(R Z2186 u108 108),Z6178,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2946,(R (R Z7191 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z694 u16 16),Z4920,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z6358,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3273,(R (R Z7447 u16 16) u80 80),Z3273,Z3273⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3297 124),(R (R Z7455 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z718 u80 80),Z4931,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1552 u126 126),(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2386 45),Z6378,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3506,Z7758,(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),Z5072,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5764 u39 39) u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),Z6596,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z363,Z3763,Z363,Z363⟩,⟨(R u29 Z1260 29),(R (R Z5245 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1971,(R Z6006 u68 68),Z1971,Z1971⟩,⟨Z2815,(R Z6844 u68 68),Z2815,Z2815⟩⟩,⟨⟨Z517,Z4772,Z517,Z517⟩,⟨Z1409,(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),Z1409,Z1409⟩,⟨(R u44 Z2192 44),Z6190,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z2986 124),(R (R Z7200 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3332,(R (R Z7485 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z883,Z4980,Z883,Z883⟩,⟨(R u93 Z1590 93),Z5673,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u108 108),Z6446,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z276,Z3575,Z7833,Z276⟩,⟨Z1128,Z5117,Z1128,Z1128⟩,⟨Z1830,(R (R Z5795 u39 39) u103 103),Z1830,Z1830⟩,⟨(R (R Z2652 u20 20) u60 60),Z6690,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),Z3823,(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1327,(R (R Z5283 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2050,(R Z6056 u88 88),Z2050,Z2050⟩,⟨Z2843,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z548,(R (R Z4818 u39 39) u103 103),Z548,Z548⟩,⟨(R u124 Z1446 124),Z5531,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2243 44),(R Z6246 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3034 124),(R (R Z7306 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3385,(R Z7654 u88 88),(R u1 Z91 1)⟩,⟨Z929,Z5005,Z929,Z929⟩,⟨(R Z1655 u80 80),Z5710,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),Z6494,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z295,Z3620,Z295,Z295⟩,⟨Z1160,Z5156,Z1160,Z1160⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5828 u39 39) u103 103),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z6767 u68 68) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,Z3882,Z472,Z472⟩,⟨Z1354,Z5427,Z1354,Z1354⟩,⟨(R Z2079 u103 103),Z6094,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2864,Z7011,Z2864,Z2864⟩⟩,⟨⟨Z568,(R (R Z4857 u62 62) u126 126),Z568,Z568⟩,⟨(R u29 Z1473 29),(R (R Z5561 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3093 124),Z7388,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨Z148,Z3460,Z7697,Z148⟩,⟨(R u84 Z1017 84),(R (R Z5029 u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1754,Z5734,Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z6556,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z332,Z3690,Z332,Z332⟩,⟨(R Z1199 u88 88),(R (R Z5192 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1948,(R Z5907 u88 88),Z1948,Z1948⟩,⟨Z2772,(R (R (R Z6791 u16 16) u68 68) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z498,Z4745,Z498,Z498⟩,⟨Z1383,Z5455,Z1383,Z1383⟩,⟨(R u44 Z2152 44),Z6138,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2892 u88 88),(R (R Z7080 u16 16) u80 80),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z618,(R (R Z4887 u62 62) u126 126),Z618,Z618⟩,⟨(R u93 Z1497 93),Z5604,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3309 124),(R (R Z7463 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z722,Z4953,Z722,Z722⟩,⟨(R u29 Z1556 29),(R (R Z5648 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6390,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z255,Z3534,Z7783,Z255⟩,⟨(R Z1091 u81 81),Z5091,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1818,(R (R Z5772 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6612,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z372,Z3773,Z372,Z372⟩,⟨(R u93 Z1287 93),Z5254,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R Z6022 u68 68),Z1975,Z1975⟩,⟨Z2822,(R Z6852 u68 68),Z2822,Z2822⟩⟩,⟨⟨Z524,(R (R Z4782 u62 62) u126 126),Z524,Z524⟩,⟨Z1413,(R (R Z5497 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2209,Z6200,Z2209,Z2209⟩,⟨(R Z2997 u126 126),(R (R Z7293 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R Z7508 u88 88),(R u1 Z45 1)⟩,⟨(R (R Z904 u17 17) u20 20),Z4990,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1594 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6458 u88 88),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z283,Z3585,Z283,Z283⟩,⟨Z1141,Z5127,Z1141,Z1141⟩,⟨Z1834,Z5803,Z1834,Z1834⟩,⟨Z2660,Z6698,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,(R (R Z5288 u39 39) u103 103),Z1335,Z1335⟩,⟨Z2067,Z6064,Z2067,Z2067⟩,⟨Z2847,(R (R Z6940 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z555,Z4829,Z555,Z555⟩,⟨(R u84 Z1450 84),Z5541,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2249 44),Z6260,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3041,(R Z7337 u88 88),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3397,(R Z7661 u88 88),(R u1 Z101 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5010 u62 62) u126 126),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1712,(R (R Z5717 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6502,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z299,Z3639,Z299,Z299⟩,⟨Z1169,(R (R Z5165 u39 39) u103 103),Z1169,Z1169⟩,⟨(R u45 Z1880 45),(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2719 113),(R Z6774 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,Z3886,Z478,Z478⟩,⟨Z1358,Z5434,Z1358,Z1358⟩,⟨(R Z2107 u33 33),Z6102,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2868,Z7055,Z2868,Z2868⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4866 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1485 93),(R (R Z5570 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7409 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z163,Z3465,Z7708,Z163⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R Z5035 u39 39) u103 103),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R Z1760 u97 97),(R (R Z5741 u62 62) u126 126),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2557 113),Z6564,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z347,Z3727,Z347,Z347⟩,⟨Z1205,Z5215,Z1205,Z1205⟩,⟨Z1954,(R Z5962 u68 68),Z1954,Z1954⟩,⟨(R Z2781 u126 126),(R (R Z6818 u68 68) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z502,Z4751,Z502,Z502⟩,⟨Z1389,Z5464,Z1389,Z1389⟩,⟨Z2172,Z6158,Z2172,Z2172⟩,⟨(R u113 Z2921 113),Z7137,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4906,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1501 29),Z5610,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3258,(R (R Z7435 u16 16) u80 80),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3319,(R (R Z7467 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z4962,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1566 29),Z5659,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),(R Z6402 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z263,Z3545,Z7803,Z263⟩,⟨Z1107,Z5098,Z1107,Z1107⟩,⟨Z1822,Z5782,Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6620,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3795,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1304 u81 81),Z5264,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2042,Z6034,Z2042,Z2042⟩,⟨Z2835,(R Z6869 u68 68),Z2835,Z2835⟩⟩,⟨⟨Z539,Z4804,Z539,Z539⟩,⟨Z1425,Z5511,Z1425,Z1425⟩,⟨Z2233,Z6220,Z2233,Z2233⟩,⟨(R Z3023 u60 60),(R (R Z7297 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,(R Z7635 u88 88),(R u65 Z68 65)⟩,⟨(R u84 Z921 84),(R (R Z4994 u39 39) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1627 u16 16),(R (R Z5691 u62 62) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2492 49),(R Z6470 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z287,Z3595,Z287,Z287⟩,⟨(R Z1145 u88 88),(R (R Z5136 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u44 Z1838 44),(R (R Z5816 u62 62) u126 126),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2666,(R (R (R Z6716 u16 16) u68 68) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,Z5299,Z1343,Z1343⟩,⟨Z2071,Z6072,Z2071,Z2071⟩,⟨Z2852,(R (R Z6944 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z559,Z4837,Z559,Z559⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5549 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u44 Z2257 44),Z6280,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z3079 124),Z7344,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3422,(R Z7666 u88 88),(R u65 Z125 65)⟩,⟨(R u84 Z968 84),Z5014,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1735 u33 33),Z5724,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2529 49),Z6528,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,Z3645,Z308,Z308⟩,⟨Z1190,(R (R Z5171 u39 39) u103 103),Z1190,Z1190⟩,⟨(R (R Z1920 u97 97) u103 103),Z5849,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2734,(R (R (R (R Z6781 u16 16) u68 68) u80 80) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z486,Z4737,Z486,Z486⟩,⟨Z1364,(R (R Z5441 u62 62) u126 126),Z1364,Z1364⟩,⟨(R u109 Z2121 109),Z6118,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2877,Z7062,Z2877,Z2877⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4874 u62 62) u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1489 93),Z5583,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7421 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3491,Z7723,(R Z167 u20 20)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z5046,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1765,(R (R Z5752 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6572,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3735,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1215,(R (R Z5227 u39 39) u103 103),Z1215,Z1215⟩,⟨Z1961,(R Z5976 u68 68),Z1961,Z1961⟩,⟨(R Z2785 u126 126),(R (R Z6825 u68 68) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z506,Z4756,Z506,Z506⟩,⟨Z1395,(R (R Z5471 u62 62) u126 126),Z1395,Z1395⟩,⟨(R Z2183 u108 108),Z6170,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4913 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5616,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),Z6350,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3263,(R (R Z7443 u16 16) u80 80),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3324,(R (R Z7478 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z772 u80 80),(R (R Z4971 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),Z5667,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u44 Z2452 44),Z6426,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z268,Z3564,Z7811,Z268⟩,⟨Z1117,Z5105,Z1117,Z1117⟩,⟨(R u44 Z1826 44),(R (R Z5789 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2628,Z6662,Z2628,Z2628⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z3811,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1321,Z5272,Z1321,Z1321⟩,⟨Z2046,Z6046,Z2046,Z2046⟩,⟨(R Z2839 u103 103),(R (R Z6886 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z544,Z4812,Z544,Z544⟩,⟨Z1442,Z5522,Z1442,Z1442⟩,⟨(R Z2237 u108 108),(R (R Z6236 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3030 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3373,(R Z7647 u88 88),(R Z87 u68 68)⟩,⟨(R u84 Z925 84),Z5001,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1631 u16 16),(R (R Z5703 u62 62) u126 126),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2507 113),(R Z6482 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z291,Z3616,Z291,Z291⟩,⟨Z1152,Z5148,Z1152,Z1152⟩,⟨Z1856,(R (R Z5822 u39 39) u103 103),Z1856,Z1856⟩,⟨(R u124 Z2671 124),(R (R (R Z6749 u16 16) u68 68) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z460,Z3868,Z460,Z460⟩,⟨Z1349,Z5309,Z1349,Z1349⟩,⟨Z2075,Z6086,Z2075,Z2075⟩,⟨Z2857,(R Z6974 u88 88),Z2857,Z2857⟩⟩,⟨⟨Z563,Z4849,Z563,Z563⟩,⟨(R u124 Z1458 124),Z5555,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z6294 u16 16) u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z3085 124),Z7364,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,(R Z7678 u88 88),(R u65 Z129 65)⟩,⟨(R u84 Z972 84),Z5023,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1750,(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),Z1750,Z1750⟩,⟨(R u113 Z2549 113),Z6538,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3672,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R Z1195 u88 88),Z5177,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1937,(R (R Z5862 u62 62) u126 126),Z1937,Z1937⟩,⟨(R Z2760 u62 62),(R (R (R Z6785 u16 16) u68 68) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z492,Z4741,Z492,Z492⟩,⟨Z1370,(R (R Z5446 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2136,Z6130,Z2136,Z2136⟩,⟨(R Z2888 u88 88),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4878 u39 39) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5594,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3498,Z7740,(R u65 Z221 65)⟩,⟨(R u29 Z1050 29),Z5058,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1789 u33 33),Z5760,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2587 49),Z6588,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z356,Z3758,Z356,Z356⟩,⟨(R Z1224 u20 20),Z5236,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1966,(R Z5990 u68 68),Z1966,Z1966⟩,⟨Z2796,(R Z6839 u68 68),Z2796,Z2796⟩⟩,⟨⟨Z510,Z4764,Z510,Z510⟩,⟨Z1403,(R (R Z5479 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2187,Z6180,Z2187,Z2187⟩,⟨Z2966,(R (R Z7192 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨(R Z695 u16 16),Z4925,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1529 93),Z5624,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2381 u126 126),Z6360,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3274,(R (R Z7448 u16 16) u80 80),Z3274,Z3274⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38162 ok38162)
