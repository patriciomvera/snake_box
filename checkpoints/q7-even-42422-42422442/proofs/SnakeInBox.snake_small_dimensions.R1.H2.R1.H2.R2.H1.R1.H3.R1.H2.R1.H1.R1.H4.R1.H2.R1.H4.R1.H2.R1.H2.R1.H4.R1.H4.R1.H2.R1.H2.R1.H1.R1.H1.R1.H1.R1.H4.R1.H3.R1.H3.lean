import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s17807 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822338305145354944536) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 90170355744804) (lf 26940786663433) (lf 26940786663433)) (lf 48933166964745) (lf 139104664576213)) (node (node (lf 79791760605869319544422404) (lf 9298113863140357341214) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049777679) (lf 107761266884616) (lf 61026049777679) (lf 61026049777679)) (lf 119311307415701) (lf 3391773)) (node (node (lf 46731190542357) (lf 900818886755680308) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 6789140491931134230550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1024029) (lf 3162479)) (node (node (lf 119309428007063) (lf 882790748243132424) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228309023) (lf 8560036937906308562980) (lf 4228309023) (lf 4228309023)) (lf 16577781959) (lf 864786796906020910))) (node (node (node (lf 1597587) (lf 6715389547731715719196) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 1098969578946330662) (lf 92919941079177) (lf 92919941079177)) (lf 128107668906181) (lf 1684411688424226870)) (node (node (lf 7379454317793297612932) (lf 8265006128515753967656) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369129474381430824) (lf 8560181037701221892104) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 135804250415303) (lf 3391789)) (node (node (lf 117108525670533) (lf 8265105215404137693238) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288703145) (lf 127554355527716) (lf 106115288703145) (lf 106115288703145)) (lf 1990885) (lf 783715955561054232)) (node (node (lf 103364630364308) (lf 1071941932861472780) (lf 103364630364308) (lf 103364630364308)) (node (lf 11806492703664705601584) (lf 7969885242734605287460) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 7449976939) (lf 918839888039215168))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 1071957876786708536) (lf 11611234443) (lf 11611234443)) (lf 59928551661581) (lf 140753999085790)) (node (node (lf 10537246853) (lf 7527172396562072010796) (lf 10537246853) (lf 10537246853)) (node (lf 93091568025198314593337364) (lf 107761669537806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 53332287332377) (lf 3375425)) (node (node (lf 100615582834835) (lf 116561655005256) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548467) (lf 655408) (lf 1548467) (lf 1548467)) (lf 7852597349) (lf 918823944650850332)) (node (node (lf 1466531) (lf 747682760227078164) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 882806686598234160) (lf 1613893) (lf 1613893)) (lf 16980484269) (lf 1008918477656555596))) (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125901) (lf 134150821412944) (lf 130303739125901) (lf 130303739125901)) (lf 53331750395977) (lf 3449251)) (node (node (lf 10671480967) (lf 105564793733166) (lf 10671480967) (lf 10671480967)) (node (lf 31339772796967) (lf 101165002326036) (lf 31339772796967) (lf 31339772796967)) (lf 1827027) (lf 3178833)) (node (node (lf 7896026205551489900690) (lf 1008923970718318670) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559221) (lf 13153992772) (lf 12953559221) (lf 12953559221)) (lf 15369543845) (lf 107213658636328)) (node (node (lf 30239724216359) (lf 1044920335768289302) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 9002902928456405270596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17248936169) (lf 7527046284777389129752)))) (node (node (node (node (lf 1106053) (lf 8265096191712208519192) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 1044925283906158628) (lf 57727112241161) (lf 57727112241161)) (lf 44535120437257) (lf 139104664461493)) (node (node (lf 11342520455) (lf 138549069316126) (lf 11342520455) (lf 11342520455)) (node (lf 131403384971407) (lf 134149546344456) (lf 131403384971407) (lf 131403384971407)) (lf 972894631594852500) (lf 3473695)) (node (node (lf 99516071190675) (lf 12080234548) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558581) (lf 8781388851895389683734) (lf 35737953558581) (lf 35737953558581)) (lf 14967038111) (lf 3482023)) (node (node (lf 119309428007049) (lf 698139315498287116) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575583) (lf 882795691481890852) (lf 12953575583) (lf 12953575583)) (lf 1621353597059760200) (lf 95668451000366))) (node (node (node (lf 1409359877) (lf 94568469331996) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 108862053597232) (lf 101716168319113) (lf 101716168319113)) (lf 1044953874296258756) (lf 16577781975)) (node (node (lf 13624254603) (lf 7896107275837910876200) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 8560262102494514708488) (lf 12148170899) (lf 12148170899)) (lf 135804116066455) (lf 3506479)) (node (node (lf 7822122132367603810436) (lf 7822338327135587500096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864792845495992488) (lf 135250937036836) (lf 864792845495992488) (lf 864792845495992488)) (lf 1990887) (lf 900809545872900120)) (node (node (lf 1288063580368977934) (lf 747682759824424974) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 141300197728441) (lf 9445705833427346587684) (lf 141300197728441) (lf 141300197728441)) (lf 16040943787) (lf 1008911880586788928))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1044942876092203076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 112713499443340) (lf 135255903944894)) (node (node (lf 13758603405) (lf 112161729380396) (lf 13758603405) (lf 13758603405)) (node (lf 134702859493557) (lf 7231862345302922264590) (lf 134702859493557) (lf 134702859493557)) (lf 12691760790363645214744) (lf 3195205)) (node (node (lf 118208171548823) (lf 1008918473160114252) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564843) (lf 15972810800) (lf 1564843) (lf 1564843)) (lf 7315693605) (lf 783715955963707422)) (node (node (lf 99517413531813) (lf 891797948303196180) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 1062950674377408560) (lf 117111747322053) (lf 117111747322053)) (lf 9298226494919463764140) (lf 14228414548))) (node (node (node (lf 11208302727) (lf 8264925058224903012382) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674276) (lf 1071975468972752984) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 14430150867) (lf 3211529)) (node (node (lf 9597722761) (lf 9298077843139431333934) (lf 9597722761) (lf 9597722761)) (node (lf 93694038668630720082395158) (lf 130851816718356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1728667) (lf 3490135)) (node (node (lf 13745439023113) (lf 117661971955796) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 127556637229126) (lf 12685058221) (lf 12685058221)) (lf 7047274535) (lf 783720904101576748)) (node (node (lf 100617059377319) (lf 11141341222) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035937878814244998) (lf 9445705851019532632132) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 17181819116) (lf 7084360455804573614104)))) (node (node (node (node (lf 1597573) (lf 117657945423896) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 91269867372582) (lf 31338833158153) (lf 31338833158153)) (lf 57730333810761) (lf 1135041812513980596)) (node (node (lf 10268778629) (lf 7379481348182792060968) (lf 10268778629) (lf 10268778629)) (node (lf 1071952929991475342) (lf 6789149491433807593480) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1761367) (lf 3227941)) (node (node (lf 117110136283283) (lf 123157382692916) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558553) (lf 7969885235038023893014) (lf 35737953558553) (lf 35737953558553)) (lf 70925010280529) (lf 3187075)) (node (node (lf 972878684850651272) (lf 85221546786828) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564855) (lf 1071946878650023972) (lf 1564855) (lf 1564855)) (lf 1621353597059530792) (lf 819754099167117364))) (node (node (node (lf 2483134469) (lf 783712102304301084) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 129752774836272) (lf 828755251310133384) (lf 828755251310133384)) (lf 1044953874296242312) (lf 70926889558125)) (node (node (lf 7453250302387237781643) (lf 138549740404776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 9395634188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 9076798001593970114710) (lf 3391797)) (node (node (lf 7822230220957885309060) (lf 116561118134336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864792845361676440) (lf 108862791794726) (lf 864792845361676440) (lf 864792845361676440)) (lf 1925315) (lf 1008895936929988632)) (node (node (lf 999886538786652302) (lf 85221681266702) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922744) (lf 891803990382477350) (lf 140750441922744) (lf 140750441922744)) (lf 68726792233005) (lf 109962102161480))) (node (node (node (lf 1006706695) (lf 9298077833243826683932) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 972886381565771846) (lf 59926672416805) (lf 59926672416805)) (lf 61028331806791) (lf 17249050817)) (node (node (lf 112711552966797) (lf 8265096202707324796972) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859460773) (lf 9002749776382260445198) (lf 134702859460773) (lf 134702859460773)) (lf 123709622493385) (lf 3342661)) (node (node (lf 118208171532435) (lf 116561923440716) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 12348686392) (lf 1400987) (lf 1400987)) (lf 16443580645) (lf 774711505823563816)) (node (node (lf 99517413499013) (lf 1071941933398343700) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 1153030364848504880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1958123) (lf 16912769148))) (node (node (node (lf 13355835527) (lf 8265006123018195828766) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 1108013062084804712) (lf 1433647) (lf 1433647)) (lf 14430134419) (lf 3195149)) (node (node (lf 1147016) (lf 123156980039726) (lf 1147016) (lf 1147016)) (node (lf 93696104730989123407757334) (lf 9002839851673342902292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 794701) (lf 3318163)) (node (node (lf 31337759285257) (lf 123159664394326) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091053) (lf 127557845188696) (lf 16980091053) (lf 16980091053)) (lf 6912794663) (lf 918828892922937388)) (node (node (lf 8486322021408760414342) (lf 13288824902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 8560262136579375169606) (lf 44535120453701) (lf 44535120453701)) (lf 16577896691) (lf 8264961083723387158552)))) (node (node (node (node (lf 1597575) (lf 9297870667660967264284) (lf 1597575) (lf 1597575)) (node (lf 57728186064937) (lf 972868789379727398) (lf 57728186064937) (lf 57728186064937)) (lf 128106595147973) (lf 1135041811574325428)) (node (node (lf 110512261111941) (lf 8264925063722461151272) (lf 110512261111941) (lf 110512261111941)) (node (lf 35737416622125) (lf 1152996279987863560) (lf 35737416622125) (lf 35737416622125)) (lf 1540279456911376406) (lf 3211559)) (node (node (lf 99516071190661) (lf 900819986267308086) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953443865) (lf 107763145932836) (lf 35737953443865) (lf 35737953443865)) (lf 843877) (lf 734172511369134104)) (node (node (lf 1269899) (lf 85221547048972) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 7231952429390097743908) (lf 1581121) (lf 1581121)) (lf 15638241481) (lf 12080930868))) (node (node (node (lf 4630814725) (lf 7527082315773431414812) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962452104) (lf 882806692436803640) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1679437) (lf 140754468831420)) (node (node (lf 9887797121271134789636) (lf 98967589650476) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64325255864357) (lf 6051207674188580175886) (lf 64325255864357) (lf 64325255864357)) (lf 53332287348809) (lf 3473719)) (node (node (lf 47832447000599) (lf 138551351017536) (lf 47832447000599) (lf 47832447000599)) (node (lf 516147) (lf 134151559610406) (lf 516147) (lf 516147)) (lf 1597603) (lf 878294296783290396)) (node (node (lf 319523) (lf 1071941932995690510) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 8560118003799113007142) (lf 1614019) (lf 1614019)) (lf 16980484325) (lf 1135017068199903304))) (node (node (node (lf 1543626759) (lf 116558702215196) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 118757658394704) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1504262754050629646) (lf 17249050817)) (node (node (lf 9961593105863866925062) (lf 8264952088618760306734) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002839869819446395028) (lf 6051207677487115059220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1008925627905638600) (lf 3260743)) (node (node (lf 118209782210711) (lf 123158993305676) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 130854232637496) (lf 4362575917) (lf 4362575917)) (lf 15906676933) (lf 810740302842593320)) (node (node (lf 8412490009117514285188) (lf 85222217875478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 1153055653616320560) (lf 1630279) (lf 1630279)) (lf 1958063) (lf 8264852997332330070040))) (node (node (node (lf 1122313) (lf 112160789856286) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 90169080578056) (lf 26941189316623) (lf 26941189316623)) (lf 48933972254741) (lf 3326223)) (node (node (lf 14161207443) (lf 7822284277342989189172) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 101165136543766) (lf 135801968418967) (lf 135801968418967)) (lf 1024085) (lf 3228009)) (node (node (lf 10330573028832560988180) (lf 10402988040) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592311) (lf 140753327095916) (lf 4362592311) (lf 4362592311)) (lf 15638257831) (lf 1008913530458210348)) (node (node (lf 31338833174565) (lf 15838961772) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852103) (lf 1153040260453302352) (lf 48933703852103) (lf 48933703852103)) (lf 16577880243) (lf 105563317338136))))) (node (node (node (node (node (lf 90117) (lf 112160387203096) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 828752501791981604) (lf 57727649128487) (lf 57727649128487)) (lf 57729259986953) (lf 139104664576181)) (node (node (lf 9740205152083657170950) (lf 8265105202209998159902) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 91276186993368266130636814) (lf 108860778528776) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 134704738771093) (lf 3359007)) (node (node (lf 46732801155093) (lf 109963242962996) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 7231862349700968775702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1843423) (lf 3244399)) (node (node (lf 101715094446217) (lf 85221278613512) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 9002758795676143108132) (lf 4228243487) (lf 4228243487)) (lf 16577781927) (lf 900815593925050414))) (node (node (node (lf 7158066364012550996100) (lf 7527046286976412385308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 1107976778201088038) (lf 128104447402149) (lf 128104447402149)) (lf 119310502109321) (lf 16577880279)) (node (node (lf 1006739467) (lf 105564391079976) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 972852292208951304) (lf 1466419) (lf 1466419)) (lf 119311441649815) (lf 3457325)) (node (node (lf 117110136348821) (lf 123157516910646) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288703129) (lf 129753378816036) (lf 106115288703129) (lf 106115288703129)) (lf 1876163) (lf 810737553325326360)) (node (node (lf 103364630364300) (lf 698140415144149006) (lf 103364630364300) (lf 103364630364300)) (node (lf 11806492703664705568816) (lf 8560181053094384680996) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 16040960235) (lf 105564055650368))) (node (node (node (lf 10000375941) (lf 7822284264148849655836) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 891820488761327684) (lf 15772000427) (lf 15772000427)) (lf 112713566560397) (lf 140753999085758)) (node (node (lf 11610988677) (lf 109962706092076) (lf 11610988677) (lf 11610988677)) (node (lf 101716973740181) (lf 129751902421006) (lf 101716973740181) (lf 101716973740181)) (lf 48933972287513) (lf 3408193)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548459) (lf 14496235568) (lf 1548459) (lf 1548459)) (lf 7047258181) (lf 10940022812)) (node (node (lf 29140078370853) (lf 85222083657748) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 891813885987192880) (lf 46734412161093) (lf 46734412161093)) (lf 15906480301) (lf 13691543628))) (node (node (node (lf 4765048839) (lf 138548935098396) (lf 4765048839) (lf 4765048839)) (node (lf 103915460010125) (lf 135250333057104) (lf 103915460010125) (lf 103915460010125)) (lf 1513254010252525640) (lf 3482023)) (node (node (lf 11745222791) (lf 7822338317239982850094) (lf 11745222791) (lf 11745222791)) (node (lf 31339772698647) (lf 118757188632596) (lf 31339772698647) (lf 31339772698647)) (lf 1827019) (lf 3211601)) (node (node (lf 7896026202252887867526) (lf 14362001486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559213) (lf 127556503011396) (lf 12953559213) (lf 12953559213)) (lf 7449944167) (lf 954870334661230632)) (node (node (lf 88859811084653856798556166) (lf 1071941933532561430) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 972885277557784644) (lf 118210990497927) (lf 118210990497927)) (lf 17248919785) (lf 8264916047727113371672)))) (node (node (node (node (lf 1138821) (lf 116558433779736) (lf 1138821) (lf 1138821)) (node (lf 31339370061861) (lf 1062939682415673380) (lf 31339370061861) (lf 31339370061861)) (lf 57730333745221) (lf 139104664330421)) (node (node (lf 13490004103) (lf 6420241649148895789096) (lf 13490004103) (lf 13490004103)) (node (lf 131403384938639) (lf 6789140484234552836104) (lf 131403384938639) (lf 131403384938639)) (lf 1098997070630109332) (lf 3490079)) (node (node (lf 117108257235091) (lf 8265096207105371308084) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813353) (lf 9002749780780306956310) (lf 31339772813353) (lf 31339772813353)) (lf 1826975) (lf 3252619)) (node (node (lf 828746454143238280) (lf 10403020812) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581247) (lf 891802890870849572) (lf 1581247) (lf 1581247)) (lf 1621353597059760168) (lf 107214061289518))) (node (node (node (lf 2483101701) (lf 9297933718055750565916) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 10402529328) (lf 128105521160357) (lf 128105521160357)) (lf 972888033719779464) (lf 16577781943)) (node (node (lf 11476787339) (lf 112161460944936) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 81373255860236) (lf 16308936883) (lf 16308936883)) (lf 9076798002144061571270) (lf 3522863)) (node (node (lf 7822230220957885309074) (lf 112163071557696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864792845495992472) (lf 140748495257636) (lf 864792845495992472) (lf 864792845495992472)) (lf 1892547) (lf 918823944382414872)) (node (node (lf 157234323775510) (lf 85221681004558) (lf 157234323775510) (lf 157234323775510)) (node (lf 106115624304824) (lf 9445777891021384646692) (lf 106115624304824) (lf 106115624304824)) (lf 15772246187) (lf 1008913531800387648))) (node (node (node (lf 13221666949) (lf 9298023790048298139676) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1062957274601717828) (lf 1417261) (lf 1417261)) (lf 129756131049612) (lf 2105473)) (node (node (lf 13758734477) (lf 9298077842039919706156) (lf 13758734477) (lf 13758734477)) (node (lf 101716973625493) (lf 7305649321597894688782) (lf 101716973625493) (lf 101716973625493)) (lf 12691792317210304249880) (lf 3227973)) (node (node (lf 100615582834823) (lf 13690847308) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564827) (lf 16375513136) (lf 1564827) (lf 1564827)) (lf 7852564549) (lf 864780749256523806)) (node (node (lf 125905692598437) (lf 85222083919892) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111478853765) (lf 1071957873766367280) (lf 117111478853765) (lf 117111478853765)) (lf 1957999) (lf 14362894422))) (node (node (node (lf 13355786375) (lf 98966650126366) (lf 13355786375) (lf 13355786375)) (node (lf 1062944631225090188) (lf 1062977065811017832) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16309199059) (lf 3227913)) (node (node (lf 9530605704) (lf 954858784151945262) (lf 9530605704) (lf 9530605704)) (node (lf 93696104730989123407855654) (lf 134150351650836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1663131) (lf 3178841)) (node (node (lf 31337759301653) (lf 123159530176596) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 14496235600) (lf 12685058205) (lf 12685058205)) (lf 7449927751) (lf 810742501865848876)) (node (node (lf 100616656707719) (lf 1269808) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466154191170060422) (lf 972886377069412422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17181819112) (lf 810731501045317656)))) (node (node (node (node (lf 1138823) (lf 123155503644696) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 882796796832153638) (lf 57728185999397) (lf 57728185999397)) (lf 48933703852041) (lf 1135041812513849524)) (node (node (lf 11342520453) (lf 7527055300772736909352) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260750) (lf 9002758780282980319240) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 65426915254343) (lf 3309861)) (node (node (lf 86321931657349) (lf 138550545711156) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953542185) (lf 91270471270436) (lf 35737953542185) (lf 35737953542185)) (lf 15101313240) (lf 3219847)) (node (node (lf 1286299) (lf 828747552983023628) (lf 1286299) (lf 1286299)) (node (lf 12819226783) (lf 1098968476816900132) (lf 12819226783) (lf 12819226783)) (lf 1621353596925313064) (lf 864790095440904244))) (node (node (node (lf 4630618117) (lf 8264925057125391384604) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468516) (lf 130852286480432) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 15772262603) (lf 140754468897004)) (node (node (lf 1155085) (lf 783720898397323308) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 129751768203276) (lf 1482805) (lf 1482805)) (lf 1777753) (lf 3424565)) (node (node (lf 1237015) (lf 9298113881832055013440) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 127554489745446) (lf 516157) (lf 516157)) (lf 1925283) (lf 10939990040)) (node (node (lf 999903581552459926) (lf 972862741193359374) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441906360) (lf 1044926379994775590) (lf 140750441906360) (lf 140750441906360)) (lf 16980484331) (lf 109964249645128))) (node (node (node (lf 1543577607) (lf 954848888547295260) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 1044943975603830854) (lf 59926672416781) (lf 59926672416781)) (lf 44535523106831) (lf 2105569)) (node (node (lf 7527046286980775231620) (lf 9298113870836938735660) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 9076536752677232869390) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123709622493337) (lf 3162439)) (node (node (lf 118209782145171) (lf 9298113888429124780108) (lf 118209782145171) (lf 118209782145171)) (node (lf 855787295240175770) (lf 118759604551736) (lf 855787295240175770) (lf 855787295240175770)) (lf 15638241477) (lf 878296496611885096)) (node (node (lf 125906229502117) (lf 10403102742) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 134148203872304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040943791) (lf 7084252369413516525592))) (node (node (node (lf 11208417415) (lf 105563719991326) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 1099009161364930670) (lf 26941189349415) (lf 26941189349415)) (lf 8929188018558074372242) (lf 3244301)) (node (node (lf 1543675923) (lf 138550143057966) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 9002983966861419020308) (lf 101717107859607) (lf 101717107859607)) (lf 1024097) (lf 3514795)) (node (node (lf 48929945329673) (lf 138552827412566) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091037) (lf 134154915053656) (lf 16980091037) (lf 16980091037)) (lf 16040927463) (lf 918841537910636588)) (node (node (lf 8486322024707295297670) (lf 1269840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 9002983994349209714758) (lf 48933166964805) (lf 48933166964805)) (lf 16443662547) (lf 100065759117336)))) (node (node (node (node (lf 1204363) (lf 7379454319987958022172) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 1044926383417786406) (lf 57727649128457) (lf 57727649128457)) (lf 110514274869385) (lf 2023543)) (node (node (lf 11342651529) (lf 8264952085320225423400) (lf 11342651529) (lf 11342651529)) (node (lf 35737416622121) (lf 882780299124572168) (lf 35737416622121) (lf 35737416622121)) (lf 1540295949653041174) (lf 3227943)) (node (node (lf 117108257235077) (lf 109963377180726) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107974313) (lf 108862657576996) (lf 101717107974313) (lf 101717107974313)) (lf 942183) (lf 756694357796782104)) (node (node (lf 1286173) (lf 972862741059141644) (lf 1286173) (lf 1286173)) (node (lf 70922862534705) (lf 7305739405685070168100) (lf 70922862534705) (lf 70922862534705)) (lf 15638241449) (lf 864791194952532022))) (node (node (node (lf 9463472261) (lf 8264952078723155656732) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 891813891691561016) (lf 1400875) (lf 1400875)) (lf 59928820162629) (lf 139104597409980)) (node (node (lf 10537246859) (lf 9297969755648862617644) (lf 10537246859) (lf 10537246859)) (node (lf 64325255864341) (lf 90169483231246) (lf 64325255864341) (lf 64325255864341)) (lf 53332287348761) (lf 3359035)) (node (node (lf 47832447049751) (lf 112163608428616) (lf 47832447049751) (lf 47832447049751)) (node (lf 417835) (lf 12348489776) (lf 417835) (lf 417835)) (lf 8929278100447367282850) (lf 774708756574732316)) (node (node (lf 1351843) (lf 698140415546802196) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1098969576328790054) (lf 1630403) (lf 1630403)) (lf 15906676941) (lf 112161125417036))) (node (node (node (lf 2617368583) (lf 9298113862040845713436) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 127553751547984) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 44535523156041) (lf 3195139)) (node (node (lf 9961593105864873598982) (lf 98967723868206) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9002857884217955877012) (lf 90169885884436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1008925627905638552) (lf 3342663)) (node (node (lf 118209782145159) (lf 9298167931624653324364) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575901) (lf 134152767569976) (lf 4362575901) (lf 4362575901)) (lf 15906676901) (lf 900827139132686376)) (node (node (lf 8412526037914533249156) (lf 882790749182656534) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 47834058006599) (lf 1153056753127964720) (lf 47834058006599) (lf 47834058006599)) (lf 16040911023) (lf 86871619387416))) (node (node (node (lf 9740061028098481635332) (lf 9298077834343338311710) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026184060967) (lf 91268592222216) (lf 61026184060967) (lf 61026184060967)) (lf 64327135043605) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 7896071253637961613364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 118757322850326) (lf 135801968320663) (lf 135801968320663)) (lf 696349) (lf 3260777)) (node (node (lf 101715094462613) (lf 738675560167014408) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592303) (lf 747687701318516772) (lf 4362592303) (lf 4362592303)) (lf 16577847527) (lf 11544059948)) (node (node (lf 22542605918217) (lf 15973179502) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 1099009158747635792) (lf 57729796874311) (lf 57729796874311)) (lf 1108019665060905138) (lf 900803493592891416))))) (node (node (node (node (node (lf 90119) (lf 9298077831044803428376) (lf 90119) (lf 90119)) (node (lf 31338833174537) (lf 882795697320525860) (lf 31338833174537) (lf 31338833174537)) (lf 48933703852101) (lf 134706483601589)) (node (node (lf 9740205152083657170948) (lf 117658348077086) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 91277957943850287122169894) (lf 118756383326216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 134704470204565) (lf 3408159)) (node (node (lf 46732801187861) (lf 112162266251316) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 7305649325995941199894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321375) (lf 3285391)) (node (node (lf 119307280490633) (lf 1062934733338279944) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575607) (lf 9445480653445977653284) (lf 12953575607) (lf 12953575607)) (lf 15503777959) (lf 918829992434565166))) (node (node (node (lf 1089541) (lf 774704903049543708) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 101165472088112) (lf 101716168335497) (lf 101716168335497)) (lf 128106595131529) (lf 16577880247)) (node (node (lf 9597722763) (lf 7527172394363048755240) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 1044909887320621064) (lf 3691421747) (lf 3691421747)) (lf 135804250415255) (lf 3359023)) (node (node (lf 117110136283269) (lf 138550679928886) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973658265) (lf 130852890460196) (lf 101716973658265) (lf 101716973658265)) (lf 1876131) (lf 819744752580083736)) (node (node (lf 846763051944411276) (lf 10403037198) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664571351088) (lf 8707755005684329529380) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 15906726059) (lf 954868685058244672))) (node (node (node (lf 11074117765) (lf 7896071240443822080028) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 107762542051396) (lf 11745452171) (lf 11745452171)) (lf 130305886822541) (lf 140753998954686)) (node (node (lf 13758472325) (lf 918828887218683948) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025331) (lf 6125057700878335901710) (lf 134702591025331) (lf 134702591025331)) (lf 53332287234073) (lf 3473729)) (node (node (lf 87421443301511) (lf 123158724870216) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548443) (lf 15570108464) (lf 1548443) (lf 1548443)) (lf 7047258149) (lf 13087506460)) (node (node (lf 88255274378863047984037892) (lf 828747553519894548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 101160438923312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130307497500845) (lf 1135019269370642508))) (node (node (node (lf 9597689991) (lf 7379454321087469649950) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 140747891277904) (lf 130303739076749) (lf 130303739076749)) (lf 1513262256791076940) (lf 3547567)) (node (node (lf 11745353871) (lf 8265060175009817395246) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508519) (lf 127553281785876) (lf 65424767508519) (lf 65424767508519)) (lf 1826971) (lf 3244369)) (node (node (lf 7896026205551489900678) (lf 15033172046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559197) (lf 13288210502) (lf 12953559197) (lf 12953559197)) (lf 7986815079) (lf 963877533915988008)) (node (node (lf 88859811120682653817520134) (lf 1098963531296833558) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 1098986069003206724) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 140753462198504) (lf 94568200896536)))) (node (node (node (node (lf 1204357) (lf 9298113859841822457880) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 1071946881670430756) (lf 26940786647049) (lf 26940786647049)) (lf 48933166948361) (lf 134705544077493)) (node (node (lf 92919001325703) (lf 774711500119310376) (lf 92919001325703) (lf 92919001325703)) (node (lf 855780147877691534) (lf 9002749773083725561864) (lf 855780147877691534) (lf 855780147877691534)) (lf 1098995421161226388) (lf 3178789)) (node (node (lf 99516339626131) (lf 8265105214304626065460) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813337) (lf 1153003976569258006) (lf 31339772813337) (lf 31339772813337)) (lf 1843297) (lf 3277175)) (node (node (lf 972861642219094152) (lf 738675560435449868) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292335) (lf 972867685371478052) (lf 12819292335) (lf 12819292335)) (lf 13282128667113555558440) (lf 11678277678))) (node (node (node (lf 4630585349) (lf 6715398554930970476572) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 118757658394672) (lf 128104447385737) (lf 128104447385737)) (lf 1044945627757707400) (lf 16577650871)) (node (node (lf 13624270987) (lf 117659019165736) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 6051207673089068548108) (lf 12282388627) (lf 12282388627)) (lf 8191327264458147414166) (lf 3178801)) (node (node (lf 7822230218758660702340) (lf 9298077853035035983936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 833265998702641304) (lf 11140464678) (lf 833265998702641304) (lf 833265998702641304)) (lf 1892515) (lf 954852741401444376)) (node (node (lf 157234323775502) (lf 882790748645785614) (lf 157234323775502) (lf 157234323775502)) (node (lf 1153027620231151800) (lf 9445831934216913190948) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1071986469458493610) (lf 12886237248))) (node (node (node (lf 13221798021) (lf 918820091125661724) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 1071964473856475204) (lf 24741897609229) (lf 24741897609229)) (lf 1062962225558880396) (lf 70926889394241)) (node (node (lf 95118293049477) (lf 1008900880974069804) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025317) (lf 8560027918612425900046) (lf 134702591025317) (lf 134702591025317)) (lf 119311441764553) (lf 3260741)) (node (node (lf 118207768879239) (lf 1135019264605536332) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466539) (lf 17180917808) (lf 1466539) (lf 1466539)) (lf 6778560549) (lf 10940039198)) (node (node (lf 99517145063557) (lf 972862741596012564) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377247941) (lf 1153022668266995760) (lf 125908377247941) (lf 125908377247941)) (lf 13503516619794991923246) (lf 15033720928))) (node (node (node (lf 10134610055) (lf 7527091324072197799966) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674252) (lf 1071984265065775208) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 14295916691) (lf 3293449)) (node (node (lf 1163404) (lf 963865983540903982) (lf 1163404) (lf 1163404)) (node (lf 93696104730989123407855638) (lf 738671705970737172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 122059885199514) (lf 3277145)) (node (node (lf 48929945346069) (lf 9298167936022699835476) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091061) (lf 15570108496) (lf 16980091061) (lf 16980091061)) (lf 7449927719) (lf 900814494413422636)) (node (node (lf 8486322024707362447522) (lf 12349300792) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 1044943972181082182) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17181802728) (lf 8264952076524132401176)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 891803996086911014) (lf 57727112224777) (lf 57727112224777)) (lf 57729796874249) (lf 1103514964915290292)) (node (node (lf 13490004101) (lf 783718699374067752) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664227982) (lf 828737101985349640) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 48934106488855) (lf 3326245)) (node (node (lf 99516339658901) (lf 8265006136212335362102) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953542169) (lf 11006246948) (lf 35737953542169) (lf 35737953542169)) (lf 17181712606) (lf 3416479)) (node (node (lf 1302683) (lf 882790748511567884) (lf 1302683) (lf 1302683)) (node (lf 1564847) (lf 1107975676205858852) (lf 1564847) (lf 1564847)) (lf 15638257865) (lf 900818892459933748))) (node (node (node (lf 2483200005) (lf 95667980976156) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 135250333057072) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13758980235) (lf 1153060609204256956)) (node (node (lf 42334217805837) (lf 8264925065921484406828) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412517) (lf 81373390077966) (lf 64324987412517) (lf 64324987412517)) (lf 53332287348821) (lf 3408183)) (node (node (lf 30238650343447) (lf 117660629778496) (lf 30238650343447) (lf 30238650343447)) (node (lf 499763) (lf 129753513033766) (lf 499763) (lf 499763)) (lf 1990851) (lf 13087473688)) (node (node (lf 999903581552459918) (lf 1044920335231418382) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 1098969576328527910) (lf 565315) (lf 565315)) (lf 15906726093) (lf 954873083104755784))) (node (node (node (lf 2617319431) (lf 10469621788) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 1062958374113345606) (lf 59926403915789) (lf 59926403915789)) (lf 61028331806735) (lf 2105537)) (node (node (lf 1171471) (lf 123156845821996) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 828740400520232974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 119311307448473) (lf 3211591)) (node (node (lf 100615985488007) (lf 8265105227498765598796) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 127555697705016) (lf 1548349) (lf 1548349)) (lf 15638241445) (lf 783718705078321192)) (node (node (lf 6641602578041397330052) (lf 738675561106538518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 1153040260453302320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1958119) (lf 8264843990133075312664))) (node (node (node (lf 13355901063) (lf 900806792127774750) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349391) (lf 1108016360619688046) (lf 26941189349391) (lf 26941189349391)) (lf 1744981) (lf 3211535)) (node (node (lf 10134659219) (lf 819754093462863924) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 90170020102166) (lf 135802102669479) (lf 135802102669479)) (lf 794653) (lf 3178857)) (node (node (lf 48932092846101) (lf 138553498501216) (lf 48932092846101) (lf 48932092846101)) (node (lf 9298023808193998979228) (lf 140751984918616) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16577798375) (lf 94568939372588)) (node (node (lf 1384489) (lf 14496784472) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 1044953867785797712) (lf 57729259987013) (lf 57729259987013)) (lf 16443662515) (lf 7822284261949826400280)))) (node (node (node (node (lf 1335435) (lf 8264898035527627112476) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 1062940781927301158) (lf 57728185999369) (lf 57728185999369)) (lf 119310502125705) (lf 1684411689229533238)) (node (node (lf 13490135177) (lf 98967321215016) (lf 13490135177) (lf 13490135177)) (node (lf 35737416605737) (lf 891787498379329544) (lf 35737416605737) (lf 35737416605737)) (lf 119311441748119) (lf 3260711)) (node (node (lf 117110136316053) (lf 8265060179407863906358) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288719513) (lf 11006509092) (lf 106115288719513) (lf 106115288719513)) (lf 843811) (lf 878294296514854936)) (node (node (lf 1279055281468375052) (lf 1044920335097200652) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 11806208975238779568176) (lf 8560118002699601379364) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15638012073) (lf 12215148598))) (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (node (lf 3154485291) (lf 101165472284728) (lf 3154485291) (lf 3154485291)) (lf 44535388872717) (lf 17249001711)) (node (node (lf 11610988683) (lf 8265006130714777223212) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 9529851918) (lf 64324987297813) (lf 64324987297813)) (lf 48934106505241) (lf 3391803)) (node (node (lf 84023517546404981246148614) (lf 963880277192065096) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414164371881738282) (lf 13153894448) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1876069) (lf 783715955829489692)) (node (node (lf 1368227) (lf 10403086356) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 9445777892120896274470) (lf 1663171) (lf 1663171)) (lf 15906676909) (lf 954875282128011340))) (node (node (node (lf 4764852231) (lf 117658213859356) (lf 4764852231) (lf 4764852231)) (node (lf 95119232770189) (lf 129752774836304) (lf 95119232770189) (lf 95119232770189)) (lf 53331750412365) (lf 3219847)) (node (node (lf 10671480971) (lf 8264961095818015064110) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424645268) (lf 91269397528596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1008925627905540248) (lf 3457359)) (node (node (lf 6715326495144419672198) (lf 138552156323916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8389140541) (lf 140749837434936) (lf 8389140541) (lf 8389140541)) (lf 16443547845) (lf 918841537642201128)) (node (node (lf 8412526040113556504708) (lf 891797948437413910) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 9002983986652628320312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040960233) (lf 7379454317788934766616))) (node (node (node (lf 9740205143286557491204) (lf 8265096195010743402526) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 9127198728) (lf 61026184060943) (lf 61026184060943)) (lf 134704738771155) (lf 3326231)) (node (node (lf 1220629) (lf 8265006135112823734324) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 6125057705276382412822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1024077) (lf 3309929)) (node (node (lf 101715094462601) (lf 747682759421771784) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592287) (lf 6789149506826970382372) (lf 4362592287) (lf 4362592287)) (lf 16040911047) (lf 810743601377476654)) (node (node (lf 57727112241189) (lf 16510050422) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 9445777919608686968920) (lf 44535120453641) (lf 44535120453641)) (lf 2007157) (lf 109961363914776))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7896161310237346398232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 891802896575283236) (lf 57728185999399) (lf 57728185999399)) (lf 57729796874309) (lf 139104664461525)) (node (node (lf 10268778631) (lf 123155906297886) (lf 10268778631) (lf 10268778631)) (node (lf 91277957943850287122169870) (lf 127552476479496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1098997070630109380) (lf 3440927)) (node (node (lf 86321931657363) (lf 9298077846437966217268) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 8560027923010472411158) (lf 1515577) (lf 1515577)) (lf 1827031) (lf 3342703)) (node (node (lf 119309428007061) (lf 698136016963354636) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575599) (lf 828752495148138532) (lf 12953575599) (lf 12953575599)) (lf 1908841) (lf 918841538044854318))) (node (node (node (lf 872488965) (lf 7822194192156302082076) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 107762541953072) (lf 128104447402121) (lf 128104447402121)) (lf 128107668906121) (lf 135805995245751)) (node (node (lf 11476770955) (lf 900812289685913640) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 1098953083654373384) (lf 12282405043) (lf 12282405043)) (lf 135804116164759) (lf 3457327)) (node (node (lf 6641530511650192507012) (lf 109964048269376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288604825) (lf 134151425392676) (lf 106115288604825) (lf 106115288604825)) (lf 1925351) (lf 864780748853870616)) (node (node (lf 1302559) (lf 738675560569667598) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 8560262117887677497380) (lf 141300197744825) (lf 141300197744825)) (lf 16040943819) (lf 963875884313002048))) (node (node (node (lf 13221601413) (lf 8265006121918684200988) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 972885282054144068) (lf 15772016811) (lf 15772016811)) (lf 129756131049668) (lf 140753462083774)) (node (node (lf 11611119757) (lf 8265060173910305767468) (lf 11611119757) (lf 11611119757)) (node (lf 103916265447573) (lf 6789140487533087719438) (lf 103916265447573) (lf 103916265447573)) (lf 12691792317210438565960) (lf 3178821)) (node (node (lf 100615985504407) (lf 138551887888456) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564851) (lf 15838576688) (lf 1564851) (lf 1564851)) (lf 7315693637) (lf 878294296917508126)) (node (node (lf 88255274414891845003001860) (lf 882790749048438804) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 1044936275599491120) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104127393965) (lf 1008922875703066708))) (node (node (node (lf 10134560903) (lf 8264916051025648255006) (lf 10134560903) (lf 10134560903)) (node (lf 846771849111306380) (lf 1044953871208480856) (lf 846771849111306380) (lf 846771849111306380)) (lf 1513262256791076936) (lf 3178761)) (node (node (lf 783713206178758790) (lf 112161863598126) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 129752305074196) (lf 65424633159703) (lf 65424633159703)) (lf 1728715) (lf 3424599)) (node (node (lf 1253401) (lf 16912449614) (lf 1253401) (lf 1253401)) (node (lf 16980123837) (lf 118760544075846) (lf 16980123837) (lf 16980123837)) (lf 7047274567) (lf 11275624488)) (node (node (lf 88859811120685952352403462) (lf 11007123492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963880284776317062) (lf 9002983993249698086980) (lf 963880284776317062) (lf 963880284776317062)) (lf 15973843176) (lf 95667712540696)))) (node (node (node (node (lf 1335429) (lf 8265105198911463276568) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 1098968479434702884) (lf 57727649128485) (lf 57727649128485)) (lf 57729259970569) (lf 1135041812513980628)) (node (node (lf 110511187370119) (lf 8264916056523206393896) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176664260774) (lf 9445471630853560107016) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1098997070629994644) (lf 3195173)) (node (node (lf 117108525670547) (lf 117659824472116) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558569) (lf 7969822184643240591382) (lf 35737953558569) (lf 35737953558569)) (lf 8657838161) (lf 3449251)) (node (node (lf 972878684850667668) (lf 747682759690207244) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292319) (lf 1044925280483147812) (lf 12819292319) (lf 12819292319)) (lf 13282128667113555558440) (lf 1135002774548742190))) (node (node (node (lf 1409392645) (lf 7527055294175667142684) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 127553751547952) (lf 128105521160329) (lf 128105521160329)) (lf 1044953874296258696) (lf 1112522164304265398)) (node (node (lf 13624500363) (lf 123156577386536) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 90169349013516) (lf 16308953267) (lf 16308953267)) (lf 9076798002144061571222) (lf 3244337)) (node (node (lf 7822230220957683957892) (lf 12885540928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 864792845495894168) (lf 101166210285606) (lf 864792845495894168) (lf 864792845495894168)) (lf 1990891) (lf 954870333587488792)) (node (node (lf 855771350710796430) (lf 891797947900542990) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922748) (lf 828753594659766310) (lf 140750441922748) (lf 140750441922748)) (lf 1941613) (lf 918844288233209928))) (node (node (node (lf 1105927) (lf 112160655638556) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 108862053679174) (lf 26941055082509) (lf 26941055082509)) (lf 129756131000460) (lf 2105597)) (node (node (lf 112710479093893) (lf 11543363628) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025301) (lf 8781388847497343172622) (lf 134702591025301) (lf 134702591025301)) (lf 119311441764505) (lf 3293509)) (node (node (lf 100615985488019) (lf 8265096220299510841420) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466523) (lf 108863999754296) (lf 1466523) (lf 1466523)) (lf 15906709733) (lf 13087522846)) (node (node (lf 125905424130181) (lf 1044920335634071572) (lf 125905424130181) (lf 125905424130181)) (node (lf 117111747289221) (lf 1153029265336860720) (lf 117111747289221) (lf 117111747289221)) (lf 1648378493358686254) (lf 15033983072))) (node (node (node (lf 11208351879) (lf 8264961087021922041886) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 1099005862830047336) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 16309215443) (lf 3326217)) (node (node (lf 1163400) (lf 8265105211006091182126) (lf 1163400) (lf 1163400)) (node (lf 93696104703966975552176150) (lf 1153002877057630228) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 794709) (lf 3342681)) (node (node (lf 48932092846103) (lf 138552693194836) (lf 48932092846103) (lf 48932092846103)) (node (lf 12684992669) (lf 17180917840) (lf 12684992669) (lf 12684992669)) (lf 7986798663) (lf 900827139401121836)) (node (node (lf 8486285992611741450374) (lf 13154607172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 1098987168514834502) (lf 1646665) (lf 1646665)) (lf 7986913395) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 86871887822876) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 91269867634726) (lf 31339370061833) (lf 31339370061833)) (lf 57730333745161) (lf 9298262528114529304756)) (node (node (lf 110511187370117) (lf 7895990182247599030312) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189365801) (lf 1098953083654111240) (lf 26941189365801) (lf 26941189365801)) (lf 65426780905495) (lf 3162407)) (node (node (lf 117108525703317) (lf 105565330604086) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638497305) (lf 101166076067876) (lf 31339638497305) (lf 31339638497305)) (lf 17181712600) (lf 3383707)) (node (node (lf 1269907) (lf 891797947766325260) (lf 1269907) (lf 1269907)) (node (lf 1564831) (lf 1153011673150652452) (lf 1564831) (lf 1564831)) (lf 15638257833) (lf 1008905283517022260))) (node (node (node (lf 4630683653) (lf 7084360458003596869660) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468488) (lf 140747891277872) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1053954476615417994) (lf 140754468896956)) (node (node (lf 9887797121270128132100) (lf 8264952087519248678956) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 6051198666989325418510) (lf 31339638464533) (lf 31339638464533)) (lf 48934106603545) (lf 3424567)) (node (node (lf 47830836387863) (lf 123158187999296) (lf 47830836387863) (lf 47830836387863)) (node (lf 499755) (lf 130853024677926) (lf 499755) (lf 499755)) (lf 1990819) (lf 756694358065217564)) (node (node (lf 303139) (lf 1062934733740933134) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1153012772662280230) (lf 581699) (lf 581699)) (lf 15906726061) (lf 13423108168))) (node (node (node (lf 4764803079) (lf 8265096193911231774748) (lf 4764803079) (lf 4764803079)) (node (lf 90671650296583557193433100) (lf 1071965573368102982) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 61028197523471) (lf 17249050849)) (node (node (lf 43433863667727) (lf 138550008840236) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759956) (lf 7969885230639977381902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123709622395033) (lf 3227975)) (node (node (lf 118208171532423) (lf 117661435084876) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 129754720993336) (lf 4362575925) (lf 4362575925)) (lf 16443613413) (lf 878297596123529256)) (node (node (lf 8412526040113757855906) (lf 747682760361295894) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 1153049056546455600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911023) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 8265060166213724373022) (lf 13356032135) (lf 13356032135)) (node (lf 34637904994343) (lf 81372987424776) (lf 34637904994343) (lf 34637904994343)) (lf 64327403610181) (lf 3244303)) (node (node (lf 12013723795) (lf 100067638165556) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 10066722838) (lf 135802102669463) (lf 135802102669463)) (lf 696397) (lf 3211625)) (node (node (lf 48932092846089) (lf 698134917183275016) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 134156257230956) (lf 1564735) (lf 1564735)) (lf 15638257863) (lf 107213927071788)) (node (node (lf 26940786663461) (lf 15570526312) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 1098997064119550032) (lf 40136939708425) (lf 40136939708425)) (lf 16577880275) (lf 8265006119719660945432)))) (node (node (node (node (lf 1335443) (lf 92369446043676) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 1071947981182058534) (lf 101716168335525) (lf 101716168335525)) (lf 128106595147913) (lf 13798700558169410289718)) (node (node (lf 13490266249) (lf 7379517376979811090472) (lf 13490266249) (lf 13490266249)) (node (lf 1369121227842879528) (lf 7969885227341442498568) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 122610110881943) (lf 3326247)) (node (node (lf 99516339626117) (lf 112162400469046) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107875993) (lf 118758262374436) (lf 101717107875993) (lf 101717107875993)) (lf 1892581) (lf 774708756306296856)) (node (node (lf 86321998758028) (lf 1062934733606715404) (lf 86321998758028) (lf 86321998758028)) (node (lf 11806492703664705601592) (lf 7305793448880598712356) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1049465172316979368) (lf 900825489529700416))) (node (node (node (lf 11074084997) (lf 8264961085922410414108) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 1044936279022436408) (lf 11745468587) (lf 11745468587)) (lf 59928820162573) (lf 17248936127)) (node (node (lf 13758472331) (lf 105564659515436) (lf 13758472331) (lf 13758472331)) (node (lf 93089501971846011145191444) (lf 101164599672846) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 53332287332425) (lf 3350935)) (node (node (lf 87421443301523) (lf 13422411848) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564861) (lf 13288128560) (lf 1564861) (lf 1564861)) (lf 7315726437) (lf 864780749122306076)) (node (node (lf 1400995) (lf 738675560972320788) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 9445831935316424818726) (lf 1728707) (lf 1728707)) (lf 16980484301) (lf 954875284275494988))) (node (node (node (lf 2617434119) (lf 9298122869240100470812) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125925) (lf 130852286480464) (lf 130303739125925) (lf 130303739125925)) (lf 53331750412361) (lf 3350935)) (node (node (lf 11745222795) (lf 8265006131814288850990) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 9932505108) (lf 1499191) (lf 1499191)) (lf 1008925627771322520) (lf 3539279)) (node (node (lf 7895918115861830975622) (lf 1008922871206674510) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 108864805060676) (lf 4094074925) (lf 4094074925)) (lf 16443547813) (lf 92369916117032)) (node (node (lf 1368103) (lf 85222218137622) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 891820483728162884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17248936173) (lf 92369177608216))) (node (node (node (lf 9740205152082650513412) (lf 116558836432926) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 101164197019656) (lf 25841409253391) (lf 25841409253391)) (lf 134704738771141) (lf 3424537)) (node (node (lf 29139004497941) (lf 105565196386356) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 738672805482364950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 630813) (lf 3342697)) (node (node (lf 119307280507017) (lf 85221278351368) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309039) (lf 7305658340891777351716) (lf 4228309039) (lf 4228309039)) (lf 16040911015) (lf 819750800632234030)) (node (node (lf 31339370061863) (lf 747687708499165220) (lf 31339370061863) (lf 31339370061863)) (node (lf 57730333745223) (lf 9445840970003470270552) (lf 57730333745223) (lf 57730333745223)) (lf 68727329169461) (lf 918817892102406168))))))
set_option maxRecDepth 524288 in
private def p17807 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6f40f64437877a10da0cfc193033d06960c981a483bb06ec0ee41db8376076a0ebc1bb03ad07660dd81d887a30ee41e843d787720f5a1f5c3bb07d50ac60e082b0877f0efc23941d5837607520d8c195036106be0ca81ae87a70ee41e942fb80e60bea254c5810951316e1c88c5a98770ee461d4cc780ba018c5624cbd827e008a616c0dd004509be2058cbc83cb15a40dc8c2d03c909ae135834304dd331620d8c32876b00dc1da4cc38afa30ca37fc565185a1bfa24fc49f07b931062ac8c4098230e346084cc180d20894310469f8d7e1a7a65fc435089532f601b8c6318420ed2616cc710b1d0bee0de82fb185932262a18c88993306f417a858303d918860de8620876b0ed42a18c98996f0edc65b4cbb8b060bd461b4cb980ee309a1e3c3b5078d1b760de86dc996f12541ef4ca18372328236ec2f30db919f62b4867c995b01c46144c7d8a86158c2c646218b06188238bc3c909b51c1e3378c7d0b191c0e63e866e8cf331cc03d44a9877601d425483ea87d3017c1f444bf897e202a2e6c2790ae206e41db84570b421c0c383870b0d7e1b5c34d867907c2079c09d80da8b43115c2d085cc8e231c2c381469783721a5a210c55308411bbe32986eb8a061452210c48108411aee38b86bb06791b4e1c58655075d19f60dc82011959132636987110dd6132209ec0f308f204f4264867d0d7e1bba65ac575186d0f561dc83d48d5b0f7406c86770dad1a5e0f182a10d5a1a5a659c579044e020e212808299630bdc0b14c418772011c62042c386620cbc1c782c705860d4a295c52b0a5a008a620c44507a5110e22184ec83e317d41a94085837a07c2041c5530b3d000604180010109188617a81f08c3b05ec62044218772108228dc6210a361872210c04b084132be1cd82a0884310841ea4cad84f2078a655c27101cd32a61db856f09260f7a653c397194b142c0d946f18de21a7a24fc6c90da9127624f849d09d9328e2c78c6b0de9328613d81e2993f0ed42a58477078d327623484ae993717c42ae853a993311e41e34c978aba11fc63646ff85ce19ea378c6bf0dfe162a336c6f10cd905fe0bf806701410c0e2c0806b07d50c061808347060532562a8859e806b06dc01a467b837219ea172c1b905ca081c0f28c710b21324e34d86778e1619da34ec00d0012057233dc56900be07921f2c3bb07c90fa60dc80f302d60b8c0f2813d0d3a1c1433d42dd80e20fa216cc2dd06820b6236ec0770db932460a48509095d323e08b848a91770d741ab8359117505961c8864482c30584570817316a505860b8817715c500560b2801502c132361898618951329dc54482bd14f1322e0dd804503a918663f7831911fd144e07a812689a3134428946138c32148430947098cae1452351c7090d4532262b3858e990f08f41434c858ac20772641c5f10c2132061c682fc98ff03d40af4c7d8d7e1bfa0e2c1b7006209540e24c7b82460b5a60ac195182a13b20f9c1bd0b0607ca35bc70f0d6d068e0c981a288d711ac2fd4c79837e0904011432186420c9c0934c778ae20f761db83dc98eb06f42bf853a98e71aac333468f8d1e1c4c33446f98df21abe38586ae98e31aac37a46ad8e221ab2637cc6b0dc131b61dc842300820f521e2c3b5078931ae38886d2968b2d146358b3303ee2c82635c20f04062c4a5a2cb15168a07f45964c6989d61122633c1b7038931961da8543080e0f1205cc0b90ce61a422f9c5f309d900d615b8545006a071a631c5430816163a630c60b0c6d317e28583970c8d051e1c7814698bb0f242244c5b8a0e18b43224c59870204d40d54c578706035c0d64c4586f6311262ac6070c0214ea0d9c195036519761c586468cb7126c3308686826318dc31c85f10aae14ea095c12b001a04c21d9c1bb007e157c166822903b50ec61d9833f0761001e003865d0cb5314e2d3843687db01d41f6467f8e1e19fa1f6c3bb095216041f64c51872a1922627c545038931361c886428907120c26d4c4b8be20bdc3174c49855e0d4a623c2a705fd31161ae83a09887006c0af4c4181ea058a61fc3b9037601340114c3d987a163a380c7110e0126e64dc84ec987b30e437b4c3b8ac201341e946cf8de21b3a61cc7130d1d30de2f8862e986b0acc19546958aee30ca32fc65f0d2902c60cc80b08ddb1c1437643e787760f9a619c3bb07d130c63318688985f07cc2bf85830c9130b62c181f0985706f40f9412181ea0572087c121021e008a08dc10b0236008a614c3bb07d9309e1dd858507d91bce1b283ae8ce71c2c33946e986ce0eba364c7130d911b762c281f08cc7198c36e46a18e2a1a82373c6f30dd1198633086e6983f064c60f4c258d9e1bc43494c238b1e308636487130ded307e1b981a2983b08fc1474c1b837e07041a94c19847e09b2606c37918191a0638a8680982f07241b48266982b03e40d946b18e2a1ac2609c3bd077e13b2608c2a7047e0da41a94c0f86d604541d14c0d854a0bb248dc11d0321051e0ca814703651aae38886968ccb199435546a78e121a9a481c91b0612240a352c7170d49302e07a8022836b06540da4c098d821a0e38b86828d171bcc345432186420d841d54c0786d209a20d0c193022e0682602c52f0a4e0e960ca81b30292051c31743a383260682199c3a506660e8a601c37d0355300618883790745) (ReplayFast.packedGroup 6 0x36a137c6bd07d10166589805f0b22017c02c83ef0aa6107429e40598606017c1f78b1d0a7a01ac20d8b4509662c8402c826e834f069c60681e686072c2c02f83ef162a0c0c59045a1813a017a2c8c41f163514f65bf853c8aa72e345d3854b84060c0a29ecb8b06062e8a265cb29196a2c9a263c6bd08c5127e1c8835288ef0d0c0d14465859e121a210c57d1851079602d8c4e80b301642b48303171a2e242a18c630dfe079437a86fb172a0b7c35586ed0b02078c61b828117262e4423b863d172e14442658139098d0f9e29e8cae84df0c0c5c6826f17110c0e1818cae84df15a402d854318c609bc0f286f505be1aac6578aff0c3a2bb2181c6ab0b210aee2b383dd0a86328a0c2c39702ff142c0da405f95760aec03481850b9e2c740bf818500be0aec1f380690e260c0c58d43e98066333a1f3c0690e260f9c05080410076127a1f3c0690e262c1402e845303ea2c1a15dcabb057606140bf805f15ea0c0e58e845306061fea1f0c54b078d0aee15d870f16350c0e49e8139026e246447a887485772aec58e817f00be0f9c181818507c22d1415d88f505c90f861f3805f163a2e6c0fa8cca86072c142298b0285cb1f74454813710c90aee3ee88a90272227a0b5c27903c5017e0c28b1d0b42017c56280690e262b243888041044e028202fc17f0b422ae45bd8185163a017c172870f15962b242b885530e0210e40b582e309ba020c569850d0ae6125c56783e118de11920b5c17f0b422ae458e818516f60b943878ac908422adc64b8ad1159615c40fa822f158e0b640b582bb07d20f6c3f542e58e222b34172806b060615a40208c9715a6028456882e703ea1504378867a8b4306142d085cd00d2173e1138ba5014117362d08069163a1c4c64945a1830a168466683e716f605fc58e84dd0a1a24042e78b1301da2c745808b15010631042b98b230b9a2c92380c0410aa60f4a2e7c453155a2bf40208553010615c41e9857308722c2423282810dc21c042e7490187ce2c6a2d0cccd045e2c5c1f385a119990b8e2ba859e830b2aec56c8189030a0f9c1718b1d1966026c58d8453199215e464a82d915b62c9c48082bb162d332658e8453162e2c4c6688cca9967062458e8b1b08a6026c58b88a7191a2c8264dc389035d2c1e64d8b06991b086458a4ad995760f9c171817f15b12c0e57e805b160a2c1c57f820319912b6656c8b1c91eb0e3c0d7459399aa2c6a180c2a901f50b8e58e8b0315762c741f382e3030a3232171c3e702fe2c745bd8189192e0b646668cb30b262c6c56d8b1716262c9c22982e3057623d418085750136020a2c9c2d9160a164c2298908973b0ab407d4b7b87ce334a585cb7b173a2df41018b8696070f9c580cb1b07e22c62556cb0507e22c0a24fcaad160e2c14581856708a60174019849f199d2b6657a8b1b163e114c24a893c8d7b1af4365459395b22c0415d8b0a8b231bd428cc5930a321642017c0f3005e028c0034cd5963e125457a43e780d60f9a387c06b0e1d334e6468b1c999b2c74666806b192531c621a80b09843281c276417f82fe2e9601d80ec973f0f1428c83dc95932b2c1f88ac896ff2e8c5bf820317152e6e2298b1a8a7f308438a453d98e21c520bfc06702fe14f429f822f162d14f6033817f0a7a14fe66a80a08a7b019c58e817f07ce334c076853d0a7e08945638453173514fe0fa83e7163a14fc2298aba97331c542a180370dee1b241e3453f97462b2c5bf8b8b0ad232bc35586f50b1a1c5429f8b9f18822e9229ec06707ce07d466b8225158e2e745cd805d0ace0f7436b8c6b0d7a1bd4231858d0e2a10e429e83d31731335e0fa83e7199533560be8b1699a7019c666cccd163932be02d82790ad2078a38ac5430b191c4656683fb15950b965668407159105fe0338b1d07ce0b94669817f0b43089c0fa8b1d15762c6c58a80ed1626017422982790ae21c540f183f10d362c64357871118822c8c2d08caf164a17845954cd3963a0b9403383e7163e2aec6468b1b08a624f42498b290e2a229c17d8b1319a307fc58a471583ea089c66542e580ce0f9c172817f0e2a2c7c55d8b1b1642114c49e88a70926081c59482fb1625333e21e8c6485cb333c03383e715762c6c22982e4999f019c666c3e71925332e55d8b1b16262c5402e8cc98ae209e45c0cb8118a50b9617281f515762c8458d805d1937159c1ee8c6b0dea1642172c06709521c4c55d8b2116262ca402d82e499272c841fd8b1a991b2c7c1fc8b1a990b02ec0114c4f98ee15c413c8b80974314140da4acf88a611445674b8f81b2324c0f147158e2a2e841fd8ba697031b6c34f81e296f72dec5c781ff17012dee103821916f530be2bf81ee981b0b7c00a471588220fe45d147138b0a0faa387c57707d504f60b6813c8e1b019461945cd80b61732172c56905c916862b585a08cfb06f4617405180a219f2385c3b919351c161cc8c8c836f06dc62741c7836e071a35fc3091819079e0dc81e687bf0edc1ef41e38372078a1f0c3b707c10ed620583b48cdf1afc33746b38e1e1aca19ec71506791b96382870c8d7b1c2c37246718e2619c219ec6bd067931de2b8806308a60f72181c3bb06050b761dd82dc8a9306ec64241c58a920712629c06318ed11ce1de8c52806b084c01a40fb832e03ea124c1bf049107be0de81ee83db)) (q (ReplayFast.packedGroup 6 0x1dcc4bd876e8eeb1dd43b8876d12f7116c4f943c1832e06641e08023013e1d4a1e0c09f0ea102061a2835104da02040cb8199077230fc01183c10daa1d4404f87510a6614b429b81970332327a36ac68d084a1b540fb820d12f91b564ff820112f51a36346820f040627fa346ca0903ee286a1e0c199032e0ee4011852509d61b520b5c34506a209b404084eb032e06644cf8a1d02d6008c0dd85251416093c0fb87510782292c34686d588960f4a346c5330a5a14dc0cb8199013e327a20cc41b083208d21e0c34506a209b40dd8a0b133e093c27583c1089a32843b84223813e08d20b5c34506a209b40408a1d133e06640ca83b90776292c52a80330ae2018c1118a0b049e15340fb8c6702d61a32111ca1d0776295403185710772292c0198523033206540ec81f5044629ac116898507ee01fc333816b8d5605ac0f18cab136d088e0fa8a1d077629541dc8a4b00660fd42a182230d9e1b32111c5710dfa173452e408189d6065c0cc81bd00460ee41dd8523089a02044cf8a4b14aa00cc6518a0b03b207d41108223130a29ac20780570ace150c36a4ca38772292c1278773194310f452e421f80ae01fa040c4eb0772113404084eb077211341288773043e265421d8998843f0ee410f458b98721bdc2c540818a460eec1dc808104a61dcc10fc441087e2912040c197032626544cb898d0a8e07640fa821f0442088c4c98977133a00b420780570ace163437b86fd0d9219b41e3808108ea059c0b8812913113186128898c89930db46304493892613246544c9f8b3a08d40dd8023039e14ea64ac5b50b7614ea243c5590aae121a649c5a709d932360df81bd051931fe0a88157004531de23484cd0911318e2dc85b30a75313e30186090a7505661c7850902b206ca61ec5290a3e1852618c509029206c2617c509029206ca616c38f02aa06ba5cdc4cf1735309e2e485e6984702240774c1186e618da12dc3590532096a606c09b01e1302e2978616974f157c0ee4295863e07ac1184291852a0d241484ba5822e067a592c36b1649096e11e825a974717645ca4b9f804614cc21b4b9b822e12225cac3950c8d045608a8b889723032460f4b8d8a061c225c4c37307452e06064819e83db160c0f64b7f8c960ec21d6c36106460eb25bdc09b01d52ca6283865c964b04540d24665850e199422c4b2186c20e1a345c68b050d2c7e2ad81d68d6b0cf435a82e88d171a2c3544b1b8cb20ec258cc55f0ab618ea584c3730c712c1e1b981a0960b16f42db853a960702440784b0186de031c0d281070226021c04d8c7915712bf60618afc95ff08fc1ca829295fb02f40114af5839208c2576c4e308952b6621a844b08922b4e2ac83d495a3032c07846538ca6145a566c6b70d0d2b2e2ae83d2959315fc0f64ac78bb20e541478ac580de0a4a383c36f0e0d2aee23680fa9573031c0d2826d04ce044c2ad81da956f031c60f4aad818e069249ec08701cd246603780229203170431c471181da03c4133806504521c4247ac5c3019609b2454cc3108b122962828146913f16041f2487581ae11623fdc2db069a09a23f5c12307450e1e1c383ae8fbb11f427646df864e0ec2332c6650dbd1c4601f80a08e1f10dc2764707818e068a2aac55503ad0ade2a682b68dff155401f81d88d1f082c15b403782e200dc34780008df701b460546d98db20d4a37cc5690a8a1632378c07119850f8623d83e0857701bc15d458f8ad2163a34fc0490d3d17d62fa82b08ddb01cc179808488e7151415b40a9815211ca372c567080600ac370c5450da91b662d482488dab1c1c03f46cd878e13dc1e245618446158235ec56d19411a7e11585550cf70b2c0ed461f8a9a0f122f7c4330b59173e03f8c7303c517361fd858c8b4b10f445245a198460f1215bc031049e319a01bc037056e071a28cc29f0df214622c9c36918311646065844e8b13050c07d456f8aaa076202dc05b04f215a434b45618af2155404281ef03b630440ec45538ac2076a29fc56103b114f601f81d48a37151461e44cb86d60e8a1f3c56907cd12162b4820903c50c0e2b8806304f611445c042e78afe30aa07ac0f5185a31fa15dc28b185d098629f83e8848f018465b41e78bde327c30f86e50d99000e0018aba82df09842d280a681b700cc21e84630dc61b843648c6b173d017e157846a80bb091c29d400381b6017458e84530006017c0b781e719820fbc58f8b29084e108c2b78b2116320f742a18c6b0dea16220f3c16f01b6017458e845300be0fbc58b8b1f084e108c5908b19191a0aea0f2c48507ad05be06d83d9000601a402f83ef096607940f382e7078210a42bc808505be05bc6608303165105be02f800301b60f640f281e709660b9c1e08429162e01a42bc808505be12cc1ec83ef06062ca417d859315ea05bc04e88108607017465484930db21b9428d42e783ca017c58c84251641079e1138b2083cb036c58e845300be0fbc0f2800319822ca4249896283cb114c02e856707ba31ac37a8b150a32086458b41a78b52029e053824881b72c6c0018069184d01661c483ae80072aec5898b1d00b2168402f83ef034e109c2128b1516322c7c02e8c770db61a7c2b8827903ce0b7c22986d70cee036c06c80030daa1b2464f8af505ce132a0d3c05f07de016458e8b1503ca080c59040db834e) (ReplayFast.packedGroup 6 0xc0c0cb819907b209bc4c6899d01b6083c3b088a7012a008a137c24f087a2824506826f137102d6078801113d6089c05a824b0dfe0af21e0c999049e2c72181c78b132902d61a8834b002215e4078822703de0a4c0de86f5016a00164f9898b13e227ec4f78451087a00120b5c9e7041627b205ac41f0e19004605a801102d50af615e898a802302d400880f1060627c420d86f0860727ac07889f30ea60d141a8826700221af427584490dc6262c4f789f7080e0c0a0f1c4eb09ca13a44cb824f184102d6008834506a21d4c13389f301e227ac04083c1016a08b42ee868d03c600c4127845b08e61a4434986730d9e118c1f4897a88c715640208463013e0f4c21c8441135e01042268cc488b726d413c8a1a83c727fc13c89a6816b27ac1e0834b06a20a3400883450ea6099c078819303c614b43b4873d049e02d45038785198a31a20f1c9f313d60f041a58351051a00441a2875304ce03c40cb81990dea116c37183ef0046078c34686ad049e28142038a088d5b024c44541e389d6139427481e30d2a1ab237ac19703320ee4020802288b727ac1e0834b06a20a3400883450ea6099c07884eb032e1394274819908921b8c011845b0d1a1bd420f86ad8d5a285237ac68d09d613942748695136e1ab60fb8c2088b70254049889087830d2c1a8828d00221d4c4f980f113d6265c4c78987131a07dc13c83bb032e06640f1844d004630cc04f875483c713ac0208449012a024c44a889108b6224a008c75313e603c44f58351032e0d2c0cc801107820a340f1898f130e26340fb845304f222543c485a58126008a0f1c34b06a20f0414684eb00220d143a9826713e603c44f5808103c61bd422485a5087a1d44356824f012a2302356c9ff198e269c2b88453014609e43564751832e066401187710eba1eea37ac34b06a20a340f181970332010401186f5045a17743468751013e1db43ae87b08edf114c4d247518ea21d7c3aec24f08a6269a37ac783013e1b543aa41e3832e06641f885a50082008c0f185dd045a1da43c4824f159d169650289ad1426093c229827911650f06008834506a21d4c13389f301e227ac04084eb131605ac35e83c108920c0c1fd83f114910c0e3468303012a024c2d289ee86071a340cb81990606008a1e0c68d032e0664020802303c60c0e18189e7049e0f02181c76d057b093c4f341e3868a0d3c1f783fb07f22b4c5048a6708fe12041278a6f139e0b6c15e876a82d70d441a5898080230d141a8875304ce27cc4f5808109ca0d2c1dc80110eba26544c7898d02d60fc4031857100720c0c4d085dd0bbe267438a86f70dea1b2461c86ab18d631940db81e318a60a6422e83af0a2a1eaa3aec787068a0d443a98267010213ac1dc8449002227cc07889eb0696087c14785dd0d1a1dbc3ae878b849e28123aec43d07e21ebc04f875c8f0f0d443a9808109d60ee422489f313d60d2c14687bf0f0e08b42ee868d0f16286c509856707f609823c5c57104f226b41f889b5040609823c3c7870f1610f422989ac8f7f263c4c3845304f21e2a3a9c9f30332065c61f84eb089206ec078803f00461b8c4f5898b0332065c0dd803f004630fc4f784e9087a0fc43d7809f0eba27a410181ff13ee27b4213869f091227d44de84790f7d1b8e1dd89f088c7065c0cc87510ea6008a1cdc5df053e0a84532824b049e0e6c58e8a3d007e08a42b740db938a265a05bc4e5069617742f18646800b0fc4019846301b61b8c0028671016d271622889a0937311442314177939a05dc4e246bd8bba020233cc0550cf21af24dbca17142627fc21e824f1181085e10b8a3e930715d43244981851e087a249c479092525fe4c0840f12fd26064c184071301267e5348c7d148d1b9652186e5140925de29785c88dcb015c372477580fe015c4f84473841e11ca250c4a119751cbe0cb8193009204a2396c1fd140119ee259819709d2066451384651386122423c816d0e5e1cb40114465832e064c274812908ca049a251c197032a128c0af454780ae01540298a2914221b744ec452b83ea087410a8a250cf62802226c197033214aa040c9eb010227e203dc05302d201ea220c0a3016d02061a2835104da02044c289790a8e01044f784eb0082113412984408a8f13ac4bb8041007e11342a38774930b01e40784441888223223bac77511910a2e0cc81950516039a179c2f30d3905c60cb819502ce05c40b48a0313aa0bcc0ae497f882a29122a3c54718c2267a2a3c24f04a6282a116c22d04fa09e450f422d89d6139427489a904f626e210fc199032a039a040c34506a209b427580811462264410f844b140209543b8843f1455087e4c88a31068a0d4413684eb032e06640dd8c3f0ade008c2268a2703ea0eec2208547006628a411687af078a027c368897f0cde087a116c3f507ee28bc116897e92f7284c13c89ac8adf065c0cc897a82d707d44c781f7040626342b7899c810305ac1a2835104da13ac0cb819901020944129898d037630fc011844d132a0eec291899703b21dd44cc83f10f5e027c2ce842c8b9f06640ca80e704e2173a4becc7300fd02060b5834506a209b42758081089a1dd43b8497b83b206ec29180228ee70df41cf4771832e06643b8877300451dd63ba843f087626523bac999088229123b7c19703320f043ba80230eee))) (q (q (ReplayFast.packedGroup 6 0x284a003ca1704f226c2001c9f903ea02dc0018033004e0044002807703ea02dc001802700220014040803300de01cc1a884e5069613a403e821b14a627844da808f000e01841498a6d096229c413e8454811f294c2298a5a80fb02dc001803303ea009c008800500de01cc51489ab011e114c5154027804e28bc10a8a00804f086c1068a088007000c4bc40078b4602dc0fa834f09d200cc2bf80810dda023c10d820d14a626d44f08a09076e015c2ad8011000a267400c8009004e028c63a81db03b20b2c166824b139e17ec0b480f3193209c406c86750cee19c400386d70cd6110428e83c100fa10e452483ef1875023e05b808103ea089c4ec8a29145e151c10a856714020f742ad80110db600144c8866f0012009c03e852b02d2270a040c081043a086c5124081842e28ba008c045002101861a8834b19322b1431040118ab609940ec4003802227a4034800303ea27ac002822d02d5004600189ed03fe27aa001c1f509ca13a40018167030606240be808f010206f431086f5095e086404b87130022274c4f889f5137a27bc4fe80610925025e0de86f502fa06240c1819703320fbc04b844d004602141dd82df13a627c44de806113de27d424a813c8433153c2bc809d0b3d028607480048103000c0fa8081013a0282047c00303ea023c03480810143153c2ee82e306961394324400383ea0d441a584e900060284032806900d6019c14689d713b2268c4ee820303ee09e44f089d50bba1bfc34f83b313c6102c4dd89e5091a115c4ed847b11d5028600181f5032e0654002803b0142113411683d913a6057c0ae82f704310f660fa841b0dda27544ec820f13c108b613283d884331394274841f084e12aa001c00302db002401d800480070fa409981f5068a0d2c1a78219045a0194034806b0836153c21e8003084e0b8c18285e3075e0cba001c13309ca13a4256846502da07dc001443d8bba153c035806900ca116c04582e2845b08641f4813303ea139427480a1000a03a4116841b083e109c256846502da000c0fb867b145908b6226813303ea0d440cb84e5069613a40cc81bd0c4207bc0118293077612c400189eb041e17744fb421987d207d410c80a10dea06f421e42198ab204cc0fa835109ca0d2c274806500d201ac146843d0836177417184b10006116c0fb822d142e26a450a8a230432115222dc4e5026613a4258834b06a20a3451589ab145228445198a3504320a0422ac49711d9106e346841a887b109436a841b945e1cb450843e983ea156c1f481d8881710942e1870087d30994002808b06a20d14388416d89d212242728133095a286450a8a131382125423c816d100d0f061fb83dc8737065c0cc81bd00ee008a181c2810ada11545c742bd83f610542b486e08577113461942b788a627c210fc071043d09be62b826198120e7a113ca2f080628a2112c34b09ca191a110c8a71122035c432421988aa114c52b412f8d860e7206dc6a30d8902662298894810327ac4fb820313d100ce0198a110436286a019c201041228ba008c03300220fd42058a508067290c52483ff148d004652983f314cd00160408005006600442ee8a5a802303c400881bd0dea00cc52280050afe27ac040819709ca13a40cc85870132036c2ad803f03b6008c1dd8a4f07ea04bc10c8a3d0c421bb41d982cb14c6277c2588a611396123424b847b12d104be1dd81970326065439c87470eb60274214871d025e1d8c266815f0eca04dc4ef412f88ea040439789ca81b700cc4cc89eb0022001404c857f03de09c40788081163a083c23986910d5e0e6a04cc0f1002206f437a8033148a150c4cc89eb032e06640fa8225044228f458e868f18721bdc04980230776293c1fa8c88806703c400881bd0dea27ac0cb8199131602640fa8227044200cc1dd85a48067036c5248a0914a610f4019824f0a9a319c1f88c250789036e27584e509d202d406d83e904c21b442b3865f08e6308206dca43140a159c28d8472816b0fec2038a428133004400282bb01d900160788011037a1bd44f58197032602d400281f5044a088406d8099131a26744d08995132600e42a2840718fa1bdc3648c39078e071c01a84750566262401e812e813327ac0788011037a1bd405a800503ea088406d834506a2099c275844901320adc15e830303c6101c13742bd89d627ac0788011037a1bd422480b5000a0d141a8822104ce07d406d808101260f0215bca53141229b45248451049e10f44624099837a065c0cc83bb0b0a008c04c8c3281b726645228a5f14b62c7415b85630a86162a002c9f313d603c400880b5057a06f437a81970332036c01f80230776001206dc9eb01e2004405a82bd09d606f437a844901020d441a282670782036c2c280951865036e275844901b62314446841b087a2634107899c883729241078a0481b7036c20d843d012a23041f8840714a5106e521845114990f060cb819900461dc429185310b921ddc2f5845d0cae1de215ec24b07b20af41e043d9807e15ba15ec1bd0dea0c0c15e8407133a093c50442bd837a1bd4181819709ca13a40cc82bd03c60eec2c28023004a00f41ec824f141228342b182610432280c36e8621185230cc20e84ae87b3064c4c6899d134226242a6820f0ac62e6463e84790dee266c61c841d038e041440d42bd8dea) (ReplayFast.packedGroup 6 0x6e6312853a836f0df40d6419986d61faa0c4c13b035505de18c833282e7174c2eb853a82e3023c580416d840219e20b5c3bd173d016e101805a811b023414a416988d22e6a0b2c0e3184504f601c861e81e70d940d0402d8ab600b2013c55d004d0366026853e816f109438040b5809a1522051c389185d02861d181a3014a043a04cc1e91901025e2818164811f031c59240818caa197203fc0c9174901f609a8c0280f7196c0d5407986d6068203bc137035501ae32c86e880c312d424d40578a160e5c3224053851e0a4c052891880a3171c31c404f872a176432140378c8a19041bb85cb115206b201ac1c9047100ce1cb81ae805f0cec1bc839d05c20a0a016c04504ca0772014c2f106720bba013c04b03c9001e03680e6800300040038978804b0c9c1184007800e0194050400786960d444fc8025004e00b4034828d011201ac001800714a228b44d98a1904f2026452c400793f20094013802d00d20224033806b09ca13a401284ad06960d4414683ef000627e40148c41005e293c00389df092a225a017c04f000627e41fc8411135e265c50a8a53014617741818a56805b0fbc0b68005089a3104619802993de27d41f989f0804f05b40128003032e06640138029134a27cc016802307760adc01a402d93d626941a581bd191a1e0c13c89e8805305b40cb8199013e00a401183bb005900a61a581bd191a1d544f489a504f227aa013c35109ca0d2c274819500d6022c03480670112021c14684ad11220b944ec89d704f2268a012c029004a01ac20e816d057500960008979004a009c4fc816d005e0014620803313e227cc01a84530142269201ac19703321ec43d98022806702d452783f5148900be0b68025004e000c4fc8351068a0d2c1a7819500d201941468035005e285452789af195e09e434d80330d5e02d414f8559192e31b4620824b03c612040ec81dd04520b5a017c065134a000c0138025006a0d2c034835100ca0a34033804f032a00cc1db800313f20fd41fd8a45142e277c2ac8c6d188206e4657848113321a6401789ca806b0d2c034835100ca0a340ca8a29145626ac1fd803381120882012c02513ed009e000897900660fbc0128003084600d40138a531452285452180e907ce26ba01ac08b0009009e0018351032e0d2c0cc803b013e03a4045828d004e001c3b7875f0ec2008a003c007145500ce0018197033206f40148069000a00ec011809f014200b63b089f30ede27c2014c00112f1009e0cb81990eaa1d5c01140018002009605b89f8800301e44fc898500020fbc620897f13ed00064fb898513f2064c0cc8001004e0094016802b0102023a013c001006626140138029006a0eec1cd8047148900a6001804f00ee00a2013c0010066000c0138037009e00a60388a2b0052285a01bc027000200d650b80551456000c2b485cf005326c44be8050804f000c01983bb0736261402180450a86014c03b800100f2009c14580ee804f31f452f400180662614001802900ae00240238043008a009c4f5807d051600d42a1805318fa1c5450689d10aca00dc53a8a4105ea07cc13880610d961b44357866f0cbe0a8400081c70732059c61a406198fa0f841da8a730942267a029c009032a1bdc37e86c9187219b41e3807f0002014c0b3806113760bcc251817680c301840b84035832a28144e38545149a158c2c686f70dfa30e43368035000201ec51c816705e6276a03ec07901dd018608181c6804f261402b8043001200a40198003004e01fc000805500a6059c4e089d7094605cc50c4027930a015c0228043008e003c0148033000619b437e8061004e015415e40278cda1bf433486c90776000c4fc8a13004e27042d1857d07c21c5451085650aae288c2f8853a80c328144ff85430b1d015e01480330776261400189f9032e06641cd80570872111403e809700fe19a433386c90d5603646328a05142606ec028802300e2018204bc1970332013c02a8023037627fa03ec9850052015c01983bb0736000c03e89f9088a10e400186690cda1b2437e8c650df2284a02bc03307760e6c01489850006064c0cc80d30496015c0db86930cda01f603f805513d1015e4fc81990326034c13283bb0736000c50089ff00aa15a403f86670cda1aac37e8051090a1c5404b402980660eec4c28079000627e40c98199004a00b4015802900fa0e6c02b844501a6092c13289ff0a96146404bc06104e2087a02bca05138e156c008826503ba0b2c11b4033930a01e44fc8033004a00b4015802900ae11144f74057832606640698265140a26fc2ac8c4107ae12042174033812e03cc00189f9149e015c03f86690d9204f421c8033010104f6001805700fe19a461c89f903260664069824b04ca06dc58e409781e6000c04b86690ee9025e3648c39027a025c4f7413d80f2000c4fc84eb0326139427481990ab2111462083d701a610bc23f824b04ca06dc6108a0f00ae159c2a0807f0e061732079c0450086011c001819501e619a403f800100ae01540298167148627245038a1513ba150c01b82f3147503ce00186e50d92025a06cc439088a28ac6328a2680fb064c0cc807c812f150c366408f81a6099458e4081888a2912030c193033226b403089a680fb0094016802b144e2804030c44504ca034a019c5430789009e50d8a1f18fa)) (q (ReplayFast.packedGroup 6 0x146c33a8c110a1a2e242418afb0f9604dc39a451b981e068428d43b98cf20ee433f4293872a0a4a346c09d01dd1a2e2df8b088cff13cc27887c48cfb2eb45ec81f7177d19ee1c8850b0366015c17b83b08cf313d43a245918b86164233bcc5701ae117445446758e6a12ec3e5467386e2170431a467186e22402337c1c3053a2e1a1dec5ff15d508a614c823d01ae08a21dcc3bd07720324224466d8192071a149c5d90525146607385188cd71964264466986e60692333c397185d197e1fb8a868cb72e4c5c1820115190e260c98c12840b08141c443ad87160eb232bc3630da5187e1c981b48bdf040457145db872e19542e9c361075d0e1e1b283868b9f173c5b88b6b07f62d9a2e7c5cf16da0ffc5b245cf88220fe45b443c780720f1a2c6c4810b1915fe48189268ae715cc2bf823482f304d462c830d02f11736064844e8b8f07e45db4389962e2cbc0fd8a7e852b0e2414a45c58b7e193c31945a586ce19641a54453872a190a0eac0d7115102160ea81d70012147c04243b386e60eca178c10b05e10d461a880010b5e0d14136402b80562c72029c45300a5163e1b78ab881eb01b407a44bf898a12fa2bcc1090af1163623f82d6888b0df403b41e5888a0792245c4e7091509a60dd82688b17135421741c786d6071a2b6c27b0ad909a60df82688b1313c427789288b0f13c427788e28b0b16bc000457988e215e22b6c56d0d2d15f627984ef12651486290897685ab0dac17a82d705aa06ec15e45678376159a062c0c5004515e6154858888d713cc27a84f110a10d1e1a3846a8a47148c25d84c5128515be2ac85e6895307641cb84a9036504463028110842b0da410a456989e613d4277885a8acf06f4118456397d62fd42018aa28abf0da43fd41e58ab207922adc35b06b20d74415449f854e127a2a9c51d102212d4405454b869a0d0c16d452b8a5624d22a4c4c1098a25022a3c1f91629151627984f110f5150627984f112b914fe27984f1125914d61b58193045b306c116835284fb09f413c8b368a6303240d142eb86f20baa297c4f309e213bc4a9452b896a24c2291c81109721ff228ec4bb098225a20f1c01303c5146e29a85230c29146604d80ee8703036458f8c8b089d0a2e62a863684970a2c12542b587020ad2289c3d3091d118e07b83528517118c14544eb80360ab436c44e9872e064c1b98c1b0765033606681130349139617b832a81ef0be407b44b78a0e191a0edcc1303b613b2158c507172903de07b82b08943242c3f684b712190ac62fc82b089130a941c08488819f044c067431d863a0ec214ac50905290fa61898936861703fc25042e586160b92174c3570581033e067819e84e709cc17442b58d0e1adc15a43c1847a0d7c19e42b5854a0c341f442a38a3e156c03442598d420cf415a825885071a14344833d0d4e0a8c1e0828280b30d9402c405186e20142266c30903e5130e0e5826a896303fc0938ade8947072c2e2826a88e7211c3fb847301fe2be42518ae0893724dc24d892289471a7428944a18206215a19dc1bb037a08ca0efc33b0546077a24dc309122112562ce85ec850b08cc142823687b30e441ec434f8caa0ec2144c289069d0a1601f8ba683bf0bfc0ef828489270de41cf418987020622026c04d0aa5122609d82ed159a06aa242c6b30d0d11ee2a8861088eb193c179447390e21fdc09a891486470c8c58d446586da182c31d43e187c2204a15bc2b7126d118e09c81351105116e29785270c5d115e26684690792122222acb950c86141c2c1862e88a706fc0de828e82ab05540a78022889b0d84369441d883a30421d9c19316120ecc2d18c5e87370dac08f839a88830d641d042a18c160a820bcc6870cfe05e221ec2d30abe0b5a03dc4b700f501a6119823900d230aa21cc5bf0c750f060ef82fe8223044416b4257847a095a09ec43b0279084e1098bb2841317441e04207840e29fc597820916a9108e2b98982883b0b3c5c443b380ae317c285857b07650f161e2893688372a645db81fb172d00ee1b481d100750a060d9806d036908765968abd05022d22108c34d04cd081610e8211040a2c4a10eca7b03f229e2103c21d040e0814543421d9666087453d403b8076099a205cac903da190a173c06905cd0fa609a82ec87cf03441dd43e1928a130c4b5417f8a160e5c0bf43d98c5a19221e2c813063222ba19bc33707390f062da85ee823b047416c43bb839209aa1dbc5db18a10ed62e1826a8767304c098439b839a0b4a1a7c5d101550d2e2df8638866706040d94303823a0aa417842f5838208b2179c5d918bd05160a28cbc85e304fc55d42ef899e11a464742e583c22cba171c8af061e248a170c50b028d0b2e4b884b712d50af6086811f00450aee30782d8856f248c188881285430dac63d429f86f60df4434429598fe06ca0bfc67d00de05fa02ec34d06860d4402e428b901e04ec3ec4265836630540b1424b8fe2248409b886e845b0aa4011422998ae0e0c345401180220b6a0dcc62b0371089e2168717085d08861ca862b0c4a017660d805d06a5087e1be837910dd086e1bd837911b908661558352842f148428f862e842b0d4c60d82430a7501ce039867c83ff098462c41f398120e720f2c04707ad078e00d816283b717dc29d40ab815609220ecc50b072e19220e3c1230349) (ReplayFast.packedGroup 6 0x22c200ccca500320612367c3710d9d1bd606583b48ddb14b40de853703761b8c04d831f046a142c31785e10c91099e1b182690b820d8c0df81bb04ce031c21446e9837e07041c583528dbb1dec36e826906e20dbc21446dd8ef617040df81bb088a10a236cc799062a1cca222c36f088919f61ac835b0e7512c639f8793001e007c2588726840719f439041fd89ae145a0fbc1bd040607dc5db81fd17ad07de0fb820f177908360de81bb090607dc1068a908b0b161400044cd86fa13340c442e986120a9417446cf8b8209a2365c64f0695185e0de81bf0c2d1b161b982b88cfb1d2409a877e8cb70b3c19543a987521d0a318c79b06fe1e0230bc3950d9d184639983110f390aee292800f003e14dc0dd81290575171e28087428b4314b429b88a50c5e015a130c31b04c110a63a185010fa1094e366825315650ebe0dd8b3b162e094419d8b5d0bc62d5a129c2530db22aba03ec07d0f390eae14c839c8573065415c43a989fe13ec1a587bc87271c641a584ff0e5501560de81bf072601521b0c4f50e810c86215822f08510ae61cb8c1a851b1b143e64201894a137202dc1d90bc2015a012c6dd0f221e6c18a8724800b06f40dd8b970b8e2f32000c38b001e06fc00b81c1003a00041b386d706a600142d280d28003149429b8001004a08043bd832106c20d941d483ab0c22016c146822f05721682146c5af0bd9016e14685af00b617b42968525045e167c0418427091d0eae012820106420ea400083270a4a16bc296809d0b3e17b2190c77b000206fc0e083530376279c12889ea851b003c00f8183024d08160de81bb0cf908063bd802507560d941b08001037a06fc0dd820504160ec42f0828f04021df414b8546840306ec0de820b03ea14b4292859f013a08043a1420580020d841b287670e861e643718201801e007c09381bb06421cca012c001040a0ebc1d8836506c20094100828c8b43007c007812703761cdc3ac871b064303fc2d0428d8a4a06f429b81bb0c220a343b34201837a06ec3bd86170ece106c1288a8f04022e12012c525001e007c29b81bb004a0c8430886310ef62d341288b2a8c6306ec30b8aeb0d962d2c1288b268c2f18c43e845a195be094456d43af875e081600081bf038208141a981bb13ce27ac2b3c2510ef508161d48567037606f4102405b8fa2016c3cc45678752159c3b3428d8cb6185c5da81fb152d0156072828c8003000402a8c1a840706f40dd820288f7101c2d0405586c211ec02a46e5952a07ec5d7456d862e1cca23dc799037606f45a281bf0ef6070c5918b150bba0a5c147878c857306f40dd8b39169607dc593405b8bfe1f2202ac0550ece0d941b082b900b61d0a15cc1bd037e14dc0dd833b07621b9423d85e301d22d1c5ab8b23166a2ddc1468ac3057209e43be405b86ca0d841cc800f003e08bc19383210f321dec0de81bb0e6603fc56f8add15b62b941278aab00b603a455a405586ca0d8429281bd001e007c29b81bb0ece08c411a8025064218443a183990e661e640de81bb151203fc56f8add15ce01542ee856d15d100960de81bb00491b961d885e30a6e06ec5598b5716461b3423d876b05722dda2c2c1bf03820d8c134858506a517be26085ee8c2f08340fb8a92877b003c00f812d0a4a14dc30b87290f721e543da810307791b8e04d85668dc30de41bd877e8dbb1b7418683090e4d1b7639183110f251b6e27a87968db3094455846d783260dcc60d46d58b9e1eda368c39118351b2e3b5871f01fe1cea2a3c5470d951b3e2ec828e8d9b094c591824f168d094e12a825316291b2e0de81bb162e2cbc0fb8b3a8a8f06f40dd854716591b263d686c58c9a1f42244c309091116b62d986c50c8e138c31c83430b591b1619f86388d7b06e462646b38c521a7a357c5d90c9115de2bb8cac84c307a462341ab84c206aa355c01300121aaa356cc0918ad1aae282814501c206c223cc4790c89006606e80188d4718a4311853a8d3f141c32045a38a0a2e8400c81b283ab075462b407b826e01ea021c0a5008600622a6c1b5067e068a23cc57b0c72168c09843c786622cea168c54d08f20f1a131c04504c60b445d3455d893e18ba0f2c04703ca0f5c2ae863a8033006437d429580320a5216ac01905a9085600c821485eb006417a422d803208b229ac0190a690a2e00c828a857b006415e4155803205520a2c0190289017600c805c837300640dc422180320882050c0190141014e00c80528d3b00645824173803205ca34dc01918fd046e00c811a8d330064631469780323252349c019189d043e00c810e8d23006457e4171803205c207ac01901e91a3e00c8c788cff006462a4131803204c229dc0190a75008e00c80228ac301242b043d180820f42249c309092519e61e086c283cf00e40f34675862a0082169c34d06860b4a062c019017e031232ec0190182321230fc7df113a0c54451453986ae0c541cf43b98a120ee228dc4c909b509f606a827d0439111606382668427194432e420b9616084c105820f03ee2ee2109c44503f2084a241cb7d170e08045454445975e07f45e3401980321bbc3e741f383e61112101cb971756080c5c243b981ca187a1d9c38b00d50e260728184804311146048772803314e401080190cf20ee432783b307120dcc60885070a36057c3a783731822)))) (q (q (q (ReplayFast.packedGroup 6 0x6ec58a8b2d03f629f2001c0030d9e00043d680050006003c1b686cf000200940fa81bb0ef61e6414e831303862e1c00b8330801f001400186cf004a0d2c007877b0f860a741ac82b90e9a005c399831909fe0e743a186c103261a0c368807c802f00940fa852d0a4a06f40dd809d0b3e2d12007c37b06fa185c15c8748800b001400186cf004a0ddc007820d06321cca007c0030d9e0004002802503ea0cc41b684c9083a0ea2002c52d0c2e005c29b801d01de039c2858057072e0e92001c025000a00041b182690b5e000c3744005800a003601286dd053a0a5c30b8780800b00940fa800f000a003431d400f812e00c401281f50a5a14940de81bf002e007c29b81bb185200140068331065e057c16782c705be1bac2418a37172e2edc0fb841b17a20814586855d0ae2167c0418bdb07de109c5e7849703ce2f52006c031004a06f40dd81870306106c28b8482800b00c40128005037a00940dd820b03ea14b429284830b3e00340fe800e812f00c4012809701720012090c025037a06ec5c58bb103f22f0a05cc1bd004a06ec10581f50a5a14942418397001a003c61785a0801f003c00f82bb0259025e0ca8031004a07d40de81bf0376025c241841b03060b0a04bcca7004a07d404b81810a2d025e19782f7012d00c60188055804a06ec0de8b44806300c405c8121004a07d429685250376120c2cf8055084e135c16c87ad0e0a0832090c02503ea14b429281c103760154241859f09ae0cc4214836b05b502e601886530905015601281f50a5a149429b8483001a183a018caef004a06f40dd841b000a07dc5db8b9703ea14b42928017003e167c04183ef084e107c5e78bd517a20b4403185710d8e31ac12383df19522c342488bdb02fa32c2012c127004a00c41b2805502421b72018c0b9006200943b38127028e14341b28483169a0ae41cb850b194e05ac1b587330f6e13145a1820109ba19240ac85e106560cea0b5c1bd037605762ce822282431eb414c878c81731bbc3e64031824e1b14012c767024e0d940de8017003e06ec133802500621b5c60f8b890c9e0e541c88b091822057432d8af7046608c410185dd01d20872018c6ef037e049c0dd84450a66149400b801d0062172430b824e8063099c3b38127004a2d1c5a0803104a20482018c025168e06ec58a812703362ac40b58031038a10fc05c42518a4a003c064859d07a62cf421d87c282d706ec129402584ce1d9c09386ef004a048619d81bf037611141b285330a4a005c00e8617024217b407380ed0192172436b8b8918220e4432d4121867606fc0dd844506ca14cc292800f002e0074327812106560dac29a85310c7e309a090c64f037606f411a809f067614b400b81c106360e4409083050c5a13741f586d48243185c0c9852d001e005c00f801d02be141c0738c3301da03240b584ed093a11a42e783bc804b099c3b3812706ca06f400b801f038209dc11781210c961b7432783af04a200941c882fd05fe18b40af425183320aea090c09f045e0d9437781211612120c12841218c2e005c00e85dd0242093e06480e701d904860df81bb088a14cc2928017016e172436b8c1f17120e44074812104fa00943088199049d09f60de8b2f157e2be413c820284ef005c00e80ef0c2e039a133c767002e007430b851884a306ec5bc8b4d1656094436e424f837a1e943d0879f0f020f0c13e8ac0824f049c1338000824f1d0c3d6827707aa111c0938429049e0db427f87c30872182c263424f8db213fc16a86db0dba06ec12785bf0d99093e1ad839f0d861a040ce84f501fe1cc2094c6dd0532171a093c7ad07aa111c146864b001e007c0dd801d0d9e049c1b684c9069604a406983930f92040456f824f15b5049e007801f024e12c43cc80ff0e6512c636781bb15be2b6c258824f9556093c3bd44b183762b6c56f86cf001e007406985bf0ace2b9a223cb8d08510f5613b876709621eb460684290d9e19f429281bd001e06ec00e80d30dc6026c183823501de035432886310c96145428b85bf0b3a138c26983d5088d18c61cf86c10d0606b43a644b18e8613d43e641478a5a14dc1cb850b0cce051c31786ed0c890dde00087ac84ef1d9c1bb82770002185c370863084ef000429681bd002e06ec33a86170f020e0c3a581590a161e9c61481470f4612c418d82330b3a1e7c1ed8b3104ee2cfa258c7270e7e06f4007801f0f2612c409380ff04ee2b7233ac37b0b8f185c3c643778b8e0ddc2c245c78f5a0dec36785c70c2e1e3a328c5050e1118ee62d832e8bf70dac29845038d5a3112266cc5918123002263c4f509f61f1a1b0c35709990b561b087c08577149400780170a6e007430782d505750d960c983650dd1120e364828d0f5108360de81bb0906083437240d981b2012424741ed959207b432042f583a20bd209ec43b098e04f2268c3730c750d462a8854f0c65003628184d10b3d0026006800902c5065e0cb869106a1163e135804d809a113a047c08f0b1d16b61ab867489d7193c2d64339872a1aba19ac551190501761a4805c84b30d7c12c4265850209920efc33903bd00be19a802e88ab065c27542ab872a1152151c54f0545044615581108953142c25443858a0e1a8c322406b870a01aa1b3c50704270d9c1c5821288f30abc2fd42138ca211e410946f789e6) (ReplayFast.packedGroup 6 0x10da1a7c5ab04910c462ca85ea85db16ac1a942db8a9212fc3fe41dd86b20d7446540bd817a077216ac345125d00461b6801084c319541d242518c9e0d3a0d5c37105a9055e1c68260806b150c23d402f86fa06aa014c035129600d4017802908be24ea01ac02908c200bc22e893e805f13c4128802f06b613c44a5802f09e2055c12888791006239c1be8c570d061b0429c83bd02ee13bc4a8803506ba0bb448383d7119500d61be85390ee60c1c48288c91156167401a402f89e2252c12883a90c9613c40ab887911ce200c2838c5b01ae247c188802f05360a6445588c90b3a0b6a1d7c64f043a0b7a1d4c3a9043a193c0df85d505bd0d6e326895c85db0d741ad885082af0ebc278846b194e061406e815705d90ebe014850f075d0d163268966866f025404142df86da009431b4251805224bc22e892a805300a427888e680530cdc1df830f04a2193440a88890c96316c283864d124a0b7c4b38c590d0e1adc3448663026a035c1a2802f08b2186c01442518c9609421efc31506ae0eaa128c2d108d2094c10e85b904a20d3c294812687b313ec3eb43d7818e071a19bc54109e2239c27883d7061e193c62d83370752172c1ec891f099a316414c8689118a198c43a43d98fc208a43ff43d7877e0f56278887887530874327869f0d66188c0a3805507510cde3278337037d0f0e27884ef10010efe27883b509e625720bbc29b02ed0ef61bd829908810ed60fb82fc875f0e5c327821d02d616e41d4c3a9037d0c3e278892a817b030c05e830e87530db4304863485b717042f641fd810606ca0eec2db04d506c628481fd03ba030405d81f9010606c20eec50903fa012408fc1f90a9901261b5811f034900a613d8028807f077402480450cd100ee01f803d05a600ea0f6c50718b607b2020c04107ad0e962e883a4874f170c24a43a5871605aa1c9c4c112a10e3e1a680fb0d1d0e1628383d886ef13cc27a886286cf11bc313847882eb08d42b98c2a82c3058453b8a7f02ea2a121b2c4f309e220121b1c4f309e223a21a7c21d028e00342ea869e868b035c01b433b8a0e2e8a19bc673043a0814012432788be2dba104c24304110c4e23484ab00ea3272187c083194d084e2838212860b13bc42c430189e613d442542ff89ea13bc42141e7830a052428481e719210bf627a82f789e2213a0dfc64f037d0bc617882f707ea197a17bcb69081e2a0a178cb5f16c6100c54042ef8656056c5a940ad8b4e02b421b41bf98b60bc40adc15b037e245a0adc1bf05dd054e0ad815300090bc662d832b16b90bbe3f9831511ed0bb64ae84f912a10b7e492831110290b7647f89390bfe24c216dc3970b6e16f40a3816b05b3177c0ec412d82d22b2c177400b801604b4334414d86ae124a0a1c14d02850b562e08c1885a313bc27889508287050c002428781ea013a017c37b026a00bc0d486890d06186c35386c1050e1902167c55304d10b1e2fb80f9077d0b0e2a984db17a90af6193834e819b0dbc06642bb8caa2e8a143c5cb050d00be1be8311026a06a434486870d061a9c35b86c1005d0ae607d8004856b03441da4287866e0a1a14ac3c909ba122a10cc2190ab90a3627a885e83ff0c440ff428b883a0ec2139c6850d0e0cf435b827284fb0784187829b175d09de15a8c5884d3136c5ba40598caa0162133c64f0ce1088e2c0822284a3141c12842538a0e11a431986390c0e094619f834502d6324c323424f8b3217b2123c0170c65088e61483ed00e301c4019421d8ba213aa109c62d0671076e09e8c1e82af055c041802303b500661cb801883f706845d28341067e030405d81fa841b0dbc55642058baa1aca101c38b0caa1bca0fec47102a20434180414b8282052c09e41fb85e207e408781ae83f3038406e8004837b043c65341b583ca0e3c0d781b5029e138c09e81bd009507960708c2c805f00bc176404b8046067a013c37303ca19a4025802707ae156426841f7994e307c5c48043030907d6219800c83e3061437884a883cf12b42c082dc83b70f2c63b41c5813a063201ac09f00690046232860b002107061b780c7183106fe0df830d062223fa0dfc7ef06121fe20dec13d08ee02c20ddc107027906e6488896b0bfe25d20cbc395183900060008196830f0004109417380020d9a0b5c00107090066000801880870004021415f80021aaa0aac0010d79051e00086a2828b00042d1413d80021972062c001018904c60008294825300040ed412780020a2a090c0010579046e0008154821f00040a240f5800206e2050c001014102e6000869c812f00040b9408380021a6a03ec0010235015600086988063000434b402580021a4a011c001021d007e00080f4803b00043854017800219fa007c00102610036000853a800b0004011400383e218da000c055000600940fa80010a5a178c0dd85250b3e0fbc2f08b15000a2d045a38b49084a107c59e800f167d000600080170019000630b852d0a4a06f401281bb041607d42cf83ef000617842f1878d003a00041068b8717922f145e58425083e2f04090800f88a204f2000c00f0e6600940df81bb063215b43d68799180e0002007c025001e007c0948546803f1eb40de80250376003c105800300020d8c2f18268803b009414b86dc801f005c006800e802f000c1d38584801f005c002c025037a)) (q (ReplayFast.packedGroup 6 0x24dc034800b011a193c26480f584b62182046c0850492023400588f10c9e30443048603012e0aac086408d856e002c3278c110c12180c128821f050e1b04341812f110d0216093800b91aa0ecc005401d832a193c02f850b00ae317c0c285d5015a04a2005c93700160074034806b8b7e193c10e86cb048e0cfc2ea82d70c8501a60b3803e80ab0ab40858aba803b0ecc48889370016015400e81670c9e0874333805718be085c2ea800d0be2171401f4055926e015400e806900d613ec4b5406b8c9e126c005883302ca0cec027832903ae207202ac069003a24dc1af849b043e0a64430892305be0a940ce86c3050d007600e811b11e100fe02a8958803b01a400581670c9e08741c8803905c200fc2df85c50d96007405f8263126e09c40358239011a146200ecaed089e0074322406b850e21843608683047e13ec62b887c80d3080c0058b9102ce00fe4ac8085126d002e1d988d5122224dc034803f0016204c4918475062a2184126829911e101a601f800b056e0cac239800b00d60efc005803f056e0cac409806b01ea03fc0348ae10b7e04ac327825280d301a427f822111c901a627f891c807f2354005803f00d2244415b832b04b224da034c00b03ee01a41df806b8496048a034c00b065601a43278c111612181c30085b3001a165c10d828505ce17aa034c03f00160cac3278c11187a01a42ce83e109be0bba005c06b0015005e327821d0072005a160c29d0532226212cc66f115d002e08d864f043a316c0058039002e24dc40988f111aa0a64095825906162b7a005c64f00150afe04e84d50321096e27d84ff129d096626d84a1168509361bc8359073a09343614255897a2512126c0ff054a067211fc4fb12bd06763588681033a0afc1608255049a096211cc39905f22442097c077025d086e195803f047104be62c892081eb20cc110883e807f0dcc58c803e810b099c02ac24900aa086c042824909fe03d2042c8d509fe0212007c21d001e013a042c2b309360594194812f103a19bc29e8555010a081a0ebc29d0386085c0eb8b8682cb21841b983a3183e05940dd421b82360152097c3730746307c0dd808701c603ba02ac055049103d6430811512210156478805511a9017e10e864f01e9015602a805f069903d607a825102d6051c300834680bf0a641ac821b0c9e04545848c1f0b5e02cc24d825b0d4204ba02ac64f072208fc1a64017843a193c12380170b72017c02a434d89fe2182150c2a118ad04a610e8217025107ae0ca8185072e015c62f80ab03d508163278205075d08fe0c98c1f160e04541b98b09182205bc62480cd8b721852047c23f011e0dbc06680c7034a2dec08381c08317052c0c5431b810e001217cc3e9115d04260848119000903d62678469081d017e07a805e85bf2444082896a85af15d42f241fd8a1207f2086c10d01c60a42086c36b0996043409e81a285871b9c35442498dde204a110c37b06120a9433c82868237193c08d420f8c9e09220f2c29906c106d63e987f5020a1fa209cc2f9044102e617e80110c9613c4014850d017213a4005801512ae12ec09c81b50a362bea0dac4f10022192c17e80b9001613a4014834d12ae04e4091c0150369002e58485b9156e08741b981930722049c091800a81730d34008804989e200d61ad892a806700cc02b40118022150427880290a1a255c25d80b8802307941da8049002200a42788957097621e4161820f00690b0e27a8838841f03fc42741e5802200a41c68ca703c606142858397002200a413280ad04d210da09cc139026e21b2024c02909e2255c43c82d7040624aa01ac179123d009e65381e5030a053c09e804903f1004617e801103ee004417e80a10a5d004601382fd006a004416841278c9e087416f80398a3e0c6a01ac02705fa06642974027871a0bf41b984f100521434327821d156e2c24608855701ea055401f85d50bba049c1c9802709b60b0c5fe8be917fe2fe45d48565041e00e401a438d89e200a41a6895709e6151429f85ad120d0d3610182fc863717540aa42d78b5a2412169c0d50cc90a86604828786b20dec1d5424998be17542e880570b8219cc01282470be218540d3c5510bd900ce3178c5f0ba20bcc02b8397032a17c42fc867306a609240558032801705542ea8455024e015462481a7001609220dac15b06562be208dc21d0bb20a1c2dc83510bc902860f281b501ba028402580230682030409e811b1575048e10e864f050e16e431c403383c600ca008c2a70246071c150831b002102e632780b8859f143416742bb805224d2012c64f0ce6087402b8c5f0af60092134c45b03b1086627a884483d715ec10c41dd818e0c6c0e48c1705a60904090808903d62bd20d5c34d06860b5a05cc4c904d100f601e80f08053106c014838d00520ee405c84f105760ea420e8029035623241ac841e817313c415d83a9083a00a428383390c4618a405c81dd083f21e448f81ff86fa07fa15dc2bb061d107601483bf08d5106e2788802881f121c1294403813e03c2188c5d706210fae11f84448383037c0718004817302e40e041ab818e06aa1dfc64f06750ea61098028874b187c18b8618871b192c19d42bb805208d628382ba83c307840e18b84839f024c11a4173839e166c11a40298052080c0b9846a86e313f444442ed85da) (ReplayFast.packedGroup 6 0x13c44644045822e05a4022819f079602ec0a14045822e133c23481a1033e063c0c683410176021c094402f805e02fc0468053017e01142974053822e133c0b4819f008e02ec09681430389011603c808d005e02fc0c98b07183e02ec283821d0c9e10dc5848c110be60332017c02f01ee011427e8972808b03dc01780eb017e023403c804506b213f44898123124a014c02ac1a1067e24942ec812e808b011401780f706e100be05f895701ee03ac1ac80bf011a011403c802f10f22414091891f00a7015408b819f016604f4043818b063e0d8c37b81c301b500be03c8045011a02fc07580f710f20df41ca811706b206840cf8341068603042ec812f0526014c06a80e908da03ec0d681330d0e00bc3308307057e06442bf84f3096612641ed894c81ef023458380eb817e0b42073c5cb045102fe046853106862e0408380cf019201fc02280bf0382098c078808715b2039a05fcc71063603aa046c4f5109213d4046405582820152046c2f7011a035403c80f706fa06b434186c1017e0e8408c86c104e220f40a684f30235023627a884909ea07e404681e709e2208c41783bd0d821a0c62b884c83f3079c022826a811b079c046846a83cf086c035837683031a0c4798c5712cd052614c85028277117c105407d813a0f2422b842b07c601f2091c3090275023614983430119046e42088350236218a07bc045102d024616c8056808b07e41708149030a0374653810f01220e5c285828100fa011432a80810762015c2ea8181015730dc2478073808e03c2022c24705c207e400e838900f207ec0c280dd194e043c04880ab072e142c140807d00e604fc0ca837502460d4c07b85f503b217840788047008a123c0ba8181040e13d440f41499862038406e807d0292133c0e2846903cd07e610d83970a160a04653813f027a061458181f884bf13c44ab423f80f220f208cc835053220a203cc23f06ee046403c80de847f095408cc0df0232303c2b441198566009408c84f501be045440b411989ea08fc12f80df04e6045427782ff104e0ef4360868318ae214a06dc3bd01b60462139c32301bd08fe14484f501be09cc03c823e85130954139c0df181e15a41b685d90c9e114c007c00f0aea17aa046c5d90c9e0234229413b827600ba04bc4b9012d036616680d8812f12d44a0405d812e017206fc0df017209cc12a836484e7037c122c0b9078506a63fc864d1029037e27984f501be0664277803f12dd037e01f8862817f0d54365855a8163091406f8435017e02c20d2c3fd17e101d603a8256824304840d24177889a05dc0d482730c96193440a836d0d9613241684273848205dc279827304aa2052139c27309e613bc4064273892209b632782ce83531fe40bbc24104ca009405c8177035209b40cc864b04b60aaa136c0b90c96096c0fbc64d051106a60bb81a90172066414a41a981720a3c0bbc0b9057207dc1bd826d00ee13cc34186c1077a05dc37b81a903320a340e486f483530ab40d4856884db0ae413682b904e507de0fb8300857300fc05c42ad870601dc34186c109de13cc2be83bd11a50a2e2dd85ec84f3024418d4241889a13c413c824112ad09e61208279040a11aa13ccc0f00510906120827904ca0ab4145864b0c9a096c4b9428b807e25cc4b18c570a060a2c14d85c301960eec45642ad848224d2155c4f503e90a56325825b06010a3e325825b0af90a3627a882a85171a0c36083bd09e6235a120c20504810a26277896e850f0d2419f88f4850b21cc326888884f300944428279040a09b60cc84f504d909e6102827284eb13cc146427389e613bc440426d89e62062135c81709fe21e2132c25f11b5098e04e80f084bf13cc479836d04aa1b2c2c3425d91c21934479425b86da0d2a12cc25f04ba113a128c50b072e0944132420b87b62faa103c20b0a7a081a12bc22308420762055c1850a160e5c0558289180a076212ac64f0991094e27a884884a3139c14a848c849712ec3fc41f789e613bc0cc8932803303245c0803d003100ce32780570b8a01ac2df85f10c2a0d442f64025804a00cc0fb806989ea20f2019c02509e6244a012c24100660094034403380660902123cca7030a03740878091027e0e5c2858281018b031407842418a8213d42fd823f89e6218a08cc3590532095a07ac0cb06d2170c07a4085810a046404281490122063211cc64d1225088627482fc843713d418241f58c9a218a0d4c5c307cd04d609a8273035209e413a86b483e7032c2e1858e83d70df40f94123832a0e5c62f8057030a048c65341d7819203b20d7c62b0c4a0676018812483172e9408b818a83070324606405d80ba0a3a0b2c6550bb2114c1ca83b10da60d0c5638621051d04be5d281a10182052c1a1805500a504a604881830571049e19a8c830aae1792092c44f08960f340fa41238512118a003c06d1886001a04acaa50ac60ffc54e408b812a022c002410d8aae302c2e4410b84aa25c2084c125003103d6135826d03a20d24120810f036606bc27080e102120e3a042cc310af207e2005c267001500fe1b686ca8017002c1b686cb11aa002c01f8659051619ac07a403f807e24da019c64f024e00ca034c64f021500fe01f81670016193c034808500670db462f82050baa00ca085c36d043a0bcc33381ea811b003c2c1829080d3))) (q (q (ReplayFast.packedGroup 6 0xddc00e888900060064008401d802e005449c831506ae000c2d681ff0ee625cc49286c10426060200bc4f3102a000c01740158406005a007c32d0761000e325800f0006005436f8b29005209842cd828a8007003c32583b1001e0074001864b006600d40128030806b2c840294033801e080c00e864b075a01a2018c003121d007600e8b7f001d0076159864b002a0074012cc5b0659007600780150146192c18e8203046a195c27a883510aa210440b838318ae0a9434283c11051006e05684ec802b003c1018003076609d2007c0030c96003c32680150036007412d86cb00660144487886b067e242445c833b096e039c132401d803a081403c401d811a243c408811509ea217200dc64b006200744b940158006192c00d801500d61a2c10d4015843a097c2838029002a0bf200dc00f06ae0acc32680030c9625cc19d8c5b04ba249415283090036009446b8035050a0a841a24035801e192c001864d12e60cec12e82b306ae316c49282a50612006c01288d70532091c00c81a9049a02e2012c209050e07cc37a81cb02d5006e007864d0c96000c4b98c5b124a0cec12e8507006a00a43338285068a0dec62b845d0cee035c3438683006e1adc360861b073a09ec175400f8006192c00d8025001e081447f400f91f6014c00782188037000c3258045043a24d400d89350576017c2c44045860214fc3258003126a316c48b833b04ba141c00c8285008a06a413b861b0d3e191416a85cb067e07541d1851101fa05e2022cc5b06760acc0c1832903da0b9445140258c9600c449a801d8676014a00dc6cb0b8a16fc19f81a702d50056608801b1611000e00a8003002f0bf42d28376802b000c325801d004a005400b80df0a1a1244125830f00d6136c0958ae3036a011441b85ef11f1011607f8103108500c611c88fe8057189401885e8804b0074001802501be00ac03582fc8057192c001801d004a00ac248850d09b604ac17e80330fb617bc43f402b902e00cc110402580060dda00ec0030c96005400e802b002f13d410d801704aa2104133883d105212241b0861b0532013c41a401d8c96000c00a802b09ea205c17982e10066083c41a8855109e20a400e837b05321174012402b8006094a012c05718be00940c28ca70c36172c06a81330056214c412883100c20b0c643402b994e04cc0c280d518be172c02b861b00561afc410882d047a0112015c6b90cc6116200ac00309ea02e2001c2030c960054338868b005613a4001801704aa2c1c04687db0ff21fbc3f287e703ca1fca001c0150c961a2c0018244809317542f54003802a192c3458b091822155c2fe83730056064c08a8c1f171205bc07e80490c2a000c1c8830f00ee015403cc4f1120901de278891e80ab0ba424281888093005432584e90d160f52022cc5f030a172c16940158056192c10180450192006412e8285070600540248079035202cc03b86830d820154326891307be235a02ac285070606a403b86850c9623fc45f823d06be15f462e84e300aa0e440d7864480ab23fc48b82a50679012600a80450192098a00ac0450032080c142802b0922192c286804900f206a426e8523026e005401c82d507ca0364493864d128d0126248850d00fe303c26c80970c262dcc0fb82dc808b080c024402b8056192c0074015802a056c1958b0e801f0dcc02785d9001d00ae015864d0712192c1c3804f0c36011414281a906fa023403e807b0192244c4b78277035e2492022c64b1746138c270804f0bb200ac2488045011e01541a2408f811e0274188868d01e217a40718521027a06ec3178141173901563258c0f009e186c015864d07120e1c248850d113e0a144a3891309720f6c2448b6700aa1362015c64b07120e1c02785d91746186c271802b0c960a140d4808d00fa032447f84490bd209dc2ac85b502aa245a015c64b1746138c2ec8387008a00ac16a4045819201fc067826308922b4c2f4402b8c962e8c607804f0bb2049c04784e1072a0e1c248803508ba00ac08b8ba5008a04bc24680c1042e0f4a015c127011e059c1c384910a1a14ac16e80eb013a0c4434680f1154e17ac2f48bd317f6038c016802b02da1674290813d03762eec17d8b9d0c5d03ae24884d916e5006e58381150aae064c30a85f3086e004c00d81da81b7032c017806b04d9019606481d700ca03c2065c02f0022106a033c0e11936019c07740b3874e07ca017c4f5005e02cc0b880c701e102ce01784f10166026c568884e816713c4017884f0b861bd405980cb01b6112c07a80ed01e210d449e40db8b861bd405980cb0b25036625c813a819b074406c40bf86fa0e7205cc1f5109100fe2dd824e806700fc01940b58a3a0b2a059c1f30701029616d83e08073149c01c408d82ce02e2043c26511b101f60b380de80f30acc0bb405385660902008c167002100be029802f010e03cc03c84f509e2208a03cc08700f2014c461802f00a6233c32a832680a713d402940798d1a098c052809d09aa0f2403e842b0aee10c2029c02f057a00bc04380f3011a0e2c32a8165063a102c0298079191614f4078408d805e021c079823e810f00bc101821a80a7210440f81e1106901160228052805f02fc017808d01d62c1c29f4053813a045c0cf84d5057e06340a583290b3a162c21880b519721062017c02f017e) (ReplayFast.packedGroup 6 0x6c26d80b50266184c2728bdc80a7004462f85d107120e5c0ac816b0362166c19580d8808f021c14c80e68033003c013801f0016329c0368019004a006c09e81330c26053c1958b5a808302cc0578165150900fe03e807a803300fc00c8024807f03c40c280dd194e142c0ca803f00b602440ec85d1008e01041e8808b01f21c3a023c18501ba329c06d833700e1010601f81d90ba2016c078818501ba329c28581950e1e03e40458078807f03c40c280dd00da329c01383ed0c7a00fc012800b0022048404f81330c26137c07d403f816e15bc02040278a160e5c0ca82e1185e329c0c2806d027e037413c80050232116c062870e800b061406e8ca7027e09e40368005072e30bc038805b008e03c200dc707004e303c053400f872e195408285d30caa015c02c850b072e065433d803f194e006c08c82470886003c20180a4807f142c00d81870caa016433d8247007e029404683b100e2136c190401b8caa142c0ca801a807b023c0774011803200f404b850500a6067c1d180c10176043c00840978e0e025c01e800b03f6303c04e8b47018e040c05c84f70145031e08b84f701ed0276005810d02662d2a01ec03d004e038201ec03d027601641988107167500f601e80c70dde025e1c4809701d100f609d8059071200f4383809d01d2025c1e3403d833e14142a680dd03460cfc01e8144820f016408340e980b2007206dc6f10bcd011606d804502aa2d7a059c0b317c62a6c0aa8bde816702cc022813917d502ce54e812d154502be540814916bd023e05784ec8103078c00480d2808703a40214079810201e45b1812b16d101e60af814316bd01d608a80b901d608a403c406b812e01ac0598297011d00e603a8028805700e40158c4c80eb0a64019407180ea01c412b408196ca2d8409a8b6c807f142c02c86550102029401f826081630664195406581622e04032802281ff15ac22880fe82d3052453f40db950604b45404047808e036a07fc16918de03fa0b6c14316cd040e2d8810282971a0c0a54123824600720a0c03101da07ac06a401b994e317c02b81850232006a07dc0fb02822f940968bf6828305040958be681f72fcc5f080fb17dd03fe1f780fe82d30fbc1ee4045881a01120b2c4090089057e203804482af12f40224155880201120a4c3fd0089050e1fd804482830fe4022413987ee011209ac3f5008904b61f9804482570fc402240158a0e0052090c36b024104a604f8154820f059c1d24053820e014a066c1cd0199046625382c680bf141c02f41058ca2002a080c37f026903ee202804480fb13e4280807c812f050408c829b012d03be17684ec8087010c0b040898126022400240e5835608b2071c3db0089037e199832e811b0cb40958613026604040468af0814b029426f8613025604cc0468af2812b10bc04a804481b710b4178804481b30a8c2f640458dde011204ec09d06320c5c06d409d811e0c5404e408d811a0364071810501f502360a180df0119030e2de81d30c1a157a028c19b00a1000600080c281c31c1c053c36b0362329c1cb806d071200240f185350242029c2d4826880db329c0368184815f02bc1a9402d813e100c2ce80ef0bd617b407280e1005a05d202ec39500b9025604a812d025204e454f4073812601ca080c02f01aa0c5c01a40df8202037a09cc12d07f62aa2096c095025210441fc8aa08253105420981a4812b02542b1841708022fb208fc0dd0379044e06e818480f7002c00b405382be14140dd8113023d003e2e9800e803f03540b38129025a007418a802f02ca0c1c0b3812d0252007418a802f0066007c012c05300a9007e00e800b002e0d74153816703260e6c1b5802700620df41c8849f0476007c01482990292192c0a58c5b00d203b406b82830c3601ec012866d013313f4081401f854e17640f4809902ae084c09c8291003e10f20a4c14900d10596005801703ba056e280805482ab167411b415389f200920a6c01d006e00a413e803481870da41a9822d05ea030c1a08210829700a462b80688007000c14f414380060c2a085c0030215050600182c08017000c005413b80060922099c003037104be001849a825b000c15b412980060f12093c003043d048e00182e28237000c3f14119800622d208bc00312b5045600189488207000c4ac40ff8006119a07ec003123903ee001880881ef000c4b640f580062582079c00312a903b6001897081d7000c43b40e7800622da071c0030fd9037e001890a81b7000c47e40d980061f5206ac0031025033e00188668197000c46640b98006231a059c0031179028e00188d0813b000c44d40978006223a047c00311410236001883a80fb000c42b40798006239203bc00311dd01ae00188de80d3000c4b240618b7a130a00ac62d0029017e31483b680ab000c43040538006002c02940518006014437788610006014e280897480a3000c5c6800a808b000c4a240378006248a01ac003115d00ce00188d48063000c443402f80062442014c00311e10096001896a803b000c49b4017800625d2008c33f0365000e0018011005e037a008c4f3002100560a984ae802300540088912802b000c0178015037e036a008c01700060094008806b003a086a012c017000600bc065802500d6202a012c003005e0f6400ec00301962e4400bc4f3002e)) (q (ReplayFast.packedGroup 5 0x2c4013400786ba0e6400f80010062003c00380bf02961b02003c00f0052035400080310c960d740138039053600d4008800718b600dc02c802f07ae056a008c5970091001e000803101aa03b409b800f00520a6c01a864b00d2035c00885ed0b3a055c26e83e501c62b5c0038b108023003c00c8038801f0004325835d0732007c2ec82b10282056c325804f0bb217ac2ba85e90a9e186c15880ed044a000401880270022003c336802b005e122401b4011832e2bfc1f5820d00de1582007c00b0066148414e805d0c5e07a401a4009801622ec0008029008e0a6406580cf00a6046a002c4fd01f9000601f8005022600b41cb838902fe003c00885db00da00040fe8009065e033404981cf00e6057434a8045008100261cb803f000a044c00081fd001e004408480d50bb6007c016838902c201f459d803b00d50006653806d001e0044084800501aa176c00f802d072e00fc1c4817f032a058c03882a9000205845a98b2f16762d445a7810b00c603fc04f8b5900d617541b480c302220852000c071000a035401680110bb600fc1978001045e027c0858b6b02da2dc2000c03f0bb60cbc653800900e201b40078109022606641cb850b01e20254211805b045630dc2a582510002034a002c02d072e142c0078011007e02140c28005060603741118279012a246c2118078805b044c01f80110bb6142c1cb804301be048c016800f07120654084806d167601ac1b4800103a20bd4072858d0486096421b87dc808700b4008800f03320e5c01f81c9039a010c089806d194e07f412b84dd0b3a027c20182270101010e08f8184805b0e5c01f838902fe142c0078011005a0574021804b09ba0ccc08e404b871205fc0c28ca701ba020c252805b039d010e01f838902fe00b40ae83970a16003c00881950c0a1f7423e8043064a0b2416284dd06a6023c05e834e80870e5c01f838902fe142c00885db046608c4211805b013618bc00f807c805b00441cb803f071205fc28585db01be0532008c011007e0e240218067001e19540bf8ca7005a0ec436f8c5f00ae1754100804b0c3a0024625821704a2144a025c18501ba195462f8ca702a20984098808902e5010e0288055007e04bc0088389001e05fc653806d030a07ec06e832b01aa012c03e812909ba010a03ec38902fe04a40c28ca716a207c406e8151169e02240b44079830a03746538667021e05f40bd80aa802301ec008815a809b170c15a80d100990166152830d0201014e1bd831504dd00fe01380a10049009e0a9807a8037000c10981268033170c04c400f801e009c06a400f807e059c653801900ae002c0078053003e) (q (ReplayFast.packedGroup 3 0x7c000801b073e1b04341800d02b6001404c85070326009c23484ed086a032433684330012083402685910946008c24081470625001628380270426017c19c8623000a03240ce400589fa000409d800518b203aa006c00f0732001c5a6801f06ba000400d839f0d821a9401384690a0e00941c88385042618b40c985cb0ba217542ef84ed0022071c0148015024a003421b80ad0662004c56a81df03de1aec13f8bae802b0e140128507032611a427680110b960e440008367055e13f400a803d06de01d200ac4690b9a32fc1e7847f002900360138001024a003403084fd00e9004606480a8801f056c1cc801f1676) (ReplayFast.packedGroup 2 0xdde000403d820302b5000600e807b0132000403d802700fe056a000c00b002e0014003835d0732007c001813b09fa0004075802101e5000e0ad800300ca009a001c005000e0e6400f835d000204ec018800100060e7c3608683004206dc07a80d700ed0016003835d0732))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17807 : (runProg 6 (evenMask 217) (s17807,get4 s17807 0) p17807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h46 h60 h72 h80 h88 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s17807 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5022,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z995,(R Z6354 u88 88),Z995,Z995⟩,Z1827,Z2978⟩,⟨⟨Z165,Z5296,Z165,Z165⟩,⟨Z1167,(R (R Z6783 u16 16) u80 80),Z1167,Z1167⟩,Z2177,Z3452⟩,⟨⟨Z472,(R Z5609 u103 103),Z472,Z472⟩,⟨Z1410,Z7309,Z1410,Z1410⟩,(R u46 (R u45 Z2339 45) 46),Z3818⟩,⟨⟨Z601,Z5990,Z601,Z601⟩,⟨(R u29 Z1565 29),Z7495,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2615 113),Z4378⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5090,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,Z6438,Z1018,Z1018⟩,Z1858,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z191,Z5368,Z191,Z191⟩,⟨(R (R Z1226 u8 8) u56 56),Z6850,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2223,Z3528⟩,⟨⟨Z503,Z5693,Z503,Z503⟩,⟨Z1450,(R (R Z7405 u16 16) u80 80),Z1450,Z1450⟩,(R u113 Z2508 113),Z4066⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z6086,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R Z1630 u16 16),Z7532,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u49 Z2682 49),Z4518⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5135 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z6518,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1943,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u72 Z284 72),Z5464,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1330,(R (R Z7072 u16 16) u80 80),Z1330,Z1330⟩,Z2255,Z3614⟩,⟨⟨Z541,(R (R Z5771 u60 60) u124 124),Z541,Z541⟩,⟨(R u93 Z1485 93),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2524 49),Z4154⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6182,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R Z7633 u88 88),Z1712,Z1712⟩,(R u120 Z2775 120),Z4602⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5184 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1131,(R Z6618 u104 104),Z1131,Z1131⟩,Z2041,Z3333⟩,⟨⟨(R u72 Z331 72),(R (R Z5539 u60 60) u124 124),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1362,(R (R Z7191 u16 16) u80 80),Z1362,Z1362⟩,(R u109 Z2318 109),Z3689⟩,⟨⟨Z561,(R Z5823 u103 103),Z561,Z561⟩,⟨(R u93 Z1527 93),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2558 113),(R Z4284 u103 103)⟩,⟨⟨Z941,Z6270,Z941,Z941⟩,⟨Z1791,Z7738,Z1791,Z1791⟩,(R u120 Z2871 120),Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5037,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,Z6378,Z999,Z999⟩,Z1831,Z2990⟩,⟨⟨(R u72 Z173 72),(R (R Z5310 u60 60) u124 124),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1190,(R (R Z6790 u16 16) u80 80),Z1190,Z1190⟩,(R Z2184 u110 110),Z3464⟩,⟨⟨Z488,(R (R (R Z5629 u60 60) u103 103) u124 124),Z488,Z488⟩,⟨Z1414,Z7316,Z1414,Z1414⟩,(R u109 Z2421 109),Z3830⟩,⟨⟨Z611,Z6034,Z611,Z611⟩,⟨(R u93 Z1582 93),(R Z7502 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2649 u56 56) u60 60),(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5099 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,(R Z6458 u88 88),Z1029,Z1029⟩,(R Z1865 u104 104),(R u127 Z3042 127)⟩,⟨⟨(R u65 Z227 65),Z5376,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),Z6863,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2235,Z3542⟩,⟨⟨Z507,Z5718,Z507,Z507⟩,⟨(R Z1461 u124 124),(R (R Z7409 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 Z2512 113),Z4082⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z6118,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1645,Z7551,Z1645,Z1645⟩,(R u113 Z2720 113),Z4534⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5145 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1091,Z6546,Z1091,Z1091⟩,(R (R Z1972 u104 104) u110 110),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u72 Z288 72),(R (R Z5478 u60 60) u124 124),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1346,Z7085,Z1346,Z1346⟩,(R Z2266 u60 60),Z3633⟩,⟨⟨Z545,(R Z5791 u103 103),Z545,Z545⟩,⟨(R u93 Z1490 93),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2529 49),Z4198⟩,⟨⟨Z920,Z6198,Z920,Z920⟩,⟨Z1749,(R Z7638 u88 88),Z1749,Z1749⟩,Z2785,(R (R Z4662 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5230,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),Z6638,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2110 109),Z3352⟩,⟨⟨(R u72 Z380 72),Z5557,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1381,(R (R Z7198 u16 16) u80 80),Z1381,Z1381⟩,(R u109 Z2324 109),Z3722⟩,⟨⟨Z567,(R (R Z5840 u60 60) u124 124),Z567,Z567⟩,⟨(R u93 Z1531 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2579 49),Z4314⟩,⟨⟨Z967,(R (R Z6298 u16 16) u80 80),Z967,Z967⟩,⟨(R Z1814 u103 103),Z7753,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 (R (R Z2890 u88 88) u104 104) 120),Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5044 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,(R Z6402 u88 88),Z1003,Z1003⟩,Z1835,(R Z2994 u124 124)⟩,⟨⟨(R u72 Z178 72),Z5330,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1197 u88 88),Z6807,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2189,Z3491⟩,⟨⟨Z495,(R (R Z5644 u60 60) u124 124),Z495,Z495⟩,⟨Z1419,Z7363,Z1419,Z1419⟩,Z2452,Z3866⟩,⟨⟨(R Z617 u80 80),(R Z6054 u88 88),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z7508 u88 88),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R (R Z2653 u56 56) u60 60),Z4422⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5107 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1036 u88 88),(R Z6474 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z1870 u104 104),Z3169⟩,⟨⟨Z244,(R (R Z5415 u60 60) u124 124),Z244,Z244⟩,⟨Z1304,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1304,Z1304⟩,Z2241,Z3564⟩,⟨⟨Z511,(R (R Z5735 u60 60) u124 124),Z511,Z511⟩,⟨(R Z1465 u124 124),(R (R Z7414 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2516 113),Z4102⟩,⟨⟨(R Z772 u80 80),(R Z6138 u104 104),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7569 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2754,(R Z4558 u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5163,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,Z6574,Z1108,Z1108⟩,Z1983,(R u127 Z3294 127)⟩,⟨⟨Z293,Z5489,Z293,Z293⟩,⟨Z1351,Z7092,Z1351,Z1351⟩,Z2279,Z3641⟩,⟨⟨Z551,(R (R Z5799 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1496 93),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2550 113),Z4254⟩,⟨⟨Z926,Z6218,Z926,Z926⟩,⟨Z1760,(R Z7659 u88 88),Z1760,Z1760⟩,(R u127 (R u120 Z2815 120) 127),(R (R Z4722 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5263,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z6666,Z1148,Z1148⟩,(R u109 Z2122 109),Z3373⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R Z5578 u60 60) u124 124),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1385,Z7245,Z1385,Z1385⟩,(R u46 (R u45 Z2331 45) 46),Z3756⟩,⟨⟨Z579,(R (R Z5854 u60 60) u124 124),Z579,Z579⟩,⟨(R u93 Z1535 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2591 49),Z4334⟩,⟨⟨Z986,(R (R Z6314 u16 16) u80 80),Z986,Z986⟩,⟨Z1819,Z7776,Z1819,Z1819⟩,(R u113 Z2921 113),Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5071,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1007,Z6422,Z1007,Z1007⟩,Z1847,(R Z2998 u124 124)⟩,⟨⟨Z183,Z5335,Z183,Z183⟩,⟨Z1203,(R Z6828 u88 88),Z1203,Z1203⟩,(R (R Z2211 u41 41) u47 47),Z3500⟩,⟨⟨Z499,(R Z5664 u103 103),Z499,Z499⟩,⟨Z1430,(R (R Z7401 u16 16) u80 80),Z1430,Z1430⟩,(R u49 Z2490 49),Z4050⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6070 u104 104),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,Z7512,Z1606,Z1606⟩,(R u120 Z2666 120),(R (R Z4458 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5118,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1041 u88 88),Z6494,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z1924,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R Z273 u8 8),(R (R Z5440 u60 60) u124 124),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1322,Z7054,Z1322,Z1322⟩,Z2247,Z3577⟩,⟨⟨Z522,(R (R Z5750 u60 60) u124 124),Z522,Z522⟩,⟨(R u29 Z1473 29),(R (R Z7420 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2520 113),Z4128⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6154,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7582,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 Z2771 120),Z4582⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5175 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1117,(R Z6602 u104 104),Z1117,Z1117⟩,(R (R Z2001 u37 37) u47 47),(R u120 Z3305 120)⟩,⟨⟨(R Z323 u8 8),Z5516,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1357,Z7174,Z1357,Z1357⟩,(R Z2289 u124 124),Z3647⟩,⟨⟨Z557,(R (R Z5808 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1502 29),(R (R Z7440 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2554 113),Z4262⟩,⟨⟨Z932,(R Z6246 u88 88),Z932,Z932⟩,⟨Z1765,(R Z7686 u88 88),Z1765,Z1765⟩,(R u127 (R u120 Z2822 120) 127),Z4932⟩⟩,⟨⟨⟨Z141,(R (R Z5282 u60 60) u124 124),Z141,Z141⟩,⟨Z1154,(R (R Z6779 u16 16) u80 80),Z1154,Z1154⟩,Z2151,Z3390⟩,⟨⟨(R u65 Z447 65),Z5601,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,(R (R Z7296 u16 16) u80 80),Z1402,Z1402⟩,(R u46 (R u45 Z2335 45) 46),Z3795⟩,⟨⟨(R Z588 u16 16),(R (R Z5970 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z7482 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2605 113),Z4352⟩,⟨⟨Z991,(R (R Z6330 u16 16) u80 80),Z991,Z991⟩,⟨Z1823,(R Z7802 u104 104),Z1823,Z1823⟩,(R u113 Z2934 113),(R (R Z5009 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5026 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z996,Z6358,Z996,Z996⟩,Z1828,Z2979⟩,⟨⟨(R Z166 u8 8),Z5298,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1169,(R (R Z6784 u16 16) u80 80),Z1169,Z1169⟩,Z2178,Z3460⟩,⟨⟨Z475,(R (R Z5614 u60 60) u124 124),Z475,Z475⟩,⟨Z1411,Z7310,Z1411,Z1411⟩,(R u127 (R u109 Z2411 109) 127),Z3821⟩,⟨⟨Z605,(R Z5998 u104 104),Z605,Z605⟩,⟨(R u29 Z1567 29),Z7498,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2616 113),Z4382⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5093,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1019,Z6442,Z1019,Z1019⟩,Z1859,(R u127 Z3037 127)⟩,⟨⟨(R u1 Z195 1),(R (R Z5370 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R Z6856 u104 104),Z1254,Z1254⟩,Z2224,Z3531⟩,⟨⟨Z504,(R (R Z5699 u60 60) u124 124),Z504,Z504⟩,⟨Z1451,(R (R Z7406 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2509 113),Z4070⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6106,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R Z1631 u16 16),Z7533,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2708 113),(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5141,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z6534,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1957,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u72 Z285 72),(R (R Z5470 u60 60) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1336,(R (R Z7077 u16 16) u80 80),Z1336,Z1336⟩,Z2257,Z3615⟩,⟨⟨Z542,(R (R Z5776 u60 60) u124 124),Z542,Z542⟩,⟨(R u93 Z1486 93),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2525 49),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z894,(R Z6186 u88 88),Z894,Z894⟩,⟨Z1723,(R Z7634 u88 88),Z1723,Z1723⟩,(R u120 Z2776 120),(R (R Z4610 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5190 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1138,(R Z6622 u104 104),Z1138,Z1138⟩,(R (R Z2053 u8 8) u56 56),Z3335⟩,⟨⟨(R u72 Z332 72),Z5552,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1368,(R (R Z7195 u16 16) u80 80),Z1368,Z1368⟩,(R u109 Z2319 109),Z3690⟩,⟨⟨Z562,(R (R (R Z5825 u60 60) u103 103) u124 124),Z562,Z562⟩,⟨(R u93 Z1528 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2576 49),Z4288⟩,⟨⟨Z959,Z6278,Z959,Z959⟩,⟨Z1800,(R Z7741 u104 104),Z1800,Z1800⟩,(R u120 Z2877 120),Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5039 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1000,Z6382,Z1000,Z1000⟩,Z1832,Z2991⟩,⟨⟨(R u72 Z174 72),Z5313,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1193,Z6795,Z1193,Z1193⟩,(R Z2185 u110 110),Z3465⟩,⟨⟨Z489,Z5633,Z489,Z489⟩,⟨Z1415,Z7317,Z1415,Z1415⟩,(R u127 (R u109 Z2424 109) 127),Z3854⟩,⟨⟨(R Z612 u80 80),(R (R Z6042 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z7503 u88 88),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R (R Z2650 u56 56) u60 60),(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5100,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,(R (R Z6462 u88 88) u104 104),Z1030,Z1030⟩,(R Z1866 u104 104),(R u127 Z3043 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z5387 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2236,Z3543⟩,⟨⟨Z508,(R (R Z5722 u60 60) u124 124),Z508,Z508⟩,⟨(R Z1462 u124 124),(R (R Z7410 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2513 113),Z4086⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z6122 u88 88),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1653 u80 80) u88 88),Z7556,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2726 113),Z4536⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5146,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z6550,Z1095,Z1095⟩,(R (R Z1974 u104 104) u110 110),Z3264⟩,⟨⟨(R u72 Z289 72),Z5479,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1347,Z7086,Z1347,Z1347⟩,(R Z2268 u60 60),Z3635⟩,⟨⟨Z546,(R (R (R Z5793 u60 60) u103 103) u124 124),Z546,Z546⟩,⟨(R u93 Z1491 93),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2530 49),Z4210⟩,⟨⟨Z922,(R Z6202 u104 104),Z922,Z922⟩,⟨Z1753,(R Z7639 u88 88),Z1753,Z1753⟩,Z2787,(R (R Z4684 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5244 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),Z6654,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2115 109),Z3353⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R Z5559 u103 103),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1382,(R (R Z7199 u16 16) u80 80),Z1382,Z1382⟩,(R u109 Z2326 109),Z3725⟩,⟨⟨Z568,(R (R Z5844 u60 60) u124 124),Z568,Z568⟩,⟨(R u93 Z1532 93),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2587 49),Z4318⟩,⟨⟨Z970,(R (R (R Z6302 u16 16) u80 80) u88 88),Z970,Z970⟩,⟨Z1815,(R Z7769 u104 104),Z1815,Z1815⟩,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z4983 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5048 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,Z6410,Z1004,Z1004⟩,Z1836,(R Z2995 u124 124)⟩,⟨⟨(R u72 Z179 72),Z5331,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1198 u88 88),Z6815,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2197,Z3495⟩,⟨⟨Z496,(R (R Z5650 u60 60) u124 124),Z496,Z496⟩,⟨Z1424,(R (R Z7398 u16 16) u80 80),Z1424,Z1424⟩,(R (R (R Z2483 u80 80) u104 104) u110 110),Z3868⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6058,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1593 93),(R Z7509 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2654 u56 56) u60 60),Z4426⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5110,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1037 u88 88),(R Z6478 u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u109 Z1905 109),(R (R Z3205 u110 110) u125 125)⟩,⟨⟨Z247,(R Z5423 u103 103),Z247,Z247⟩,⟨Z1307,(R (R Z6941 u16 16) u80 80),Z1307,Z1307⟩,Z2242,Z3566⟩,⟨⟨Z512,Z5736,Z512,Z512⟩,⟨(R u29 Z1468 29),(R (R Z7417 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2517 113),(R (R Z4110 u60 60) u124 124)⟩,⟨⟨(R Z773 u80 80),Z6142,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7572 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u120 Z2762 120),(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5165 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,Z6578,Z1111,Z1111⟩,Z1984,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z298,Z5492,Z298,Z298⟩,⟨Z1354,Z7093,Z1354,Z1354⟩,Z2281,Z3642⟩,⟨⟨Z554,Z5800,Z554,Z554⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7437 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2551 113),Z4256⟩,⟨⟨Z927,(R (R Z6234 u16 16) u80 80),Z927,Z927⟩,⟨Z1761,(R (R Z7664 u88 88) u104 104),Z1761,Z1761⟩,(R u120 Z2817 120),Z4910⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5265 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1149,Z6690,Z1149,Z1149⟩,Z2133,Z3375⟩,⟨⟨(R u1 Z408 1),(R (R Z5584 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,Z7275,Z1394,Z1394⟩,(R u46 (R u45 Z2332 45) 46),Z3763⟩,⟨⟨Z580,(R (R Z5860 u60 60) u124 124),Z580,Z580⟩,⟨(R u93 Z1536 93),(R (R Z7471 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2602 113),Z4336⟩,⟨⟨Z988,(R (R (R Z6318 u16 16) u80 80) u104 104),Z988,Z988⟩,⟨Z1820,Z7779,Z1820,Z1820⟩,(R u113 Z2927 113),(R (R Z4999 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5078,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,Z6426,Z1008,Z1008⟩,Z1848,Z2999⟩,⟨⟨(R u72 Z184 72),Z5347,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1206,(R Z6840 u104 104),Z1206,Z1206⟩,(R (R Z2212 u41 41) u47 47),Z3501⟩,⟨⟨Z500,(R (R Z5669 u60 60) u124 124),Z500,Z500⟩,⟨Z1441,(R (R Z7402 u16 16) u80 80),Z1441,Z1441⟩,(R u49 Z2496 49),Z4058⟩,⟨⟨Z671,Z6074,Z671,Z671⟩,⟨Z1624,Z7513,Z1624,Z1624⟩,(R u120 Z2667 120),Z4470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5122,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,Z6498,Z1042,Z1042⟩,Z1936,(R (R Z3209 u110 110) u125 125)⟩,⟨⟨(R u72 Z275 72),Z5441,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1323,(R (R Z7068 u16 16) u80 80),Z1323,Z1323⟩,Z2249,Z3589⟩,⟨⟨Z531,(R (R Z5758 u60 60) u124 124),Z531,Z531⟩,⟨(R u29 Z1477 29),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2521 113),Z4130⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6170,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7609 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 Z2772 120),(R Z4590 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5176,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1119,(R Z6606 u104 104),Z1119,Z1119⟩,Z2031,Z3319⟩,⟨⟨(R Z325 u8 8),(R (R Z5518 u60 60) u124 124),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1358,(R (R Z7188 u16 16) u80 80),Z1358,Z1358⟩,(R Z2291 u124 124),Z3651⟩,⟨⟨Z558,Z5809,Z558,Z558⟩,⟨(R u29 Z1503 29),(R (R Z7441 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2555 113),Z4276⟩,⟨⟨Z933,Z6254,Z933,Z933⟩,⟨Z1770,(R Z7687 u88 88),Z1770,Z1770⟩,(R u127 Z2831 127),(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5283,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1155,(R (R Z6780 u16 16) u80 80),Z1155,Z1155⟩,Z2156,Z3427⟩,⟨⟨Z455,Z5602,Z455,Z455⟩,⟨Z1406,(R (R Z7300 u16 16) u80 80),Z1406,Z1406⟩,(R u46 (R u45 Z2336 45) 46),Z3797⟩,⟨⟨Z594,Z5974,Z594,Z594⟩,⟨(R u29 Z1555 29),(R Z7489 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2612 113),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨Z992,(R (R Z6334 u16 16) u80 80),Z992,Z992⟩,⟨Z1824,(R Z7812 u104 104),Z1824,Z1824⟩,(R Z2942 u125 125),(R Z5013 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5027,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z997,Z6362,Z997,Z997⟩,Z1829,Z2982⟩,⟨⟨(R Z167 u8 8),(R (R Z5300 u60 60) u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1170,(R (R Z6786 u16 16) u80 80),Z1170,Z1170⟩,Z2182,Z3462⟩,⟨⟨Z478,(R (R Z5622 u60 60) u124 124),Z478,Z478⟩,⟨Z1412,Z7311,Z1412,Z1412⟩,(R u109 Z2412 109),Z3823⟩,⟨⟨Z606,Z6010,Z606,Z606⟩,⟨(R u93 Z1580 93),Z7500,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2617 113),Z4386⟩⟩,⟨⟨⟨Z35,(R Z5094 u103 103),Z35,Z35⟩,⟨Z1023,(R Z6450 u88 88),Z1023,Z1023⟩,Z1860,(R u127 Z3038 127)⟩,⟨⟨(R u65 Z221 65),Z5373,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R Z6857 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2225,Z3536⟩,⟨⟨Z505,(R (R Z5705 u60 60) u124 124),Z505,Z505⟩,⟨Z1453,(R (R Z7407 u16 16) u80 80),Z1453,Z1453⟩,(R u113 Z2510 113),Z4074⟩,⟨⟨(R Z722 u110 110),(R (R Z6110 u16 16) u80 80),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1632 u16 16),Z7534,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2714 113),Z4526⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5142,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R Z6538 u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1969,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u72 Z286 72),(R Z5473 u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1337,Z7082,Z1337,Z1337⟩,Z2260,Z3617⟩,⟨⟨Z543,(R (R Z5780 u60 60) u124 124),Z543,Z543⟩,⟨(R u93 Z1487 93),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2526 49),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z906,Z6190,Z906,Z906⟩,⟨Z1735,(R (R Z7635 u88 88) u104 104),Z1735,Z1735⟩,Z2779,Z4616⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5198,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R Z6626 u104 104),Z1140,Z1140⟩,(R (R Z2054 u8 8) u56 56),Z3339⟩,⟨⟨(R u72 Z334 72),Z5554,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1369,(R (R Z7196 u16 16) u80 80),Z1369,Z1369⟩,(R u109 Z2321 109),Z3691⟩,⟨⟨Z563,(R (R (R Z5829 u60 60) u103 103) u124 124),Z563,Z563⟩,⟨(R u93 Z1529 93),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2577 49),Z4292⟩,⟨⟨Z960,Z6282,Z960,Z960⟩,⟨(R Z1812 u103 103),(R Z7745 u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 (R Z2888 u88 88) 120),(R (R Z4963 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5040,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,Z6386,Z1001,Z1001⟩,Z1833,Z2992⟩,⟨⟨Z175,(R Z5319 u103 103),Z175,Z175⟩,⟨(R Z1195 u88 88),Z6803,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z2187 u110 110),Z3488⟩,⟨⟨Z491,Z5638,Z491,Z491⟩,⟨Z1416,(R Z7342 u88 88),Z1416,Z1416⟩,Z2435,Z3855⟩,⟨⟨(R Z613 u80 80),Z6046,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1590 93),(R Z7505 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2651 u56 56),(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5103,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,(R Z6466 u88 88),Z1031,Z1031⟩,(R Z1867 u104 104),(R u127 Z3044 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5405 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),Z6918,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2237,Z3545⟩,⟨⟨Z509,Z5723,Z509,Z509⟩,⟨(R Z1463 u124 124),(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u113 Z2514 113),Z4094⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6130,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R Z1655 u80 80),Z7565,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2731 u125 125),(R (R Z4542 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5157 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,Z6554,Z1101,Z1101⟩,(R Z1975 u110 110),Z3280⟩,⟨⟨Z290,(R Z5483 u103 103),Z290,Z290⟩,⟨Z1348,Z7089,Z1348,Z1348⟩,Z2270,Z3637⟩,⟨⟨Z547,(R Z5794 u103 103),Z547,Z547⟩,⟨(R u93 Z1493 93),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2532 49),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z923,Z6206,Z923,Z923⟩,⟨Z1755,(R Z7642 u88 88),Z1755,Z1755⟩,(R Z2810 u56 56),(R (R Z4698 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5249,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),Z6658,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2116 109),Z3357⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R Z5560 u103 103),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1383,(R Z7203 u88 88),Z1383,Z1383⟩,(R (R (R u109 Z2328 109) u110 110) u125 125),Z3729⟩,⟨⟨Z569,Z5845,Z569,Z569⟩,⟨(R u93 Z1533 93),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2588 49),Z4330⟩,⟨⟨Z984,(R (R Z6306 u16 16) u80 80),Z984,Z984⟩,⟨(R Z1817 u103 103),(R Z7770 u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120),Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5054 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,Z6414,Z1005,Z1005⟩,Z1837,(R Z2996 u124 124)⟩,⟨⟨(R u72 Z180 72),(R Z5332 u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1199 u88 88),(R Z6818 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2198,Z3496⟩,⟨⟨Z497,Z5658,Z497,Z497⟩,⟨Z1425,(R (R (R Z7399 u16 16) u80 80) u88 88),Z1425,Z1425⟩,(R (R (R Z2485 u80 80) u104 104) u110 110),Z3875⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6062,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z7510 u88 88),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u120 Z2660 120),Z4430⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5112 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),(R Z6486 u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z1906 109),(R Z3206 u125 125)⟩,⟨⟨Z267,Z5426,Z267,Z267⟩,⟨Z1316,(R (R Z7038 u16 16) u80 80),Z1316,Z1316⟩,Z2243,Z3574⟩,⟨⟨Z518,(R (R Z5740 u60 60) u124 124),Z518,Z518⟩,⟨(R u29 Z1469 29),(R (R Z7418 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2518 113),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨(R Z774 u80 80),Z6146,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7575 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u120 Z2763 120),Z4562⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z6582,Z1114,Z1114⟩,Z1987,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨Z300,(R (R Z5500 u60 60) u124 124),Z300,Z300⟩,⟨Z1355,(R Z7107 u88 88),Z1355,Z1355⟩,Z2283,Z3644⟩,⟨⟨Z555,Z5802,Z555,Z555⟩,⟨Z1500,(R (R Z7438 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2552 113),Z4258⟩,⟨⟨Z930,Z6238,Z930,Z930⟩,⟨Z1762,(R Z7672 u88 88),Z1762,Z1762⟩,(R u127 (R u120 Z2818 120) 127),Z4916⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5269 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1151,Z6694,Z1151,Z1151⟩,Z2136,Z3384⟩,⟨⟨(R u65 Z434 65),(R Z5590 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R (R Z7293 u16 16) u80 80),Z1395,Z1395⟩,(R u46 (R u45 Z2333 45) 46),Z3793⟩,⟨⟨Z581,(R (R Z5866 u60 60) u124 124),Z581,Z581⟩,⟨Z1552,(R (R Z7473 u16 16) u80 80),Z1552,Z1552⟩,(R u113 Z2603 113),(R Z4338 u103 103)⟩,⟨⟨Z989,(R (R Z6322 u16 16) u80 80),Z989,Z989⟩,⟨Z1821,(R Z7797 u104 104),Z1821,Z1821⟩,(R u113 Z2928 113),Z5005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5083,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,Z6430,Z1009,Z1009⟩,Z1853,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨(R u72 Z185 72),(R (R Z5349 u60 60) u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1212,(R Z6848 u104 104),Z1212,Z1212⟩,Z2219,Z3503⟩,⟨⟨Z501,Z5675,Z501,Z501⟩,⟨Z1445,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1445,Z1445⟩,(R u49 Z2498 49),Z4060⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z6078,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1627 u16 16),Z7516,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u120 Z2673 120),(R (R Z4502 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5124 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R Z6502 u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1937,(R u127 Z3242 127)⟩,⟨⟨(R u72 Z276 72),Z5459,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1327,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1327,Z1327⟩,Z2251,Z3591⟩,⟨⟨Z536,(R Z5762 u103 103),Z536,Z536⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,Z2522,Z4134⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6174 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7622,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 Z2773 120),Z4594⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5180 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1127,(R Z6610 u104 104),Z1127,Z1127⟩,Z2032,Z3320⟩,⟨⟨(R u72 Z328 72),Z5527,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1359,(R (R Z7189 u16 16) u80 80),Z1359,Z1359⟩,(R Z2293 u124 124),Z3684⟩,⟨⟨Z559,(R (R Z5814 u60 60) u124 124),Z559,Z559⟩,⟨(R u29 Z1504 29),(R (R Z7443 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2556 113),Z4280⟩,⟨⟨Z934,Z6258,Z934,Z934⟩,⟨Z1788,Z7715,Z1788,Z1788⟩,(R u120 Z2867 120),Z4942⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5293,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1158,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1158,Z1158⟩,Z2165,Z3430⟩,⟨⟨Z459,Z5603,Z459,Z459⟩,⟨Z1407,Z7307,Z1407,Z1407⟩,(R u46 (R u45 Z2337 45) 46),Z3799⟩,⟨⟨Z599,Z5978,Z599,Z599⟩,⟨(R u29 Z1556 29),Z7490,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2613 113),Z4370⟩,⟨⟨Z993,(R (R Z6342 u16 16) u80 80),Z993,Z993⟩,⟨Z1825,Z7822,Z1825,Z1825⟩,Z2946,(R (R Z5018 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5036,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z998,Z6366,Z998,Z998⟩,Z1830,Z2989⟩,⟨⟨(R u72 Z172 72),(R (R Z5304 u60 60) u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1172,(R (R Z6787 u16 16) u80 80),Z1172,Z1172⟩,(R Z2183 u110 110),Z3463⟩,⟨⟨Z486,Z5623,Z486,Z486⟩,⟨Z1413,Z7314,Z1413,Z1413⟩,(R u127 (R u109 Z2420 109) 127),Z3825⟩,⟨⟨Z607,Z6030,Z607,Z607⟩,⟨(R u93 Z1581 93),(R Z7501 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2628,Z4388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5095,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z6454 u88 88),Z1025,Z1025⟩,Z1864,Z3041⟩,⟨⟨(R u65 Z226 65),(R Z5374 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R Z6860 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2231,Z3540⟩,⟨⟨Z506,(R (R Z5714 u60 60) u124 124),Z506,Z506⟩,⟨Z1456,(R (R Z7408 u16 16) u80 80),Z1456,Z1456⟩,(R u113 Z2511 113),Z4078⟩,⟨⟨Z724,Z6114,Z724,Z724⟩,⟨Z1639,Z7546,Z1639,Z1639⟩,(R u113 Z2719 113),Z4530⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5143,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z6542,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z1971 u104 104) u110 110),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u72 Z287 72),Z5476,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1345,Z7084,Z1345,Z1345⟩,(R Z2263 u60 60),Z3632⟩,⟨⟨Z544,(R (R Z5786 u60 60) u124 124),Z544,Z544⟩,⟨(R u93 Z1489 93),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2528 49),Z4192⟩,⟨⟨Z907,Z6194,Z907,Z907⟩,⟨Z1736,(R Z7637 u88 88),Z1736,Z1736⟩,Z2780,Z4654⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5217,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),Z6630,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R (R Z2055 u8 8) u56 56),Z3351⟩,⟨⟨(R Z352 u103 103),(R (R Z5556 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1380,(R (R Z7197 u16 16) u80 80),Z1380,Z1380⟩,(R u109 Z2322 109),Z3719⟩,⟨⟨Z565,(R (R (R Z5835 u60 60) u103 103) u124 124),Z565,Z565⟩,⟨(R u93 Z1530 93),(R (R Z7454 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2578 49),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨Z962,(R (R Z6294 u16 16) u80 80),Z962,Z962⟩,⟨(R Z1813 u103 103),Z7751,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z4976 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5042,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z6390,Z1002,Z1002⟩,Z1834,(R Z2993 u124 124)⟩,⟨⟨Z176,Z5322,Z176,Z176⟩,⟨(R Z1196 u88 88),Z6805,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R Z2188 u110 110),Z3489⟩,⟨⟨Z492,(R (R Z5640 u60 60) u124 124),Z492,Z492⟩,⟨Z1418,Z7346,Z1418,Z1418⟩,(R u46 Z2449 46),Z3861⟩,⟨⟨(R Z614 u80 80),Z6050,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1591 93),(R Z7506 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2652 u60 60),Z4414⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5106,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1035,(R Z6470 u88 88),Z1035,Z1035⟩,(R Z1869 u104 104),(R Z3049 u124 124)⟩,⟨⟨(R u65 Z239 65),(R (R Z5409 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1293 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2238,Z3547⟩,⟨⟨Z510,(R (R (R Z5729 u60 60) u103 103) u124 124),Z510,Z510⟩,⟨(R Z1464 u124 124),(R (R Z7412 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2515 113),Z4096⟩,⟨⟨(R Z771 u80 80),Z6134,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7567 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2734,Z4556⟩⟩,⟨⟨⟨Z88,(R (R Z5162 u60 60) u124 124),Z88,Z88⟩,⟨Z1107,(R Z6570 u104 104),Z1107,Z1107⟩,(R (R Z1976 u104 104) u110 110),(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨Z291,(R (R (R Z5485 u60 60) u103 103) u124 124),Z291,Z291⟩,⟨Z1349,Z7091,Z1349,Z1349⟩,Z2272,Z3639⟩,⟨⟨Z550,Z5797,Z550,Z550⟩,⟨(R u93 Z1494 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2549 113),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z925,Z6210,Z925,Z925⟩,⟨Z1756,(R Z7651 u88 88),Z1756,Z1756⟩,(R (R Z2812 u56 56) u63 63),(R (R Z4700 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5253,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),Z6662,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2121 109),Z3359⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z5572,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1384,(R Z7237 u88 88),Z1384,Z1384⟩,(R u46 (R u45 Z2330 45) 46),Z3732⟩,⟨⟨Z575,(R (R Z5850 u60 60) u124 124),Z575,Z575⟩,⟨(R u93 Z1534 93),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2589 49),Z4332⟩,⟨⟨Z985,(R (R Z6310 u16 16) u80 80),Z985,Z985⟩,⟨Z1818,(R Z7773 u104 104),Z1818,Z1818⟩,(R u49 Z2895 49),(R (R Z4988 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5070 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,(R Z6418 u104 104),Z1006,Z1006⟩,Z1838,Z2997⟩,⟨⟨Z182,Z5334,Z182,Z182⟩,⟨Z1202,(R Z6826 u88 88),Z1202,Z1202⟩,Z2209,Z3498⟩,⟨⟨Z498,(R (R Z5660 u60 60) u124 124),Z498,Z498⟩,⟨Z1427,(R (R Z7400 u16 16) u80 80),Z1427,Z1427⟩,(R (R (R Z2487 u80 80) u104 104) u110 110),Z3881⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6066,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z7511 u88 88),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u120 Z2661 120),Z4450⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5116,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1040 u88 88),(R Z6490 u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R Z1920 u103 103),(R (R Z3207 u110 110) u125 125)⟩,⟨⟨(R Z270 u8 8),Z5438,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1321,Z7039,Z1321,Z1321⟩,Z2246,Z3575⟩,⟨⟨Z519,(R (R Z5744 u60 60) u124 124),Z519,Z519⟩,⟨(R u29 Z1470 29),(R (R Z7419 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2519 113),Z4126⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6150,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7577 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 Z2764 120),(R (R Z4578 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5173,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1116,Z6586,Z1116,Z1116⟩,Z1996,(R u120 Z3304 120)⟩,⟨⟨Z320,(R (R Z5506 u60 60) u124 124),Z320,Z320⟩,⟨Z1356,Z7138,Z1356,Z1356⟩,Z2286,Z3645⟩,⟨⟨Z556,(R (R Z5804 u60 60) u124 124),Z556,Z556⟩,⟨(R u29 Z1501 29),(R (R Z7439 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2553 113),Z4260⟩,⟨⟨Z931,Z6242,Z931,Z931⟩,⟨Z1763,(R Z7677 u88 88),Z1763,Z1763⟩,(R u120 Z2820 120),(R (R Z4918 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5280,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1153,(R (R Z6749 u16 16) u80 80),Z1153,Z1153⟩,Z2150,Z3385⟩,⟨⟨(R u65 Z446 65),(R (R Z5595 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,(R (R (R Z7295 u16 16) u80 80) u88 88),Z1396,Z1396⟩,(R u46 (R u45 Z2334 45) 46),Z3794⟩,⟨⟨Z585,Z5954,Z585,Z585⟩,⟨Z1553,(R (R Z7480 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2604 113),(R Z4340 u103 103)⟩,⟨⟨Z990,(R (R Z6326 u16 16) u80 80),Z990,Z990⟩,⟨Z1822,(R Z7800 u104 104),Z1822,Z1822⟩,(R u113 Z2933 113),Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5085 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,Z6434,Z1017,Z1017⟩,Z1854,(R Z3023 u60 60)⟩,⟨⟨(R u72 Z186 72),Z5353,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6849,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2222,Z3506⟩,⟨⟨Z502,(R (R Z5677 u60 60) u124 124),Z502,Z502⟩,⟨Z1447,(R (R Z7404 u16 16) u80 80),Z1447,Z1447⟩,(R u113 Z2506 113),Z4062⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6082,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1629 u16 16),Z7522,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R Z2678 u124 124),Z4514⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5133,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z6510,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1940,(R u127 Z3246 127)⟩,⟨⟨(R u72 Z277 72),(R (R Z5461 u60 60) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1328,(R (R Z7071 u16 16) u80 80),Z1328,Z1328⟩,Z2253,Z3613⟩,⟨⟨Z539,(R (R (R Z5765 u60 60) u103 103) u124 124),Z539,Z539⟩,⟨(R u93 Z1484 93),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2523 49),Z4146⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6178,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7631,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 Z2774 120),Z4596⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5181,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1128,(R Z6614 u104 104),Z1128,Z1128⟩,Z2035,Z3328⟩,⟨⟨(R u72 Z329 72),Z5537,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1360,(R (R (R Z7190 u16 16) u80 80) u88 88),Z1360,Z1360⟩,(R Z2294 u124 124),Z3688⟩,⟨⟨Z560,(R Z5818 u103 103),Z560,Z560⟩,⟨(R u29 Z1505 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2557 113),(R Z4282 u103 103)⟩,⟨⟨Z936,(R Z6262 u104 104),Z936,Z936⟩,⟨Z1789,(R Z7733 u104 104),Z1789,Z1789⟩,(R u120 Z2868 120),(R (R Z4949 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5295 u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1160,(R (R Z6782 u16 16) u80 80),Z1160,Z1160⟩,Z2176,Z3434⟩,⟨⟨Z471,(R (R Z5605 u60 60) u124 124),Z471,Z471⟩,⟨Z1408,(R Z7308 u88 88),Z1408,Z1408⟩,(R u46 (R u45 Z2338 45) 46),Z3800⟩,⟨⟨Z600,(R Z5982 u88 88),Z600,Z600⟩,⟨(R u29 Z1564 29),Z7492,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2614 113),Z4374⟩,⟨⟨Z994,Z6350,Z994,Z994⟩,⟨Z1826,Z7832,Z1826,Z1826⟩,Z2965,(R Z5021 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17807 ok17807)
