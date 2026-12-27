import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s39499 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056435) (lf 1130522266879852612) (lf 57349)) (node (lf 1302559) (lf 10469531676) (lf 9002803823975835500566) (lf 1302559)) (node (lf 135801968418967) (lf 9297942725255005323292) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687688) (lf 8265060184905422045248) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 110512261111943) (lf 3408153) (lf 8707502788712033533960) (lf 110512261111943)) (node (lf 127004935774343) (lf 1008901980485607470) (lf 882802288686039088) (lf 127004935774343)) (node (lf 4228243487) (lf 7896107270340352737310) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1130480481410842632) (lf 1843297) (lf 1843297))) (node (node (lf 96217938927759) (lf 3293509) (lf 8781713103371979554824) (lf 96217938927759)) (node (lf 130303739076749) (lf 1144030866671910996) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532526851584983048) (lf 7895990184446622285868) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040911015) (lf 738675560569667598) (lf 16040911015) (lf 16040911015))) (node (node (lf 954848892909928580) (lf 3252619) (lf 8707691943194918322190) (lf 954848892909928580)) (node (lf 864788446912544912) (lf 7527055287578597376016) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 64327135158341) (lf 9371846805035894243374) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946225) (lf 1130500274499485732) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1597579) (lf 140204310388927) (lf 138004547862598) (lf 1597579)) (node (lf 12953297041) (lf 1008893184392585246) (lf 9076770944255903072278) (lf 12953297041)) (node (lf 1405158271937331252) (lf 7822320292945868685340) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810587) (lf 954873079682203720) (lf 1810587) (lf 1810587))) (node (node (lf 11476787339) (lf 3195173) (lf 8707538817509052563464) (lf 11476787339)) (node (lf 128105521160359) (lf 963877534855512118) (lf 882806686732550200) (lf 128105521160359)) (node (lf 11806208975238779568176) (lf 10604118046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 1130511267736879112) (lf 1990885) (lf 1990885))) (node (node (lf 1224988445433233416) (lf 3539277) (lf 7969669056758351577100) (lf 1224988445433233416)) (node (lf 91277957943850287122169870) (lf 138549404860528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 7896071249239915102252) (lf 15772262603) (lf 15772262603)) (node (lf 128108541313192) (lf 1130534357884059662) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 118208171532435) (lf 711647910458277904) (lf 8781713106670514438158) (lf 118208171532435)) (node (lf 1482805) (lf 864770300809052176) (lf 1482805) (lf 1482805)) (node (lf 134704470319253) (lf 11677859886) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 1130511269750145062) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 1062977065811017832) (lf 10000343173)) (node (lf 1351717) (lf 109962438402120) (lf 7969822192339821985828) (lf 1351717)) (node (lf 1007679) (lf 9298167905236374257692) (lf 1007679) (lf 1007679)) (node (lf 6241820749) (lf 138552156323916) (lf 6241820749) (lf 6241820749))) (node (node (lf 112709673787531) (lf 3408175) (lf 6789194527430081380360) (lf 112709673787531)) (node (lf 8560118009301034123400) (lf 13087801408) (lf 972885277557702724) (lf 8560118009301034123400)) (node (lf 97926090784102505085681668) (lf 819754099502661684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 698139315498287116) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731940489) (lf 3473755) (lf 7969876222341210996748) (lf 9731940489)) (node (lf 8781442908838841073806) (lf 6641530507245635469328) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758931085) (lf 8265105209906579554348) (lf 13758931085) (lf 13758931085)) (node (lf 62129722466349) (lf 1130522263658627092) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5972877321) (lf 1008885487811190800) (lf 8560036929110215540756) (lf 5972877321)) (node (lf 134702322573477) (lf 1008885488885170192) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 116560312827956) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664330421) (lf 1130504673351368752) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617368583) (lf 3358987) (lf 1108016360619688046) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 900827139401121836) (lf 9002803832771928522790) (lf 8412526040113757855906)) (node (lf 4362575901) (lf 94568603549726) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 138552827412566) (lf 1826911) (lf 1826911))) (node (node (lf 7527046286980775231620) (lf 3359035) (lf 8707745983091911983112) (lf 7527046286980775231620)) (node (lf 59926672416781) (lf 954875276826345539) (lf 1071975465952673862) (lf 59926672416781)) (node (lf 12027664485213765386246) (lf 14228455508) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 85221546967052) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161436819) (lf 3506539) (lf 6493929531958414721038) (lf 14161436819)) (node (lf 11216124835161333678124) (lf 963862688898400272) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101173961) (lf 7527091332868290822190) (lf 15101173961) (lf 15101173961)) (node (lf 1135037413527748780) (lf 1130511268676403222) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1286299) (lf 878297595318222876) (lf 9002893894868871446548) (lf 1286299)) (node (lf 65424633159703) (lf 11275567132) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 954863184077553718) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323383) (lf 882806692436803640) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389566557) (lf 1130533261996294212) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 1144003926019784732) (lf 8560117995003019984918) (lf 10551960982613777399822)) (node (lf 135801968320663) (lf 8264952078723155656732) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 963875880890449984) (lf 761931) (lf 761931))) (node (node (lf 756683911430455428) (lf 3391773) (lf 6051198663690790535176) (lf 756683911430455428)) (node (lf 8486322024707362447522) (lf 11678277678) (lf 9002893910262034235440) (lf 8486322024707362447522)) (node (lf 12953575599) (lf 112160789856286) (lf 12953575599) (lf 12953575599)) (node (lf 1843421) (lf 1130484879457419272) (lf 1843421) (lf 1843421))) (node (node (lf 10671480971) (lf 3227975) (lf 6124958620587021942796) (lf 10671480971)) (node (lf 1062944631225090188) (lf 123156241973344) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906181) (lf 9297942734051098345516) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 1130500273023090702) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 954862087519248516) (lf 3187075) (lf 8707745986390446866446) (lf 954862087519248516)) (node (lf 3691421747) (lf 783705507516235792) (lf 3691421747) (lf 3691421747)) (node (lf 64327672045637) (lf 112161863598126) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584194665) (lf 137999715713060) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1089541) (lf 1148555359906676926) (lf 138005084799046) (lf 1089541)) (node (lf 105563720745104) (lf 10603749406) (lf 6789149506826970382372) (lf 105563720745104)) (node (lf 106115288703145) (lf 8265060165114212745244) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 138551887888456) (lf 1826971) (lf 1826971))) (node (node (lf 24740152582155) (lf 3326245) (lf 738665110377365512) (lf 24740152582155)) (node (lf 128104984289445) (lf 900827140743299136) (lf 972878680487936056) (lf 128104984289445)) (node (lf 12953526449) (lf 783720904437121068) (lf 12953526449) (lf 12953526449)) (node (lf 1990887) (lf 1130522262853320712) (lf 1990887) (lf 1990887))) (node (node (lf 79724190736521) (lf 3473749) (lf 9002749775282748817420) (lf 79724190736521)) (node (lf 97318524510351) (lf 139646433361987) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 9371810775139363586092) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 738675560972320788) (lf 7315742795) (lf 7315742795))) (node (node (lf 118209782210711) (lf 878296495001272336) (lf 7231799298206673846292) (lf 118209782210711)) (node (lf 31339638464533) (lf 7896107262643771342864) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 100067638165556) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329415221) (lf 1130522264866586662) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 11074117765) (lf 3293443) (lf 1099005862830047336) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 123156577386563) (lf 8560172045895129923620) (lf 10773348923200854310916)) (node (lf 1564843) (lf 1144000075715706908) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 117661971955796) (lf 6241755165) (lf 6241755165))) (node (node (lf 95117487743109) (lf 3211569) (lf 8560081958509419560968) (lf 95117487743109)) (node (lf 3020251147) (lf 1144019866924638272) (lf 1098986069003124804) (lf 3020251147)) (node (lf 117111747322053) (lf 12080971828) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1130485979237498892) (lf 7852564549) (lf 7852564549))) (node (node (lf 11879456905) (lf 3408225) (lf 1044912086343794700) (lf 11879456905)) (node (lf 1450033) (lf 756691608480759824) (lf 1450033) (lf 1450033)) (node (lf 1958091) (lf 123156845821996) (lf 1958091) (lf 1958091)) (node (lf 139104127639757) (lf 1071941933398343700) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5973155861) (lf 10939924496) (lf 7969786154746709934100) (lf 5973155861)) (node (lf 134702591025301) (lf 1143993478645940240) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 123157382692916) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513849524) (lf 138000521019440) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4765048839) (lf 3244301) (lf 6493884492663606050824) (lf 4765048839)) (node (lf 1368103) (lf 1008900885470511148) (lf 7969876236634862157862) (lf 1368103)) (node (lf 4094009373) (lf 95668115193886) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 1144037459111051360) (lf 8523604055) (lf 8523604055))) (node (node (lf 25839664226315) (lf 3506491) (lf 1044909887320539144) (lf 25839664226315)) (node (lf 90673421184014633310388236) (lf 13690830915) (lf 1099008059235991622) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 15033761888) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1044920335097200652) (lf 7047274567) (lf 7047274567))) (node (node (lf 29139004465171) (lf 3309933) (lf 6789140487533087719438) (lf 29139004465171)) (node (lf 97318524526761) (lf 6715389541134645952528) (lf 97318524526761) (lf 97318524526761)) (node (lf 123158994157712) (lf 7379562416274619760686) (lf 123158994157712) (lf 123158994157712)) (node (lf 69826438291503) (lf 1130522263792844822) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1286173) (lf 864776894858919964) (lf 9002983966861419020308) (lf 1286173)) (node (lf 93696104703966975552176150) (lf 7527046286976412385308) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401673) (lf 117659958689846) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280365750) (lf 1130522266074546232) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1335429) (lf 139105000128748) (lf 1130537660042870852) (lf 1335429)) (node (lf 12819095695) (lf 774708756708950046) (lf 882787995034877974) (lf 12819095695)) (node (lf 9076626847213796245654) (lf 7896026204447548293148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007711) (lf 123158187999296) (lf 1007711) (lf 1007711))) (node (node (lf 900812294115631238) (lf 3522845) (lf 7969660047360073564168) (lf 900812294115631238)) (node (lf 97318121824421) (lf 954862087988478004) (lf 1071953475719970864) (lf 97318121824421)) (node (lf 12819292319) (lf 8265105202209998159902) (lf 12819292319) (lf 12819292319)) (node (lf 827459) (lf 1130493675550572552) (lf 827459) (lf 827459))) (node (node (lf 11745222791) (lf 3424585) (lf 6124985642184786214924) (lf 11745222791)) (node (lf 26941189316623) (lf 15033172035) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564270217) (lf 8264952087519248678956) (lf 14564270217) (lf 14564270217)) (node (lf 1621357445551800392) (lf 85221681184782) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 5838659603) (lf 3416479) (lf 1062927584633339918) (lf 5838659603)) (node (lf 7717969971) (lf 7379508356586416799760) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632852) (lf 116559910174766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992432) (lf 1130533259848810532) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 4630585349) (lf 8523849793) (lf 1130531064315183192) (lf 4630585349)) (node (lf 123158188507280) (lf 1144003926154002462) (lf 792723699068698660) (lf 123158188507280)) (node (lf 105565532897448) (lf 8265096193911231774748) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056395) (lf 9298113888429124780108) (lf 2056395) (lf 2056395))) (node (node (lf 24740957921293) (lf 3260711) (lf 8781388844198808289288) (lf 24740957921293)) (node (lf 101716705222793) (lf 1008911880586788928) (lf 1107986671322316856) (lf 101716705222793)) (node (lf 614467) (lf 954857690277511212) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1130533257969762312) (lf 1925315) (lf 1925315))) (node (node (lf 9731956873) (lf 3424599) (lf 792710504929165324) (lf 9731956873)) (node (lf 131403519221903) (lf 16913031292) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249052438445024641036) (lf 109962706092076) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726059) (lf 792714906532446228) (lf 15906726059) (lf 15906726059))) (node (node (lf 963870386419851410) (lf 864770297789153296) (lf 8707538824106122330132) (lf 963870386419851410)) (node (lf 93089501971846011145191444) (lf 8265060158517142978576) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 105565196386356) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101522781667380) (lf 1130533259983028262) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 1130534364192292972) (lf 13221798021)) (node (lf 95119098552453) (lf 1597608) (lf 1062939679261245476) (lf 95119098552453)) (node (lf 1466523) (lf 900812295054622750) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 14227996756) (lf 16980386013) (lf 16980386013))) (node (node (lf 95118293049477) (lf 3391797) (lf 7231952413996934955016) (lf 95118293049477)) (node (lf 11745452171) (lf 109964249923656) (lf 8781623064364780814404) (lf 11745452171)) (node (lf 8412670172896167502018) (lf 12886278208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 1130494775330652172) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 3195235) (lf 8707908114877520871436) (lf 1204243)) (node (lf 35737416622097) (lf 7084261372214724771856) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040681615) (lf 1135001672419770412) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590573) (lf 738675561106538518) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1261056277933637652) (lf 1134986279256612880) (lf 7231952420594004721684) (lf 1261056277933637652)) (node (lf 1098979476296319124) (lf 6715326497336932417564) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804116164759) (lf 138550545711156) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 1130531061630828592) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134610055) (lf 3293455) (lf 7969624018563054534664) (lf 10134610055)) (node (lf 10847144907794593103878) (lf 11544059948) (lf 9076770953051996094502) (lf 10847144907794593103878)) (node (lf 1564735) (lf 7084369466302363254814) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 16912449648) (lf 1843423) (lf 1843423))) (node (node (lf 25840603750407) (lf 3408193) (lf 1107960283043250184) (lf 25840603750407)) (node (lf 97318390292621) (lf 1144026468625399884) (lf 9003056061838852423768) (lf 97318390292621)) (node (lf 57730333745223) (lf 16912810108) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 1071941932861472780) (lf 7449927719) (lf 7449927719))) (node (node (lf 5704687637) (lf 3342703) (lf 7231916388498450808846) (lf 5704687637)) (node (lf 97318524493969) (lf 7822194185559232315408) (lf 97318524493969) (lf 97318524493969)) (node (lf 16309199059) (lf 105564793733166) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 1130533258909286422) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478164998020038606868) (lf 954852741669879836) (lf 7969732112650693017622) (lf 10478164998020038606868)) (node (lf 105015777091751) (lf 6715398554930970476572) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438565960) (lf 123157516910646) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9372058511608756486326) (lf 1130533261190987832) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 138003205521478) (lf 1335431)) (node (lf 15100797085) (lf 900806791724818462) (lf 972859988790263830) (lf 15100797085)) (node (lf 35737953558581) (lf 8265006121918684200988) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 138551351017536) (lf 1827037) (lf 1827037))) (node (node (lf 80396297311661228071944203) (lf 3473695) (lf 6124994647185017716744) (lf 80396297311661228071944203)) (node (lf 101716705222823) (lf 12080144436) (lf 8707836077074692112432) (lf 101716705222823)) (node (lf 17114325151) (lf 1008893185466564638) (lf 17114325151) (lf 17114325151)) (node (lf 942187) (lf 1130500272620437512) (lf 942187) (lf 942187))) (node (node (lf 9346855575561) (lf 3391821) (lf 666609715362562060) (lf 9346855575561)) (node (lf 34637770711055) (lf 1144037463741677664) (lf 34637770711055) (lf 34637770711055)) (node (lf 7181279307) (lf 9371756731943835041836) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542600) (lf 1044920335231418382) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 30238650327059) (lf 3408255) (lf 8781623034677966864398) (lf 30238650327059)) (node (lf 12282388627) (lf 7379517363785671557136) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771155) (lf 1008901981559586862) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662547) (lf 792724804284579878) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483200005) (lf 8389533793) (lf 1130534362850115672) (lf 2483200005)) (node (lf 1351843) (lf 95668786282531) (lf 9002803831672416895012) (lf 1351843)) (node (lf 499755) (lf 963856089681149980) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 9298167931624653324364) (lf 6510321749) (lf 6510321749))) (node (node (lf 80999653353768227677749252) (lf 3391789) (lf 747672309632122888) (lf 80999653353768227677749252)) (node (lf 6789194545579406164104) (lf 105560633008192) (lf 9002983986652628320312) (lf 6789194545579406164104)) (node (lf 1728707) (lf 900815594260594734) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1130537656016338952) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1187983) (lf 3277145) (lf 9002803818478277361676) (lf 1187983)) (node (lf 131404458746023) (lf 1144052854756982908) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124504285601103884) (lf 112161729380396) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68726792478797) (lf 1130511268542185492) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1543675913) (lf 900827137522073616) (lf 8560027921910960783380) (lf 1543675913)) (node (lf 101716973740197) (lf 954842293356625936) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 918833287546896436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 1130537658029604902) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 1108015261108060268) (lf 1543577607)) (node (lf 125905424130181) (lf 783720904101576748) (lf 8781623046772594769956) (lf 125905424130181)) (node (lf 2056347) (lf 7527046288075924013086) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 123159664394326) (lf 14832803997) (lf 14832803997))) (node (node (lf 6346382602072256233604) (lf 3408183) (lf 9002839845076273135624) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 1135017065582231619) (lf 9003074065242245660740) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 13423149128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 828747552983023628) (lf 15906676933) (lf 15906676933))) (node (node (lf 10134659219) (lf 3228009) (lf 9003083041655174840332) (lf 10134659219)) (node (lf 62126769446957) (lf 774711504548495376) (lf 62126769446957) (lf 62126769446957)) (node (lf 1679505) (lf 9372080991117006307372) (lf 1679505) (lf 1679505)) (node (lf 1135037413930598572) (lf 1130500273559961622) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 237595) (lf 711654507528044572) (lf 8707691946493453205524) (lf 237595)) (node (lf 31339772796967) (lf 774711505353801756) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108004270019068054) (lf 900819988549009462) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 113039213249465437307715638) (lf 1098975076504469552) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1122313) (lf 3522833) (lf 6124958618387998687240) (lf 1122313)) (node (lf 96218610196615) (lf 864786790463569966) (lf 7969822198936891752496) (lf 96218610196615)) (node (lf 8523358271) (lf 819742001116659742) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 85221278965768) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961448981879698046982) (lf 3178821) (lf 9002983960264349253640) (lf 9961448981879698046982)) (node (lf 130303739125901) (lf 14227767363) (lf 9076861052532334362712) (lf 130303739125901)) (node (lf 48933166948361) (lf 6715398563727063498796) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 1107970729880502284) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626117) (lf 3195253) (lf 8707655914397899292686) (lf 99516339626117)) (node (lf 106114751766673) (lf 94567664025616) (lf 106114751766673) (lf 106114751766673)) (node (lf 16309182611) (lf 7896107279136445759534) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 1130537656955863062) (lf 17114718383) (lf 17114718383))) (node (node (lf 14832345237) (lf 89620667564060) (lf 7231916392896497319958) (lf 14832345237)) (node (lf 135802102669479) (lf 7895990175650529263644) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 138550679928886) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007731) (lf 1130538758749208632) (lf 1007731) (lf 1007731)))))) (node (node (node (node (node (lf 90117) (lf 2056427) (lf 1044942876092203076) (lf 90117)) (node (lf 10551816850382935736334) (lf 13087506460) (lf 7231952421693516349462) (lf 10551816850382935736334)) (node (lf 105015642742935) (lf 9371729701549977747484) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866671304) (lf 112163071557696) (lf 123159866671304) (lf 123159866671304))) (node (node (lf 92918464454789) (lf 3424537) (lf 8781289765007005958152) (lf 92918464454789)) (node (lf 100617059360903) (lf 95668451278894) (lf 7969876242132420296752) (lf 100617059360903)) (node (lf 8523341871) (lf 109961766567966) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348696) (lf 698136016694919176) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10671497359) (lf 3342661) (lf 9003074032256896827400) (lf 10671497359)) (node (lf 792728653582860428) (lf 14362632278) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564270277) (lf 8264925065921484406828) (lf 14564270277) (lf 14564270277)) (node (lf 16577781927) (lf 747682759824424974) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087519248530) (lf 3277175) (lf 882783596988366862) (lf 954862087519248530)) (node (lf 864788446912512144) (lf 7822203192758487072784) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 64327403610181) (lf 7822338317239982850094) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211049) (lf 828752501791981604) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1335443) (lf 1148555360443678942) (lf 130852286480454) (lf 1335443)) (node (lf 15100780689) (lf 89620801781790) (lf 9076843001849941131286) (lf 15100780689)) (node (lf 106115288719541) (lf 900805694897848348) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 116561655005256) (lf 1827027) (lf 1827027))) (node (node (lf 7453250302387237781643) (lf 3227941) (lf 6125057697579801018376) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 12215148598) (lf 7969876246530466807864) (lf 128104447402121)) (node (lf 106115691389105) (lf 1134993975838375966) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876163) (lf 85221278531592) (lf 1876163) (lf 1876163))) (node (node (lf 1225005488064806924) (lf 3375445) (lf 6493992581253686394892) (lf 1225005488064806924)) (node (lf 91277957943850287122137102) (lf 138546787516483) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980235) (lf 8265006130714777223212) (lf 13758980235) (lf 13758980235)) (node (lf 128108407095464) (lf 1130537656418992142) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 118209782145171) (lf 92369916657680) (lf 9076861011850404134926) (lf 118209782145171)) (node (lf 31339638579237) (lf 105562780467216) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510599237829) (lf 138550143057966) (lf 121510599237829) (lf 121510599237829)) (node (lf 9224480056519836713138) (lf 91269867552806) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 1130533264412213352) (lf 11074084997)) (node (lf 29140078338053) (lf 109964250382408) (lf 8707691955289546227748) (lf 29140078338053)) (node (lf 417835) (lf 9371954881531346681884) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 139651667968076) (lf 8389369941) (lf 8389369941))) (node (node (lf 95118293049483) (lf 3457327) (lf 7231916385199915925512) (lf 95118293049483)) (node (lf 8560118009301034107016) (lf 1135012670153392192) (lf 1044942872669372484) (lf 8560118009301034107016)) (node (lf 97926681079912863791333380) (lf 864790095776448564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 666609718919331852) (lf 7047258149) (lf 7047258149))) (node (node (lf 11879456909) (lf 3490139) (lf 8560172032700990390284) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 7379400270195359711248) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906480269) (lf 963864885774172204) (lf 15906480269) (lf 15906480269)) (node (lf 68726792233005) (lf 1044920335634071572) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5973155863) (lf 89619862257680) (lf 6789194534027151147028) (lf 5973155863)) (node (lf 134702322573461) (lf 123154966773776) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 9298113875234985246772) (lf 65426915254295) (lf 65426915254295)) (node (lf 134705544077493) (lf 882802294390292528) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4764852231) (lf 3490059) (lf 1130538762373087342) (lf 4764852231)) (node (lf 8412490009117514285188) (lf 918828887084204067) (lf 7969822193439333613606) (lf 8412490009117514285188)) (node (lf 4094074925) (lf 9297933719155262193694) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 139652339056726) (lf 6510338135) (lf 6510338135))) (node (node (lf 7527046286980976582788) (lf 3391803) (lf 8781532959386884407304) (lf 7527046286980976582788)) (node (lf 59926403915789) (lf 1008918479804039244) (lf 1098997064119550022) (lf 59926403915789)) (node (lf 12027736542807803314182) (lf 14362673238) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 137998105100300) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3178861) (lf 6789077437138304417806) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 92368641327120) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13758963857) (lf 7896026214343152943150) (lf 13758963857) (lf 13758963857)) (node (lf 1957999) (lf 85222218055702) (lf 1957999) (lf 1957999))) (node (node (lf 1302683) (lf 810737553593761820) (lf 972858889278636052) (lf 1302683)) (node (lf 93694038668630720082395158) (lf 6420241642551826022428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603593) (lf 116560447045686) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310192311) (lf 1130511270958104632) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1106053) (lf 8389566525) (lf 1071964473856475204) (lf 1106053)) (node (lf 10671546511) (lf 1144000075715338268) (lf 8707691947592964833302) (lf 10671546511)) (node (lf 7010591510958326464662) (lf 810733702350274588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 117660629778496) (lf 1007709) (lf 1007709))) (node (node (lf 900799099506311300) (lf 3440925) (lf 6124985639985762959368) (lf 900799099506311300)) (node (lf 8486285992611741450374) (lf 13087653934) (lf 972874282441424944) (lf 8486285992611741450374)) (node (lf 12953575583) (lf 9298077834343338311710) (lf 12953575583) (lf 12953575583)) (node (lf 1843417) (lf 698140414741495816) (lf 1843417) (lf 1843417))) (node (node (lf 11745222795) (lf 3260743) (lf 639588117598289932) (lf 11745222795)) (node (lf 1062946280693858444) (lf 123152819290179) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119310502109321) (lf 7084360466799689891884) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621357445551800420) (lf 828747553117241358) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1237015) (lf 3219847) (lf 9002893891570336563214) (lf 1237015)) (node (lf 3557187603) (lf 95667175669776) (lf 3557187603) (lf 3557187603)) (node (lf 64327135043605) (lf 9298077843139431333934) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 972867689868099620) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 872488965) (lf 9408965512754617893054) (lf 135250333057094) (lf 872488965)) (node (lf 123155906789520) (lf 13087522846) (lf 7969741127546529169444) (lf 123155906789520)) (node (lf 864792845495992488) (lf 918820093407363100) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728715) (lf 139651399532616) (lf 1728715) (lf 1728715))) (node (node (lf 42332338626571) (lf 3162407) (lf 7969732104954111623176) (lf 42332338626571)) (node (lf 101716168319113) (lf 918839882200670272) (lf 1044936275599605816) (lf 101716168319113)) (node (lf 106115624272048) (lf 810742502201393196) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892547) (lf 1044920334828765192) (lf 1892547) (lf 1892547))) (node (node (lf 9731956877) (lf 3539285) (lf 6494001588452941152268) (lf 9731956877)) (node (lf 105015240155303) (lf 139651063988336) (lf 105015240155303) (lf 105015240155303)) (node (lf 42336231399437) (lf 7527172396562072010796) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261412394) (lf 747682760227078164) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118209782145159) (lf 878297594512916496) (lf 675621312663830548) (lf 118209782145159)) (node (lf 64325255864357) (lf 900799097828081680) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 7822284277342989189172) (lf 119311307415701) (lf 119311307415701)) (node (lf 64329148440629) (lf 1044926383417786406) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 1108013062084804712) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 11275624560) (lf 8707745998485074772004) (lf 10773348927598900822020)) (node (lf 1564827) (lf 138548935098396) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 1008922872280514644) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293082253) (lf 3244337) (lf 8707655911099364409352) (lf 95118293082253)) (node (lf 11745468587) (lf 1144021520621748288) (lf 1107993268392083524) (lf 11745468587)) (node (lf 117111478853765) (lf 864791195288076342) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 738675560435449868) (lf 7852564517) (lf 7852564517))) (node (node (lf 1187977) (lf 3473761) (lf 1062926485121712140) (lf 1187977)) (node (lf 35737416622125) (lf 6346391609265000529936) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663119) (lf 9298167914032467279916) (lf 1663119) (lf 1663119)) (node (lf 139104127639725) (lf 1098963531162615828) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5973155849) (lf 9664225296) (lf 8560081965106489327636) (lf 5973155849)) (node (lf 134702322458773) (lf 138548129792016) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 9371954894725486215220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1103514964915290292) (lf 972874286937866288) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9597689991) (lf 3162383) (lf 6789032397843495747592) (lf 9597689991)) (node (lf 56628540203047) (lf 1008913530458210348) (lf 972868784883286054) (lf 56628540203047)) (node (lf 8389107757) (lf 7896017198347805163550) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 138553498501216) (lf 6376054815) (lf 6376054815))) (node (node (lf 17043571204103) (lf 3277117) (lf 1062924286098456584) (lf 17043571204103)) (node (lf 90673421238059478307651596) (lf 13691805772) (lf 1108015258624950342) (lf 90673421238059478307651596)) (node (lf 48933166964805) (lf 1376368) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 1130531059214909452) (lf 7047274535) (lf 7047274535))) (node (node (lf 46731190509587) (lf 3162479) (lf 7969732108252646506510) (lf 46731190509587)) (node (lf 106114751783085) (lf 7084324422609508073488) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 7896071250339426730030) (lf 5839167571) (lf 5839167571)) (node (lf 13503521126143666995246) (lf 1044920335768289302) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 51129237020685) (lf 900827138327379996) (lf 8781695095570539806740) (lf 51129237020685)) (node (lf 93696104730989123407757334) (lf 8264916049926136627228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288981) (lf 9298122883533751631926) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280234678) (lf 1044936279022436408) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1597573) (lf 139105000128732) (lf 1107993270875504708) (lf 1597573)) (node (lf 8191210140077751713934) (lf 810734798842003486) (lf 7969876227838769135638) (lf 8191210140077751713934)) (node (lf 9076653869361651826838) (lf 8264961085922410414108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 9298167925027583557696) (lf 680011) (lf 680011))) (node (node (lf 900812294115631236) (lf 3359007) (lf 8559955857719852957704) (lf 900812294115631236)) (node (lf 101716168335525) (lf 1008913530995081268) (lf 1098975073886847024) (lf 101716168335525)) (node (lf 17114325175) (lf 963857189192777758) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 747682759421771784) (lf 876647) (lf 876647))) (node (node (lf 11745353871) (lf 3457353) (lf 6493920523659648335884) (lf 11745353871)) (node (lf 61026184060967) (lf 15033983072) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012041) (lf 810742498443296812) (lf 15638012041) (lf 15638012041)) (node (lf 1621357445551784008) (lf 137998239318030) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 3691241495) (lf 3539325) (lf 1098956382189174798) (lf 3691241495)) (node (lf 12282405043) (lf 7822230214356251344912) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 8265105211006091182126) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1990771) (lf 1071946881670430756) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1409392645) (lf 8523751521) (lf 1062968269717995608) (lf 1409392645)) (node (lf 123158188490896) (lf 94569275613228) (lf 7969786163542802956324) (lf 123158188490896)) (node (lf 105565532881064) (lf 954848890426392604) (lf 105565532881064) (lf 105565532881064)) (node (lf 1663131) (lf 117661435084876) (lf 1663131) (lf 1663131))) (node (node (lf 42333143965709) (lf 3309863) (lf 9002749773083725561864) (lf 42333143965709)) (node (lf 128105521225897) (lf 1008911876090257472) (lf 8560262128882793775160) (lf 128105521225897)) (node (lf 680003) (lf 963864889532268588) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1071941932593037320) (lf 1925283) (lf 1925283))) (node (node (lf 97316511015049) (lf 3473751) (lf 7969786150348663422988) (lf 97316511015049)) (node (lf 131403384971431) (lf 17046986878) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124496039062568972) (lf 7822338316140471222316) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943787) (lf 1130500273425743892) (lf 16040943787) (lf 16040943787))) (node (node (lf 963870385950048390) (lf 878307490117713936) (lf 6493992585651732906004) (lf 963870385950048390)) (node (lf 93091568025198314593337380) (lf 918813496337596432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 109963242962996) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 1071947981182058534) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 1099008061853302892) (lf 7231862348606289805445)) (node (lf 125905692598437) (lf 138549740724348) (lf 1098968476817080356) (lf 125905692598437)) (node (lf 2056371) (lf 11275583518) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 138552693194836) (lf 15101304989) (lf 15101304989))) (node (node (lf 112710479093893) (lf 3424565) (lf 828737102924939272) (lf 112710479093893)) (node (lf 15772016811) (lf 13423108168) (lf 9002983993249698086980) (lf 15772016811)) (node (lf 7822338331541218279556) (lf 918844286421270600) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 792718755963994124) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 3309923) (lf 8781695091172493295628) (lf 1543675923)) (node (lf 62126769446959) (lf 7379409277394614468624) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783528078) (lf 1144008871808729132) (lf 130856783528078) (lf 130856783528078)) (node (lf 130307497500845) (lf 747682760361295894) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1261056277933637640) (lf 1143993478645571600) (lf 828743699994705940) (lf 1261056277933637640)) (node (lf 1098977826827436180) (lf 7895918118056491204636) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568621101266) (lf 139650057355316) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69826975260759) (lf 1062946279485440048) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11208351879) (lf 3375377) (lf 8707493781512778776584) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 11543273516) (lf 9076861025044543668262) (lf 10847144912192639614982)) (node (lf 4362592311) (lf 7379517371482252951582) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 17046683760) (lf 17114603743) (lf 17114603743))) (node (node (lf 81604190059559036492267526) (lf 3440961) (lf 8560262102494514708488) (lf 81604190059559036492267526)) (node (lf 130304007577771) (lf 1008922877850550356) (lf 9076843038133824847960) (lf 130304007577771)) (node (lf 48933166964745) (lf 17047027838) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 1130534357749841932) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801187861) (lf 3408241) (lf 792711604440793102) (lf 46732801187861)) (node (lf 106114751783057) (lf 7895981161854204739600) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295916691) (lf 9298023799943902789678) (lf 14295916691) (lf 14295916691)) (node (lf 17114718439) (lf 1071941933532561430) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478164998020038606860) (lf 954870333855924252) (lf 747680006213517334) (lf 10478164998020038606860)) (node (lf 105015777091735) (lf 7379481341585722294300) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509781) (lf 9298167919530025418806) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056315) (lf 1071957876786708536) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1597575) (lf 8523800687) (lf 127553751547974) (lf 1597575)) (node (lf 12953313425) (lf 900809546275553310) (lf 1044917583901933590) (lf 12953313425)) (node (lf 3825655861) (lf 864776897878818844) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 139650862661696) (lf 1810643) (lf 1810643))) (node (node (lf 9597722763) (lf 3490079) (lf 6789077433839769534472) (lf 9597722763)) (node (lf 97318121824393) (lf 1135006073083625524) (lf 8781623053369664536624) (lf 97318121824393)) (node (lf 1581121) (lf 123155906297886) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 828747552714588168) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175854093) (lf 3440973) (lf 7969660049559096819724) (lf 26939175854093)) (node (lf 61026049777679) (lf 1335408) (lf 61026049777679) (lf 61026049777679)) (node (lf 5167996939) (lf 7896026213243641315372) (lf 5167996939) (lf 5167996939)) (node (lf 128108541542568) (lf 1130531059349127182) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 47830836371475) (lf 3506559) (lf 8707908115977032499214) (lf 47830836371475)) (node (lf 16308953267) (lf 100065222246416) (lf 16308953267) (lf 16308953267)) (node (lf 119311307530389) (lf 123156980039726) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662515) (lf 1130500274633703462) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630683653) (lf 8389533761) (lf 1098997066737025112) (lf 4630683653)) (node (lf 1368227) (lf 95668787241006) (lf 9076590807967389319204) (lf 1368227)) (node (lf 1007677) (lf 117658213859356) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 9371954907919625748556) (lf 6510321741) (lf 6510321741))) (node (node (lf 81000833945388945089052676) (lf 3457325) (lf 7969741112153366380552) (lf 81000833945388945089052676)) (node (lf 8560118009301034123428) (lf 107215269527616) (lf 9076770962947600744504) (lf 8560118009301034123428)) (node (lf 1613893) (lf 954858789789138990) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1107970729612066824) (lf 1876069) (lf 1876069))) (node (node (lf 11879456911) (lf 3359067) (lf 9076590794773249785868) (lf 11879456911)) (node (lf 131403384938639) (lf 1144052852273938499) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980293) (lf 9298077842039919706156) (lf 13758980293) (lf 13758980293)) (node (lf 68726792478765) (lf 85222083837972) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3825393685) (lf 918813493921603600) (lf 8707601874500905631764) (lf 3825393685)) (node (lf 101716973740181) (lf 116557896908816) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 112162266251316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 1107976778201088038) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2617319431) (lf 3227913) (lf 1108015258960576620) (lf 2617319431)) (node (lf 99517413499013) (lf 878297596391964716) (lf 9076861023945032040484) (lf 99517413499013)) (node (lf 1126004372394033306) (lf 7822194193255813709854) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980353229) (lf 9298167937122211463254) (lf 16980353229) (lf 16980353229))) (node (node (lf 7526974222789667537028) (lf 3424567) (lf 882780298453483528) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 1135017070347386952) (lf 9076861041537218084932) (lf 24741897609229)) (node (lf 56630687899719) (lf 1008918477992099916) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676901) (lf 1130504670935449612) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013707411) (lf 3260777) (lf 9076897039547911536652) (lf 12013707411)) (node (lf 62125695672337) (lf 783718703803252752) (lf 62125695672337) (lf 62125695672337)) (node (lf 1843401) (lf 8264952088618760306734) (lf 1843401) (lf 1843401)) (node (lf 1067481769849749676) (lf 828744803063103510) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 253979) (lf 92369916755996) (lf 882786895523250196) (lf 253979)) (node (lf 31339772698647) (lf 954855490448949276) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568621101206) (lf 109963377180726) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204310421719) (lf 1130537658700693552) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4899086345) (lf 3358995) (lf 7231763262812585050120) (lf 4899086345)) (node (lf 127005338443943) (lf 900827139535339566) (lf 8707691961886615994416) (lf 127005338443943)) (node (lf 4228309039) (lf 100066161770526) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 137999849668635) (lf 2089183) (lf 2089183))) (node (node (lf 96216999387275) (lf 3195205) (lf 8707908112678497615880) (lf 96216999387275)) (node (lf 97318390243469) (lf 14228676692) (lf 9076861061328427384936) (lf 97318390243469)) (node (lf 57729259970569) (lf 7084333445201925619756) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 698139315632504846) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525670533) (lf 3277173) (lf 9002803819577788989454) (lf 117108525670533)) (node (lf 106114751733905) (lf 9297933711458680799248) (lf 106114751733905) (lf 106114751733905)) (node (lf 8929188018558074372242) (lf 900815590502498350) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144045712696983726) (lf 1130538756467507222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14832345229) (lf 85769423708188) (lf 792716002487304214) (lf 14832345229)) (node (lf 135802102669463) (lf 8264925057125391384604) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008925627905638600) (lf 139650191573046) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1007723) (lf 107762541969476) (lf 1007723) (lf 1007723)))))) (node (node (node (node (node (lf 90119) (lf 2072701) (lf 1130531062973005892) (lf 90119)) (node (lf 10551960965571011592206) (lf 1134996726765027356) (lf 828744799506333718) (lf 10551960965571011592206)) (node (lf 135802505322663) (lf 7084360458003596869660) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 7896161332227578953792) (lf 778333) (lf 778333))) (node (node (lf 110512261111941) (lf 3490073) (lf 9002650693891923230728) (lf 110512261111941)) (node (lf 127005875364007) (lf 95665028358190) (lf 8560172052492199690288) (lf 127005875364007)) (node (lf 8523341855) (lf 7896125284738862252062) (lf 8523341855) (lf 8523341855)) (node (lf 15101321433) (lf 1130481580922486792) (lf 15101321433) (lf 15101321433))) (node (node (lf 11745239183) (lf 3162439) (lf 9076861008551869251592) (lf 11745239183)) (node (lf 1062946280693907620) (lf 14362001475) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15638012101) (lf 783720900679024684) (lf 15638012101) (lf 15638012101)) (node (lf 1108016365787996326) (lf 1130494775464869902) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 954862087049461892) (lf 3309943) (lf 7969876223440722624526) (lf 954862087049461892)) (node (lf 864788446778294416) (lf 7895990169053459496976) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 48933972254741) (lf 7896125293534955274286) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913457) (lf 882795697320525860) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1597587) (lf 1148555360443678910) (lf 138004682096710) (lf 1597587)) (node (lf 15101075613) (lf 86868935335966) (lf 9076861016248450646038) (lf 15101075613)) (node (lf 101717107974313) (lf 109961632350236) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 123158724870216) (lf 1827019) (lf 1827019))) (node (node (lf 1155085) (lf 3260709) (lf 6493992579054663139336) (lf 1155085)) (node (lf 101716705222821) (lf 12214362166) (lf 8560172056890246201400) (lf 101716705222821)) (node (lf 12953575609) (lf 138549069316126) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 137997836664840) (lf 1876131) (lf 1876131))) (node (node (lf 1225005488064806920) (lf 3391829) (lf 738667309400621068) (lf 1225005488064806920)) (node (lf 91277957943849737030778894) (lf 138551552344176) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1925323) (lf 864785693971841068) (lf 1925323) (lf 1925323)) (node (lf 1925227) (lf 1130538755930636302) (lf 1925227) (lf 1925227))) (node (node (lf 100615985488007) (lf 107213659176976) (lf 6051207677487115059220) (lf 100615985488007)) (node (lf 29140480991253) (lf 7527172381168909221904) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007239381) (lf 139649654702126) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007157) (lf 137999849930790) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 1071984265065775208) (lf 13221568645)) (node (lf 55528894341157) (lf 112161461657676) (lf 8781478931584518651940) (lf 55528894341157)) (node (lf 94905178124558540946620442) (lf 10469900316) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820701) (lf 9372081008709192351820) (lf 6241820701) (lf 6241820701))) (node (node (lf 112710479093899) (lf 3506479) (lf 792708305905909768) (lf 112710479093899)) (node (lf 1400875) (lf 1135012667535679552) (lf 1062957271447289924) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 954862088324022324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 1130484879725854732) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187981) (lf 3318163) (lf 8707745985290935238668) (lf 1187981)) (node (lf 8781505959783715618958) (lf 7822122127965194256400) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 117659287601196) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623630630956) (lf 1130531059751780372) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3825377289) (lf 79172353941520) (lf 7231916391796985692180) (lf 3825377289)) (node (lf 101716973625493) (lf 9664593936) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 117659824472116) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980628) (lf 1130511270421233712) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2617434119) (lf 3178765) (lf 1130538762775740532) (lf 2617434119)) (node (lf 8412526037914533249156) (lf 918828892922937388) (lf 8560118003799113007142) (lf 8412526037914533249156)) (node (lf 4094074909) (lf 7895990176750040891422) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 15033303136) (lf 8523620447) (lf 8523620447))) (node (node (lf 1171471) (lf 3440955) (lf 9002893888271801679880) (lf 1171471)) (node (lf 90671650296583557193433100) (lf 112163273179212) (lf 1062977062656868422) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 1144031964371599446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 972862741059141644) (lf 7449944167) (lf 7449944167))) (node (node (lf 1220629) (lf 3195245) (lf 7969669057857863204878) (lf 1220629)) (node (lf 11216124835161333678096) (lf 11275468816) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101173905) (lf 8264961095818015064110) (lf 15101173905) (lf 15101173905)) (node (lf 69826572574767) (lf 137998776188950) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269907) (lf 810733699330375708) (lf 1044916484390305812) (lf 1269907)) (node (lf 93696104730989123407855654) (lf 6641602571436743295004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401685) (lf 8265105215404137693238) (lf 5973401685) (lf 5973401685)) (node (lf 135805189939383) (lf 101165472202808) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1138821) (lf 114852565098911132447113276) (lf 1130534361507938372) (lf 1138821)) (node (lf 12819095703) (lf 1144021518205829148) (lf 8781478923887937257494) (lf 12819095703)) (node (lf 9076653869361651925158) (lf 98966515908636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 9371909865326282195008) (lf 778323) (lf 778323))) (node (node (lf 7379454313395251101828) (lf 3473693) (lf 6789068426640514777096) (lf 7379454313395251101828)) (node (lf 8486322021408760414342) (lf 1135002774548742190) (lf 1044931877553094704) (lf 8486322021408760414342)) (node (lf 17114341567) (lf 954849989938020382) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 1130485978969063432) (lf 843877) (lf 843877))) (node (node (lf 96217938911367) (lf 3293511) (lf 7969633027961332547596) (lf 96217938911367)) (node (lf 1433647) (lf 123158389456992) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 7527082324569524437036) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 1130504671069667342) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2080563219) (lf 3375485) (lf 972855590743752718) (lf 2080563219)) (node (lf 7717953587) (lf 9297942718657935556624) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400632900) (lf 9371864819434403758126) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194609) (lf 1044925283906158628) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1409359877) (lf 8523849841) (lf 138005219033158) (lf 1409359877)) (node (lf 123158188507292) (lf 1134996726899245086) (lf 6789194542823244169252) (lf 123158188507292)) (node (lf 105565532897460) (lf 112160655638556) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 8265096220299510841420) (lf 2056403) (lf 2056403))) (node (node (lf 42333143932939) (lf 3211559) (lf 8560027915313891016712) (lf 42333143932939)) (node (lf 128105521160357) (lf 954868679756505152) (lf 1062950674377523256) (lf 128105521160357)) (node (lf 565315) (lf 900814494748966956) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1130531058946473992) (lf 1892515) (lf 1892515))) (node (node (lf 97316511015053) (lf 3359063) (lf 6789194529629104635916) (lf 97316511015053)) (node (lf 97318524477583) (lf 16912769148) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 7822320301741961707564) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1130494775867523092) (lf 16040960235) (lf 16040960235))) (node (node (lf 819742003734659206) (lf 819734301515366416) (lf 7969669061156398088212) (lf 819742003734659206)) (node (lf 64325255864341) (lf 109960827043856) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 8265006135112823734324) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 1130531060959739942) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074183301) (lf 3326211) (lf 1130538761970434152) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 13087604848) (lf 972867685371658276) (lf 88255274414894044026257412)) (node (lf 2056383) (lf 139648446742556) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 123159530176596) (lf 15101305045) (lf 15101305045))) (node (node (lf 112710479126669) (lf 3309873) (lf 8781442887394336833544) (lf 112710479126669)) (node (lf 11611234443) (lf 918844288233209928) (lf 8560262135479863541828) (lf 11611234443)) (node (lf 125907571875973) (lf 12215189558) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 1130493675819008012) (lf 6778560549) (lf 6778560549))) (node (node (lf 11879456905) (lf 3514795) (lf 8560262104693537964044) (lf 11879456905)) (node (lf 26941189365777) (lf 6420178585559972954128) (lf 26941189365777) (lf 26941189365777)) (node (lf 1958111) (lf 9371954890327439704108) (lf 1958111) (lf 1958111)) (node (lf 130307900154029) (lf 1130537656821645332) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1261038683465875464) (lf 13087408144) (lf 8707655917696434176020) (lf 1261038683465875464)) (node (lf 828761849185206420) (lf 139647641436176) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415315) (lf 12080513076) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298262528114529304756) (lf 1130522265537675312) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10134560903) (lf 3211535) (lf 7231754255613330292744) (lf 10134560903)) (node (lf 10846928735012479320070) (lf 94568939651116) (lf 8560262118987189125158) (lf 10846928735012479320070)) (node (lf 8389107741) (lf 810734801861902366) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 139653010145376) (lf 8523603999) (lf 8523603999))) (node (node (lf 25839664226311) (lf 3350935) (lf 1071931485487415304) (lf 25839664226311)) (node (lf 90673421238059478307602444) (lf 1135019264605519939) (lf 8707908156658962727000) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 138549740404848) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 1062934733606715404) (lf 7986864231) (lf 7986864231))) (node (node (lf 3557007381) (lf 3285391) (lf 8707601871202370748430) (lf 3557007381)) (node (lf 97318524526737) (lf 7379472327789397770256) (lf 97318524526737) (lf 97318524526737)) (node (lf 5704933395) (lf 8265006131814288850990) (lf 5704933395) (lf 5704933395)) (node (lf 17114718443) (lf 1130531059885998102) (lf 17114718443) (lf 17114718443))) (node (node (lf 10478020865789331144716) (lf 918820090991370268) (lf 9076861015148939018260) (lf 10478020865789331144716)) (node (lf 101717107957927) (lf 774704905331245084) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 9371909859828724056118) (lf 5973385289) (lf 5973385289)) (node (lf 1112522164304265398) (lf 1130531062167699512) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1138823) (lf 139105000063196) (lf 1130538759554515012) (lf 1138823)) (node (lf 10671595665) (lf 819741998096760862) (lf 8560172038198548529174) (lf 10671595665)) (node (lf 9076653868811560468630) (lf 100066027552796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 9371954901322555981888) (lf 1007699) (lf 1007699))) (node (node (lf 1006739467) (lf 3408159) (lf 8707529810309797806088) (lf 1006739467)) (node (lf 92919941079177) (lf 98966986162228) (lf 1107982273275805744) (lf 92919941079177)) (node (lf 12819226783) (lf 117658348077086) (lf 12819226783) (lf 12819226783)) (node (lf 942183) (lf 1130494775062216712) (lf 942183) (lf 942183))) (node (node (lf 6420178585566483398790) (lf 3162443) (lf 6789068428839538032652) (lf 6420178585566483398790)) (node (lf 61026184060943) (lf 1135030264486920288) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906121) (lf 98967589650476) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 972862741193359374) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5838725143) (lf 3359103) (lf 8560262105793049591822) (lf 5838725143)) (node (lf 12148170899) (lf 810727105280507920) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 963865985285799982) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913395) (lf 1098968479434702884) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2483134469) (lf 8523751489) (lf 1130533263338471512) (lf 2483134469)) (node (lf 303139) (lf 94569274826796) (lf 8560081973902582349860) (lf 303139)) (node (lf 516157) (lf 116558702215196) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 1008918474234003532) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42334217707533) (lf 3326247) (lf 6494001586253917896712) (lf 42334217707533)) (node (lf 128104984289417) (lf 1008913531800387648) (lf 8707836081472738623544) (lf 128104984289417)) (node (lf 1614019) (lf 1008900885806055468) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1130534357481406472) (lf 1990851) (lf 1990851))) (node (node (lf 9731956873) (lf 3539287) (lf 8560081960708442816524) (lf 9731956873)) (node (lf 131403384971407) (lf 17046683715) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285601153036) (lf 8265060173910305767468) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9224444023324234301610) (lf 1130504671472320532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 963870386419851398) (lf 900799095143424016) (lf 6789140490831622602772) (lf 963870386419851398)) (node (lf 93091568025198314593337364) (lf 112159850332176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 7822338320538517733428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434676543674628493180980) (lf 1130534359494672422) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1130537662727225452) (lf 1105927)) (node (lf 99517145063557) (lf 139649252352126) (lf 8560262117887677497380) (lf 99517145063557)) (node (lf 1400987) (lf 6641602572536254922782) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 139652204838996) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552835717) (lf 3506485) (lf 7969822176946659196936) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 13422362691) (lf 9076770969544670511172) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 954873083440300104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 792710508485935116) (lf 15638241445) (lf 15638241445))) (node (node (lf 5570224147) (lf 3178857) (lf 8781713105571002810380) (lf 5570224147)) (node (lf 62125695688721) (lf 7895918111459421437968) (lf 62125695688721) (lf 62125695688721)) (node (lf 1679561) (lf 138550008840236) (lf 1679561) (lf 1679561)) (node (lf 139104127393965) (lf 1130494776001740822) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1261056277933621256) (lf 1144021517400522768) (lf 7969822183543728963604) (lf 1261056277933621256)) (node (lf 1098979476296204436) (lf 711654510547943452) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 999917878962176150) (lf 8265006136212335362102) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69826975031351) (lf 1130533260654116912) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11208417415) (lf 3408145) (lf 5460875831733246869512) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 13087637548) (lf 7231952435987167510576) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 7527091324072197799966) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 1144052852273938544) (lf 1827031) (lf 1827031))) (node (node (lf 9961376916589078724614) (lf 3473729) (lf 8707836055084459556872) (lf 9961376916589078724614)) (node (lf 95119232770189) (lf 116561319690324) (lf 8781713147352444665944) (lf 95119232770189)) (node (lf 57729259986953) (lf 1144052855092527228) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 1098963530625744908) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339626131) (lf 3457393) (lf 7969786151448175050766) (lf 99516339626131)) (node (lf 106114751766697) (lf 8264916043329066860560) (lf 106114751766697) (lf 106114751766697)) (node (lf 16309215443) (lf 9371810776238875213870) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 1130534358420930582) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85837127663780156267462668) (lf 1008892084880957468) (lf 7969741119849947774998) (lf 85837127663780156267462668)) (node (lf 135802505339063) (lf 7527055294175667142684) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441764553) (lf 9371954895824997842998) (lf 119311441764553) (lf 119311441764553)) (node (lf 1024123) (lf 1130534360702631992) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204363) (lf 8523800639) (lf 138004279394374) (lf 1204363)) (node (lf 15100797073) (lf 900827138461597726) (lf 8560262110191096102934) (lf 15100797073)) (node (lf 4362543159) (lf 105563585773596) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 7822338331533634011208) (lf 1810635) (lf 1810635))) (node (node (lf 11476770955) (lf 3522847) (lf 675614715594063880) (lf 11476770955)) (node (lf 128104984289447) (lf 864791188510081078) (lf 9002983982254581809200) (lf 128104984289447)) (node (lf 4362575921) (lf 9298167906335885885470) (lf 4362575921) (lf 4362575921)) (node (lf 1892581) (lf 1130504670667014152) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854089) (lf 3457357) (lf 8707529812508821061644) (lf 26939175854089)) (node (lf 91276186993368266130636814) (lf 917571) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12175328511995280900106) (lf 100067101294636) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1049465172316979368) (lf 1062934733740933134) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 47832447049751) (lf 107214463729699) (lf 8781695092272004923406) (lf 47832447049751)) (node (lf 16308920467) (lf 7379562399781945344016) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 9298167915131978907694) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 1130504672680280102) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630814725) (lf 8389402689) (lf 1130537661385048152) (lf 4630814725)) (node (lf 1400995) (lf 107214062026798) (lf 7231952429390097743908) (lf 1400995)) (node (lf 516147) (lf 1008892085954936860) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 13691125836) (lf 8389402717) (lf 8389402717))) (node (node (lf 81000834017446539126980612) (lf 3506477) (lf 8560036922513145774088) (lf 81000834017446539126980612)) (node (lf 8560081976655523119240) (lf 12886237248) (lf 8781695115361749106744) (lf 8560081976655523119240)) (node (lf 46734412161093) (lf 1008901985317683246) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 1130538755527983112) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731940489) (lf 3391835) (lf 7969822179145682452492) (lf 9731940489)) (node (lf 7010555477762724118670) (lf 1144052856904466556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980237) (lf 9371864818334892130348) (lf 13758980237) (lf 13758980237)) (node (lf 68727060930637) (lf 137998641971220) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5972877333) (lf 918841536031588368) (lf 9002749779680795328532) (lf 5972877333)) (node (lf 134702591025331) (lf 963849492611383312) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 9298077846437966217268) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 1130538757541249062) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 1130538762238869612) (lf 4764803079)) (node (lf 125906229502117) (lf 810742501865848876) (lf 7969786164642314584102) (lf 125906229502117)) (node (lf 4362575925) (lf 7895981169550786134046) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 14362214486) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046280383705464964) (lf 3506487) (lf 7969876220142187741192) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 1144024264971190339) (lf 1044953867785797702) (lf 26941055082509)) (node (lf 47833655336967) (lf 112161461239884) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443547845) (lf 882790748511567884) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013723795) (lf 3309929) (lf 6493920524759159963662) (lf 12013723795)) (node (lf 62126769446929) (lf 900812294115098640) (lf 62126769446929) (lf 62126769446929)) (node (lf 1646737) (lf 98967723868206) (lf 1646737) (lf 1646737)) (node (lf 1135037413930401964) (lf 1130504671606538262) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 221203) (lf 774708756574732316) (lf 7969876226739257507860) (lf 221203)) (node (lf 65424767508519) (lf 1008898685977493532) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 7822338321638029361206) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310421687) (lf 1107982275759226928) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 9740205138888510980100) (lf 3391763) (lf 639585918575034376) (lf 9740205138888510980100)) (node (lf 100616656707719) (lf 918841538044854318) (lf 9002839867066505691184) (lf 100616656707719)) (node (lf 4228309023) (lf 8265006123018195828766) (lf 4228309023) (lf 4228309023)) (node (lf 1826975) (lf 130852286586990) (lf 1826975) (lf 1826975))) (node (node (lf 96216999387271) (lf 3227973) (lf 8781695088973470040072) (lf 96216999387271)) (node (lf 130304007577765) (lf 1135023662652096579) (lf 9076870070726705397868) (lf 130304007577765)) (node (lf 57730333745161) (lf 7527055302971760164908) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 1130484879860072462) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136348821) (lf 3309941) (lf 7969822180245194080270) (lf 117110136348821)) (node (lf 7084346957107568115856) (lf 7084333429808762830864) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1744981) (lf 109962840309806) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 747687708499165220) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121506572181645) (lf 107212853608476) (lf 7969786155846221561878) (lf 121506572181645)) (node (lf 100617327796375) (lf 783712104586002460) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687700) (lf 900825486107148352) (lf 123159866687700) (lf 123159866687700)) (node (lf 2072827) (lf 138001863196740) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 548871) (lf 8389566573) (lf 1062957274601717828) (lf 548871)) (node (lf 10551960982613777399830) (lf 1134992876326379548) (lf 7969822184643240591382) (lf 10551960982613777399830)) (node (lf 135802505322647) (lf 7822230220953321111580) (lf 135802505322647) (lf 135802505322647)) (node (lf 761939) (lf 116561118134336) (lf 761939) (lf 761939))) (node (node (lf 110512261177481) (lf 3375389) (lf 5534689829625983565832) (lf 110512261177481)) (node (lf 127005338427527) (lf 107214061568046) (lf 8707746005082144538672) (lf 127005338427527)) (node (lf 12953575607) (lf 918821192918990878) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 698139315229851656) (lf 1843423) (lf 1843423))) (node (node (lf 96217938911371) (lf 3211591) (lf 9003083039456151584776) (lf 96217938911371)) (node (lf 1062946280693907596) (lf 14362894422) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13490495625) (lf 95669054717996) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 792718756098211854) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 8560172033800502018062) (lf 7822230220957683957892)) (node (lf 1466419) (lf 8264925050528321617936) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 8265060175009817395246) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584210993) (lf 90170355925028) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 7158066364012550996100) (lf 1148555360443547838) (lf 134150821412934) (lf 7158066364012550996100)) (node (lf 15101075601) (lf 10940039198) (lf 6494001601647080685604) (lf 15101075601)) (node (lf 106115288719529) (lf 7822338307344378200092) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056415) (lf 13422690376) (lf 2056415) (lf 2056415))) (node (node (lf 15944059559947) (lf 3309861) (lf 6789140484234552836104) (lf 15944059559947)) (node (lf 97318121808009) (lf 13087719478) (lf 8707746009480191049784) (lf 97318121808009)) (node (lf 12953575601) (lf 139648580960286) (lf 12953575601) (lf 12953575601)) (node (lf 1925351) (lf 972862740790706184) (lf 1925351) (lf 1925351))) (node (node (lf 1225005488064790536) (lf 3424597) (lf 7969732107153134878732) (lf 1225005488064790536)) (node (lf 97318524510375) (lf 139648916504688) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663115) (lf 105564659515436) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 1130485979774369812) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532423) (lf 774708755769425936) (lf 6789077440436839301140) (lf 118208171532423)) (node (lf 64324987412517) (lf 7822320286348798918672) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510599237781) (lf 7896026217641687826484) (lf 121510599237781) (lf 121510599237781)) (node (lf 68727329415253) (lf 972868789379727398) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 1130534363923857512) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 123156577386531) (lf 7969876235535350530084) (lf 10773132750418740527108)) (node (lf 1564851) (lf 1134992876326748188) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 963886876006727764) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552835723) (lf 3178801) (lf 7969786148149640167432) (lf 112711552835723)) (node (lf 3154485291) (lf 1144019869408149568) (lf 1071964470836248644) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 1008905283852566580) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 698140415009931276) (lf 7315693605) (lf 7315693605))) (node (node (lf 11879456909) (lf 3375457) (lf 972854491232124940) (lf 11879456909)) (node (lf 8781505959233624260750) (lf 85771570872336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 1008900882047959084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 1062934734143586324) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5972860937) (lf 107212048302096) (lf 792714902975676436) (lf 5972860937)) (node (lf 134702591025317) (lf 1134986279256981520) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 1008905280094470196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 96767425691696) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4764917767) (lf 3195149) (lf 5460866824533992112136) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 918841537910636588) (lf 8707691956389057855526) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 783713204097630238) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 1135030259722092640) (lf 6510338079) (lf 6510338079))) (node (node (lf 17043571204107) (lf 3473723) (lf 972852292208869384) (lf 17043571204107)) (node (lf 90673421238059478307651620) (lf 13691543628) (lf 1108013059601662022) (lf 90673421238059478307651620)) (node (lf 12027736550504384708614) (lf 123156577517664) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 1130522263121756172) (lf 7986815079) (lf 7986815079))) (node (node (lf 1946329107) (lf 3244397) (lf 6493992582353198022670) (lf 1946329107)) (node (lf 11216124835161333661712) (lf 6420241635954756255760) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101141137) (lf 100067235512366) (lf 15101141137) (lf 15101141137)) (node (lf 69826438324271) (lf 972862741730230294) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269899) (lf 819740898585133084) (lf 8560262109091584475156) (lf 1269899)) (node (lf 93696104730989123407855638) (lf 7379472334386467536924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 963870383332311094) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365782) (lf 138001057890360) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 1204357) (lf 139104664527069) (lf 1098986071620747332) (lf 1204357)) (node (lf 14966579351) (lf 92369916772382) (lf 9076626829067826954262) (lf 14966579351)) (node (lf 9076653869361651925142) (lf 9297969746852769595420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 1008911877164236864) (lf 778315) (lf 778315))) (node (node (lf 900812293645844612) (lf 3490077) (lf 666607516339306504) (lf 900812293645844612)) (node (lf 8486322024707295297670) (lf 1144009973803499566) (lf 1062946276331012144) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 116558836432926) (lf 12819292335) (lf 12819292335)) (node (lf 942181) (lf 738675560167014408) (lf 942181) (lf 942181))) (node (node (lf 10671480967) (lf 3342663) (lf 8781289767206029213708) (lf 10671480967)) (node (lf 26941189349415) (lf 15033720928) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638143177) (lf 7822230229749414133804) (lf 15638143177) (lf 15638143177)) (node (lf 1621353597059760200) (lf 882790748645785614) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3691175955) (lf 3391869) (lf 1044913185855422478) (lf 3691175955)) (node (lf 3691405331) (lf 9371729694952907980816) (lf 3691405331) (lf 3691405331)) (node (lf 102762089264516544363790356) (lf 8265096203806836424750) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584161841) (lf 1062939682415673380) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 2483101701) (lf 8523849825) (lf 1044953871208480856) (lf 2483101701)) (node (lf 1008911880251736208) (lf 1134993975838007326) (lf 7231916400593078714404) (lf 1008911880251736208)) (node (lf 101717040857256) (lf 9298077833243826683932) (lf 101717040857256) (lf 101717040857256)) (node (lf 1728667) (lf 116561923440716) (lf 1728667) (lf 1728667))) (node (node (lf 15944059559941) (lf 3227943) (lf 8707601867903835865096) (lf 15944059559941)) (node (lf 128104447385737) (lf 963875879145463872) (lf 1071957873766481976) (lf 128104447385737)) (node (lf 581699) (lf 918828893258481708) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1062934733338279944) (lf 1990891) (lf 1990891))) (node (node (lf 9731956877) (lf 3408215) (lf 7231916387398939181068) (lf 9731956877)) (node (lf 131403519221927) (lf 16912449603) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285601153092) (lf 7896107278036934131756) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726091) (lf 792718756500865044) (lf 15906726091) (lf 15906726091))) (node (node (lf 963857191810515078) (lf 864780748316999696) (lf 8559964871516177481748) (lf 963857191810515078)) (node (lf 64324987297813) (lf 9371846788543219826704) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 864790092018352180) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936101522781798452) (lf 1062940781927301158) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 1071986464089030764) (lf 13221666949)) (node (lf 99517413531813) (lf 1376419) (lf 1044925280483328036) (lf 99517413531813)) (node (lf 1466539) (lf 774711505488019486) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 9371954912317672259668) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552868493) (lf 3375413) (lf 9076590792574226530312) (lf 112711552868493)) (node (lf 15772000427) (lf 963880284506996808) (lf 8707836088069808390212) (lf 15772000427)) (node (lf 117111747289221) (lf 1008911880922333248) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 747682759690207244) (lf 15906709733) (lf 15906709733))) (node (node (lf 1450129) (lf 3162467) (lf 8707836057283482812428) (lf 1450129)) (node (lf 62125695688749) (lf 6715326490739862650896) (lf 62125695688749) (lf 62125695688749)) (node (lf 1958031) (lf 11543642156) (lf 1958031) (lf 1958031)) (node (lf 139104127590605) (lf 1130538756333289492) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1261056275651919880) (lf 1134996725959720976) (lf 9002803822876323872788) (lf 1261056275651919880)) (node (lf 1098979476296319140) (lf 9372080975723843518480) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804250415255) (lf 1135006070466281524) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041811574325428) (lf 1044931880975925296) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11208302727) (lf 3244303) (lf 630578719320277000) (lf 11208302727)) (node (lf 10847144912193109418018) (lf 107213927350316) (lf 8781623047872106397734) (lf 10847144912193109418018)) (node (lf 95509714830349899516968988) (lf 98966650126366) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101321431) (lf 9372081019704308629600) (lf 15101321431) (lf 15101321431))) (node (node (lf 25840603766799) (lf 3375425) (lf 1098953083654291464) (lf 25840603766799)) (node (lf 97318390292645) (lf 1135019269370642508) (lf 8781695132953935151192) (lf 97318390292645)) (node (lf 40136939708425) (lf 139649252049008) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 1130533258238197772) (lf 7449927751) (lf 7449927751))) (node (node (lf 5704491029) (lf 3309935) (lf 7969741115451901263886) (lf 5704491029)) (node (lf 106114751783081) (lf 7527046280379342618640) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 864786793483468846) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 1062934734277804054) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478164980977407000588) (lf 918841536836894748) (lf 6493992586751244533782) (lf 10478164980977407000588)) (node (lf 135802102669491) (lf 94568469331996) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 1008906379606097974) (lf 6510288969) (lf 6510288969)) (node (lf 1144050110474928310) (lf 1062950677531951160) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1204359) (lf 1139548161054703836) (lf 118757658394694) (lf 1204359)) (node (lf 12953313437) (lf 864777994370547742) (lf 9076680872263355498518) (lf 12953313437)) (node (lf 1515577) (lf 7822284264148849655836) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 12885819456) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 5033287691) (lf 3440927) (lf 8781316786604770230280) (lf 5033287691)) (node (lf 128104447402149) (lf 12080930868) (lf 8560262124484747264048) (lf 128104447402149)) (node (lf 17114325167) (lf 9371909846634584522782) (lf 17114325167) (lf 17114325167)) (node (lf 843811) (lf 792718755695558664) (lf 843811) (lf 843811))) (node (node (lf 1187857) (lf 3375437) (lf 7231790286609372577804) (lf 1187857)) (node (lf 25841409253391) (lf 1144037459110920259) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874296242312) (lf 9297969755648862617644) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 128108474212521) (lf 1130522263255973902) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5838921751) (lf 3383707) (lf 8707836058382994440206) (lf 5838921751)) (node (lf 16308936883) (lf 98965710602256) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400518164) (lf 117659421818926) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 1107975678689460260) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630618117) (lf 8523620417) (lf 1071975468972752984) (lf 4630618117)) (node (lf 319523) (lf 107213927809068) (lf 8707655926492527198244) (lf 319523)) (node (lf 499763) (lf 9298113862040845713436) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 123158993305676) (lf 1810525) (lf 1810525))) (node (node (lf 42334217805837) (lf 3375405) (lf 6789149491433807593480) (lf 42334217805837)) (node (lf 128105521160329) (lf 105564055928896) (lf 8781623057767711047736) (lf 128105521160329)) (node (lf 1663171) (lf 94569275195436) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1098963530357309448) (lf 1990819) (lf 1990819))) (node (node (lf 11879456911) (lf 3211609) (lf 8707655913298387664908) (lf 11879456911)) (node (lf 105015105872015) (lf 17047249022) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 918828889500385324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 882790749048438804) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551422750854) (lf 900809545336029200) (lf 7969732111551181389844) (lf 7896026205551422750854)) (node (lf 93091568025196665124454420) (lf 9298077826646756917264) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8117540287063797563540) (lf 8265060178308352278580) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936101521842143284) (lf 1098969578946330662) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 1108015258624950299) (lf 1006706695)) (node (lf 125906229469349) (lf 139651064332414) (lf 8707836070477622345764) (lf 125906229469349)) (node (lf 2056363) (lf 6715389548831227346974) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 1008923971792142422) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552966797) (lf 3359031) (lf 8707691939896383438856) (lf 112711552966797)) (node (lf 1417261) (lf 13423370312) (lf 8707908145663846449220) (lf 1417261)) (node (lf 8412670170696942895236) (lf 109962437984328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1130500272888872972) (lf 16443613413) (lf 16443613413))) (node (node (lf 82814444134824463330082835) (lf 3211625) (lf 9076861010750892507148) (lf 82814444134824463330082835)) (node (lf 35737416605713) (lf 86871082516496) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843405) (lf 139649520484396) (lf 1843405) (lf 1843405)) (node (lf 1135037413930598604) (lf 792718756635082774) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1269787) (lf 734173611149213724) (lf 8560117993903508357140) (lf 1269787)) (node (lf 1499191) (lf 86871887822876) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 105565330604086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 1071953478740197424) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 747680011046158471) (lf 3457297) (lf 6051171642093026263048) (lf 747680011046158471)) (node (lf 100617059377319) (lf 1135001675037114412) (lf 828759093157494832) (lf 100617059377319)) (node (lf 4362592287) (lf 8264961087021922041886) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 139654889193596) (lf 17114587351) (lf 17114587351))) (node (node (lf 9961448974183116652550) (lf 3547567) (lf 8781623031379431981064) (lf 9961448974183116652550)) (node (lf 130303739125925) (lf 14228414548) (lf 9003074076237361938520) (lf 130303739125925)) (node (lf 57730333745221) (lf 6641611587432091074604) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 1130537656284774412) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525670547) (lf 3482023) (lf 8560081961807954444302) (lf 117108525670547)) (node (lf 97318390276241) (lf 774698308261478416) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134419) (lf 7527172397661583638574) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 1098963531296833558) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312397) (lf 1008913529384468508) (lf 6789194535126662774806) (lf 10537312397)) (node (lf 101717107859607) (lf 7822203199355556839452) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 12214730806) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 1130537659237564472) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335435) (lf 115457101795695841518534718) (lf 129752774836294) (lf 1335435)) (node (lf 15101075615) (lf 954870333990141982) (lf 8707836062781040951318) (lf 15101075615)) (node (lf 4362543157) (lf 9371810766343270563868) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 112163608428616) (lf 2056413) (lf 2056413))) (node (node (lf 13624254603) (lf 3178789) (lf 7969669054559328321544) (lf 13624254603)) (node (lf 101716168335497) (lf 900827140072210486) (lf 9076861030542101807152) (lf 101716168335497)) (node (lf 4362543153) (lf 9371954882630858309662) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 882790748243132424) (lf 1925349) (lf 1925349))) (node (node (lf 26939175837705) (lf 3490125) (lf 6493929530858903093260) (lf 26939175837705)) (node (lf 91277957943850287122169894) (lf 1597552) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679563) (lf 7822284272944942678060) (lf 1679563) (lf 1679563)) (node (lf 1049465172316979368) (lf 1071941932995690510) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615985488019) (lf 702640711203520528) (lf 9003056021156922195982) (lf 100615985488019)) (node (lf 8929043885775664726162) (lf 7896071233846752313360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 9371954891426951331886) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 882796796832153638) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 9463472261) (lf 7584096321) (lf 1130538760896692312) (lf 9463472261)) (node (lf 1466531) (lf 100066832859171) (lf 828752496087728164) (lf 1466531)) (node (lf 516139) (lf 123155772080156) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 1144026463994773580) (lf 6510321693) (lf 6510321693))) (node (node (lf 95117487743115) (lf 3359023) (lf 9002758780282980319240) (lf 95117487743115)) (node (lf 8560118005452542083208) (lf 12885450816) (lf 9076861034940148318264) (lf 8560118005452542083208)) (node (lf 55531042086981) (lf 11678318638) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852597349) (lf 698136016963354636) (lf 7852597349) (lf 7852597349))) (node (node (lf 97316510998665) (lf 3440987) (lf 882782497476739084) (lf 97316510998665)) (node (lf 8781505959783715651750) (lf 6420169578360718196752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906480325) (lf 116559775957036) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930605) (lf 972862741596012564) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3825393673) (lf 1008895936393117712) (lf 6494001592850987663380) (lf 3825393673)) (node (lf 99517816152213) (lf 117657408552976) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 8265096207105371308084) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 828759098861748272) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1543626759) (lf 3326217) (lf 1130537662861443182) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 810742495423397932) (lf 8560081975002093977638) (lf 6641602578041397330052)) (node (lf 4362575917) (lf 774706004842872862) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 1144031961552912470) (lf 16980353181) (lf 16980353181))) (node (node (lf 7527046286980976582794) (lf 3277113) (lf 8560172030501967134728) (lf 7527046286980976582794)) (node (lf 59926672416805) (lf 1144024269602144328) (lf 1062968266563715142) (lf 59926672416805)) (node (lf 12027736550504451858498) (lf 13691584588) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 1130511268005314572) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161207443) (lf 3342697) (lf 8559955861018387841038) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 954855489643642896) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843345) (lf 7084369475098456277038) (lf 1843345) (lf 1843345)) (node (lf 9298226494919463764140) (lf 882790749182656534) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 221195) (lf 878296495806578716) (lf 8560172037099036901396) (lf 221195)) (node (lf 65424767508503) (lf 92369446633500) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 112162400469046) (lf 1777753) (lf 1777753)) (node (lf 140204310323415) (lf 1130538758212337712) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 92918464454791) (lf 3375385) (lf 7969633025762309292040) (lf 92918464454791)) (node (lf 127005875314855) (lf 1008901980485435427) (lf 9076626843361478115376) (lf 127005875314855)) (node (lf 8523341879) (lf 105563719991326) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 698134917183275016) (lf 17114587295) (lf 17114587295))) (node (node (lf 9731956871) (lf 3260741) (lf 9003056017858387312648) (lf 9731956871)) (node (lf 130304007577741) (lf 1144030862041055299) (lf 9076897092324469669996) (lf 130304007577741)) (node (lf 12101460469257547055112) (lf 7822203208151649861676) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577847527) (lf 698140415144149006) (lf 16577847527) (lf 16577847527))) (node (node (lf 810733704834072708) (lf 3342709) (lf 8560117990604973473806) (lf 810733704834072708)) (node (lf 797232803100295312) (lf 7379481334988652527632) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972369477) (lf 9298059828740921819182) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211053) (lf 792723704772952100) (lf 7584211053) (lf 7584211053))) (node (node (lf 990878240020267148) (lf 10940022812) (lf 8560081966206000955414) (lf 990878240020267148)) (node (lf 135801968418983) (lf 95667980976156) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311374647496) (lf 109964048269376) (lf 119311374647496) (lf 119311374647496)) (node (lf 2089211) (lf 972885282054144068) (lf 2089211) (lf 2089211)))))))
set_option maxRecDepth 524288 in
private def p39499 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51fe1888270a8fb12bc11b86f704e613941eb85bd0fd951ee486946104e151e6476890f27d951de0fb9475808e20a2a39c4af0de616fc2725471865e4e32a37c2b1012151b6a2a8708a883510445a546b8016006c36e85a909ad51a6005801728cf16ac0c0546585e2116aa31d343120d51864a288b2a8bf502c47c545d8d5e1deaa2dc6bd0e1d5166a29870ea8af1c3ca2ac4e328a74f044aa5451862609c2a27c4ad0d92160c262544d90be176e476890f09c5138625784e08bb3176431185daa8971e2438554498f2e1b7435c54478b0a13129e5c6dd0b524f2a98ac4b52629511602381f727f1510e1f0942aa88323b44af870aa87f12a4114543d8de61714272543b841e505242ec94510b9104e036808e882310442238412825300fc09494028e3f1b4438f543980be025400453b7846a4edaa15c237285550de0d981b1001e040c0455435846e0c4413880f3286722bca18c98110dd50be007800b035950b600581aea8571bac0328272a8530adc28a8090a84f19d42e95349892e4d22a12c5050da61c620dac61f0c32124c41341b1836a005c0d847cf8472012412f47c982b205fa3b0c7cf0d421f223aec7610d3e1d7245dc9771175508e374870ea8430b1c190541f8dc2099aa0ec40907f60aea2cfc59f0c69506e04d80d8a8331e5c3e343f58f2e1b743e343ef87ea0fbc22d54178d6e009aa0ac159035d504e34e869f0ef5504605a8c28a81f23b44af540d878605faa05c989120a138a124c235006a0b8c124540982b20612a03c17d07a1501604d8114a807026c06e47ef8f2e1f2a3f5c7eb0d521fbaa00c23b051f1c0c1474539891214e246dc98711b54ffe3ff845aa7fb0c1418582cd01b54fee3f487e7081217529fcc09b01b54fde0f381e101b525e64c58978a7eb0eec0bf53f3847a0b3401353d180ba4f429f8c3dd04e54fbe00c86b8a7db1bdc271c4af09c54fae02d806921dd1ed6365824d0f6a4fa6452897b92da25ea9f3c39308b54f9622a8302a7c7013c0c053e184761c0435c53df929e215a9eec06b27654f6e03e88a191424f664c5885892b32564465c98111954f5e38693d584e24f4e4a78954918f262446353d1895e138c9e7c07d120a262442b53cd85960cf2493c987124d4f2e25a850b008a135a9e4c5090e314f1e37c871aa78b12b42615117806a00f488b53c3895e137a9e0c98912094efe11a8248a77b01b404553b990024ee29ddc2f308b54ee63cc8634a76f0ea4361803904954ed636084f70e1d4ece16580a102294ec63e08812905305640c040e38cfe126441440df81be003407153af8ffe19dc3f18826a75b076c23e8193040d4eae3de87b90d7120563ff848d0ce6209c37f8651102a1cb40c446098ce64ea229cc2cb06d60d0a299c5330c1214e29d4c7ff091a20a29d3c5cb274b214444b53a39cca4e864168e6c9c2b327c4168c989c274e8470a8e0f105a384a9d0d3a11cd220c473353a1906a20ec737539f8cb620520c4c7fd102620543cb86d70d71060e0c1800f0311024e11c80430dbe0f1c15582648123024c0058090908f013c269453d8012211c422409f813e14f406e4883930e220a9cec49710554e6e36984d0a7331b5414b871ca72f08ec1fb82a105194e563c286e50e214e4e3618248a72308ec14c83f705194e3e24988248b5f16b42fe459d8b3a16bc31a538d84761bf414e828aa6c71b943c18710800f001c0009362a7170e6c22d5389872610329c1c20b270604529c3c04f03094e162d98184a70700740d75381931225529bfd305185a02d45f7537d82b206ca415c7ff1055237e4b688dea6f712d411c8051004d4de62b78634a6ef1aac34e84d90aaa135a9bac6550c6925f69b8870e92d726244b5484b909625f29b9cf211e3e18d29b8d36912ad4dbe370805109a94db64a28900a6d7082c0d6801d02294da64c588a0a6cf1e5c3f6536582b6116a454c159009a0f2c0c2484f909e22a2051c1e701450c9e195832708b54d8e360870f2672131249cc96d12714d56419882f1aa1224e9aa8892a6c31ffc414535f8ffe0a3c380870310554d76381828ca6b708ec147535982ba06b29abc159035935ce41c8d72a6ab265c4a3535382f605dc013535188b61e7c3f6534f82264d361658342a69719542db53498ffe19ec3bc8828a68f23f4434c98110d1259e4c08966a68b1ff440a5343931623ea9a0c947125b265c49649319112252245cc991117121464288930a67f0dbc255533d92022514453493791f6262c49b533b91a6261c44548258ffe209299cc8fb1316255a6b4c3551ad14cde1ae835316fd4cd6165833ea6671bec38c533185961d4c12983048e471a743f447218e421a7439149758dfe1fa2429c85312e94cbe11e823f08b54cb61658306a6571ff43aa8816a65323c4444c99111114c9e127830291a326444685325896e12e431a5323937226dc013532187120ed298fc56b0b954c7639f82eaa6370e4c165845aa633076432581f0a62f0acc1c153158dba135a989c89f129f262445548439086253c34d48c392ee230a45fc997117d4c462b785b8931f26444c7530f91de4c364cb88929137253444d4995932e265242ac855111d4c2e0ec80b103e64c2609193079112264443a5305a60a34e40598b78a60b02c405b8bb4a607076431f846103e14c0639a84550c69) (ReplayFast.packedGroup 6 0x4ec2304c8150c11247636993c883e307640f8420383b6080a104c1db041120363fa880c849b08d41264247846a091a125c235049507ce0ec81f283eb07640fa41ed83b207b20f7c1d903dd130625684c0898f12b4263420783b6081a102c1db040909d611b827484db08dc13644e5895e1392138c23704e109be11b826e903f1fdc40f491986d24cc2273c4af09cd23de27b953a913b23dc44e489191ee224243cc8f710f121064a6884091db253448f4885929a221242fc8ed10bd21264a28848921b25144864871928a21c248ac9771239244e4bb891290ef25dc43b4911930e2442469c98711a5238e4c888e290c72644431486193222182475c991123123964cb88e482af265c0ab4099932e026246bc99711ad11be4b6846e91d325b44c148679316219a28ec9890a3900264c480088e572584395469b92a61a6a30bc93f0c2d239e4a0861691cb24ec30b48e3927a185a28ec9150a3911be475846e888b23a4222487d91ca111243dc8e70889218e471844482af21ec0ab486190fa055a04cc86101312106431809880132104004484990920022a57c063295d52260349488a95313cca54541f8472507a124c6c704914fb603493eca22f00e488b539f8ffa4e7a423c4b5108d4e6e25a939aa72301d49c853998dfa4e620b1c1e502c51e8e40087a285ab08f416a48238ffe208a413c7ff104d0a2e11d828a851308ec14441ff83c207fa133c23904cd099611c826484c308e413042638472098a269c4b509a5136625a84d88e6b200c39a48138ffa204a408c7fd10210e7e11f839e8af712e42bd425f8472097a109c1e30425205e3fe881689ab12d426a44d1896a13429aec07526b953e633d94f8a72f01d49cb538d80e64e329d7c493275d038e3ff80e2a6df12d49b7532b8cb64caaaa1c54109a9516622784490819137e37484af28b2137aaa0c56f0ba5549e1d087c8aa4713dca93536787f64d9a139c6eb046e548c139553f8786116aa9cc06f04760a6c196828a9287185c22295391285511e27b9446aa7b025407b553b8076511aa9ac1f702fe007406c55338e5a1d5aa71c06f2a65101e20394b7841a06b29c0c6e92a6a4e04a1149058db252da455c2370dd212bca118955131222ac48294e304e54c6e247931a911f223c2229539929a23a2a9bc3a1030922d647688b4aa6b08dc25788ab120a09cca4984e4898700dc05a84c2aa670a6ca9953d5846e4e5418993d4aa670524044495f916a23b44af878f0e1554c60a48090a7af08dc189878527ad54be486894512ba54b63c7870caa57011428584128bb71ba42ed55298dfe1cb435c552780764ed499c9446aa4b4fc4a91d3d30e1d4d7611d840926b9548631585dc851b08ec146828b07da0c9aa4bc23b292d24964c88924a88f12b43609446a6534ca4250550f895e543a2d8d3b90c6a057c2bd459f8b62167aa8fc237063609c2262c4ad098954763c1870caa3708dc13954d1846e1baca685519865e0a3aa3dc237295e0c6ca3d5517823201f2147c0750476102414755158dd2138aa89c1f702fd54460858026aa1f17042725451846e5142a86c6eb28fd542e36086e50f0a1c32a84c11f00f9521ea438924aa0f1afca1155058dd25152a51c7970dba528aa4bc703292d540e3978634aa030be422d54ff903639caa7ec8071ce1503e42f940f0e1953eea07885ea9f31de49ce54f78f161c322cdc59b0c6953d624d822892cb262c4b254f3808a023aa78c14928dd21ae4c4886a8e8f0b84362852d0e8d53be463836286cb08dc1b254ed8082023a4b8c76b116a23b44b854838da6520a4bfc8b50f6623b44bf54eb841606baa74c1310115539e022808aa9cb19ec99254838b56520a470c99711c2111269dc8071a7551fe11b947ea9c7065c27254e18f2e1f9aa6fc219036153763679498a9b70f6ca4454d98082022aa63d43301ed51e60208088a8731a3c3eb498180d2531a437c06928f24fc2426c909130221bc07948458dee01a411b84af012a0c44a1c884d1092211447689451316243c459886d09ca09d40ce80f289af12d426b54d789c6527e07b94311211189631586250ba523ee47d898b00d2527a1b2c27106ca231e46388aaa9ab00fca69c13d011553461ed8272a99f18ac2e954b7896a012ca5b49858d221a3c34685c5287a0f7c48689850fad53362148228a9970f242d687caa9930ca422d43bb8776116aa63d47328c24fc611b93f08e8f1c9c3a354c58792060aa61c1f701b553061eb8430a97f1e7c3f454bd83ee08a29c6c32d271952ee35586ad004d52e625783e1287a5224a30d461121952de2a284d4a96b082c0d854b38cea18d2a3cd479116952c6377876aa95f1bbc27154ad83ee011c06d45db8bb622d2a55c05d09c552a602e9472a94f1e6c22d440587fe101422d54a58d1a4f424a8c98b12a21a6a9ddd3bb0eb51f6637984af287a171448687d9130b25144c2490184760a32425c84b1201528e2d994a187921f2aa4fc90727d95276023814303ee027417880d8a93708dc02d93f18dea4fc2a4cc72d0eb5525e1fc828ca92b12b401884c4a92716f41eb81b2a90712d4a4154918dee4f42a47c88911295236169845aa7b34f6447d548b8062513aa41c04f2905522611b86f704e54e5e37e9396a90f26444a48682a90b127c1b254838a12135aa40c02d27a1)) (q (ReplayFast.packedGroup 6 0xd416e9539123d04fe91292f902664a7c04a811b06fa13a44228201027e2134a3c939324e651be14f88faa72704cc94f9393173f1bdc975484d80be04cc94f806f25d649cc2e086f706222134272413f827e48925aac6fd0daa240414582652636098a422c37d09d204cc94f811b244a4be497585d90b82070c5aa92bf037a06348f68b9f108a49cc037829f28f12e7e0208035006e496c96d82ab078a1a46370826486fb04cc94f811b01ca029497c837d0bb2489425185e9177d128e5d4819516a50df697c85d9175a04cc94f837d2b0910c615b92be86fb112424a848b060e17a45b98b9f06962e12139c08b008204fe0de91ec826704cc274827324e60a6ca98413384e649cc14d814d026656dc97c413384e649cc037829b029a56e496d94c123da04fc8ab80330266468ca9a92fd25d652bc48393430b0a511c26292fb0d761bf4289871c827f04cc8d1827324e654d497e92eb295e241c9a1829b00de53048f6803f027e023428985110a0e4bec97c88f725b50ac6370826284e7052413992fb0a2651ba139c6eb056256cc97c94e70266468c03094c123da0df492d804304e64afca9192db0dc2098c17d9157012a00ccaba922502a61a42139c133234653048f694e72b660ac41be925b00861bac97c806120ba416404992ff0d7e548c13992db07ae1b84131826505de0ee422d84a308610df6375806100721b0c4be93b7123e4afc16b870f12aa253c138830d09520df24bec6eb12f90ac6a7394c123da0ad415882a725f64afc92d86eb276e4dc4ad455b38a2256caadac2d705f6247c92d55b3829251be048946f257e539ca6091ed056a0a9c97d925b0dd656c69db86c312f9539e274814d29ce4b6c04882b52b664beaa73c4e9029a539c92d82a70121539ea6091ed09d20534ada946f257e4f2c97f83ad0266468c03080390d96092c44f894f29a256c497d54d1a9ce53440369224ab6b4be4ada92fb09e24baaadac14d09d256c615a8090a9834bac0a481332346018ca6092f9008256d493995b129b20244a37806d056a0a9c95f922525f6496c49f86c3115a4da4ade84ed25b64c542d592ff09a60eac2a0824b006a455aadec3db04e556d6037829b011156c6a60851125f15306020813323465304912806d02b24bac03181490116022427482b505360a9c97d927324b61b0c9c054e3a6d2092aa60d2eb0082538c93981490266468c02f86f711f60ac4254809109d2543c48788b52982546a47dc1c3257d04ce47d82b525f604cc96d95b12b6713b497555b191f60a9c92d82b525f60ac495f829b24e656d402091ed276e54e6ad8889e826723ec15a92fb2a720a6c939813309d256ca099c045026656ee035808a91f723ec09995b78a22024247dc13300d64be4adb91ed2b764bec9c692732b7a4b6c01d85852b7e010c92d86cd012213a426288fb25d556fe099806b011a13a4ada55bd808a143404655bbaa724be4adb91ed2a464b6c03581332b73011404455b7826601aca3c55398dc61baca9c9272ab6b04cc0358089056a0a6c97d92730dd656cead489552b63559497555af89d2022aad6d52323d956ae2a08568ab530a9c92d86c30e1d54de01e84c5049615f4a9b55a791b20f9aad2c6f700d2568e189943cab430cecacfc70126b54f5e19d93d6ab3b169c2cd559b8afa56661d08182aa1f019ca875597840208b2acac2f92b071cc4ac15593890e12aaa4fc063295e0c54a4f559187260f32ac7c703051546e62c291b8ab1b147c29394c28e13255c384558b8b661362ac4c6e90d82515aac3c6a70ead561633e8212ab07027416a5581831a14f29a3c6c5012a00dc17080bd268e4f12abfc5e71cb955f6340822caaf71be4367871aaaf3124c22d4275832609d2abbc681045555d60368088aae7194440b557180ca5342ab7c3c90b6955b632685b6aad7559c388556983ee060aab3c9552acb4f049f655638e5a2532ab0c6bf0e1d557e10f8dfeaabb1b242625461aa365184272555b832e1392aacc94f2a35555e114837501b1555633e849104254f2637b83112791554e02295518da61352aa7c393079d5036188940caa9b0ad4a98554b87b651f2aa4cb99033a2ea2aa3c39502c555162c294f2aa870a8c037808ca9c31beca70553b8d1a4f12a31d46309c954d614d806f27e91c4e151871c8e231c4c34687108d2308dc1ed94d104e622b4348853ca62b16cc98a55258cfe084aa86c52301453e267c38f890c6953de00488f8a9e752e4360803b12ae4d0c26254db80c25432a63c6eb04e152e6360870ca8fb4fb4a3dd46129110d9624f8364a893018ca1a543da7f64fb2a1bc6d909a950d69f686f728670c449fd540d81ee50cc13853fb921e22d413853f5865e4f5e380828aa793531c13a53bb80d251f29d8c6d7277516c699285b0908b046c42242998e064fea146c29905194e4e0309434a70701c4a1b47b5846a1ed2985c46926154dae0239534a6bf1bac9eb53318d7a53da261c4ad09854c763759524a6031bbca3d49978a1253ca3ecc0670fb126160338984932301c49b5498b80e24e0a4c4c23b26bd261e4019300930711ac98e4977896a550a4b6c4f12a0d258602b950c8e8f1e043a3495380b651fa4a6c4b52891251603494b8928312bca1e493f80d2536a49ec15b27e924ee0ad940c923f08d49c948158ffa) (q (ReplayFast.packedGroup 6 0x417482c81bf0396071491292f923da1a2c02381f728ee5634115867d2b3904b697e805f220a0acc14e92bf24e6016c0e2812d23da468c02392eb07e24c02a69c05f220a0fc4277804b25b504b604d812d00be44140df81c5244a47b4105804703ee555aa68c1c523d952ce0e292db25f2520c8f6546f863601f49ef8270a8c7023c9125457838e4be2a23c50f0e414e0e48684e2a67b072c97c47cf89d21c8228ac07516a9108602f9105037e06e495f83c523d90fc602f910509d213bca23428d8d0208ca099c2fb04c61f3c34e869f07720a34193801505120b541f8845a811f06e48f6405fa5d6108401f805f011e4afc09986e90dee4bec9398515056e518a099c42100be023c95f813325f604f4a144133884200fc02f808f257e04cc94f933d002a01bc03592732346536c45693690a22050404882ab24b64e0c27692db0a82134c06e85ab05ae47b401c891ea70704cc94f94e3267a01bc939806b2346536c4a789552a594cf6210803f28de534a210d383011e4afc14f927302664a7c210922500ca0adc97d86eb0556496c8ab803505ba247c44f894f28fe468c138831326794e0e02f8511173d108602f851122ae10845cfc14b0121108604792bf02664a7c15582b7053e496c97d92730d861bac46f889f129e536c8d1805f0a2204d49c192ea88271a2c300408f811e49cc5cf84130841237e01a82dd277d104e02f86bb0826496c36586cd29a1104ea2b92fb02664a7c047927300be010c157841304ca48941d083db29da52cc4584421a8ae4bec099929f011e49cca95922507b653b445688b126d2237ca9c925b00860abc36a826507421082a9cd45725f6017ca9c92db2796520c97f91ed075a56a2a9cc133253e017c01e95ad04964efc8f683a107560b7497f91570b5a55a2a95d45725f604cc94f808f24e6017c97580692a72468ca3f88ad26d254ac96d841324b656b401e91ed049601040ac83a1075606142d692feab5b00ec1d4824a8827145402182af082554aea2b92fb00be4f2ca41952b25fe47b415783ad24b656a601c824aaa73515c97d805f25d61454047927302624e0e034806d02664a7c0458029008600fc92d915705ba4efc44f894f278252241eb93832a6b16f427354ed80ca0f6ca8d5457a8ae4baaa71c05f0d821afca68d2db27964bfaa2bc08f24e61bac099929f00be01a4a2b92db2796142c97f86bf0296257ca685457811e49cca29c0690dd61b042769456811f017c288808e932f019cac4408f811e0a5492d8997075247b40379538932f265c97d945300de524e0a5808a811f524c03794ed23da023c1d683a925fe496c02186df04c9023e037899725f6023ca29c04500864b6ca71925a932f01bc02f8133253e417482c85150546514c37e94ed132e496c38f890123da4b6c366803d25fe0f5c1d7824b114a52ce46f8421893e1082a49c05f2966524c97d851505461bf438f549380be52cc9e592db074201bca71949324b5538e360953725d552ce1d0806f082e4bfca59925b07aa1b2ca9a82a325f6538ca9cc14b29b154de01e84ed04964dc4a1154e380be13a428592eb25b6508c01e94e312ad54d6a3794eca96701bca49c043052a023ca37c51100bd25661b189590e21518e037808ea8a70abc021806f16a94e4e36a82628e134da4384405f8296017a47dc56f296510c6481884f0495017e97c8133253e4bac47d925b00be00a40228041007e4b6c8f6915709d6161416e884480bf017c03695af25f2017c97588fb27264bec92d806d08621b34a294431a7264bec92d806d2926518ca3792db02b200f48f694c11206213c12583a908620222a49d39325f6496c1d09492a9cf01a437b9450a9831614262549380da022404582a30a1a49cc96d803d0496559444f546f80da51bc456890701120a8c93980690dee5224a4984e4a8df01b49a1946f28a7514c96d546f807a13142be8585030a47b2a31c06d28a714340455393a4b61ba427886c328a64e4c95f870f12ae25549a1936927824edc8f681592a6e4b6ca3183a1075606142d992fea8c7092c00084e2a8a704cc94f8029008a010401f92db23da455c2c2943385ba09ca9c9c6c300da55d4045829f24e601a427886e900da141c9c092db02b256b247dd2eb00be4be447d92fb008655d49c9829524e54e4e02184f100da01a49c991ed02b2022c9c085070d824b6a9c9c0430dd201b4a9192db0a0e022a47dc04300be0abcaba484da72e4afa139c4f7108904fe0fb822a80bf4bac91282732346017c09f9157007e4be42e0884d11f649cc0379543011a4bec14a86e909e2496c27286c3272523ee2e0805f007e04cc94f83110dee23ec97d94330b8213942759447a5b61b4c4bb48fb8dee13c49fd84e4909b13a491285c12346017c28992fb0dd21394486895d0a0e4ed496d4273827e455c01f806b0112489497c827324b6213427488fb24e60a8c97d86c325d6019c2e086e909ca4e4ea29942291f713a4032827324b604cc94f88fb056e4bec361935f267b153c97e484d827e455c035837d807e022a139c2ab11f504fe91292f9027e468c1be806b04e5211636693bf267a13121bed2f9244a04fc8d1806b06fa13a4adc851328f24bac96d92fb23da019c2e080370dd2518ca23437da5f213a49128133253e51bc93981c3257e0aac15b925b25f6) (ReplayFast.packedGroup 6 0x50cc28a804d29a150ce02f95e122092d5636882a1278d213622d86918f360e7a210c67b104d0ce63c7871084bf213402f910501361c0412f91ed06720cccad4433980be441412f9462866701d41fb890084bf213404d870120ba416412f80750516240419c833307fa116a12fd5d1109a017c88291a302664a7c08e8057244a2d54210825f005200bc018925b0d224b6a12fc05f220a468c02b8133253e0474ae8922516aa108403e885926d2097c92d95e9123e56fc8ab425faba2017c88291a300ae04cc94f811d00fa21649a1884d244a2d5421092ff0d7e026c380804d04be099437092db098a15f40c18185002e0a2c0fb932c88434bfc35f83a12bde21649b4943304961082a19c05f28664412af7c05f220a01f4a19c02f0843108492d4b55a44a017c882943307922d52a19d1a302664a7c42695f324b657d4af79432abeb017c8828047009e455c96d95e909f6229c42e92fca867017c882802f030a05fc2be85b30b5a07dc96d92f92866455aaf9c04d0dbe0f2c13255ef909a026c380905d20b2005c0ad828b06720ccc22d484d909a4baaaf5c04b09a5213602f910502664a7c8d1811d09ea1ba442692f92bde4b6caf9802f0056496c8ab85412bd557ce374805f220a13d4099929f234657c608e93d0abdf1ba402f910509ea04cc94f91a32bdb0474ae1484d80be441427a86e92346015c099929f023a513442655eb80be4414af385ab290247b2426c05f220a01f401781cb109a496aaf4c6c311bd579e370805109b1579616e8b58abc71ba427a802f2bbf1b0caea55d38e660b52201c1c125f104ce04d832f0e0204cc97d829d0512100c9e34b55837e4afa201c09b0d3e1dec33d95de8267468c02f91052ba6573c04d832f0e02017c882805720ba416497e91570266496c017807d022e2d54912807527224d6c95f840307fa07148f6949d08b504ce04d832f0e02017c882905d20b20a44024828b026601d495f95e1837e4892ae9c05f220a468c02b95d325d5577e2498826aba7215c9e0805f2ba64412aecc6af0d3e1f2aae9c4f52a29545e36186e50f0a1c2446f52fd8056015ca8b409b80be441404d805d25d5026eae9809b25f64bf4aec895526c5577615283c704c9576e02884d6abb34f04ae992fd01364bec37284e325d5575e257823500b200ac4ab895512ba4da49e0885d123e139403e8191015214f2aead40f00f94ce699c93c4aba7026c97d95d180be4414ae7c4f525d5534e29493c4a987011c0fb94770f9215f41d0843109892d5602f9105037207040df91ed25f24afc0fb868b095208ca426c293257d168e0e592be87e307dc0ac812d878a05fa04dc05f220a04b494f83f10b46045c08f915701364bacae392db16aa143c97c884d038e47b42aa94c2909b017c882803129a60124023884d24b647b436694c096ab017c882812d253e168c08f91572b8e4b6c01892eb29a6045c5aa8049008e496c8f686cd109a530426292f92b9715f4ad1c68b0c052136024925b29a623e44819565109e21349394b5580be4414096929f0b46047c8ab83f125d6534c97e86ef00ba045c5aa95a324e52d5602f91052b8e4b6c97594d300ba417482c807316aa496c426936ba816227a426c6cd00be4414018824b277e0e8416b936b23da06e4ad6884d2449571e369850512ed168e1f8805f220a4bacae384e929a613cc27792f925b6520c8f6805f220a06e4912813904161a2c301822b0b4607faae3d2fd25d604b494f95c72b4a49caae3d5c725b64bf497586ef00be44141f8905d20b201ccae5925b2b9b00bc9e855cb80a22d52ae4c04f262925de0258976ab8f4bf497586ef00be4414ae1c03127a1555e29a88e7922a239a5aac29716a95146378945087e304b494f92fd00be44148d18057062a04741f893c110d603dc04a91572aae4baaa42c14501b10fc6a4292bf2b7a017c882812d253e047402b92fd10ae219403e95c122ae02541f891ed03724bac91286ef272e503493943f1ab82455c274805f220a570c1f855c589de4baaae1d5bd0da6013cadc84d524b614a416e80bcab83534c97555bf85ae05149b555bd80be4414014802f005a496c8f695b9855a1b54ad9c3c504c9521602f9105290a00c401692db23da520c99e5557a9a652baa59c3ab2aad5216096929f25fa0c5402f9105023a015ca32885b11961e1ca42546580be441403e81cb038a4be48f6948307e34bac27792da825b519415992bf025a4bac02f910509e613bca59412da5fa519414e92730de20acc95f82a924b6017c882812d22ae00ac1f8946f234604ec975940b11f2072c0e292f923da143c34594830ad24b6c29495af8d9a4f12a37c6f100560464a3755a9838a4afaaabc6cb04955196a328720aa5713bc271546589d2519492d805f220a04b48ab802b07e24bf428292db25d61b34377952b2816227c47c84c3277d519602f9105025a455c01583f10daa1f3ca3292db2a721b8c97587210a1e4be4a0588f9038e513c0e591ed25fe4afc02683c904c954e636a871aaa574bf4377805f220a04b48ab94e380564f42a32c5050e411cd62908734881f0e4c20743f180be441402d805724e64e348d1412d825a0fc298bc58510890fc60a3805f220a417482c83f1257e511c97c81c723da12a402381f7262e0e14114893d092a51921f8c05f220a)))) (q (q (ReplayFast.packedGroup 6 0x5272b1ec1a1034e009ab1dc5d90bba15bc30156398ade17d42db56278796589ab1bc7bb0f7e1ae2b1ac6630cca3832b19c6a90d3a1f2ab18c63f2c5d0bb636e95c909ae034e06981fe85d30bb421c82e8aa4319d4a908552ac5f11a405881f2ac5b147c2a3562b8ad617942c856298cbe4d12b11c45f0696588ab13c6df04cd589633a8552868b1de41a0c34508920d02b11c2c705d5588639b9344a8b309dca2c833eac3f101415f561d8ce6586e24b9360ac330dc40978342ac2f19449a2561589120cfab09c57702c5584633b93a8ac1f149c051560d814a0b92b05c6db04c5582640993452c0f1b5c047c08f0eb55176354945cac0b09e4141842eac070fdc03a9356ac031e7c82d55ffabf60c82afec67b275157ee44d88c4abf30b1c1a782ea87671d0c323880c85b3110c16c83b2abef1b5ca4c55f584d21f4420855ef90921a6aadec6510ce6124c9a2882726c21d2cade55db8192576aaf0c2cb06da04143bc84970685577637e8718abb702fc01355d186ee573e12782b8ab9b194440955c591b6225aae0c6dd09a956fe3808288ab7b1bfc0c455b9912224aaadac3030db60992ad5c24f079d56a62b785d4ab370c441f1555da7721f2aa68c7d51cb952760b681f0a903113c182546588920c12a30c60f0a694f5e71385ed1ca1311e3a18c468b33166431a53858712238299ec531122a2232440c88911014bfe18182cf0ead4bee0279436a5f31b5c3e386af0ead4b6e62f80b717a94b6613b833ca57f109c390529f816a03bc1a692738412496e09191f390ee226284ed1f3213a01a40339098a13b47cc85c8065213947ce02c805b00ba47ca912c6cd11bd468e36a804304c5455e36886d325b107f6023818703c207f431a51058dee09c282ec8df023e4f6a82dc15b073d415e03995a092fb00bc08f93db2bd121ee19088c310f524f637b95cc927719cc41345a38b16557228ac5bd07ae518204dc11727a1017e04d854f00bd0fc6370850312ed0efe03993d682670e84125408f8d5e1f2a02fc51500be44148d1805707e24b6c01883bf00fa215c9e0808f026649ca201c4c52b36092a1dfd1a300be441408e929f077e4be420184a90b45100e8d1805f220a04648ab8403023a4a7ca4e81f7008e045c82e9059045224ec95f893d12fa083422d497d80be44141df92f90382489249dc05f220a4cf41dfd1a300be441408c91570806047494f949d03ee011c08b851507e24b6c018905d20b21a2c11582330916116c0ad893b030205fc97f857d07420efc36484c50862496a28ac3f125b6017cae2910487e3100c047927300be44148d1805720ae416c28a915707e24be4a4185ab25f625f492d802f262a4e1403e84e90a82211a9c2c1170d16534298ac6c3005e1bac02b885910ae4da44a7891f04962584a63951b0712118c18b831925d7238445b82ea92fb100c1f892f90b5614548ab85412bcd0fc628a915707e2571c97d43f18a2a455c201808f24e6017c88291a309fa4c541f88117023a4a7c0fb854101be0b5c17d925b005e25f448f43f1a5d614548ab8403009e017c88291a300ae01f40e081cb005e489495f83f124b54c5628a91570806013c35d86c30d7e496c97f83cb0b66099c26c80d703054bae047927300be44148d1805710ae21744a7895d262a4bec37584fd12c24baca8d929f28ca4e1495f53158a2a571c8ab52eb90ba2574047927300be441437584fd0e1d1456201804f011e49cc8d1805f220a4bac97d86eb29024c5497f86bf0a2a4be427e92fd29f61c3a28ad2eb25f6100c0279481262a4bfc35f805f220a468c08c80950056015c2d584d709a61b84294925b2b52216428a55a980be4414015886726d202ec12581e92b315206047927300be441497592fb0dd6468c27492fd10ae253c02b951b10ba25749c29481257d4e1604792730dd6100c02783db244a1c3c0ac86c30d7e496c97f83cb27095206047927300be44148d192eb25f61bac97e8857129e254c94f885d12ba519438752eba346017c88281190056100c047927329064be497586f723db13cc9e8440380be44148f684032b51515e01684f9298150ce1d482468807017c88291ed28ae100c97d9433253e017c882802d011e49cc8d180572902045c08c915709521a2ca6892db09f64bac9f68907121e4da445a95b5298e0c341c054d18a0656aaa40c40325f6023c93986eb00be4414ae8948125d5519635d86c30d7e496c97f80512bb9518e37095daa867023c939805f220a00b48d18057023a536c459885d0a2b573c03e440380be4414016808f24e6468c02b809b0df24bac37b8403253e0474a3f88b310ba01f4277942525b5100e02f9105038e4be412fc2b3288d04ce9f692ea811f017c882825f25f6145495f9397244a023c12f92fb0a2a4afc9cb87cf24b604cc20192da8f9f0134adc4403a44a017c8829483080504ce12f92fb0a2a4afc15095bd00be44148d18133253e047402b9433114e21743e7807ca867026c12f92fb0a2a4afc5aa92ff0d9656f402f9105234604cc94f811d00ae237c12591570742570403e81f710b2060c9a1857d0989145602f91052bc2017c8828133253e145492d802f04be4bec8d18057023a519442c936929664bfc0e581c525f247b4a4185ad25b651dc36688df22ad145602f910504be4bec82e9059052e) (q (ReplayFast.packedGroup 6 0xd84537c11729e9296e0f381e32cc126a63108633134e01142a38455060e25c407887812c9e079c0f189a90492228c4b388cb0e8e28d4b308f0e946b0c5408d8362935301140f381e31f0a14b467e8caf062a020c08a8f0081e3593c31986211de23e4c4d480f11d66011452d40f1935208d477880290c66078431081e3023e2d641248a3519522f6462788a701e23d240278a5b8a8e278480540f19de204e478f809501e2059c42449a98d8e3bc412488a726da26a4022804f1d663d240f281e103c607140e381b91fe640dc7b9868b035a109c11649a99de200a431981e10c42151c805852d17d24f1426389a91d6601044efc16f1e9126a6277902292e3269c22a83070c6607940f0862103ce4dec026854712e2402c7788f490a5a0b845f48caf04aa05b468649718c4218cc0f381e526f6151c4d3804308aa0c1c39387811352277c73f89711d9e0a2c37186fd2c963ba24f0c52d195d277e1708781196d26f61898ca893531e04026804303ce07949bd802904aa26a417089bd1d3e3cdc08f89df1f3e231e18986f100b60d8c463827093bf079c0f2937b052607147f049bd85c2078429686c50e8e33f45f48d0d12d20c4c9b693c5098e05cc7958e87052e13ec7a149a98f021c9c0218e7f12e23b3c14b8ee90dca592a4b8c3130de2016c4b88270934f1154183863303ca112c31081e7134e29d411c824126f6599c4de80270a8e26a44ef82e12ca23bc4767833f0f020c4c54349df8c4218cc2a3845503c2112c776904f200e407c4ef833f1f5e0c4c53e80b713c1277e3778037052a0a5c7579041023e13bc02e807d0f0a53eca5c49a988aa0c1c53a81e703ca08e401386210c664dec2a389bd134e0784225966513be29bc776904f016626a49c18a5b02720d0a9c1c31502723c72537c455060e188431981e703ca29d49bd85470472009c4de8241134e112cb28833f14de59aa53ac9a708aa0c1c0f2844b03ce595c9c1964f2caa0cfc11d8a75004d5956b2781e503ce078c52d966b14de413c7c78313062a00d47d78f1d0476045401381172ca929beb32852d14de59b631986290aa529be0f281e703c604542ae8a6f004e1a9453684d52cd929be25a8a6f2cdb1e04805566b94b607940f38eed1de21e041898ecf047629bc013564facd6593c7765383acae269c22a83070c660794225862103ce151c25a802704760cfc9c1965b14b659acb368eecacd70b741708f8eacb7596c18a83111f65596e31986290c4218bc781831326e54e0e0f381e32705595e4d38455060e18cc0f2844b0c42079c0f18fd31da63f5c7bf965705c6151c25a802704760cfc7cc8a5b06363c1c9c1c5590229269e22a83070c66079431081e727063f4c76989bd1efe0b8cb2b8547096a009c11d8f9904923f1c44f86f700d2253c13881e31422153c2ac8f0701de269ab2bcf7f05c607940f396650a5a3f0c25a802704761a9426a85070a0a0af451949bd9da63f4c22a83070c6607940f0862103ce08e49bd9667004e151c7e1852d0d8a00dc7e38a6713de02c44de9657159a4f1404389031d2e217cb2d565789da13bc7e782af1d2d4e0e22a83070c660794225862103ce595c9c1854f067a59ac9bd96670a8e59bc7678ebf1dba3b84030943509da13bc77482af1cfd59be170966f14b559ae2258455060e595c2a7833d270618cc0f2862103ce59b4170966b14b6009c25a85472cdf59942968f9f06223c3ab36cecf1d7e3b2c18882df14b559ae22a830727060b843c68a6caccf07940f39666a81713a4a055669a7be01f2b33c26304721a8c013566583ca079c5328a67004d4e0e22a83072cae07940f38faf2706009cb329007203e1bdc77682391f1e0b7451981e113ba00d4352966714ca135405984e9134e4f440438eaeaccf3bb411c8f8f05ba15642a789a702363c72b32cfaf04723e3c7769225113e253cb31d01f0dee01a4b31538388aa0c1cb2b8faf1dda12d4803901f006e1bdc03493831f1e0b7436693bf113e253cb31d47f0a9e3c729c1cfaf203e1bdc25a9007006e1a8c1318267270641041578eaf023e597627793d0a7073ebc80f80690dee12d480384ed2cba4e0c03486f703ce078c45994db04e23c741869661826a0452b2ec4b5200e407c27687071f5e01a401b8eaf0582047c1e283c700fa3d1c82988592686168ab2bc63303ca18840f3823b004e12d435185472cae3bb4803901f006e59747c78263052a0a5c7579041023e13ecb2fc6e927a1597625a9007006e078416e8a6713be02ccb2ad65d208212d480386cd05ba00dc80f8a3705463abc2779654acbb26a480f84b5200e13b448f8a61146e229c043885d1d5e596e02e807cacaf188431984b50a8e595cb2856598e12247ab2bc2df0f1a29bab2ac05d20b9594e9b489570e15594635184b52ca20b84533852d1f0a098c14b90030f1629bab28c1e503c23b747708ecb0d8a098c1498295052e3b6473f8ee9006213ec3c586e90e1a255c9a184c50afa07140c08ec094b707940f38a5b14b2009ab27c2df1d9559360f381e526f63b74372823b2c96009c3518ee104c613b414a94ab1cfd592e0f381e526f63b74021804d1cfe3b0427d94f30b163bd436f81c51db20a4cb235649832a081240ac6571029591e1e38260ac8b02dc0f956438db21b5c2da5641847a08ec19e563f8c7e) (ReplayFast.packedGroup 6 0x1b14296854714c62fa462c868b0a9e34d474186670c7e1a0c04a811b128e02f4432886911fa3a8c2638d51001215b447287290a3926a622a8307134e03c41b3891d0dda0b8401488c71d3e08d402782491d4612bc6a8854f1d06025408d89a89aa3018c69dc54f1d0526a669d8e86923b07840f1814b0e3f1a2c11546ed805239fc022804300823b74b278ecb0e3e3ba437686f90a262322376cec11d963b7431084510c5e3bd41e985bb0dd9232636887188e3f1b143c5891f26d2255c77084ed0dd21c321b3c3671dc20d9c07889a70052153c75f811d1a323ba437c871f09de13cc76e891d1dc91c7e014811d1a323ba402e807d10b2215c9a19369129e232438f82971d9e1bdca3f48c99d961b1c464471f805207940f3937b009a3b7476086c528ae168c772871f1de92326b2793bf1d950d9e07889a700521154183811f06ce23244d48d190a9e3c6268cc05d0f161af427a86e92ba926a602e84af023e0b840148095135234648018051009e3e347a18235049234ee44f88a3001221a40b380b89a33047c277896893531e2c35e84f50dd2503c97e48c98052047c170901b0f16346445688c906c60c344d4804f1e76153c78894db1f4606e40e2870126b63d8c69bc3f71fc926a631986210a8e26a47fd4d198d7a18cc0f286290c4218bc0f3934326d209247c4937b1ff633f629684fb2789161e9ef92fc86cf0d9c36388df114e217407889a70052161c82e92fd00ba277e2a78f108b0f18844ef88170df20b8422a83070b0e13bc2798d1919fa40ea68cc6f91a3224748074d198c42205c67ec78d100e35422c3c2e108aa0c1c2c386330c4224742a38ffb0a5a34e22c3d02704821884228862f202e13e47fd804f07a63cec2dc83af0b0e343a4efc6c711be228c43486f9023e0b8401486d113be02f4002905d150f13a438c49df8052277c53ac6f92849277e29686d10d8e1be44ef871894bf127c69249df89d241744b1c05d1ff50d9e07882e1134e1154183863303ca18840f3836712c6277c9bd804d055a151c69c852d1fc2071479b4a3583c205b45f449df85c200a422a83070c423df402d8a35102e3e544ef86f90c66188469d94250a8d28d608f86d113be1be4a1287191f0a13a436293c527b201f24efc6f90a5a50947c2496385c21154183896292df162c699436785c21154183836712c71e3465b436781e20a5c2a78963134e3c0404a811f05c200a453a885910ce02f4296836692c7258c14b82a11f05258e07886f92a72258a4b4c52d268d258e7c193971ea2511c0e08f8a8ed325a49b693c48ddb162c1d78d0e81e303c44d380290dda1da446382df0d8e4efc44f896b12c63acc022900a92c70c3439387810ed61bbc75180451ff51da622a8307061a18cc31084bb0a8e1da44b787270f02277c73f874712c625aca588ea293bf188431984bb0a8e010cb278ecb135314b469b496f9d66010c7c947698d8a00a40f082df277e227c45188a712d6259c9b687691de23acc296804117d2277c26347698e4e1e043b587470ed1231e4638051008a3a3a463ce9f00863e12376c455089603c419f830d134e00a4463964f0dda1b1c9df889f114625ac465896f0f1a0d8a4b7c30d023e3bc439387810ed21daa463c455089603c419f830d134e0c1c31981e50c42079c9bd8547118e047c7788a5f0e4e1e0477086ef00ba1dac271890d12dd231e02681e703ca4dec186802903c6231c4d48781146a297c1708363119225943a38f37037207147af8fe114fb0fdca174a5f9dba13bc7704a358f02079c0f2937b00fa216442b885b26864f04465836305c23b7476086c528ae168c7728ef52c9a3ba414b86fd0e3f143c38f49a9861a3bc480582e10a5a32bc14b90450f1613ec4ac48c783ce07949bd88c692e33cec0e28fe4918f017477090230f020b841b188c912ca1d1c7fd46edac9e3b2c7c9811f0f020d8c46489650e8e0d9e7c2804f1e5207940f181c503723e0c7a8836187ee06b2078c9a708aa0c1c4b8964f01e21e041b086ed13523a3c08f8367118e3df21b3c97106c226a43768e8f023e115418389a701e21e04b278029196e28d49ad8a5f05423e0c53a885b1196127c1b34a75823e00a431986290c4218bc53a807d00ba3e2253ac1c51e52013c7c284ef1f0d297e0148e8f023e0b0c7c683f71ea2016452f807d09f606e47c2804f1e51297e37286bd0f0218cc31486210c5e21744ae870d09ea3e2251ac6e30dfa3e1c7c6805d0d7a13d4aea49a98dda0d8422a8307134e25c407887812c9e079c0f182491146232c51a89a9130e3a0a4d4c6ed08aa0c1c4d3897101e21c9cb2787810d8e0924451896711961d1408f8367023e593c22a830716ee157c41e8d46930f04e408a46ed86c2115418389a712e203c43c0964f0c4218a4319862f130e00a47658e7f0d8e4efc44f894f13521bb4767884380b65142376c7270f023b2c3638029277e4da44ab889f046a0044009845114ea3ba437e82a126b63b643768edd095a1da442187930d721b4477a83cf0756344a3b4c6ef1dc11bb676c8ecb046a00440098451009e1b4c76083cd0d720ea43c98a5f19ee210c37687691df21f7468c4a758dca1c3427a8ee0935311541838cb686c3115418389a712e203c4b2789a91d961b1c3c0802903c2078c9df88a31196296c75f831506c6))) (q (ReplayFast.packedGroup 6 0x29c367845504c23f2c2758b7106063dfc3ad86cd0a524f1447c894f2782298474b94a903963f747df871b05424eec7cc4a6183ca07840f3851313d62984058814b26452dc67e58b710a263a5c38d82ad03963efa5c1c55b045d2dc638e82ad055e3efc531c1cb1d2d25be04789e1014e1b3c22a862104721acc181896f1f96143c3ac8a359192204a4b7ced304723dfc01a845506061acc04789e1014e1b3c4b7875b0a5213a411c8f7f0a0a3f0c7e386cd146a23e49e24a3584763e6403486f703ca078c4a793c12a1e13947ab85bd036e0f5ca4449a3816e02c45228563134527860f281e7297509ce2ad822a848f1a9c3af408f848e3f0c01480a70d9e11541398fcb011e1cb437c89e11d2e010c02083031efe3cbc3ad86cd0b0a14a4263851312061c7442782b72b5a3efa4f0c08f0df2029c367801100261cb435c82731f96091c7e18ed309f23f1c38981c713c23cba389c05d09f2216442b93432782522ca398fd90f2e3f72284cf572c063e62047c2471f8609cc7e585091d2e13e401480a70d9e3b4c22a8713009a0c0c7bf86cd13c221649a1936929164f14262824b1fb214a42be83a1011d27867e581e50c5218bc0f192fd1e0e072c0e08fbf1eae53ac9ab83fb0ba51c4e1398fcb0a123a5c0e38f2e8a1309cc7e582471f86029c3678ed308aa1884317804300820c0c79785b70b0a144c28486fd0e2514267eb845503c2112c7cc833f14b63c1c18d8cbb19fe2fdc04180b1170509ce1238fc300523b4c22a844b0a121b8c37c86fd067e3f1c13989a7923a3a5a139c2732cb9142605382618d9e143c38c4247814e11540288045009e0c0c13082470a1125be36787188a131424310853f1192204c3ae42479e5e3a5c0f186e30dfa3e647e3805b03723d5c12385bd285e0f5ca4488b3121a139a139c1e703c6045c08c81151e0d091e0f281e3035d03c6367871c814f115418389a701e23f4c76982471f860984028804f1e5e011401482731f9e3dfc12488a710ba0b8c11a8e9703c2140c7e384af00ba13d403e8be702ce029c424472989ea3f1a1b3c77d0e1509ce0288f7f1fa63b4c124889f129e013c79780451d2e115418381e304e63f1c37e8f99291206e41eb942f1ead09ce2848f7f1fa60b8c797862108a2232440b8fd907a60ebc4038d1684c3013c797804504e63a5a123c0f11da63f4c4d38455060e18cc31084bb0d8a14b42a3824705c63dfc021804d1d2e3cbc1308273838e3f2a130c04d1e5e010c74b84bb00520784310862f04e609349e288f9129e0d9c13086df1fb216ec2c58db502da309a1b3c04d1e5e010c74b81e3037207147ab8fbf285e0a4c1eb8f9929123f1a139c0431d2e093412a8cd3009a3cbc0218e9703ca07840f181b9038a3d5c7df942f035e108c2fb822c848f188431984bb0a8e03c47698fd30a5a269c22a8307048e010c0268e971e5e09cc0e28fbe84e709cc79783c7146a3432139cf2f097618843178fd90b7625ba123c6210c6612ec2a380f11da63f4c29686c5134e00a422a8307048e3a5c7bf852d0d8a0924453936d278a09362778fc6848f3dfc0f08be900520104797816d03c20934453936d16e2131a078c9a70052115418386330c4203c477682470a8e401c1b38eaf00860104b278f8f1e8e1ca42898511208240cc2c282728e53407c02080430e523c7422a81e1089604d452d854f067e27845b68be7016634aa4f0cf471f1e114427584ed20664104a1482a31fde0f341d48caa8e53407c08d87290adb13ac2b6472982962db22b6c91d20650d9e0788455060e269c123900700523bb42b68f8f009a0d9c82084fb023e1ca49e8901e8e531ba480f4367a00e0d9c384c4ef203d0d9e803856d1f1e1b547a3836710b2215c9a193c10b46414c80f93ed1f5e0a5cb2386ed838a3fba1b3c11f06cd15b608f9225114e217480f805d09de01f2123ceed00520144022804f2c9e3e3c7578f47048e071c81981b91ede15b4820891f113e253c0f181c5285e3fbc1eb83f7203e52247d7456d83723dbc0f081e3038a50bc7f7868b257e08b228ec1c72065091e0228eaf023e01447c78029099a132c28e885910ae4da49e093bf048e57a436583a12082414c284901f206652a43e5879720b11476274836780fa017480f40f1934e115418386330c4203c41b386ed0a3a15b402285470e5202144f088c71ffe144c80187091ff5278617089e08e5318bc3108045008216dc31985470dda0b84531852d1a6634ec79f87291e7534ee0f08b7182de2fa2531c62f0c42011402085b70052231c79b823505c23fec12484af113e228c434814b0a9e3c3c04a811b00c602e45b8816b00111c26363878b0dd213c4384456d8a3a115418389a701e20d9c3768ea71d4615b429688c71d3e1b1c124936912ae29d4755878b0dd213c4386456d86ce03c44d38455060e1bb428e856d1d463a9c17080290e52231c12488a310d234ec4d4c095023602f2394c6330c4212ec27585471a5515b64d380f106ce115418386ed0c66188439484bb0a5a151c2b6472989d2231c74f86c70a0a3aac751878b0dd21c2638482488adb13a44d380f106ce115418386ed05c2153c741811b12d207845f48e9f009e3a1c265816f1a6514761b38455060e269c078891d1cf2177c37682e1005218cc0eb81e10c42078c4d484bb095a) (q (ReplayFast.packedGroup 6 0xce469984f51a1e3b82655c3af1955343e31986290c4218bc7c48d0f204534ce19c80651cfe3acc7478d0f8f0a1b9436196532bd10ce600281e503ce4dec19c899d9d3e13b47514961816e2d9a19cc1e703ca4dec05cc4fb09ea3fea002c06506720014699802b023e02e4b2f811f0056079c0f2937b03c6408c7fd950b0d82255c4ae934310ba131403e857d00b601644ac8fa31ec63cec0d681c51a6d02e619c8065000a34cc08f802b03ce07949bd80a70db608e40f0872d1a1e3fec25686c10a9e3c4404a805725fa216442b934310ce253c43584c5278a258407b857d0a523e8c186875b0e020a2c16b8251049e02e401381871e7605ac0b9899d0a79343e19c8065000a34cc08f8d0e9a67079c0f2937b00ca3b7469d8d331de134ee0f381e526f63b7403286e52a16255477093c1295534ce0188d3a800b019419c80050f0a34cc7658ef1005e34ee7708d3b2cbd36d676e8a518db2294269dc54f198934ce03283390056047c69d400580ca0ce400280a71b6a00ac08f8d330dd20174669807d1f1621744ae870d29721aec35f8f851f2a140c29f8f5f8b5213426dacecb0d863b84374805d28d934eeb2f8d338e0e18cc31486210c5e3e244be951700b6015c02c90231f463c447b183bf2b420fdc1614d2b9ff6334c7c24d0f8056597a67fcecb1dc2334e02e95e2998b047408f8ebe8673019419c8eb3000a3a9c73f8ea312c63a0c603c1e103c62fde09c871e97cf01a49af4963812a046ca4f45098b7a06ba19cc3391d3e3a8c1b0c54f2b12018c74143399cfe01940f281e70671001603281e503ce14240028e7f1d3e0ce69bd8e8f2bd24da44ab81e703ca4dec74786c328463a8a002c065000a3b7419c811f0056257442e896300f9001603280a708aa07940f081e726f60c0c0028ecb0d8600bc1b0895726d2092c1d081c1038e3b1c7608a63809e1f221b0c1e703ca4dec76586c328463b82002c6d9000a047c0f381e526f61b641b0885d12ba4e547c98a518a7e52621b0c02b03ca078c03e81cb0382016c7c18f5106c23df2002c11f00560b74af4897d2a2e228c002805d10d202f4294875b0e5a408a284c50900c9287e50f87010dfe3eea50fd0610e063eca455c05d09c91426284885d12ba0ce2284c8ab0a121b0450f934312ae542c9da89a328461bac7f28ee1204640ac7d192fd07f2415c7884a1f80621b0447b84c5289e15f450f8ed9023e01f402e8fe4943f294408f807d143e016c0f08fb7298a3caa50fca1f14a3078476094c51de9287e0f081e3023e01f40e0805d1e76580c0c183c91eed25660f281e1009a0602455c5091cfe3a6c45586e30dca1b9c3758eb31d763a4c1fc949726b6415c149830d1d063a3c08d82dd0f1e2562455c0370d8207940f0870f2a46255c743934326d21314a2792250afa3adc74783c9009a061a284c6c103ca0784284870f2a46255c9a19369039639fc7438037244a1314a278e8f0afa3adc02683cb030d142637481cb1d4507ae39693e080cb07ac0328fbf14c601940f0844b03c6052c261c4ab045101960f581e503c601940d781ad07f618bc2ef86290ba501960f581e503ce3d5c2618509096a0194013823b1f3114262ef8509011f07940f086210c5e0604ab7817e80cb3d5c032808f1f9e029c0f584c3143e07940f3937b1efe1b0c4558fc6943f13a427b89f39f8625be36c8a60898707ac7ab84c3008214260de8f2e89873d5c0e08e9683d7023c7e78fcb03d624743948e9683d73f2c48e808f1f9e07ac50f84c300523f2c74b89f314a214244b78fbe94a3269c03e4a1f8d821b0c7e180511efd25be42c9369268600a45288fdd12de2f9c7e18a1f009a3cbc2d18fd90f2e0f1c3e54a1f805207847bf8a1f00a52f9e0148051009e3dfc797824b07420ebc3f78fd892df4da49a180290afa13147e180511efe25bc1254a5190ba25744d1c6e70e1d142642e895d10b24da42848fc30d821c3c3748fc68a1301440278f7f276e3cba261c1eb00523f2c0478fcf1da6029c22a81e30d761b6436d86d71f860c0c7bf8fd913463a5c02984fb098615f4262890310be213ca598fbf134e01f402d80590a11269e0f081e3022e1c7a261cfcf1d2e13ec7bf81e1134e130c4538a1fab32092a261c1e110ba4db49e284c300fa27ce02e8fc68987130c0598bd8934f3a5c7bf81e103c60b0c15e960303063d5c1d0842900b2092c453885d00fa045c11449a39fb23dfc7e181e10c42114431780411e5e16ec1e9858b075e33146038d0f010602c45c941eb9f9607940f389a3004e1a8c7e58fc7011e3f3c0538b711f8613b448e8e9700ba1ba43608ed3006e07ac2be945f098907ae7e5808f1f9e029c5b88fc303ce07944d1802717ce3b4c5288fd91f8e13b43748fc71f96247474b805d006e07840f1868b134e3cbc2c585a313e6287c57988f9120607ac33386832782217c4a384e525fa4c34b2449a783ca07840c049a3814e2dc47e1808f1f9e3b4c22a82390606268c27d89a6934708e411d81e1123a0af45208a331346276a528cfcf16e23f0c7e384550f96568c2888e9717ee3efc528932705860714b138f2e97ef0e8436083c72a6e3dfa5f3c1e503ce1ad4a0b4b718db2140c530c53f09a925be2d585a91e5e0ebc7ec408f9da6079c0f2808f12de009c25a8fc3006e3f1c35886b513c2) (ReplayFast.packedGroup 6 0x19603580711d2e3d5c4d381c11f95001600280830a22029c09a8065010e021422a81e10896188431781e3045208ac2b084ab0556023c21483030b6e28ca041c0050106052c5be4083814e1154002871d00860c0c09a8065010601040f0844b0c4218bc0f1891d045216dc2558429146758243ae49a59466269427684f7202d28ce7fd900309e23ffa4d2ca5b20351c76a498004826b1b64022850714c1019622a80050e3a010c181813500ca2694020802903c224740a58a331d823cdc79f82dd2bd213dc5ac8bd9114e02cc9b695ae946718bc31080410b6e1b0c021802903c228cc51b82dd1dca23dc2c2890317b6213c0b6824a94670784658816f17b12696020804300f20784310862f118e3b2c794891d02963e2c2db858519622f6c0588b5e8e3b0014044814b000904d609a871d1dd2019422a823900220c0c7c682dd146504d64d2813494b713ac81749a58e3a3ba403280050a9e3c6408d814b134904d609a8a5a934b1c74774800500ca11540f281e7134a009c02183032bca3e3252dc45508960d0c52d4135800a04d40f081e304563d7e2ad809094b70014319862914b51c7600280a70c661154314844b0d9e144c38e86f90dfa0cfc52dca5b0aa528de51b8edc9a6f18cc31486210c5e3b8416e8f88974b3df4a6d8f8c96db2e945a180b716d928de16e8f84946707940f38a33146e009a662c3030eb52f96367872d0df228d43ac4b8980fa21649a194a52789261e7c98ff30f9e3d22284c2a12af5100e0df8ed884e74d0c9b48402815b01f49ef9450800b00141398eab00ca3ba428480a708aa079422581e72036261c19f823b171212d436c937b0a7e009c181804f1e8602b40b381c7205d2e26822901b0dde3aac08f802b2cba400a4deca7d1ed5261e00282731d5614248228ee900ca079c0f189bd04762e2480184ef12c6261c78c4b898dde0194774811f0056029c22a81e503ce12d436c937b0a7e009c181804f015a059c8f6902e82cf140c7af40ad9e863e3416e823500ba12bc01581e108a241241e986cb075e237c6868be502ce227c0568008937b14240028273208a1bbc755805d00ca3ba408f802b08aa07940f38fab062609c4459885d00fa13bc801937b06063e3415e82dd137909ce13985092cd92dae7678fb31f46258c7814299805600c476e427383ce115414c83030a12078422581e30272045419f827327310a6614c8b6b16f92e0e15084aa96fb07840f1855704552dae2ac829886670ccc5b38b6b069e2e825b3c34b06a62dda199cb6706662e2214cc0a70c421d7414c881286670d645be4299814e1b3c3ad86a70a1211540f0844b03c634dc14c8333067e130c09c84ab1705297e37793d089870a8438d433383ce078c2ae81148533029c367875b0d4e1c6c69b850f0a12112c31480a726c2079c0f286cf0eb61ac435980270d4e1abc52f86210c5e0ccc3f494e1053217541fd82b9009a0954b1c87ca866714242258d370a1e13a405381e703ca1b3c3ad86b10d66009c52f833300ca07840f184c30ace3314255822c998b18bc31485d3198a00a40f281e103c60a84156965b045a06bc24d909d00fa216442d936911960d7c7c18fb71dca40ac7704fb785ba3e4c780946f1ef93e0e77c9013244a3e5a261c50900ca029c52f8333198a1154225834309860a84b2d8b8a8987078422581e3098534de0538cbb8d9e1d6c353871894bf1b3c29f875b0d4e5092199c0650a12029c73f8e9f1d661b3c22a844b0c4218bc1998a5f1d260cfc1898d37055a591c3e78eb71d0e16ec2c58cba9a6f1b3c52f8e93062632ce74d844b09561e1c24f8d6e94bf1bf47db43339d663e0c7478d3705ba0ccc74d844b09561e1c52f43338c5218bc15094970666511c75d8e8b0bae3a9c2e18cb29f073a3c16e8eb308aa112c749833f06261e1c6824d379d1e1b8c37e8e931d460c4c0349225262609c2284c0a70a123e0c69b5037a06e13cc2778ffea06f3fec27c9016946b188451a5027805e00ac7654f838d9e526437c85550e3134de053850914a200140328ee91d56400c015811f1a6e3e343668f83204e41727c1c4ef203534de75586db1a6e3e0c813c05d20353e0e36d94990a522944801807d10b24d0c9e2868d27a2406a4d5c04d2c4d1426053800500ca11541818f8313563ba416b86db1a6e14240f381e526f6400c256811f005640dc80d805d204e01f418688570a9e21aca9e8f18a06f40bc825901b205701749e794a88a13079c0f2937b2006406c08f802b2056412c379805d03ca078c03e88572782250445585091ed540ae80d84ad2056017408f802b00fa409c42d830d11960d7a815c1e103c6126c345822ca04f00ac02e807d10ae21ac9e088590a9e3c649e884e127da025407a86971f5614f4147819b1ed53eee22a844b0ef626ce2a7833c93571be47c18065014e115418186db03ce079411c844b0e361c64156829704a2009c2a7855d198a0cf44e389ab06a612ac4d94f8380ca0014053845506061b6c0f381e504723aac37c8f83004e094438d4fb7852e1c6a7c1c6f90db61c6c22582ad1d3612ac7bbc49f158134ee37c82609a6f079c0f2937b09d234dc19c8eaa9a6f13a469b84ef0672406a69bc4e920060ce637c8718800b029c22a81e503ce001419c8d3326f60c0c5284d338172267219cc00500ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4e34a38855292131bb47a3408d828200fc04648cd88aa07840f382af056a00141828141007e0362465c6cd007a4f6c9df48c9a90606e47a348658cda08223ecc6bd0e191ca63948fce86cb22ec47a4363a60a2d1a1b0c1e103c608ba07fc5e9032a3d9a047c1e503c2519a043ccff1dd1020e00280831d0601cc74980711d16021c1b0808f055a3a6c1ed8e7f1d2e03fc75782e108aa0c1c228844b0816019409c8b68811f001474b80831d0601cc07f80551d5e39fc7498e8f0492227c4a7808e86c300140058e9701063a0c039808708aa03fc1838eaf1cfe0b847518e9300e23a2c0f18c4f27263a3c124889f129e064ca4440ff9d2e03fc1b087871d650d8639680870df21b3c00280831d0601c474580731d263a8c00c801b08aa18841b0957b055a0c0c3ac871909d225140c48eba86c301c474580731d263a8c74d83db28fa13a40aa40ff810e00140418e831d4601cc74986f700e23a2c73f8e9700ca015400586290896114431780ff05ba219474782ad1d36102c1ed836306c23a9c2ea85c11bcd0d8e7498e971d660c4c1b240ff800a020c74180711d1601cc7498ea31d2e019402a86290c5e063475983611d4e17542e080ff17790d8669d8086831b0c4ca77945082ab1b3c19c4087800a020c74180731d263a5c0328e7f02aa0c4c04341559d0601cc74b8eab031a0b0409c815486bf3a8c278899d16e23a9a0aace83031a01cc74980551d461bdc13888af1196055475788ad26d257a474786db001607840f1835f05ae5334133435f9d0601cc74980551d461bdc13888af11961e3c1b1418d80e63a4c02a8ea30dee09c445788cb02aa3abc005886506c61e14043408381063a8a0aac2e10f160d8a041c155031a3a5c1af83151d66020c75384af1cfe0254002800b08aa11443ec8293052e3aac1b086e116e2140c26b946b060e16ac1e8826686c33a7c4ce83608fb31c0400280751d1639fc74b8055001618cc22a862108a20c0c74782dd006a1f6474388cd1d360b0ca41850f1d3e23245f28eb7079e3abc2a383ab0a5a3432466c1e503c20a840c08eab0afa16ac4ce88451d3d1f6601a82dd046a054c004889f2bd250cc75582a11d35055674b8005031a01d474580831d4e12bc73f80951cf2019402a845503ae07840f187d906063a3c11a82dd006a1a2c4668cb516b22f646278e9f0cce18fc3419225128e227c2ac8009195e055447ec52b11c91f660c68e9706be0c54759830d2b7e23f475583d70e02001403a8e8b01063a9c73f80650036233474f899d12d23abc39686db0ef64f8440c87930fba1f6475d48fd800a002c22a93932af60c1a466ce7f1d2e0014005845503c211445b8850328d251ac1838eaf1d0e3adc17082b11d1e0f4c655486585ae2192438c99d1d551c760f081e304550d7e0418ea70d16039431981e10c52078c4d3822d0936154c002805500ca39fc04a80f710e223340c680831d4e002c22a835f16e2157438e8eab27320c0c5f2471d8dd22674a6b435f80ca3a5c73f8eaf05c20d7a0c6ce7f012a039474b8065000a01540f18e9300ee0c4437b93c901ee0f5ca1881b1121254d2041c00501063a4c03a8e8b0b82177c314862f0baa39fc74b806508aa063418683151d661c741838eaf05c22dcc2ae855f1a5e17bc6a0471d800a01d473f8e9700aa115447e89851d560a5c1818e8f05ba1c724c2c72d00ea3a2c2e08055003613c437484e1120e24349b4895d2bd225b47478eb70db60a4c9f08e9b0f2e3aec4c2870e91fb1c04396877b00ea3a2c2e080550036114431795bf11fa13844839369037a3a1cabd8eab2bd23a3c36d95f327c21f743d148fd89d213c4519418d800a020c74980751d1617042ef86290c5e175473f809500ca01540c6827905060a1c47e80f72862242427384e10dd213a4519c0f11d5523f62e08e7f1d2e11540f183071d5e0b8468d819318b9219616e960b1d1d1c765288e9f09d63a2c2e085df0c5218bc2ea8d2f0e3a537428b471d8a5214fc74f803709d626a44328869278223f4a9d84e4831b001403a8e8b0b82177c314862f0baa01945c2818d1d5613c42ae8d78831b07842ef86290c5e001403a85d51d1617045fc8065170a39fc22a855d0ab24e646c28303016e3402041c0051d2e1bdc73f809500ca0154a06406580ca020c0c6811b023a39fa0c6c083022e00140c68e7f1d7e01c438e8ec6934f07840f1871e8e3b07840f181c10e3e3b92096c1e503c200b4813812d1d8106360418065022e001402a81e103c6047c741807300e23a8c7498e8b04561a2c75385c1031a243c45a808e831b3a4c057c6f709cd023ea2880878a9e3aca041c065000a01b40358087123a020c770811b1e21021e763811b1dfd020e032800500d6023c0f0811703c608a422585c109560194002806b011e078408b81e3045201bc0058087010606f47954083800a002c08b81e103c608a4314808700ca01ac047806d0c5e1754225845500de0cf404181bd1df5023e772811b1e29021e0f281e1011e05fc28384290121020e0f281e103c6046c1888c65037a064c7608d63084605fa032c117000a015422a81e10c52112c31781e31da6019478381191d2e01b4037891d1eae3e6419e8fc71f96175411b86f70b8208ac0418bd30166155c6424083895e025407784e717f2241c0c680af0a79) (ReplayFast.packedGroup 6 0x7047b7409b811a01e4383808f0a2e1ba4803803109d2026c4d3408f811e3bb413ac1451465023e04685071d5e140c819808f02d7071c7a3408f811e3e3c028808d0a0e3abc281903303ca07840e5817f078a3fba047c08f1e8e013c04685071d5e00ac0478f470a0a4104361901f0dd2140c81984e903c205ac829896d12ae575c9b48f6f2a4e092a0b5c08f1e8e07940f085b30301023e04685071d5e140c28e408d811a05ac8038275011e3c7403580710ad9023e2c38faf04ea05ac803808d00161154225845101ca023c7b7806d1d5e407c27a84f3208240ccae3948328d63d1c82982b11f1e0c241e98909075e097c7e9833d0622593c67b42b1a9061b4cae3845508a21bb41588265060e097c1e846ed88aa114415482ad060e0f44a0f408f8dda09d4047891d203e40cc27881c320820adc7f7408f9d5e05ac803808d001606e40e08f47011e40ca376c6ed0b0e062c04680e500f201da2c3c27502d6401c046806f00ea15b680f8eaf1ede13d42799041119240ca13ac16b200e023402a800b08aa078c13a8eaf0ada01cc03a8f1d203e3dbc2578587022e053c0a28fd3060e3bb401592fd012a216442b93c112d209f442d8a1918e626d60c7853c92d332b4158964e90b712bc02a885b0a7a1a5c9e8485b833613822c3c08d0ada407c25780751ede01cc78e82751d5e05ac803805503c628cc776802b02324bf404a8b53136a2d7442c827d0a7a06645cc456d84ea3abc0b59007011a161c78e813900e228cc7b78eed005607045a1856d2065161e7d782751d5e05ac803901f0dee161c5198eed005604649e84587829e05147e98eed0b0e254a13ac1e3011a0154314862f00d601bc036814b04e91bb65cf8eae82d7023442d806f1d5e00c43768fd300e63c7408e901f02d60154005845503c2079c03e885926864da44b4868d0dd24f14820852927323e3c18293bf01c2593a4b4c08d10b6407c0398f1d02d61bb47e9806f2bda3aba42dc6ed1fa605ac04680551f5e216c7578031203e1bdc4b48b439fa63ebc757901f168640cc0c58c0700ed2d0e02a86f7038225a67b780711e3a0474b34895290b73ebc3768fd302d6023422a8629089618bc035806d123a3c7419e901f1ede40cc2ea83110b8235e2376c1e302d6023402a86290c5e053c3768eaf00d601bc0368275923a3c747d7901f1ede40cc2ea86f70b82543c5d48c81121e03bc45a82748ddb15b481986ed0e13072c7f746ed83c6053c0f0943e8adb078c0a781e10e3d133e1d0818682d705ac3848eae82d715b480f408d811a41040b5900710b625a4776808d2082029c376816b200e133c5d38f1d012a1b0401b84ad0c4218cc2a3845503c22ef4757811916da2d0c4da8309009a096c7a38b9102e605a4262805729ed2ef6267816b200e188431989690a8e3bb422a81e10c5e24740208043206616dc7a383090b0a308470e80b71a592e9e0f381e3174d133e0b590070dda25a4053808d2082079c0f184cf174f045480f832d0dd213b47d7806916e5133e0b59007011a410478e84cf10b713b480f44cf8dda25a477681e503ce4c8c08c808b1d5d05ae2678eaf0dda05ac04544cf811a41040f381e5096a05ac013823b1f5e1bac3768969014e016c2678f1d203e13d45b944cf83ce07940b586ed12d23bb4046904102324c8c27a901e82d7079c0f2937b1f1e01140278eaf1e8e2ef4267816b203d02ee05d886910b505ae046904112d23bb401a82350dda029c0f084af0dd213d402e8b731e3a025408c92fd16862e9c42c816b0a792dce0f381e316e52ef60f381e526f6023482080451d5e11544b483090dda029c77681e103c6407c37484f500ba2db408c8f1d16e70454186832d09c64fec7d746ed8dda25a60a28969203d2d7e345856894c3255ca8e4969811a410451990070d8207840f3896914c22d7c2948b7301b20b5c17d8f8f16fb00f4ad78903109e4efa5b9c1e103c600fc0238eaf1e8e071c5b4c71f20652d7e3748a33200e1b040f081e701b6037c014803f00920b5c7578f8f00ba4efc466889e9467012c5194a6189ea13b47579007007e28ce2a093f692d3023482089850a82401c27689850a82401c294808d208225a41be8eae92d31b04374803112d24f124c2c45503c2079c06d80df00920c124b4c05d11f223369e0952a8ddb053c053408d930a1bb475788cd01191bb64c295c7200e078c01886ed12d23ebc02d901f09de1bdc9f68c5127a2243c08b88b504e20c3407794051e3925a6376823b130a571c803901f12d213bc7e9814508aa07940f38b5d1486009c0248305195a0d6c66b46ed930a29847a38a331f5e0a843764a3388aa26145198a611e8e2d7c1828f8f1fa6016c5b488f9129e5144b31904e96d3571c803803103c2407c27786f727a256bc08b852901bd2d7e15686ec94c328cc22a81e503c2011c5308305049e05fa530c1e103ce5212519d5c7200e00c40f081e3028e0aa41598f8f1fde28cc453936d14b60dd40e28f47008e4fdc2ab822e94b7571c803803103c2037c29487092b5d28ce36681e103ce4efcad682d71e8e011c06c4985a03e029c77681e703c625a47d780690dee26149f6890f029e22d442f8271061a045478e92fd1d5e23340484985814e261475788cd2a61261605384f309de40cc803948304be24224b4c6330c52)) (q (ReplayFast.packedGroup 6 0x3dca4f872900e6009c25a8d2b015b0c0405640f78c66078431486210c5e079c7c480f71ff5219e0f081e7201603dc7c9472983c2079c78780f71e01100e043808d03c2079c48480f58052100a05ec087011a07840f380bd0dd603d47e3812d27a2100e018802f1f863dfc07bc5450602038207ac0bd0dd6021c07a902301ee04b601493d081ef03d473e805b014a02340eb81e103ce150c0b580e1025e0c0478f8f93005e4c5403e40f58dd6016c9ea40bd810e02340f081e71f323e8c7d9878519a63df41808049015b150c0704087811a0014032800b00aa021c039807101ea03dc05680bd1f323b3c7d18f5300561ba403e885710ba4f044ae950f11922dc47d340bd800a021c03980f5011a03dc0568071025a0a64015802d1da63b8476380bd1de23b045f381bf0d7e3b64a518ef4825b1bac002805500ca01f442b894f298e04b418993d11f8d04b600280550dd6019403e8857129e546c1eb93c1089601c431490231ee6251427290610b7a4d843f540ad800a01540328fcf1dd23eac822802b015903de002800b0e5203dc4ac901a81ef13d420140f58a9e021a05ecee91d8e3b3c77c84f51289021e00280550036019404680870db604b480d8fc71e223b8404a802b08064bf442c885710ce253c43594db1f4601d47b180f501ee0c3418a90230e5a1c049f080bd04fa1cb402a86290c5e51744b18a190eae17742ac85552a91258e396801900361884144c1890c52112c41340bd811a1b6c002801b0e5a4f84380801900160194228862f04ca098c14482d7017a517429487dd0eae58dc3d1440389d213ec42d8ffa825b001402a800b00ca258c27a86e9146e01d4a7186e909ea3afca268ec7025a100a51bc4f5000a015451b802b1da63afca1a8ece946f1ba427a806527a125f636093c492c7001402a800b00ca02347e78ee91e3200ac4ac807d10ae253c4b18f6b00ea3eac37b895292c702347e78f191dd20014005895912c64114396806500aa00ac03e885710d64f0404a80870db6006400d80790c42062c4a0807720961c049f0897d061a062450cc72d0ef61d5c2aa87dd0fb61564aa480f492fb0234005895900aa00ac03e885710d654f2043c00500aa019404684550896078c9f290270e5201f442c885726d24f0450c84af010e0c3419e8283068601d413c897d1f9e3e347748f191ed608d482e82dd012a14f43468c4f033613924bec4af00ca001402a902700fa215c43593c127ca1ba4272897d1e023b2c7a8809501e6066c0ce8a3f001125f6032800500aa01f442b93c10dd21394257886b10b208d44be8f071da63d5c04a853d033603ca4bec6e9011a25f4ae18db49433406c7e38d37123e3e1a043c08700ca409c04687292cbe001403c82bd050201d40328055204e0234394807d10ae4f0442c936900323f3c7c68ee91e323dac912905d12c6250480186cb208a412c4b4d56320911ca69f2800500161ca44ac901b1dc213ec7fd8a511a1d256627a84f309de40bc5b89002810f021cb36493d9e0252bc7c949098e523f1c7e78fd70dca4f42043d02700ca021c3948fc72cbe3f3a043c08d27ca2944032808716b632a469b8a3709de157465c4087a7ca001402a806503c2242449e8087196e2f7c05b855919b924f61a7878f20363e3480184ef119524265ac834f16c52336378945104e20c6c78348c99f563ecca858f9e825b01f497e812c90b714fc9b7470996d63e62158c0490561130e37e86cf09851bb62e18de8865b01cc09d832c8b0f12d47c5823b03ca079c027802700ea07047a8451da03613bc801432d83ce078c196811485631b6c180826282d7150c9fb4133aaf6154a053c6cf0eb5024e310875d0eb61b5c409408f83ca079c35886b3004d023604680a71d5e407c2899041011e401c0498f8f0d9a13a4099934312ae508a099c08d014e3abc2889033011e401c0498f8f0d9a00f427481e503c21314a60857d1e8e01040c040a7811e401c0498f8f007a0234274901f014e045c099850f2cbe4102099c08f200e024c7c786cd007a0234274816b10b24d0c262857d10ae4f049b4901f00f240cc28b948b2952414c82c86d10f2e04cc3e5416b814e045c80f805d011e401c0498f8f007a15b404640a783c2078c5b482b1011a01e404785df0a2e407c02e900701263e3c01e84e9014e24f4815807d11963ebc82c885905ae01d49ae9343053a296c00240a7811a01e404785df0a2e05ac78e80710a3a029a0b5c1191dda023c80380931f1e1b3401e808d09d2530c0b5451da03e017404684e9271a3ebc37b8b72814f024c046845503c20c14002855501bd024e80f809300863abc0479007011a017428e90330a1e410437480a7119a215a053c08d0a3a40cc2879041014e024c0218eaf00ba00a42b6c4e900f9029e04980431d5e002c02480a71dda023c803811702322e9c78e451d8126010c757804d02d5024e04680932082144c2878eaf206614743e787088a3b023404990410a1e40cc289816b1d5d026e06d80648127023c04686210c5e026c7578511012616d44ac808d01363abc28890330126414c04790070b0618bc31085b5203e1ba4360823909d207940f38f470076530447c93c12a1e3dbc0368afb004d024e046809b1d5e144481980931fde14740e48f468a3b07940f083cb02fd026e04d901e8563) (q (ReplayFast.packedGroup 6 0x1cb419d84038a861d5a19dc0bd01ee02340a281e103ce036c3aa80d884c3006c9f740f7811a000c19d80f70a9e054e00286cf0df21cb422a844b02a60cf43bd855512c61d5a0a9d57b052e4f942aa94dc81ef0174032807d10ae253c42c8005095e026c00186330c52188431780f704c201d49e8868d0d2e1bbc77893731ee6417404a853d02a606fc4c3433b811a000c0aa805d00ca01f442b894f01361b3c07b95dd04c31c24b2d910481ef0194002807329224f443778fb28137023405e8fc701ee017400186cf03c2079c1268fc30136143c130854302d6038408b82d70602161a130cfcb00623f1c02e86290c5e0014032807d2056215c3898fdd129e4f0437d93bb0e363e6413e80750baa1fb204dc08d000602f41268fc300623f1c07b805d013614a42a180651711026e04680bd1f8e03dc001824d1f861b3c0f081e704c23f2c19d811701350cee018902b26663f72130c6330c521a2c2b4813902aa154a126c50512dd03de27484ef13e503c62948866817b002c002804b017a3f0c12680bd1f8e002c0028047017a3cbc046800300ba07147df84c31f3203c437c8289061a2562078cf991fae24249808f06817b002c00280470052000c04684550896250437e80bd04c203c41a1828b054225c419d81c50016001402380291e9203dc52f433b9fe63c2c37795f081e3023400189410dfa002c00281e10896078c095822b0452156c5c180f084c31bf40058005009613a481b8543146a1d740648b5e817b000c4a086fd00160014025808d04c240dc046800312821bf4005800505120cec36782610a86526406488c905ae14240248047009600a44ef885926d202f479b8f8528663f8205ec08d0006250437e800b000a0a2419d80130d9e09842a194990192232416b87630092011c0258029017a047420180f6817b02f44658f86817b023403e93d110b21a34379934326d24efc7c280bd1e5125064a0808d000625a4005800500963e7c7d184ef00523ecc48486ef2be23c0a4a0c00b000a012c001808d04d2016c4a0903712d22424b2d89df10ae253ca2882710dee408a4efc00b000a011c014807d023a03dc0e38f14937b18a4225936092d3002c002872d0df23eec3bc8288928309a404689410005256637b943c9283002c319862904c21be42a9890988aa112c19f800503ce078c09781148513004400986cf0c421cb43bd82890eae03543ac48a18d9a56b205cc17102de2d02043c16d03d9000e0468087000613a448280b90006021c04684e9120a1472096c14502d5000e22a844b03ce078c0018fcf12823eac80d88a1001604b408b811d1e32153c19f8114825b1bdc09648a1800625047d5805b010e3f3c4509003006201e4046890912b201f47c688590db60ac4180826726860b041e283c71e86168c82449418006021c7e788a1200600c404681e103ce406c02e89411f1a0c0402480e1121214a45c4494180ba22848018031011a07843668959008e3d0c4a08117023a3c642a1854f01be411416b86ef26d64efa4a0c6cd00ba00c404681e300fa071442c88571fd64d0c9b493c1098a168c125857d20920e8436b87cb0f2e412c4a089bc92b3228480186cd006202340f081e7121201f4465885905ae4d0ca6980e0914302340f281e103ce12d4025854501c24fdc16b8301022e3e3401788a11f5608ec013901b00aa01cc03a807d1e323dac42c885726d24f049df94af12821b2c822904b143e25a2450c02f022e016c03e885910ae4da44a793bf0d1a254c0978f188b0f232c7bf44039e024c5c78a40f79e5e047477d40bd8b463e4c7cb8f950e5a1e5c36b93e08007021c04680030e5a02f42018029006200bc016858701ed1ca6a2a95608b0f02340f081e70a861ca407083011f0a3ca436c84d916e216cc7c585871f2a2e949e9896c8807023420188a11213045c0b548a18806597c04681e103ce150c0b5812f01c23c4416b830100ae3e1c03e88a1123d100e046872d1212150c20149098092002c31986290c4218bc16b80c912124da448f8f892cbe04742a78f009213232442c890700fa0474a8a89de9193079c0f1805d00b6015c7d18f1106760452201c049008e012c0f081e301be045c201885900fa017402d80591e763e8c7b181c514fa3f92201c08d26d2100c79b8f850d86092c3ad83af0dae403a201d36926861b04262965f1e763e1c07ac171049502f60468fc700ba02f407a807d10b24da420185430125100e04682d70602247c7bf40f583c2079c07a40bd80ba02340f081e7022e02f4014803101b615147e140bd822e02340b581170805000e043808d0006045c05e8fc700ba05ac01484038dd202340f080491efe150c06f82d7119102f608b808d03c202f402e86e90806150c0b580df0052012416b8f9311934dac48f44038dd202340f087850806150c9fb80df0052012c02482d71f0a1b0cb2c44038dd20174a2a950a817b02340f090230a8605ac51980df005201247fd82d71f0e542c9b8891e8007021c0f281e103c602f411d84030006597c81186e50f0a2324a8586c112ae25749a1885d098a01f42be805500b23d8c0d683f71fca0714a3a8f3a919302340f281e71ff612d4025802701ee0154aef486785ae0382394c54303c2079c394812f01b5000e11d808d03ca07840f38029000600c401788670f0a) (ReplayFast.packedGroup 6 0x3a3c4d58e87007653cc4be8171027633ac6228d4f04aa02dc0708e7e827707841338d131816012405b8e7e8267020c75586c1007a1314125857d07421f2a047c08d01263acc07b80831d5604b49a180f30eb61c943ae880512f24da43728e7908b218cc0f281d703c218a4225862f03c63a9c0998955278204ec9b08783011e12b436095231d0e26ac7478235007a02f44a8897d098a092c231838d0c8215f42bf83a103fa39fc16d80b725b614ac624866d090a250a047c0831d563a9c04680931d6604b49a180f326d203dc3ad813312aa4f043728e9f011e231c0278e87276e3a6c75193c101063aac37280032a1e3a2c9c895651d2504ee0418eab1d6e1afc753808d01e61b940a08e9f0276023c014804f04960ebc743408f811e3a8ca8794af1d1601c474141419d6e1afc75381e503c2188431784bb0b06548ca2785b50f6e3a1c01484ce82773a7c74788c7283e579c1d0857d0f6d03ce29f80f28267020c9b18eaa825b020c755895726c503de0418eab0dca023435d86d90db61b5c74f8e8f1d6e03dc4ab8783297103de01e81531d0e0784139409381063aac0498ebb0dce023439680030c52112c413877b061a0cbc1988e931d06018413888ad26d202b407b8a51133903de0968ea281e73a7c294854312fa00dc73f40ad81063aac001808d05ae0bfc07940939d4602b427480f71d264fb4046872d120e4da404980831d56000c046855d14a228cc16b80f385fa39fc7478035123d024e001808d1d3e155404982d705fa03ca07bc08d015a03dc11d872d0c4212d436c81890aaa1d5a096c003061a0cbc19c8e92815b023439680831d5604b44ce86d9015904b6001808d0c4204b44098e2919b2389c41d8dff06ea294407b412d8006053c046872d0dae1e5c2a78ea31d06354456b81e30d724f8450d89b71d2603bc4ac40f79d46020c75580031d3e2674360942312aa55947499519132e3a2a056c4b50c420d7c0088189014f14fc3ab4083811a1b3c07b86f9150e000c04686cf01ee029c74786f90e5a3a8c0568e9327da241c0418e9f0a0a1c6207bc0ad1d46000c3198629089618bc759855301ee3aec415812d0566097c75385d30b7e206c672412d9d763a4c37b806903ca112c22881e31d3610349f888b3121a139c2de85c51d1603fe03881b681ef18cc3148553000604ec0568e931d46023436781e703c61bec07b811500e23a2c38c871b09d20accaa58e9a81ef1bec75180ad1d2601a404686cf061a2a1c4ac40ad811a000c3198629053a0cb409940a7855255ea041c03d26864da4ad780bd0a520b5c0534003800602b47518003015a03dc755808d09863a9c74b808309e21ba4096804b1d3e05140a040f7811a03dc22a844b02aa0d0cb20833d01fe000c05680830a86130c7538e9703ca079c15895c729ba3a3c74f8ea305ae00f427588450b06161475b8e8716aa011c74d84ab1eee009a0aac0ff01ee000c0568083011a05540b586fd05160a24096428b8dfa0a2c1508e831d2e3acc18a8cb282d703dc0b5966c867713dcaa2416b800602b4755815501fe020c046854301ee3a0c2618ea70c52112c39687010ef63a8c145935b00c613c437484e3121a25744b68eb70dae526418082c307f2209a0aac003015a03dc74184c31d4e3a5c74980611d46055475584f12869055600180ad09863a9c07b8e831d2601847518e970106571c74f84eb286903fe056800301060234005812c81ef03dc2618003015a3a9c041808d03c2150c0b58a3301be00a402380491d463a7c16b8e871d1e13ac98b40f7800602b40958082815b052c05640f183ca079c5218a41004d02b619d808d015a03dc00240ad815a0cec261808d0c5218bc037808100d601b42ea80f10896115419e81e316b62d245b081950e123d5a056c4c3011a18a4317868d000a019403685d5015a03fc7e38f571f9605542e08ba881ff130c346800500ca112c037845500d60cf407f80ad0c5218bc03685d5011a078c0aa84a30e133d4c1888efe82ab04d44d240ff8c5218bc03685d503c62dfc5c280ff169902b63468005011a055405646978d9a2df2346c33b01ee02322c3c6cd007a054a284c0cf0ead03d6a5c94f312ae4da407a44c3800624740418145134d0cee005803f00090ce60348958853301a498041538b460ebc21841418d8202342a181e102d6037c02482d71d1e02f49b489572a5903de0a0816a81e73a3c05ec03d0d9a4efa056c6330c5201ac2a9409b83ca079c51d8a3d004d000e0468003013613a43678339011a02f404d8003015a093481b40f1822e05ac03240ad83c2078c5fb966c8137023400180bd015a093407b809b1ff603c4002806500aa01f442b894f01e601cc7d194510a9e408a079c62901ee1884319862f011a000c05e824d1ff603c4770809b015a0194002805500fa21649b492251f12215c435894f095a11542258f1102a602548118343119a0c547d180f3052e01d451c95811ec503c604681e103ce150c0b5812f01c2045c788830100ae3e1c017807d10b24d0c0f081e7119603c4ad7415382a6055207bc08d000602f407b80ad805e00c40f081e7049a0a640568f8481ef017405e8003011a07840f380f7067609342a1816b025e038408b82d7060201f442b93c1127a232c78794af20150ac614b82b0867703dc04680030d9e)))) (q (q (ReplayFast.packedGroup 6 0x3adc12782b9046232ce65c8cad15622ad408b82331966075e12781d69d6f32b46958cce9d5f2df4ac24d2b9a8212aa0ebcd2b264e113c0eb4d5185861bf46a8935a9d2f186430e85529aa301cc6a84e938a3e154a745d3b3280a0c1a743c38710c532ce0368cb29973093c020803f197139f612e86d1079d39e637d87e89c5b003408a4e1d8ec657f26dacdb51b312c664168b188e371a8438d4db5905a367a6bcc8d7110d35066a08ce89aa301d4ac24d41995a0dd47084d3b8ec64d82695c0d11a5534de03681b29a5f1bfca2e87e89a5b10343e8881e85b7097416d4d2b83ee030c1ca83cc827f0f3409f93269a3744cc863811922e9343e94d92970efa4a62680c01501b533fe274870e99ef01bcacf4ce5822e08c266bc0d106050c8e2f2931e82830c8c221831d063e039440d814104250c8e1f183e50316206c10980e50645334e0c983e699734c9c65bc44f079928e632c8a38996701acac24cb18cda4eb2657c117046532b651d8e6a931319fc24c89889957367464e89f31be532a622783d2990b1d94aff4c81906a399263dc439094131de28f85470aaa518a639c3cd08b6090416282e498a31bec15f43658afe0d94b114c4f85d61cdc3a0939f1c753126992818896db1f44a7c498993122db44154c2181664c22605c46103cd301e61f81e71c6d2fe622383cc97ef200c167845a96ab19b45aa4bd98fea22e44318997070e2f6471a4be58e7e0b1c1734b7f96fe36625b0c0d716c12f6e33d936097b30f3432e82412c1a07fa5bec10f16f92ef61c388e097531204104410d82225442083c10d020d034e0bc80d2943703bc2408a1a974f22ec4464ba581ca06da5cccbfb03ce361a5afcb5f11292e562f28e4c97231f141e84b8982ea05e40134141831605025c2c41d1be12e0e396830496ff03bc64c4b7d8212009a4c4c28f131201cc0db4b7386a20d746cc4b6da0ae262403a821296d70b1422d4b69889e0f3a083c107004d2d9e6f2819518ed1e8e1cb87a296c70f3c1e8804d04c52c265848b0d0d710e561ca802696c319740ff4b5f911226923eec7e10fb91486290852305a92d7612782bc96b7125c9a64b59872e116a5aac0ef04112d4e61881e71c592d266cd80ef19352d0e350869d0fd92d0603a8988950f336c0f38bdc94fb4c3c2504a618096136252fc01d0365296e3ce86b894a319ec4114a4380d606da520d3491ad928fe05082d4947b0c141dcc3b908b528ee41d8e64905719fc24c882a947305f40ff4a378eea1ae23eec7dd0d7128ce2b885b4932f1d0c4cb4a1fa626546a50dc66b0411286606b830693e703bc14549e18ede1cd24efc49108b526de0ce866b040d2696325962e933b0c2c18482cb0705265e05a82ea930f22ec1754971849e0b0a4b7c481253d055627681548fb31bac3ec42d988c60b624b4c6cd2a6d258e276958885db1b74176435f8cc60d7a365c6bf1345020e365808292b30d445b349438cd659224a0c465293924f6023958c923b01c4a75490980c251fa0abc1dd02ad1cae3fd872a90c30774430484183be210204cc1df013123362348712856311b415848cb80d24412464c6cf22ad231e27c948a8b4700ec2d143b388d60eca261c67d0985059e36d816682770f0c09d412d8dba04b2452c65f1025219e15791a290b31434aa9484580a2507a392c48d275254a441347138c925912384c64926525912372d36f120a0c0a346c17b03fd18ce321816f08da07c22bfc45f06ae1282176c4d10cba0bb2267c6452c5d079e32481e689871254089821289473b9c772863488b306a4aaa4451a74e081a225c44906ee0c121f5c20923e604921f4c66b032a081a1ecc35b26150d7e2f0931e8663123c96c432f8cfe1264413432d889e093c18242dba9020f3a158c64b03e50a2e0c9820285131924059812310e621d498688eb28c20822139c0732801097e3aa939e83fb1a0411841e7816607ca0ebc3cd02ea4fca0dbc4992a4905ae221847309420f6418e416780920c0413341558dd21b04a11803112ae25549a193c1098a17944554153825651120a0c3eb087a0fa209dc15b0d2104ce02d94c6825b013cac540f3807a1b3426240ad8caa147c47d409380da4df2047c195032e31ea041c3af049500ce0418eab011a023c005835f1d4600cc04980550dc604b2047cea300661a9c34e80831d5602344f080f3011e13a44ce84f109da013c29f8ea7118e3a1c3ad875709a2059c05688050afa3adc45283af12f61eda047c03300063a8c04786e3012604b648384e281e71b0436188c6812700cc353869d01063aac046934326d203cc056875a811f01a40318e93065a3a0a019c083011e21c404784e901063aac04680330d86216c7474033811e13a404689051cfe04b475b95c91d0e00cc0418eab01263acc37281e110b614fc74781330e16255c9b4891f188a02dc71e413381263acc04187831d5504b604784e9011a241473f84bb01263acc0418eab000611443d2812d118e013c0288e8707a60ebc29f878303c2302c6dc80b3029e2e52096c08f011a020c1af8eaa81ef0a941e8408f81063aac0498eb30dca000c046808f05fa02b474793690d862982047c093011e02340418eab1d6604b49a180f30eba1884409808d1d6603dc0418eab025a4d0c079875b0d5e4da437281e103ce059c74f87830266) (q (ReplayFast.packedGroup 6 0x98e1e68a1b04c532d636d8758995b1f5440f4cab900652320d2c7710eee1ae20cfc1a5033e009a63bc113098631dc03a833c96b320045ac4c9d996a0d6c6734c7786860cf4380890098e732b47084bbd8caa4de251dcc7317d602cc69a40a18142574a248cd49016230fa017c11714761ff463b8bbd03c208c4017849906cb4cbc64e402f822e31dc1188a3b177a078409f87fd005e0d941c9849108b6197cb1488a52b063bb21b2cd9b1e523cdc63b8a3b177a197c01784172c52229439b83c903fe02941b28e10993b197c0f096291df21cb40714c858cb64e7c3a48ef898ef264c0174c738162504251dca3b1cd52f660c58ba4947728ec5de8bd9042e3842069c65d01a5075ea3c81d703fd2f660178117132608c25dec02f022e264c1194b638aee18d25a9c6751d25277e134840a8c87225c0fcc88303a100be01781e113be1ffc0fc865f2c52190c24c80e3265e1cb477c41f99cd628ec0fc4a1b879a1b7c1e849df9cda32040fcc1f91c21265e1c989de8cc32a045aa464399ca07e601781e103f21ff432f88a50c86123499787fd29ca3caa321c02f042e326c09f8d9b1e2a00bc10b8d491e1e0b1c0778e6d1e7e57ec5aa41f9805e085c5b1848d09560d247948d9b058e07e464e80ef090219ec9d487630642231444d8a1b19564ebc72d41f9805e085c64d802f0c862d8c7948d9b091a12ac1a48bbd08d61fd416381db0902198444a8863070e07e2330c481190a08243308c7283f33ca46cd82c708d600bc5b1848d09560d243218bbd1a7622dc4cb87ff03c2501c1e783d116a607e40fb87370e7e31dc71a4b53879e116c12082c505cd263633585e51aa120360778b528c8739ac017821716c63ca46cd8c9b058e11ac24684ab06921e940778d3b116e26345ec873f2bf220340528643147239325ecc48d09560d2416380ef1a76248c24081db08d6321444a889917b2230c0b2817d0642392c3b18643275258ac33b8e56990b12044f98a1b1bde4ebc72b4bbd842e2d225b1c02f042e2d8c70a8c9c96c704fc01782171a9636d41a682c71e1e03bc9d18e6f1cce2d4e6428b549503226c2224a7f879e1b6c5b149f78c0a2032476c2bb058601bc9ad45218a42116a435c7632bfd12fe23e8d64805f00bc61f419991da14d204bc4ab091608aa017c02f177a27dc40a881110261cdc32d8b531e5100be09f8d031b320d6c0588469150229fc5de89f70742205440888131b1e1cdc31b865b099e361c443888d10ee22ec48a83d90a6a049c29982eb05d2184c04b8057005e12fc221824107aa0f3c0b283931aca092c44f886b001203e40cc815696a711a4058834d058e2d4c769cba705d53a1e134840c98e712040ed848d0fea11ac1638d3b275222dc3b18be5064209044608e87079d2ef661f8e6b027e366c78a89f71e5202c41638bbd072631ca727c071035931ce23483cf07a209040b28c72977b0b1c0588469027e3c540ec87f5134a221c44688bb05ca260c1208def079e11ec5de4c739e2207b2586c06b01112b8e78e8e1094d7147c2d849f7995e045c79d87fd18e6123438e932f13ee31cc08b8f3b04561c7433f813f14d602c43fe848d265e1f0408b8f2b0ffa00840098b0d1da64c9457980d90cb6203c0b78ae30e824472535c7fd091a4cbc5358f2a98e730fc79d8e4f0f8204fc6cd8c731a923cbc058834d26113cfe7368e6509061d941904c73891604fc0728d4903c656140588469058e0d340ec87fd1cda399472687f70906133c443888d11c222ec1c382eb18e61cdc3a0882928ee38dc027865b2c593cee61f8e6b1b363ca405882c7027e3c544d2888d1176260c7324f3788f6120c6fa49f793ee3caa69dc481261a22fc10483210cc234ea727cf291b361f047878c9b187e03bc1a68f371c9e19149854f3796aa22544448f2f899e39325a9c469099e2d4a795cecb2bf93ca609f8d489e3f1c0c3f44d4b9a9635344168d469e2b0d541a68d469e232e9c172427d912209f26dacdb51b393c3e2408483193d05e665e834d196904fe0bc8f0f0cbe078409f87fd022e3c443a58f15046212649978ef89e2b3c5478ecc811cd93c6633f93249e2b04fc7084f1182f258a4787c13f195d114633584509e170b2c1b483049d971db47654881a60e049a0eac88103a93bfe3228efe9e0f501400593f89a03075c01f8d009e0719142308eff82de07c2143d60f0eee009c14383469df701ac037833c9df31ff419780e30cfe1bfc624413f99d20dd421481170956093c2148375088e1124245813e9deb51942554ef18ffa197c452962907920ef4a8081fe9ddb0f240ff4ee782de58aa76cc48906d612aa769c013004a0602767c67b26c2209c3b687dc9d971dccb1b4ec78f7e1d44408471b8df61c6c3f44ec1816607ba75bc46d03cd2ad655a889682f332b47088179094a3ada75dc6fd05853ade75b817909161124223811719d2093c09f4eb7894e05e26a8c56b08a134ae33b961a82f305e49a48e13132634aa6a0c117045532e69a493a299670e4c2054ab59106074a0bcccad02f23842521c06d148505e64c9817895634c346584993885233a213ec9931019075e01f808882f3350465681171a562ad45588cb9199e093c659839304fa0f34119817903ad32ce6958117046232b46958d411972333c1278cb31aa132e66958d41022e) (ReplayFast.packedGroup 6 0x7400780da876f007406d4141822e08ac61f802f1b9200bc0bc81411cb60edc2328c0702f2050472d81e309120b2c3fe845b17d60e1c4438f7d08ca076424483690fee37c423f8f82876f078c24482cb0ffa116c1c3932f06d224643aa932b265a3c2c3d2879b014a09043e583b7152619f21dbc465076e3dac46a43b788ca05b41db480d88ca079c4068e38810f1194043467d8caa078c33e81130a3e14e40d288011e8d2fae1b482cb02260cc2091c35502450c661aa831897b319a46564141828235025d3c171186105060a08cae974b08e411d82ba9733153cac24a8796e60d547074a49891610bc255414199d2399c61f8179116e396c7be8e6d1b36097c2458141148f0d5473241419b961fdc33e84651be238dc60380b3110e223445e88bf11ae21dc0918317028128ee12880d50615261e0a980470f92561245bc17910db0dd41d14855807e036a429c69d0ef5056e0ec80a5008e07b40bf888702b62dac470480d82da4c620bcc1791a91124608c81cc874b221c44688d710ee0f8c5ec812282f332bc0bc8c3e85d31e5c3f44179822e05e411542d9876a444c3d281830cae204a0bcc17906b639920bcc02f1b92045c248817905b2037c174934906de02c476a83a308d237c4406843f08fe0e92174c201016211a41868a49148e339c66d8a870c921d04443888d07b221dc45d89151e220ba4175853500ae090c22182c90c2603e4261886d031614f40b4c16902ad20360ec848906de0e8c25584171be2130c0898389031632e446b88e107c60b14134833c85b312243fe81e3265e02c4234802f0cb6321440987a5101a0d241ad8c9d074612ac6e38e691bde105c3fb847f1a5a05b416c933b03d920360178dc9016211a4043865b10264e7c3a7873709121ff40f1932f016211a444688bb05d60b1422d879b03c61ff474943a3890e3e2218cc481101905e66a08caf07462fac0178d1108ca12440bc81e30ffa122c9978c851a6a079c4468877110e0764681811701be28ec071832f0dfe19fc78a8123024e03940db828f0eda31240b6807b0cae060c8888ec3062e0c644709119071251f21d1cd9b005e12440bc81e30ffa122c9978c8514762154429841708c60cbc3e880e30ec60d34163898717ba30f41d184272bf2304c45b838908f622fc46b8ba507cd261e163834d005e28ec42a811701be12a461448559812371c6ad8c4f1b6e11a4389d5f9174e1c4a429c117091612440bc84ab06fe0d240f187fd265e321451d80e30ec60cbc0178463130e2fec6cc8b991b0e215444687411aca21dc45d885305d23c441758791048201e416287072c3d261e2488179058e118c24584ab0692078c3fe932f190a28ec7328c071c6e22343a0898682f305e46a44cbd8f2e58cc3f44c2982da11a40f69113111a060c45d86572c420baa0bcc179187d21f6469887c87471cdc3a0939f185105e6248802f08d202c41d18cc7197a05e467382c702da07b444688bb05d61cdc3a0939f19b50e8e24883a31b36372c058802f069a37241638469074a1fdc45ec1d9117a37c26e5cf371aca11fc6cf4d2d83b237bc45ec16d0712223c0f648558712106c0b681ed1116234c1da87a51026196c7c743a38922122c21384ab016200bc1d188551b96120c6ad4855869210fc23483a5090636640b681ed111a22ec17587370e824e7c6c343a588d20e9473443a38692109c058846903b2122c01783a31b8e372c6ad87650fee0b1c62782eb25d622dc45e8387132a22fc42a831f2c5e09a43028d2c989f1cdc3a0939f1b6d0e8e05884690746367c73482c7074b05b40f6888d1176313a1d1c4271b361fdc058846903b200bc08b82c7010e221c44688e111760e8c17582e50e6e0e949cf93451f1f037c32b818322293e363bc833e9f170dbc2448f89884e12aa7c2c0df225912462488d4083f307e44454491892232ba19ac4730afd028619a80a0892312447354cb9910e021a248cce91a9232e47c284909f0f01ec09344919b360d341638490974b062c5d283209f0b122c99f43a388860e8c1724f8391ae238416284c30226062c19e826907c53df620d8df0997300bc6e48cb9082e109c61f8d4908d602c44d2888d111622ec4698d9b069a0b1c0b6898305d637bc40393209eef0ff419e4f738732116a5adc77916b53dbe36a830a9ed7215404341f188ca19140b981f0936f11f44db4c778596125463b4f679116234c1d84f3f833a19ac1f395c5040d399e0178dc8946f4cec1da427d8c9611b413e82b08f6f007c00880da8f6339b43ea8e588d1f1edc34787b093271b6428b40f781ee0f4a09fc76f146d00be09f802f1cce264c79f8117046207843fe8495265e2294b14865f0f761efc749c1130cfa4c940d28e930eb63d8e39785529e7f32bc4c9c9931e7d3d5e2a1939e9ea7002c0c04a7f94fe205a7a8c82904c53d2602082b89e8f15c431a4f43802a002c06e4f3f805e1224255836f19d13a4e33e8e929e7719b424282069e5f1f0432b881690cb12144324b85970a3842794d42f27793c4605a8126818b0b44062950c9cdf11cc2504e4b814a392a733ce6b197200ba72dd3a31cd532460cb81931921392e0b281fe9c6b47cc1014e158d5e1a9c3f64db59106225a248cc3f1cca12444d28ba71305363e264934a9aa3586c41286770e061fb26a5c52511f5))) (q (ReplayFast.packedGroup 6 0x4d1240fc66d261a265445f8207103e0c7c0c595f48e2702dc3a08712919f12041f4487b83c6339c109480d914a57dcb14434f869e33a2302c145061512fe32b93ab10250d3e1a78c9106f6088425f848d082e12aa25fcdc91922086c1bd834f0cf6123441393490746181464d880d090212fa406cc3f0fa237c41c4869111ae21ea302c7d11936233c6208df31b3a11ec348880d11ba181444d93ac919f366c64d8c3f09021f443258df1101b2034348434f9b9239b41a78c910442105c4678e5b11c20e244cc8cb091c3086c64d48cf884e37c243dc887119e23821a7c87b150e324472d8dc909561224238821b044239946578c43193e367c6fa816d08360e240c98bfb069e353412f8e3b0c922504443930d11ae566c1014bfba3862fec8fb4caf8436088464d8df1071232c420d8999912a22244688c3f11c311940b68941076a18dc3d288129183221c1f1d30d27590c5e98688d711c2080c18b83e288ff1d9433681db071211fc3fb834f10c60b1c4cc889511812a1e43d83a29183230440f8a87063d32460438bc290f7021c1bd8bc285b30e2443142c983c2336a043cce91922021c1a48cc705924d2433d82d9091a12ac41384290fa221ea648c2c90926021c1a48f89195d021e6638ce505921234043842096cf32445b34cdb8cbe3122043ccc7010e0e8c164848d095610a43e8934910f7372464d8d9b1be2120443d89f28e4b19642a488fa874f11f443d408799b60e9c164848d08420b2404381e10cbe58a445286d70ffe123499787970cf61ffc99287249933123421043a7874e4d241644b498dbe1f1a1d3ccc7022e08c40178375198e32643b18b49074d34b62138429073d09860bc82610d71344635c801304cd0e9e7328dc91a92326c6cd8e6b09020e9a681c06b1c5a022a673c15d08b503fe00e80fe99b7045c663823099af00747274cd38f061dfc8cd4cc7810e0b241b2821718e532e61288cd6995f4d2416c4365893207843ff836488030fec216415d8802057264ec3fb1731007600e80170229296e9928a5b0c691fbe3f78826851312040778288993357f4164426184c2008408a43a987560ea48e74c8583c61ffc9978c8482bb05743cf839e989f0e2461ec47d1e7d07360e68db504051a3632c80d10d19301e059888103cd2f9603a935897b307fcaf98302974f11fc5ec4b7f81de0faa5aac48316a90c660b68ba685930c6467440a9859202a41754b73809a0c0a543c3e1040d2a060f080ac948f06a4261498785fe0e02476d0c7219213c486248d98cb223ea46acf4306f922f633c81e11d5e07dc2bb816308a618d243dc89711b61a42431c2c708c6218a348c3890836334a21cc69d0db623b218cce5b10f633940439629114a1e9432f87fd005e1a441ba874b07460c641ba86d703c21224165932f117a116c3cd86b904f6069499a4319805e37247368f7d1be20e246e58e651b36326c077831916aa10e444a889911a221dc1da8e4b02451a4645296290cbe1ff446a88d909120dbc25584170d2239b23d8c61127591a460178dc9005e399408b86911a920d6c3fb87370dae1e940f08c9b03b612143d887cb0f36116c1628df10712118c97588e1014a233c0ff816507691a4636b81e10eb61cb41698cab068604ec34881ff001e500a3d8cdf1071212140c98cb1112e236c1f380ad0f61236646a8e6d11b2261a46ad629114a0784243842707460dbc73687fd11aa23666cd8c9b06320b1c6a448d58fee0d2436b802f1a8e36645bf8dc71932236423182c71e1e21940ed83871132235422d88c30f2e1cc416a81410f961d6c00a801d015a06ba4fbc41b0769277e006801d0309261e0178dc71bde0e2446cc7f7005e351c6cc8b7f1b8e326423182c71e1e21940ed8a80918b03440ff487b810e085c57143a78e7e0b1c23587f503b621ec19088c1118a22e44c7889b17ca08241d389f691ab225444c886311860e1c743831c81ab094406a48bd91aa116a16ccb73150e35b20bcc01f003204520adc4990ffe078c99782d926890506221838713be0c72043ccaf02824d2408b822b010e05040bc815b19d122de20d83e682b7056c61f487d8bfa0e962e78b9882b700bc6e48d9b06ea097c24684ab082e0e8c0ad8df085b31d2c77c415b871211ec232802f1c6e301c73280b3111a222c0b68355074a21dc46982d90246056c18b88bc901b23644448940810f33a40a08179116e30fc6a080871b35182e23d9384810f291c0178dc9010e39aa0adc9871e61021e1ba8f7d03c612343ff87f50c9630f4043880d1b36192c3fa8989189e223443b8375005e12343ff81e308b60e1c05287f508ca37c445e816d08f6056c8df831702463992043c02f1b920dd40438c9d1cd50ec60b6846503b230c41d8860b10f932b699d8940993b1fd432587ff091a078c7be8c3d987a313e162846503b2366c6f8894108f60e244474c3d8c960c0c22d8241070e30c6232816d1ece2502043c0a5010e222c4698e6b014a00bc3fa8d9b18620b1445e4c31891a1ffc0f1845b11aa0e1c3fa8f7d08ca4cbc33f8df102da11ec1da815b100e0cbc8e6879f0ea61c9245ec4651be211ec45e4c29808e05fa06ac0d50605304e3d08577073d0506736814119d12feea1787c897d70da413b848f266905060a08cae952720041ce845a91ab1ad4012839e8cfb) (q (ReplayFast.packedGroup 6 0x1afc1d6879512fe52223d4d571116223a43d485c51bd706ec79e47a987ba1ff40dd8deb1b4e1f5c3d48f4c8ddb189c31685dd2026114c226840b1e4a3c8480c8fe71f4a3d9481683db0dd9358e1898d62a04f1e3c80fcd4f1b420d2c70b4f698626359a6afc0431abe0002790c4f11f523f347f4903f1e4201a49f886bd0f165102792cf2509da13c48004f25a03213dc7fe4d5f89d221a2437c7ff0fd5142e35e86bf200e04d482a426f800209bc274804310d109be15782a71fa20aac7f6849f055e0a547d682ab1fda3db41ed844d08ae0a9c021800109d2114c2058131067a3f4478d83110956357a098c06b29d100061578001203a0004157886f052a55947d6400190de4f044a782ab000209bc09842719ed226047b2426f84de4fb47b2426f8dd653b49f68fe682630a54000886f27823d548098fa500ce138a000c29520260a54153886f203e253c000813129b609c4a8d830d04de4f044a794512a360f5c138830d29b618c440086270c3e1ffc316850b0fe21bfc81393728a1716f427290271e2509be1eb82ab04de409c786426f90de253c9f890271e4904c6000829510de4f042718fa4800340cc0008295054e0aac437901f0a16255c9a1894f026201a481b903504de0c4c2a7902484df09bc1eb9026a06b115c400844d0ffe0c3419f826f0dfe0f5c4d987f11ffa173c36084c5203215f447b944f1e7a22a48144131852a0a9c43793c108ae1134098833f1f4a018c2a78f049317173c3f341319f4a018c7828131206a262a819c295054e0aac437901f2782253c81990371f4a018c7825037a9b601a47895033a05640cc186903700d209bc1ee902ca06f114c226840d1f4a082c0d890358b7a4f0a819c453089a1034813502b9fce01a47ce50278262264280fcf9b27824fb47e4486f854e0a54157895510de3f447cd86eb0e1e516c3608fd5026a3f12437c95505560a9c14a82af0a163fb47d6901d10de0abc14a82a7055625542858fad203a0ce4157904d203a0a547d688010ffe0c4c823947d07ae25d24d9c803100208e425a86e10d71268e998956120a9142e22b844d203e142c4d9901313463f9c7ce854f28923c32809c6e90dd63e924d1c8030ffe268c37f877a9347268c809901520471e3ca5c501387ba3f84360947d1ff9268e7d28feb1f41142e0218803100208e425a86e10d721b8c37f850b266204d47d8450b8a16268c9989013130204d48105013826a017a4d1cff913461af4809450ba6625584790850b2796135429f9054a03f407c9ca9024a03f1ba49ca933120a23fac09a900ca02704d47f84f21826a40d25f3d0131e263c145f38f20a0274f044a794db1f6a52bc7d2500f9f523f34a6d8f16a017407480284ef1d59401e36086bf20213fee37b8909262602f27f9c2df277d3fbe16f9126976f1b747cc4bb3976e2f1c3a18bb2976f1d0439f8bb69fd71b0427694229fcb1be438082bc8f67160c36487b29fc31bac3874fdd80ce1714273431788ee11741c484a1062e23ba7bbc44f1eed3f5e0b781f91dfd3f4e0c993ad0836190a4d4c51f26e921a60369492827324244d48869115d03fe09c820b01fd3f3e989893e9f9700aca84476980b601f23a3c52d006e1da43a3468f807a160c1d5868f29653f1e9e084e683eb22240fa4fc38cde56a27ddcf0f09553d4e00b8f529f6f11242554fb3a5a6201c9674fafa1ea201c87c4cf5906633d2347d3e90d1d3eae0f78fa792621a0a7d1c6390cc6521cb154f9f8ca607fa7ccc64d0be64c427cbd6430eae200ca814f939282523c1f44f8f892e209239ac7490e693e263a787bd102d3cde79b84fb09ea4a027c1d109023e41e2760c6491d81320641b8c8093c30b4c4f040838072020a7bec4652c7d115622a80030e6e0c1a66dc06927011c2623487089527079454942db8da20b6a18ac31522de46641899174862b0c5466d925c992f19943338663192d3dae23b83e89ecf01d4a0a4ba981de2ea25fdc6750ba9188e3118bfa9e8f005400580d89e2317bc7154d1b9a363c4483f811f221929862a28a609e7f4d742e94f37a50a13bc9464e879cd2437474390f29e63432486184ed21893c561a082d49e23046c08e90709e1f111c1e74f0ba99e154a757c2391d5d3b5632f88169d8701ec0e9499783c6265a734ce69259a13bc96e4eaf847a0c12749ce6921ba3a1e27690e69cd313d427d92c09ccf1cdc0014e5b8faa382a702c5eb0bce3812727d20725760f849314e4b82de0742613c63f0c7618e46134e3995ee17845814e31ac6e205a716c18104c5383e14785d29beb08e411d82be9b0f08e46c34df389aa004435c4dcb8726124c2054db78d4a1acc3af42478d3a091a6dac63d0c7e18ec61745a5801a002c08a45998b4a16626cec63d0c7e18e461b4d8784760ae26b2c8891199356e36c84d094c31b645304d4d888e0f4a6a0c893040d34d63ff83932af1339e36e87c499531b5436893fd06160c140238ca899cb17ac2f78e22872b0784997839508b50c5618a831124dd336e18d929a998f44cc1719232995f00ac08f8d18993f17ac7034c91a4ba0f6c8fe4c858c7a18ec31c8e3098831a046724bfb8c56154a5c8c3d10f2e286c5c84a878bce17ac72444ff8bde01ec27f45c78cc6171a52fc5e71c15266600a8a5e862f12040ed8316932b126464248e18cae) (ReplayFast.packedGroup 6 0x1f441ee840d154d03de00080f703be3a5475094531d49077e07b80010e0e0b0417d805d12c60bf20eec1dd03be39ec11b884885fb13d437482fd06cf13d402e950485f703dc17d8ffc85fb516c550900885f71b0427d82fb2686255c809870e85f709c42fd86c1006213ec9e28529292a15f413788030ffa01340ac81850302095c127875f204207dc1ef8ee281ef09c41b380f705fa1c3413786e702b2189c17d89810d7e072c81e498189ea3f844ae81cb10ba336c97e80711e2d1c3637385b30e190bee0008707058226044d987fd0d7a1afc77b905505f61514123498184e20d9c07b82fd0c4e13d4ab38fe092ff071c796470d8dc220043fe87cd07961b9e0e581c51e810bf61b380f709ea0174370827110021ff417e870d1f7216a43e683cb0dcd1c364d986e30e511b9e0e28f2c85fb03dc1b386e104e220043fe86e713661b8c38682fc8efb00ac0168ec485fb13d417e81c51e991c362d5850328c50bf6ab3956081ef0d9c37080010e0e0b0413888010ffa3a5438686e700d226cc00084531d721afc28194630afa16ac74480f7075a211417e8eb10efa3af49f8879512fd1df63fe86ff1d6a2b3c4038dce8e1b00044d98ea909e2260475e86ff1d6a2b3cab5436780023a94000870705820d9c55090208c4f072c7d443678d7a09c400087070582189c4d986e304de3e9402d870d205a0d9c4aa894f2a360f5c3be8b91839640623bec7ff0b9e1faa1b3c9b30dc61af4386902d0dfe0d9c812470da882526a313c9b315423e94810805b0d7a1df481286ff205a4c7427484fd28c640642d585fb838a3cf2138cfe704e23f8c4d987ff0bf63fb415486fb0df23f047fc8ff50f0e53fa2fdc0011d3a3e7402d870709ea0b042fd95050e2109c67ce80011fce09c41608fed0d82000474e84ef0dee016ca3685fb95421e247f8427180023a747f384ef1f3a0aa47e082710df217ea138cfc11f3a09c42fdd5a51fe909c640187ff0ef60c3419c426f80021134229840b04de0aa41388e9d1f3a3fb47ae86eb0bf63fe465a870d1fc6189c4d58fe68c4f20043ff94b9154225d43138ff093571bac02d8955129e4f04aad94888e1b000474e82a91fda32d402d8fe72a0a26cc37f8ff51fce01440008e9d05523fb465a88010ffa1c347fb89ab049e2d22386c6eb0d7e25b43868fe90efa2dc47f849ab908a1ff422989ab03823fa42d48b908bf709bc15482711fda000474e85fb196b13d47f345fb8fa217ea313c77d1fe90f7e01586bd19f909c613782a904e20f7c313886e8dcf16a43e2462784e209bc1ef862715421b9c02d93f1129e25540df8f7128b613d47b24aa190061ff455043df855200047568e951d1a3a944a283df09e23aa2567c8030ffa1df47588aa185fa32d254fcfeb1d4921be0df8f6c84e3114c226840b000209c440087ff10de1fa475e486f837e20043ff87e91ef509c600082711d2a189e0df8f5484e3000413886ff1d7a06fc7bd42718002427413782a908a6113420587ff0e0a09c41ed8e8d1eda1fac7b284f50d3a1b8c40086270ffa18b42de85d509ca241c486934312ba55847bc87c50b5215f47b086c1292909c637182a90002189c316951b1166243443785bd0baa09c400084e509d20f7c27a8f6d201606eca3183e18b563d121efc4e900023ab474684ed03763a8474485ab28c50d9e35e836684e33d940df8ea484df114c226840b0002115c313862d058209bc13886e30df20cfc2ee83df1ff23ef47ef8f7b20c60f6c7b443dfa13a1134229840b07c20f7c4afc457089a0cfc7e48fa5204a1ea61ee8f6887bf115c226833f0ffe1ea47aa8fb507be17146b38ded0eca379a3d4d3f107ba22cc4868fdd1eea359c1898f5887c3115c226833f08a6102c7e08f9d1eba3f9c7fa83e10b8a358a285c3dd0ffa1ffc6eb8df9106237ea138c23908a61134205800105821b541378803100226cc35c82c104e2114c226840b0a1e142c37687a911633af481684ef20291ea655383dd07c23d72376ce951f4a13bc7d045fb9f3a3d747f389451ff109c6229844d081609c474e8f5d03823fa2138c6270c5a17741388f551f4a3ea47de85bf07be2a82138c2950bf609c47bd45fb87b62a9a285c6270c5a1774229844d08161ffc54f8acf15be1f547fc8fbd07b63dea14ac2951d5240642779000852b0a5475084f31ff90a5627584f91d4909be40087ff1cf1000614a82a7055600041378d5f0bf6142c229844d0816189c3ff862d0baa1faa285c4e90dda26cca3185ab0a163f9c6f58f648a171bb42d593cb0a161bfc3d48fc11e6606ec7ac47a9a026257c3d48f9d1fea40aca2847a98f523d540dd8f2c8f5301a449f8f5928a23dd2376c453089a102c37684ed1ec23e847f183db1f8a3e8422b8801089a1ffc4ba833f1ed24032376d013116117ee6af826f000213a415582a7052a189c31690130bba1bb43d48f210bf622c67f38fc91f4a3d947fe95710d82257a2fdc4e909da3d847d08fe32ae20f6c2e2868b116206ec2fd88e91e721f5c2d6879520213c8681684ed20291ea6313862d0bba010c22986e128c613549e5857d0b560f441338b610f523fe47bd81bb1e9d1ea622983d1089a102c3d48f9d1eba3f9c79a83e10b8a369c0b68c108f53404c3d48f551f4a3cb47dc83df0b8a0eb46d347a987ba1ea47bc8f271eca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x200c40086e909ea016425a86e127c20d9c40187fd28b604e49ca80a720a104e640187fd014e3f5202cc4f50dd2017402882930522016409c8fc11fc63fdc0a98255049e408c018895712ba4d0c42e897d00fa14a408b811f023a3b6ca018f0c827301744b1813882a720043fe8b488273016480881cb038a06fc8008f391ec216b445440f790021ffc38184090fe1016627a86e900ba1ca2028c0010272014474a81531f4213ec7d280f712ae4d0c02c40f78d82508a02cc0510272000474a81531f4213ec07b82a51f36104c7dc81330afa257442e80310b463cb402683c5030606140ac8f5500b207dc03e811f1da1054e0288fa500a203dc09c82a51f36000474a818f1f5213d44d986e308ae11340a9802b005a3b447968541025a3ee435f896d12aa4f0445594a92a1e16f47de8f550dfe0fec19f80ff17cd054e02880f702720a947cd80011d2a063c7d48199023e04747688f050a82054c4bf419980a203dc09c82a51f36000474a818f1f5213d402e89b3055a20043fe807d1a3221747d8895d0a7e25b41238fb916ba2d220c7c6e10a0625dc42d8ed1195e3ec204cc0011366258c75040518272000402880f70dd60a9474c809912aa253ca6d8e8503324f040c78ebd28863a3475280692a6a09ba0ccd4891d49063e0c783d707f650ac746418f90021ffc4ba8ea529ce3ad2055c8030ffa1e2c0c7409980a2000404c8ea10dc204e437588030ffa02aca2d818f814e3ac2055c0510002026475080f7054a3a6409c86eb09d202ac38586bf08263ae2055c78b10b63ac204cc00100a22a7c09c40518272026402884f500b6176a028c099129e255409c80f7054a01440558413200e3f8427e901882671b0427d9494815720043fe8133081a02aa099c8010ffa1034375818f02663f220c7ccff10b504ce09984e905fa4082099c6e108ae187c316946312ee16e4183829480a302644a7895502721bac07b82a5082604cc02880ab16e23f24810878b0e1504ce07b84130132253c4aa88b310ba22b49a1805b02720a9440187fd026613a47e48ffd1f960bf4018897d1dc6408429486db06021d7a099d0071ffa13ecae59494813304e407b82a5013213f427d84f52032063c127842902660c348138fc8831f3ff40abc84500a2115c13840ab8d7e40a204cc0f710021ff4206805b01ee0a9409c82a90156536c375951b07ae04cc186851512ba21740ab803101321da47918117205226444d58f7882af0aa44aa95651ff9026602d80f7054a04e415480ab0a2a257442e8fcb12ae4d0c4b2895b200e04cc18794db0dd6546c23d8237082e1fcc256803112fa52542d185890b02513c3b481dd06aa0d441a6809912a20e443ca87a70f561d140ab851b0a7a063c43095a682af16cc29a8445124211bc44881ee813303dc1528139055202ac28a895d10ba00c44ab9343289e016c80394950b0216242d1897d095a3f2c4bc8133061e5144a6d86eb2a3608dc20b86990a3206642d987370e7223743d783890762510c0e8887f0132055c29e43b1848204e409980f7054a0aa4055830f082e1bac02d951b08f6257442e80310ed20e241d8834d0d220f9c0c5819708ae18c4226861f0ffa08e46aa8b31189632947308251117a0c1a2d9c885108226d40e841998a3206643954515a00e3f82055c6eb00b604cc11b8fc50d82104c7ed870f0d8200c4256895712ba4d0c42e897d292a168c03e85290afa3ccc02683c5030a054429e80e901563c240a98ed6882720043fe840c855304e407b82a50552104c7e495071fb61b8440087fd078e1f342d985a91e66071c7e6441380b625549e095151f9110361e38b488553016ca28813929b60aa44aa840d0826153c78944138272016ca8282a8881b559481242a980b651444d986e100a204e407b82ad054a000440188010ffa0bf415486ff20a240945b8853f20721d7c4b68b5d1692417a154c2fd29b61b8440187fd0552029c02f42fd8f161f62154c6cb1366014438293770a9e3c8c2d985a91dfa071c8074295878a2112137c3d7296904e609c80f7055a3eb41528fd1203a5694a24826f208d04e607b82ad000204e4805418d83ee1c7a09cc4e901ee0ab40008ead1f5a016c1528fd10dc226cca31936f0dc614a480e84f3206216ac4bb885b1dd61df482182e1023e04e478d818d0a9e411a0c6c781031909c61f88b71060d09be2a78f1a83bf15f4a0440f783be03dc14a8fad04e209bc3ff82a9203a0bf43f583d728fa13a4279841320610f8680e800100fa13a480584f3038a518c1f0903085fb173c17dc1cb20610aa607b82951f5a09c42268453081a41341ee87fd0ffe37dc6fd882d1bf10a560ef827100020aa414a86fb0e2a1be417d82fc8a17376c20e8dfe85fb1ff43ff8e291c5620b471342fb88a6113420682fb28c60bf44af902c85fb114c226840d09e612ac17e94830b520f44313850b1f363cb428a8fb88c4f3f7c7a790650a2b127c1d68db085fb40fc2858fa885f7114c226840d0dda22c4255850a852b08e436a880310021ae43ff8b370ffa2cc44168b1e83bf03dc138826f000208e475682a90daa0a544d981de852b3a5474c8457089a114c37d86f9081a3af419f87a91d69077e7528e95100620043ff86b903be3af417d898b05290bee37b806910021ffc3f385150fd1077e74a844d08a6) (ReplayFast.packedGroup 6 0x1ad459b46c7905217ac0b7911a8d6b05545898833163d1a6621484aa84cf099c34c43b186d60ec234ccad70aba2732313c5fb0aba2a2c51580ef13991316560883f163d00960aa8b13004a006c25c84c50baa1f8c0d645fb84ce2b5a2edc1c5235916ce31f85468b5711847eb45a988ca3f5a28ac6370a2a078499245a39dfe05bc0ea45898bce146c7b544bb83c612ea2c0c63d0c762bba2a3c68312623df228dc8930d0514662408f928a2b18fc31d89ee89c712045bf44e197f212aa262c5e7160d12ee3ff8f188947064c20d916288df197406681fe888b197c0a281fe8827108cac9440d8cae16ea205c6570b6d100e3fe81e10cbe4c921fcc32d2b550f461c9842307a10fc61c98423090e102a137c16f1f5505562ad86a304de05521f0c6491f25055e0f0865302ad07761b5932c82ab156c13383e1155208944f580130036089c04589b9096e12d425c80210ce21a242ab8acd01b602cc25183f103ba39fc7708edd02aa3ba21f8c4b51d023b8c76f81551dd50f86133868907e2100c00d81e3081228744dc80ef14f64d241f043f184ce0fc40f0801b07e210241fc89b88813053c0a28004880707740ab87fd15be20c456d43f993d611842ab8ad1159a0d7461081e687e307743fe8adb10762b421f0cad1106a2b7a1efc66f0ba9099e00d801309d2524c13343c5a51e48c41719130876312249e6436785be02f219fc2df1ff50c3e98993b685fb13b494142fb85ba453a138c271157620dc5954271907e09c2133c4b504ce0aa427486a304dd0aa673484f309fa13e496142a589d613c486f42978d621aac35186b5052a2c2458c8b14852b0a54419882f16490a565958839167909c64198aca84df1aac38c425995ea096457942678d461aac2748267096a3a4c38c90f284cf1a8c35584e904ce13ac27b871921d1099e25a84e90d561a8c86d90dd09e21c6486f425990662c02123c4f721d1077e2a182ff01b9077625b84b90d121a1c31a4199831a3ada0c7c01b0026022a0c6c0b32679055e3ff86732649054e34e86a70eb504e679b8f30826716dcae085b8825f1b1c7f940ff8e5a214c3ab40f7a68a58a4328822c8157052411840a7807a131204cce2b105e38a202cc78929f9000600087fd0ffe016203eccef105e33b2033c1e9045901666798cf1105a33aa02bd3410d05014640087ff0e060fe43f44007809a56ca000c057000e014414b80011d4a407427e84fb2032029c7fe4057800e0144149829700ce02ac7f3901d0272015c36d86df04b2095c810902901ee1c444ab93430266168c2be94091e79015e09c80ff0156014414b8007203a1b041488fc905263f9c03380310132054c0ab818d04aa063c0cc90252a16255c4ae934310ba25f403e81bf0a52015402b8f6500b23c4c105812f28090666401880127c2271c2ae8ad0831f408440186311002187c77185470e8e0b84296902514ce4f820c6c15302ae001c81080ab00a20a5c80e86c105223f2440188010472099c68880490e023b8c3a3902482af04e40288291000e0a5c80e82931fce02ac0338457060e1c444ab9343026606fc2be81c51eca51dc79e415380a20a5c003901d05263f9c03380ab00620a4400088030ffa054c4ab9343026625f40df857d0a5207147b2875f1e7a25c4128940882a704e40038051052e1c4480e413981fe001c02882911f920a5c80e880310021ff43c587852042409436d875703d615642aa89b881ff001c02882911f920a5c80e806710061ff408f8ee301fe1e2c81086db080503fe003805105223f24033811f1dc60a5c80e82931fce02ac00088010ffa03fc09c89710e22255c9a18133037e15f47b287cd28ee40a42c58f3c8273001c033805105223f2408f8ee300920474789811705263f9ca0d81f70bf503fe003806700a20a447e4811f1dc6012408e8f13022e02ac14b901d0d8200c412994030a524ce438840f78e22255c9a181330b460f7c0df857d1e4e55a476440ab8132001c7fe409980ce001c02882931fce029c5c84067800e0004752405988ae11341a196192805001e0288291052e000402c8ead1d321ba407b80071d52019c4aa93c101323a844d987031d7a16fc9e14099800201640288297000e0a4c25d851701ee0a4474e8e99089a12ac24f8dfe80cf508c7f587110d7602ac750400781ee014414b800100b23ab437482911d32029c75086c12a5e08e44008803000e00040288059052e3ab407b80a71d42019c74686c1013203fc35c80252a2a018c48e8e8481ff09ec13f87011d6a52bc07f8e84813316f426f406781ee014414b800100b23ab40339514800f014414b800100b23ab40538ea101ee1ba41488e990d3a1b6c36f825904ae3ae44d189572686168c74480990dd2019c00381df1d19029e02882930522114c28180a681ef014414b800100b23ab4149829108a613a427684f11d423aa4053c0f728c50166028829305220a5c000845300b2029c27484f32016518c81880f78b5216ac1e88156814f014414b805905263fb402e80f70272243c42f80a700563bac1f882fa827303dc4d986e3295503de028829700b20a4c7f6805d200a00c405388572782017427184e10de616f482680f710dd029e0288291052e3f441498fed07c2045c08f811d039607140df8eeb1e3640c47a28f6d0416063202cc0510522)) (q (ReplayFast.packedGroup 6 0x27363ff8499265d101e356823d0032008c35b823f0cde15bc20349c7800a2af2203c77d0baa1fa420393fe9387255c4ad8005085925fe46e8b0e92fb20fc58d4957800a255c55e496d92da25f4548495792b6109408b89b5082e0014538835712fe08f411f895716661ffcabc495788f215fc477930d106e2c3c10c8a2712ae2d542478a8892ff2a5c08b80110046007c06c895113fe05fc0b6911292af045c114895f12ad256e4ad8d87174a144c569495b9b0e004400c84e9292511fe32f81fe800b001423f8429149d11fe23f8a4e8d4725fc596447f800a1a946c3895b0d5a09f62898718800b29c4002848d090e12242458a971666289c5518a8908fe2c6a002c27d000a1ffc351897f8c4e2c3a351c0050ffa2cb2313c82f166509f653889c3000a004400f897f044e089406c86270e6e271c4e48a97047227fc058827d0d463b324e3c7fd1536273c50280b102da3b124e1c699149d256e2148ba481c329dc534883914d90016008823d003208fc00f895b12be116c00180050e6e4e7c07049bf937e0b8c1709238937f44a416f913892b726fc352823d0d6e08fc22d84ab149e10a43e3895b100e2cb24adc02303c200440bf82391fb23d2c7ca82df12b526e659689b9152d26fe001932e8203040419e49b98f5a2bda4dac0110032007c0f080d9000926ce11e823f1d5e399c22d49ab8eaa3aba4d3c48b265d268e35986a5047a08e43db8757061125f60b689f092e325c44be8b38931b28144fc882d1411262e5618ab7105a2b1a4c0c7571d5d25fe0088023044a05fa4bec835164125e64e180ef150525de3ea8c3c92e320c441d8b268027193435986ad0d4a1adc2b785b70aca159c009496d82de05c44f149658022007c06c825f0f6d257e0f087fd265d256e52e816d13b9255e4188b2c92a327fc0588a7092632af446ec83d165922de1c488b6917b106462748b18e1e4e3a422c7df108922ae5d98b6f16ee1cf45bd48a988fa37ea442c2a521b521f600a800b01b521c63aa8a188e6b19240b781ef097a22344458915124e14c4309858e85a70b4c39a486f81ea209a431c7df0fb61ae2430cd37001e4ef242dc66717511f660588ed32c611476b1587d907d10556165815506da0cf4996851d0605215e16580c30216583a429c5b914c616d2422c6771045190e32182069083340c8b247f38ce6194441380f526c11f760ca898c8fb3249c44b47cd8ee61db435c47ab85ee116a3d4c6fb0f3e1ae23d3c087137d02ee04a811901764bf207ac6ff268a1cb40c44039807203d2053c6cd0b0a029a3cad3b90b3a1f323bec66f2a811da63338d410d051d7e3f68d350fcd1d1e0258a6109b21b7440b4013802637ca39cc0131c610e560098394897f004c25f472b80262e220cfc013033d069600981a4827f004c09f472980263b2a143c013050d1c7e0098f2a8e27004c767410d80260432388c01316f9041e00981068e1f004c3ee41eb802607aa386c0132c791c2e00996368e0b004c9a946f38026576a376c0132b791b9e00993f28d97004c9d54609802618220c4c01303111ae600986b8804f004c01346c7808a134a35ac1592a251ac635886b51a1a1cf468946b58e861cfc6dc46b19b7a345c3a08dce8c4f00043138f811dae0b8c7ea46ab90c623c2351c3af1d8919860008e9105be3ac2313c0010cc2189c7c8466185be0b74777462785c23b322fdcfc7113d05160a280de8b330114434458180824ef22a6c56f0be616d20f7c16f03dd151e664841f19a1147600986db03d51456007942c898b08d4366803d2bdd0556165836d0685004e0aa8013098a2c4a25dc6731045074624993608027055458980132bfa074225cc67f27510a5e2438296896f108c9c444b5891a12aa206c48906d64cd2204c0cb0605100e2348efe852f108c2074295890a0fa2138c1db0fee121433041d183a22c7a137c489267d063e22b818e82ab1a2c0aa4267830a07fa12cca7d1ed507ee05981578bd609ba012c6650a8d006e09b812b0009004e01280130cf6055c5898403003607ec592401b90722c7a009c2590aba2c7c12c82670036009458987ff0026180c3008677081a07ea133c55f04b3004c3458b13098a00942468013163e2c4c33d87ff03f6209c11581e3081a21f20fdc8391661006e00d840883a320cc59b418f80020c12012c0130d16099c2a68b1304e20094274818f0ad20a5427486ab096a196c9928a351a661474438402596260094568883315bd00961388b1304ce1ac4355854d0ef6004c2ef8555004a07ec24482970806160420b822b1732062c4d3840d04b212ec4458889110625240e8868302de1994506440d896e12d425c959d0b32103225dcb1304b214544198ae513fa12ec4e345818d561ac43bd848909560dbc52b8833149914564ea8af1141a2c0425dc16f1d8109c658987fd0529099e2a680130aba157c00d8409052e1ff499286570c0507ee1388b12804b14543fe8580804311a4389401382aa2c4c26286b50bf61554575854f0ef219ec3ff86b10d4612d424688270026078410b8403264a0094313875703f64614886852d232d004e5018b1f04ce055458986b50bf6155457580b30ef22a2c1aa80131456189c333848124e5004e0aa8b130d6a20e4598826715d602cc08b80210026036c24684bb1732195c3638afa8d6b) (q (ReplayFast.packedGroup 6 0x1acc3568011003e03644c6877b01c24cbc1308a7716722c8405887651de5098619a89c90f8a189c04340e18de61a9435987590022007c06c833513921ab435b81e3011a09844e787c501c2021c39f882f164d187e30f8621265d1f161c083351392087c538898f16be27fa19ac38113921bcc35986ad0d4a004435b801f139a0ecc3e280d904c2273c19a8a590eb22a0c39f808c866b0e041d986b70d4a1acc35687c504c2004400f89cd01b227243798349130628444ee80ef1d7e0cd42ab80e09307273c35986a50472260c4eb80ef1e023afc17187590119260e16389a50162223475f88bb01de260c51149cf951a29dc5028a2d016203bc75f49cd83c20eca4e3c56f0be6175a379c019139115c613c811106810f1e1b58c7682cf0f1c0b343f78732584a1f6c571135106ce007800b0365058e1fb83ed02c5055624782cb067a0a0c3fe81550de607947b941558ffa123c1658455271605524e1d1d5037243524b8c7c512e11eae00087aa83df19140f742a589e60a924dac4471eed1ea611f87a893670104aba477d8be61df225bc487096d1536326854c8d6b011c35a498b8cb63e224c3c6d1283125fe0008e90903f00047c0443d8906207a21bc7fd18910b263fe82c8828310f40a042878d5a0a1a0b5c43702d525e624b8d5092e3078c77c44398d9e10e24b7c1e11de10b6e36782da877300041dc469188fa1a42389c4930e250b4e33b939d05a6218a4afc67710c6209a4a8cceb106633ca222c4450c6e08046208ceb10660064679867b10dd23c633b886f891a1de23d3c56f0bea2fea3bcc86f275115fe3fe8a808a134cac3aa80d716c257cc4ce44a3a9f21de4169870e888b18f467843b3847a08fc3ff848d08b50d863fe845a822b125c22d409b92e2262a019c6b30d4a08f411c83030a123aba002c9b30009006601981170ffa004400c896f022a257c99781e306c226cc1a4857f06ea0dac12f809b148a283c4ed834b8166124208ac3b312de00cc08b801f069623c425284a70912121c4a289ab022a021c05294ad088a254408b84a310660d542488a308947008c00c81ad1bee288c3d384a3152925462448a8f10662a0a1a5c3b300660d2a1d9c7c5022e00cc1d9848d04610ece3e28033022e254208ac019003e084408a434b86960eca4b7c1170022007c4b78f5701b925be019896f12f2021c3e2834a92f300cc08b823112df00cc08b88f1128a129c4a8c95f04551e9e4bc8a228aff00cc1d9c1170f4d05e6333896e80672544019895f02f2125c2bf41798066086401180190066257c4da8493035a25441d99629022e05e44bf849b0ca2270c1ae8aa3144e2a240c980ef130d270e0118019035a0ecc08b8179093637dc5118a83032625e41a88987a2c6458421689871dd926d62bf8950934f0bfcb14497f914a00ca4b2c3c9085925460198225157900ce4bf8033157903c62ad87188067045c4b287fd002208f400c823f2c2e25144d38737094e116c4a88089006601ec2ad80f092a31ab43528011003225442b08719011637d24d3c4a91289263e5998a8916aa289a4bfc57f0f8a29ba4adc0ef12af308460549518d661a94b0b83750eb5251611e823906060012478c1e30ffa269a2bfcb33106a2c6a248c85b01de496a222c23f04720f321d9c41d15450cd605880b314c904062af822880270cd40098223161e0014009810107661a9435b87c712b610b44af84930697263c55e4101800a2af419a8013044604044bf421d8cce4eb2080c33512b60ecc00983c90889004e19a83b312b6105c002857f157a29c44ff845f002610943e08aa315ee11cc781888911e21242009cabd13fe105c54b801308be08740808b0f15123df423a834b2651004e4ff8023002205fc55e845f144e08b423b801291e70d2c25048dd92622af23e2c1e313990cd619a89c887670ecc4e3833512b6105c11f823914e2272422f821d042a040458789ff15120d2c23a84a111e222249818f7d02ca0f4c54b43b3938e00141d987c52b9a2cb2009c013092312841ac8b1a802723bc478930d11123dac7818b0315ee17cc00943b3961e08b445288dc820308ec11e849502010cd64ad841712ae270c4e383b302ca045c4da8a711546117c1ab833508e623bc47888f3261a2224441894503ee273c5518019004606b45138193223e1244101494592a207b44ff43b3938e256c4e18957022e26d420b8005047e08e41d9857f07a61f045388aa315ee0d5c19a88ef11e223cc986888911063c0c4ff8945139f08644e6802f131f20dc59949459546045c00c8023046206b45138193136e47f47618b030bee2b4a2bfc931138d0ece0028117136a255c4e183b30afe156c2034931965a1f1641d8b1a8aff177c08b86ad0d4a1adc11f8239046608c401789cd1c720f4c3f487c512be08342ec43b39386001411f8239076600bc1e987c112610ece4e1823f04720ecc1e944078d5a1a9411d8011003208e420343b3822e1ab4352823b0022006411c83b3080f022c38c82bc8767270c3e0895b0f4a177c4e38957022e26d420b8011003e101c5388357128a18b499784710afe23c44c783b30ac203721d9ca390ac22b9c38483b3140925164e3835712ae008c4e1801903661ab435b87ed09d21f0408b823b002208e400f8d8f01ba36dc1e28ae7016a44ac88f89452275) (ReplayFast.packedGroup 6 0xdb42208a010c821ca610b8a288c830db42808a010202190408b823107cf2afc41e883f106e2c8c1b28b3482d705ac1f3464188822804320858d8b1a20dc514821506ca274a320c641107a1632320ca2f042a27422e3c6570c9d128e33f86b6888312bc25986630b9224d444e89331226076c3f98207136e3cec22087c50c6e18ec31e84a3141627a44f684ff140d128e79d84a3155a2bfc5708afd09ff19ec35b44a3840e120479d8b35095a12bc25185c709fe185c576855515b1185e33d864e89472b1454e8a791556262c25145c7844226ec4d689d1131608f2280c1011621136632f874708fe013c09684d90db23b521b6c1010c2e0db451089f502020854280436d8c8220dc1b68abe8b1b1d6450b436d8c7219a41b686830c7212b425984af128e252449689250b8e163c2c687d502ca05c43d2821713ce0f444f2436d8c7219a430b84ad096612bc3418947129224b449285c70b1e16343ea816502e21e941b646418c2e1904505810113ea18e4331861713b212cc257832f0fa2015e02b85c68c83190459787290202288441c8a248e531ca439cc839107a1ce23acc21513611ce610b8ab88e530404585883b042e2aca320c4ad096619043318639290e16343d288a48c83040458b83651441185e08084b30962076c3f9866b032a1ca449a8851113a081c22086170c7227d455982210a03021c4e0436d942a0f44509419981de048a080c19902022afa0ccc2251162190425684b30962066410f8227133e26844e981d90c9219b43fb88e5122e14bc39b961713a220b44e241999162190410f85010a520db439c87591416066459d47598a521ce425684b309621fdc4fd81d9016614c448b892111ca224433682b1145d0db6b0b873716521fdc3ac836d13f51d663368a248a031de4b0b87370ab612b425784b10eb22b74505807b0c9202cc297891b1242244443c85010f1e049a3acc7792c2e1cdc50087f703b221bc3ac47798a5212b425984b10e7222dc5038b3b145e076405987f70cda1de245bc82d0332282a458c6410a52009c11382250e72272c5978a01033312b42588198857f0afc25482bc90df28a43368b348e731ce4503864915d91f1625984af0f89218e33789c685db0bb44524101820219062ab8ae88203040458e418d908e57ac7cf4101906a20ec5978b35031a58a439b88a50f4a218c294849b0c82040457c4641895a12cc25886410a5e246c49385ed0b1904063958aa503c2156c25684af102a10b438281012541218e2ad8ad48fe719ac39493a51ed50636500818d0abe272a3e6c461083e4ca44a047c7892e10da3e2c70d125e172229bc9150a6d1edeadc8efe86db07643ac418d895a12c46058649031900161b680048ef3239c2984759896612c432480b32aad1ce6325864713d9067625984af033a172449a889d136d1cae24984368e5312cc25781950b91164e2c986070b2d1c7e0fb8b7303091c4e7098713107a20dc73b47139c261c4c70c42f585ea0ee2389c82f1c351c460598ba901de0d5492d470f928235e445b470d896212cc471470ba75e10b2382c41b083a36c2379cdc91c9a1eb4735459d8da21bec3cb83fb130e4d9c3e582e9085a195c313433186d20cc2080c6510dda585c48292fb08fe204c01386510ce61ffc2ce872f12e20402376c651268a1b2e29f8d5a802700f400946b9891e0dbc21394588d6f123432d86968d67170c2df92048d5b481490785bf240d1a963968f628d4701aca6a426d8622018413641558dae1cbc00f4005800a055234bc0050ef1193e002886e8c4f0014478461f800a257a169c00505a5128e00284a28c1300144584545800a1f3225fc00510c503d600280f4886f00143f94431800a1ce2203c00514b50ece00284be85930014395427d800a0b220cfc005033d069600281a4827f001409f4261800a1ca211fc0050e3d08f60028712821b0014086423b800a1c42083c005020d08e6002870e8313001421b40f3800a1c32078c0050e150386002870481b70014376409b800a2532019c0050d95009e0028608804700140c4401f800a1ae200cc005004d004e07986cd08610046a538812800b001411f80e1000b001400882230de5004604d8a4f002600144d58239047a0c0c3db86ad0d4a08ec09e80f10579001604d8a4f00260b5c35686a50476004401186b70472098406d801f05720af438c84e900321f1c0bf88dd044e129475789a3000a187c2a285290765006611d8239149e026c00f82b9002624c421480330031007e04d8a4f0026098406d893104fa04f400f84290031036e04d86b30d4a035c4c0401f8d4a1adc3e3809b149e098409e840709d209f400982d70022008c00f80db126205fc294864f0032129475780050a8a0ece31685bb0c4d09f604d8a4f0d5a1a9411d823904fa0aea130c26111b908fe04d8a4f00263abc39b80030766098411d823d047e08e434b86a3027a0d8425282b88d2f1bcc3514019935e006446e46278d4a1adc3e38011004605fc11c896d137246f434b91e0866b1cfc89b4261928a026e0a7809a81c32af44be8b0e81b311849948f028137026c9a480d881371bcc04d80d90de60dbc5298a55105a292a06cc0d901c20dd452740e18de6237206cc6f313920e0419a80d9044a021c3138b3910662c8206cc6f307020cd454484a71392)))) (q (q (ReplayFast.packedGroup 6 0x385a1d2d3af01c60cbc24c83650e0a10b464f87610f5a0e9495c497d92fa2294b1488450e9603c24d7c1fd107a20dc41f8681046639c41b28e72935b038c19787db0a8926ae01f93fc8863196c218413f827e0b4a4d1cb490615268630d8575102624bc9a2499f8daa1c624c7ce03016630724c6c04927f116e62dc8bba931707945b147998f961e642e94945928a031c00c40b981722d140b68b92930f0b3c18341158ffe0b2c08a49838e96576476a497d8cbe09843b98ed511ca03d42bf470592fa1c146eb491b9236323a4c0c35d06a236824bec70512f906ae0d581a3003125f620f8da8882b10746fc43bf877e10523d6cdb11c321eb47034971873e1aa448045b997961eb45cb43f5ac720fd42dc496d8bd62eea20ac39308291d363a9874d003d25164a280188a070b2c1b4830280a71444281805292bf069c07986e70145256e11d857717f5099e30d857704cd25362ba85d6928b1b9ca86493585960da465c4933808211fa498c0d104a20c2a122c62317f5030e0618244925f1d443e5492b8bd63952490c39906c1246e3d68c6e922f2f2c41c8bc49227329441c8ca092231b9c22d48b191622f3c41c8bc8916320bc4198bc687df1a5cabb83ef09591e7e1ba8429012d0fbe190848b03c61de43fe832f01c61bfc3cf82cb07de3b623cfc6810f3e22c4071832f0642122c34b8c9d012d22c6190837519c51e7e340877902b6195c43885fd177e0c8434b8c3b065e038c37f848b03c6097c3fe87ed0f2e1e7c408845b05e60be472e88b106aa365a458c8b1226524167be8dc4909b1294214884c91e3005c00581848c2f185c25648c186d60b2c5ec4697864208945df8697091a12b40434697864208943bc865f0d2e3964256ce5d1066398a070c177095a038245bc65f03c21ff49a288a50dae1d2c17993b100220f0c3e546978cf61a5a438ca871cb10c861908557118121be986845d10dd0c861908e5c8f4703d41a343219c160c8441a887086431e8c72e416b88ea064c0b58321040521be477841f09411e8e7198e0b0f4620d45df88b71c1621bc61d8d9712b63252437c7791182194461d8e631b2e00840ad8d448fe719243e647a39c1620d43bc88c11c162efc73188b70ce20d94437872b192a365c0778de90fe61e8c0b5832191324c343e888c311de0c84411469b85fe11fa122c0d10031090e12182450d35239e9a48d6a8f3b02d43a082ea8af71e740af857a91cb1d443a5801e91bb0d9411848c1977e021c46087598eb220fc41b8e5e918308c411983650ef122de45b8d6b06ba365245bc35106aa38220f9c46503e522c60598e32913b37143d68e488d37212434d42ef85de116a448c839010d21e60b582030fa2226498684bb118623bc190c763064105ae23b841d0326080c44c8897261a230c46d88ef02d51de63bc8e6090e34d2473144c590024e2a004c009113d015e02b84c48013015c004469b80ae1a6a424c057109114f602b853c8f4710746f447798f461de2437c47708ea31923d1c83b1cb91de63d187791c150fae03d83ea8ef31abc2ab87788fe7365c3f98de890cb01ec09247f388fa27ca3bcc7f326921de23f9cbbf18761abc719821f1cba3adc44689150166192c3f98d97192a183c38847f38e7a14d21f7c3ef26a11cd605985ed0e691f1644688771f0d1e8e35782251c151de672e882d1cc51d7e4328121a3e60482190cc7b06411d6670688331c111ce65ac875e8e530dd477a470da91e3df2357c641010e2efa320ce610bc320e472e450983261da2270c24f264e07dc2704501832637a2259c2971ece12da258c8c111990e9e1d393ac895f12549a744ad8dce583a1f3c2cb0a120da443841b584be06762688d5b0dba20420b9c6dd09a1040633d85c680af12c41f3848d096612bc080850100ae28a433385450d521abc1d9861f15f217845828173033a204c55282390369015e1f3848d096612bc080867f065e171c3e884ad00ae165458240578a02198c02b45958eda187a29bc7d1084112ce1f395fd09631ca459a44ad8e721402080c5010d3e1a74080863f095a12c425783b315f205cc40887370ea21d3c539853715d105ce08085010c7e1e940788173153112be2808641165d0f9e1f3850080af0404280863f096612bc02b4537816e233429b888c83e30de4209417382e624ac44881f08aff15d43d1436d8ffe26f40c486350e5e4d120b9c101095a12cc0b98594820304041b68b108a5f170c96544418cf203cc109436d94020db439c870d165e0db438687790eb219943fb84ad096612c42bf8ae90c7620dcb148abf0e6e085c2978a290882245a3bcc5e716091d662f38b2f166a1f1458247398bd62be2386c82f06da1c3439c8a288e1b20f433387f50c7a076c386889510721d644e582211592179c9d68aaf275e2a723acc85b166a4d2454245e1960a178457c45b98cb215bc2dc436d86da1ca62808833163916ee4a3868282fb15bc32c87590f823cbc0be8a39120a16ea1b6c50114021ca41b68b2f166a197c3bc47c58cb21de631383e68eb3197c2b787c102fa16e62fa85b886db0db458247478cbe185a394c5010c8320e458e458d8aee06840ba95468883076c47243e7957e20fc58e436d940214041b6844107ce14041b68441032a04041188117142e20f42c68a2e88830654394436d8a02) (q (ReplayFast.packedGroup 6 0x241f2887d03460f94024868105e60d2c004809700ca10bc2c384a505e9161e024868105e60d2c0048097085e15a44a88675091a209c3b6861f04563b1c10984cd0b9e145a1f2c0490d020bcc1a58009012e19d411584a508b2084c524895f04b60c0c18582cf0ad22544192c8270c3e173c4c942ad8bde0262024c68105e60d2c00480970ad2012437c82ad0e2e12443bd80ff859e2e0a024c3250a921a042b4800910fa0d2c3cf82f3074619d4032804906020be44f6851107ca517407f8975140a26842e943e58ffe12341fb822a80931a042b48009064a21f41a5879f05e60e8c04b867500ca063c1f289ed0092094c248945d12ea24441db87a70bba26840a84491891a1652221c9ad1312279a1f2c03f13d10c9634082f30696002404b83250df20ab44ff830308920b3c30f877a864b0d2c17983a30d02002404b86750ad20aec11584a50426257c0d3825113d90aee1558085060611244af822a824318f431d8e4080130d2c179821700ca0024a098121278e1be41d1877b10061cb4292962911b205461338912824300244a8800928ba504c1a582f3042e019434083a30242054407f818f12261c94133c667190a284c2f586830a36251c6b38ab11b49054633a87fd2c52197c18081eb13160af2090c3a328ba504c10b8675024215240a888a52c5228140f58b5d0f950546a2e8975282619d407f89d51226063c498824f11b2286464282670bbe177428d818b02a21da440e8da4824351741d189752826085c67b8121114a11fc15d824f0f9616b450c42bb88fe229418182bb089225bca658a188243504c07f89d5060e0aac7db4009869619d424688270ee61db413e8a0d069612343b6861f0d02002438b856880130d2c1798217275e19d424688270fa21dcc3b6827d095610a430f8253082e1d8c4898009014a0ce4240885b01de12440908899112e0d5403c88c311b637dc15f8269064a110c1f243398cce359c1d38d5c8243216c077812082a3244c33389c513d60e9c6b34009869619d43b9848d104e1db413e82f3042e244c33393af0c3e094c340830b0db2002467b8b410ad2145c3d385df190a039e341851b128e4c349d68d6680130d2c246876d0c3e094c179830b0db2272c1668675104e1f6c25584290ee609f44d182171226199c9d786bb0ffe019416b85bd0d020afc03c85690a9214442748085010223641338019190a284c5fd81510316056400480e70f1e37dc23e80eb8bd61da2073c9e3046a445c9df88a7014e467c8af8587230d029e07580e7109100262718339143a445c48f88a726da00248b89175014e4572004c0eb01ce002250ec4df2461002611a91170012247a19cd25f06724a324c5c5690a9202044c580c285e70bcc1a58a1786ea25420fdcc271ce638f462281fb1ca10bce3b686750696123441384bf0d020dd417987ff142e28747638a0c943b21ec1154a178eda19d41a5848d104e1dcc1ba827d14192846340856885e70d2c1ba82f31422254250acda310723682508c2cf0892187c763834b06ea2832179c2f3059e28443bd8a15142d28662ec85d3285e15bc1334a1786960dd403e4a15a68a204432b963294230d2c1ba8a110d0208ac17996291419284e72988391ca128461a5844906ea4ebc33a88270fa2085c109818b1422171c6138a12941730d46f18dc114163642509ccbf199a33245058be0942319d441387d1275e36d4507ca0f107236846fb8dcd14163112507cda3189637e45058dd0941b33ac41c8cf0941711ec387498d86d60b2c4c64a07876258144a24065800601944c2c7371309154633a84890596272431a8a09022215440868a070819282633a853907621ddc5f294bf0bb9281e54993591e3e17721dcc3b9060528163fe865711f5280e31d86391c5d07ee33281fa940318fc0ab440b8ade102a4afd58503421104293895e93ff1b3c7b749a3a5f2268a4fecced17be3adc66e47238d421c8a4fbc9f72c7527ee2ba87e893f328ec4ad49f784e60b0437d899e93e715bc4fa89f3011527d602280410b6d27ce03695a893df19e44f749f1a85e21a24f7c1a10dce0fda4dcc217137211fa1fbc87b1392174a0d1c4590456030c0fb81a307ed267e160899f057127b615e8fe526b527ae6ae851b18dd26ae15589ab061527a615593fc876f50bc43e83b693cf094c15e498d83ba263418249e5855241fc152907c876f0edc0d6474d90021d340c749e3a4aa46e4924407d80fa20e467a43c7948e0f1a4e7c36b059656d40ee44cd899a4ff436c89ce899b012c26689d493bb1a74ac34911891656140d0839f1221276e22c822a8c5f18bc4e449d9841608aa4ebc1e526c9275697f830a93a721f41be451b8cce146c42d49d193960c1c4e7c6a50ead001e18189cb000d273600e85a50309272e18386db0605261ea2e877b0e9a261a4e4c62d1826116a4e3c0190186028a4e2c63d0c76362a4e0c57518262fdc00f49bb871205b44fb49b18bd614221a5c34b174626be41f8bc486970d2c4bec25f108b26c441ec83f107a39c21a5c681069621143d689b10cae056c1184845869620fc41b883d1ce639c432b88e110261d2c01983a58ee621121a5c9af074a1eb44d893491d8e26b44be8e171c0635c460e8c7f06aa0d2a4dcc8f126ad26c670b88391c310e960fe89af051a0e943d6ce1b1066) (ReplayFast.packedGroup 6 0x22c43fe89a1018e589474b8527268a204c220884d04a232f417c8053284d031e33a82130342069c1ba945d122234b4128808517ee3f943bd40498aaa19d41ba83a30ffe123441393610eda0124115871710f6110c166885505750206340834b01fe042c33a83750746078410b818f0956112424680c70ade17d432c85d30222073407a80e70a0e0204b1c41cd8ade19d42fa85d30cb215541fa81f713a1063e1a584a5021603541a58375042e078434080ff0cea0e8c063856f0bea19643d385d3022205740a8962901ea0d843d582ab05f202040ff4151801222c2063c34b06ea078434080ff02160e8c00488b10ffa26844c188a52c660ba43bd80c7039903561a586750012123441393610fbe1db406a41119006352a085c0091422097c48b40ff86ea05443cf40d584fa245a063c6750a223c2a03ed36f0dca0c1200ec5050b3a16d2004c34b00123b641b582cb0d02007403e80c70456001e5b080d7000d031e1a58009078e01f600e834b00123b64244836b05961a0406a807d022608ac5b080d70a0600044eb810c80fb10a41b582cb01aa246424485390762281c3808293152603fc00f401d869600241b5801d022201f4089810b00ca1a04506822b1db2122416587fd0cbe22941b088c1045603440618395073210ba03ec34b00120dac0329349003a0e8c76c84290912044c340822b126a01f4165810d1526272407286750242244c333854f081a3c7ca1385dd0bbe062c3418893040901f6165848902261ff432f855106c100761a58009076214e4380801d078e4d241b5806509120b2c340822b00fa01463fe96290cbe16b200ec34b00120ec49a4836b00ca3b6424482cb0d020cc4214827905262724281801d0456282406181f708b60d84b0980510242244c0c594270bbe1da4012c485115100761a5800907623b6421482cb066214e43b88701269219d41b58065082e122410b84c3031600743fe83b307ee177c0fd8833189a39542d48dd2803b00249a4834b06d63b6421483b1053e0a4c5088217054219d409084cd0a2e177c2fa802480130074004825f141900760048555018e002433a834b06ea0e8c340818f19ae340c4fb84291a0600742d286750e3a08ac5b080d7139a08ec00080ac831f002412f80c706960dd41d1868103c6122c10b879f13b2094cb08826708ae00040c785430605099e156851f0cea1a045de86031b3a119c16289c917f5094e1ba821713b219d4129963b0dfe1d32129c51f0cea1c745de860306ea0e8c4c882f309221d4c4fc40c7801219d428f855304ce1a041a58009018e0dd41d1945d12ea155433a83750456035c4c386f90e0258ec7948b5d1fca000412942678d020d2c00480c70aaa147c33a83750746097c0f1848b042e084c3cf81a1034e0ab44a280d5058a115c5de8d9d08cd094e28f86750e3a08ac5de80d70c062862063c67506ea12349b084910ea6094c51d830b018e035c220822a81030204288935717f5043e7218e771d6e3132070cca11066329a004c0e106960024b08895081c31a04087822b0c7a0d2c070815188523edc27040e194220d2c31e83a30d02043c11580092c22038466b86750f4e054445289a1197a1772070ca11069618f41d18681021e08ac03280092c225894315861d0c62149c29280e1114a073404080850a0e144400c8245284e05642058cbc839b58a43a888a507465844073850f0bea1f2c65e879b2a4226e417c830108b6129416140e7ac5219d4122942705560a3c0ae827d0f561c5425282c081c319d4b0884e9074616f448980e704ce062ca1785f5284e3e5c3e8828f06720fd40fb80e1010203bc24089d103fe0c2c22481650956105c3e781cd05ea3e0c08f8313221d0bd68b9917922ee1af426f42ab8cea0914a13828f04fa1c5415e40e78cce048412285df01cd08ee18186e700e658ec15e86fb13fe1c62087c34b001258444a8834b042e043c24580092c2218f417a95850212215425586810f3e0aac181844f142202143d3823b0306584a17ac68113b2589429384410ad202144a8410f86960024b08810f12a106264fd85d8821f0d2c00496110d0215a410b818904161e9c17a892b184e043c31e848b0956105c33c806507461e7c392818309960af412082510476584c1c3c3871ba630c462644cb84e64d6c2ee861b0c5a15dc3c741898696122c33c80092c22589422c82130c463a5c29385250342069c220895103161a042b4834b0c7a12ac03280092c221e7c12881890bea214c26586250b3a145a0c4c6310956309c17a892b0f1e4d6c15e850f0c4a1f440c48a0e8f1f1aa4b198d2d10262dac23347258e2a143c38b89c117f50096012883903f518f61a580092bfa285a2d6c01111c916560358e8b042e26aa233c025105e31346d281d908cd00966258dd1004a39da233c7f5105e374c6fd8c4d1efa0e24233847b111d0bce4c882f30c0615d45fd458780f60f9671388391c5100262a7800885e719d44ba89912c75068e0c78a3d09550126246861e808717ac717400985e60d2c3408009012e01244ed842f008655ec65493c68087002402481a31a020244288868105e60d2c04b842f07ca010c12e9575092234bc2ec43e580921a04179834b0012025c21781a30cea0c0c185844f089208ac10989b307a61b5c248895085eb20cc0fd41a38d02))) (q (ReplayFast.packedGroup 6 0x5e448989890a12085c004875d069a02d42de868101be161c0d091370ad20dfc1e3914b0e2e1aec26f91508b0f1d046234509869a02d41638021119a11a4156888d0e8621dc45d812705ca0f1c67680790b0e090438b82be816f19dc48b86270b8e197c4b68509168e02dc01088cd17722234445815702de2454493860f0c1a132e29a84cb0b2114260048b78892307ec7218491019207ec0d180091aae14240bc8c4d042e329a284c0211ce512460d1804888f31d0c73a42739ab222446a941a383f6032423c81a304e6129423d850909220322284c6770b8e064c021876884e707ec72181a3819211e42fa86270cbe068c139821b17ad09ce0d185f5019211e413980210a1204e42ce45098c0a1672139c21b1941068e06485f50cee11e4313865f275e171c24081a3182a26c461a41a3819217d423c86270cbe19dc2e3861b027212049d7827300420fbc2848d1c827319dc24688270fbe1f6c313862106f204e447282cf0345186e313865f275e19dc2e386050902199c139802107de16cc68a46058cee123441387df0fb6171c1bc88e510221f2c36f86048beb03240fd85f50436329a2fac47903f6032430d85f50c3a374c31e814f082518f633384b08c3b199c2d9855d1e2117d62fa861b844231322fac379090217d440a8413125614246fd45f58902199c08b8dd31282221c9868207031616cc2ef8bfa89971cdc26544b19bf612c46ab45ef82de190a23cc4790b6b390441c8e3c8b5b233405b8ed288f3032423c85a98436244a2a8cd551072353a23cc0c903f6169433b848d104e1f449d785a90aa2088423c4551a75e199c41c8df7275a225444488cd0aa116a62d485ad1aaa0de42558429141916b641c8d4f06f212ac2148cea8b53199c2d48dd1074e37e22d4c667107237dc1d38dcc8b4b39cc41c8e768b3b086c63041fb906607ec71e450f83b2223cb1741fb8192143c00485950b3a085c41988190092353c62281fb069a0b1c32b9621055916762878009106620640248d4f02f232822cac833105e39c22c4cd6510e9143e2418665106620bc0648e710a1e1574713450f8a1e15461108c448a1f17bc3418949111216cc4668dcd1a9e20541bc821b082609cc65045038bd616ca270c17908ce146a16cc4830fee0b62266c0b501662fba265c7a51021129672193af1bbd124610d8c8888f339c40108c4a88cf17ac69f4443885210e2217c73d1b45102e39e874118c50ff65f888cd19f10fde1fb80b3016a2f8a1fbc961167d0fd61a683551aa50fbe2f58d91186a34fc0108e5087db1b9c4e341178ade2682073c35b0f3902ee01580ba81ab039c08b80d4878f1244afe43b188ca26ea1cac48727cd0d2e3679332867320041f64331908a31ca18bc3fd17c90c1600483ee85eb0b2c1984065822e0192179c6751e150b2636e879480731b0401c42c388320c5a15dc5e71f450a1e0868286855b11a43ec42ab8cd61622149c83f1c790a3623a84791b19094607888128193094441f80c91b4109466b880c981920944422883f02ce328423a828d0ade205433393af0cee38f46fb8dcd0c76064c1d387690fa2177c2e9428d99424ebc23a8a0304e737dc4d88e5084a3211412887ac84cf04440194253919a34a2128ce0304a2120431d826703c2197c45296290dae094c31d93af0902199c6eb8db103260e9c00e87690fa2177c3124253a75e05f464f825284cf4ebc3338267193e375c60e8815275a1c346d842678c764ebc24082538ed2064c6eb4251819231fa09ccec7097d032642281390192059a109c83f1ce5032609c80c9040b20fc6d040c984a2040c0db818b08b2085409c8475107e26b41978c451c7a37dc3e8863f01921c3c7638dcc827304e46b841578c76055a09cc13904a21eb209cc7ad0206116410a89ad065e06dc4c48e030b9e174431d8139040a195cb2188e0840b11642168705036e0cbc2e78c9f040a45f209cc213039a1b64367855d029e052c6ff81391d2627941548311217909461b2828c847723344a08d0a8427205464f42058fa2262407281b70316173c50585eb24c6053c18892788193407c6228df71a9e107438440bf8932032405f812b0881055e05b8156839b1efc40841a782de36aa0d0c5ef1f0e063e31d887510ee23ac4a585350c1e1a0a0b3c83f106e39ca0a8c681108a042e46e823281ff354c39e8d5881cf039c6b7835b19f5039e1aa834d1a4903561ae895906ae3412063c2c908fd025e01f8932803b19d4502955c80130074004934900910216001898508a902067078bfa80a7097c2539629116e1a6a00ec01d00122d9200ec009003a01265e2883317990076340834b06ea012404b801d001208ac48b848d0cea4d843b68827097e1f6c3ef83750746097c472859510221b4422140498cea00741a5837507461a040f0821719ae01242b786590f4e044468189f700a658a445283b30bba1d443dc86fb2b5209cca6582bd02ce07fa029c0d502a1012606a801d06960dd41d1821719ae1a0407f8675001222c44d089830cbe22942ee9633004500761a583750d02020404b84a50d020d2c08580ff01020dd404b80490cea0e8c115871d0426069c029856f0bea174c1478d2f2c4a3a5c318801d13de094404282bc80a702041a58681045619d410981a106ea1c7408580ff012e01241d180090306) (q (ReplayFast.packedGroup 6 0x29423f813b07fe0d1c6b8410183ce001429c87470c76004cb14874b114a1b5c0f08a5f1c1606543b48471090211f46b88dd7059618243ba8050800b079c3408539000a08b2073cd210042239a002c013000a039c0808bd70c7607ec33185e70d06251c4a48889124a068446683870a0507ee62e802126923192080c1011925039e00980050c76199c24885e7032a18343418769129210fc21a847d111222e40fd8c1517de039c5a3825b17c107ee31d88cd03f63bfc270460d8026001424881950bce199c31d8769086a12042dd934917fd16ee31d8683129222243068eff119a138640a8d3e8923004c0028491094b351461d80212692365a248c6670c7630e46a1957f0b29001631d8005192a198c2f38683128e25244448925092220545eb8387191d12462f3863b0cc61a0c4a48889092104065ea85e70cc618ec34185b3128e25246368889124a205427040058d02129420b863b0cce04042f381950d061da44a38949086a120423e930d1112250c07280050b76205460a8fd71bc516ee60a85b31b51001621185bb000a08aa080c63b0201183e386821c8203199c61d81011bd2087423e8193112a1da44448a87102a2412080cc3b0d0212942118dc50b660404543453983ce004c29c86408c1b18ec3418949111216cc4668d128a73244c0ca85e70c7614e43b44605911231144a08dcc8a731204120d3491429079e0f3853901d6004c30285f5192e18ec3418947261a004c64b80e107d24eb42408dfb048202da29cc1e7002618142fa85388c0b16943ac41e7802617d464b81e7095a18ec29c86831292222462688cd042514e631d853901c1079e00981a30bea079a0fcc16d03f117d62f384ac83cf325c25680e10c7606543418769128e252421a8481090a11f49868889128603946fd8c4d016e079c00280488bdf12042f745cf832e065463845bb9aba25045ff45a584421a5a064cfa7019116762f3863b0b2b3e9c466459192922494444894712820e1c6e04539832a12143b443339136266c5d340d581aa0cca298c425196514ae70a8f8e8a07205462d44e197aa0e1c64644df86b6349a265c73901420b544cc81b681a3003400580d1018d12c603c83750852573a0cfc19f084656421dfc19f0846553a1b8c197032a2d3a1a2d62903c234d43988138859b06c428a83930846096c7a84105820a0dc413b834484b70dec1d1419f849e1ffc4cb82cd09260e4c0f18bf704ba096c11c819f10560efc0db44a5896a0de4115438783b215ac77f81ef02de0e1a248cbd7128231ba233c6ff0e710ff662689411ba50fbe4eb818487671e7c67943878b1e10ec47e43258a56163a149c539081a263414288e484a7396c6eb401b8526380a009c0130036094c139d3491c85094e00d80fd906638f200dc01b00264d24075401b8026006c10b9349043600240f1863b0092068c12980fd189a24ac2848e5481fb199441980fd0241094e50286570a4a4d140a983b2831f18ec2338b788037004c9a4801a80cb10a4137401b80361a04032823082571a049aa827280cb004c0c7801b00121a040d1895106de09bc21480650456197c09542419f162542109cd571066353a0d1c5950b49063e00d804882af317c3a18ca282572294b1486d7031e581a00dc0130d02006c09581570cee125c695882706621dbc3ba827c82af006c07541398cbe58a40a982508257006cabe4123919a353a075c6810f5a320410940c984a6307a00dc2210026006c0649349194d032640c80e08037004c00d81212692313200dc12300260dcc06483ef0036199c00980eb269212c207ecd4f02ae3942075d3af0649006e00983ef0cce18ec00d80fd034603ac9d68139102a4c3449585ba81fb199c7be8887261a4eb46fd86770b8e140c6f140eb8c76374c6d486770b8e064c23e80eb1b81006e165848906e612ac20b93af0826001407e812b00360c0c1b08241070d0fbe24483730956105c31d883307de37dc7c58cea87df32c40c98895112e222444189411b9a205472885eb1c95032606493490b490c961d18cf283f725044668d14834737ec09c8da8834325044668c548247004c9a48805105e1692090c833188903264198e708027004c6c481210cee0324009863b0342189c2e3865f024600241f783f717fe132c6c841238026032409081a10c4e197c33b85c7275e068c1f78123043631a2091c63b0cce048c34141a3827218120d0c0131429048e4a38949261a22249d683fc8243004c05bcda110663692009c0130c6e02dc9a288130dae280c0908009024607840c7c1110eb5048e31d863f1859048600980c90c7618fc1108c2c816f0484009c0c903f6068c004849100262ed42da86270cbe34e4163834d094a30b4b1782ad11161cdc46983c7102207343d283b11b75004e06481a3001212449d78677275202dc26f85c70c4e197c06f85910026138424683ef078e1db41a680b50cee209c6228bd70e8206840c78c250246049c072807917c206dc38b85cf064a453a009c34d016a0b1c01088cd08d20ab444687371176204417287a5119a22244a4888b11a6223448a8877016a0fbc7c386830996183c6f085310762004a2c8c6270cbe19dc2e3800908cf119c69f8bef0a1302cc265c16f140207bc307860d111a222c48a89270995137e06481a3092202dc9d780090aa2) (ReplayFast.packedGroup 6 0x1d4425f855d2c750c1e5b385fd10e2481a11fc40d1c2208fc7328e371b92366c64d847506a608543f98c3e847f11dc7368e651b92366c1a98435027507ae18583070dbe11243f741e7879211fa082c4690b59040e081958480cf3994082821b0ab204140338e0115c608541fe41059a92326c0f3823f03d604141108df11962225444488151c9a100c61f4105820a39b211fc1e703d608fc1b98412847f079c0f58423047e088440a8413187e366c7268349058e1d9421e8887080508fe0f381051b3e088462180210ab238ea0f5c34f03cd04166a481eb03ce04141d986770d6e088411f9349078e20441e98bdd070e38da1e9c37b08850ece0f384ff03ce04140f5848d0cf657f411f88270eda20445a1875a83cf019c708410583d60e4c082842304424ebc12d81e7096a0b341b98dcb052e563c00b800b1c5904162ac80671c02019c1698105183107ae2ac806703d60d3c69141eb80ce07ac1e983b3069e31f47008dd50c92008423e81930e1e2db46b643b380ce0eca1e9c34f1b590ece1a78e01020b00846b68105199d07ae03381eb07662034b1488a50dae1d6cb14872f114a1b5c32f81e10cf6208c00e8e148767019c0f582d38cbe09f20f5c34f183103d607a934503d64e2209fc2d30e921d3c09f84bf0f7615fa169c65b102e278421887bf0eea0b4a149d5fb284109f640993450dae08f2033c55900ce38da0b5c74f086104062f28fd681cf23bc30883e280cf399478e80671a92326c10a8c3f00424d246cd40679e3a399424d852901ce2e1403384770cf64d246a48dc91be2366c1ac83d302d630fc07296290d4a04e2073cf1d0926126c33d83b3047a209c34e869f04fa30fa033cf1d0936080403380e70202399424b845f187e19dc695865f04cf03d44134101883e0e8429482671a8e3664080829284cf0e8422f8c3f074a078432f88a504ce0ffa149c1db1bee1ec414940e781ce3c7222fc4771a9239641ac886f07d1039e9a48f1d1b36107c23b8d4901ce10d6477930d07d24ebc72c440f9686101a149cd991a8e371c1498dee881b206457143ffac52581c45243fd9832348c0108a4087a70d6438443b395c64d247328d49070f00846cd4333866626da1afc38912ed0c263ea88bc852711d420c83890d56039a042d5cd2c2e1b5c32887fd044e12241b582cb1db202141b08011044a0ef447281a5081a0a4c13d839f001e19f44e742f5abce0c22155c7510da2205a0e6c2cb091e24820d0ce87055222120c0c1e10229052617a89350219010e064801b019230b40d085e70026032407e823b02920aac021867f0c9e18dc19784b90dfe1a046ef8b431c2a1fb40cb8797030220446dd875b0f3e337a021c67f0b8e073471980431b760c8e33185b283f3179c0ca81f8855755dc0a4c01301fa08ec10d80c9185a38cc0a493490bce32240ca863f030236ec40a86630556105c25a837b19bd0aae644863f055611f43b441818472377a0a4c013019238cc07e823b043632240ca85e7185a18fc246868104b60c8c6dd88150826108c2fe837906e60b340a4840f07e2481c84f958f038a005c005818123590c8e0ca851903f2105c6c4837309690aae63a8d610bde377211dc0c90b6908e620d81f983f225020e6c7ff132e12e4211832f0e661f8411c80f1039a1b6c5b440fd819203f472141e78cae1f0453f40fd819203f20d0c0131c66032634080c90936059c0d081e706ca0cc20f3c013019220fc72e883f0c760aac65041a1819220fc31d81a103ce179c331883f09361a041988c45102a39447d38f0283cf179c3318c450b6637320d0c013019220fc72e413b883e11742504101a61e039e22f847511e503260028101019204ec1b280ea81930404009813b0342079c41980c9183a18ec07386630bce1a0c4a389491112249411d88cd070e205468f40c98c7617d4b1a80c883cf0684080863b0026306c7048d250cc6179c2ca41a1827604040028013183a18ec075815b0cae381470586630d06251c4a48889124a0e1c703418f90520f4a09dc8450203001410b81e700260014080813b0436068419787d10cfe171c071848b0c761294543818f0cc61a0c4a38b990b3a24b40c5835f186907ee496832283cf004c00281010276086c0d0867f0b8e3114abf81e70cc6063c23485ba83cf18ec5df85091c8d068610d832f0fa219fc2e3863b0d020c1433185e70d06251c49681a1186a0d7c0cb8c1510da2f820d0c949124a22244a38591070e1e7c670413b802617d409d863b095a084c09086630b2904ee00981010bea001431d821b060a198c09d88330d062524444863b0d020ecc1fe413b8bea086c18286630c761a0c4a38949111224940908941070e373440a8e50824304846264101800a085c002863b0026040441c81a10276198c2f38683129222242a888cd1895068641c863b0d02086c35786630bce1a0c4a48889043618ec3408c4b128237443cf8a0c8203001400981010276198c2f3863b0aa21654622413b84361de2080c6810026001410d86af0bce198c31d8683129222243408005043618ec30289170f3e27f2002c1e7000a14e43a38c7f03ce001429c87472c52229436b873703c21ffc31d80130cce04043ad87310e5a382c2f381950d061da44a3894908e21204986892d11d6209422d89430fa203942e586130a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x312064c215018b0e8400286810642004c11984950b1a034c08380c50881014e350869d0fe100362ed909e800b001406685bd01420034064848102a2014c0d181950bce16f407a87d108a2181c3b440f58826108c1c98487104e0a5c25b84b30c52145407a4053902a014c07e865b273e097c3a482510256088416683f10e060a5a095c65b273e1d24128881304be20543fe848708260e4c340812b06fe1c7413f839505a60fc4aca82d50b6211fc00a943a80a7205420984ff0086014c1a24151800a028400680cd02a2068c11d85bd0192059c32a8559091a1ffc11d86810e3a19ec28f95fd0ee61db4207882682cf12342408a130a6e1f720a8c00d000a16f40d880a1019a032424083e91132230c0ca85e70d0220542fe815101fa1fac140922102ce15640244167858e1204077834d28420c748fe881b095237ec1ee920682a313fc3a380428193244c06484ff01c103260648c8881eb0f3400082ef0522098a066c845019a097c00d40cd908a03ac0068681045a0014050800d03c2197c00488a52c521efc3dd80cd092634d4aca873108fe18241e480f4819b16f440a88a503fa06c40a78481019a006e064801a819b11bc0668165079616f434085fd150e198c0ca864302a244848f8849f05ba349a0a8c681150e17f48fe4009994220fc63f4005801a0544004852909360012004c15100121904719865b0c2d04ae1408049273e0b1c1a681f1024100260bc8167001103c62f5892b10663942004c151014200340044099869a5082004c19f0012004c240866701e222c4077812b069a15541f5809881e3004c340822b0cba1c740cf80090902199c3fe817d050201249a288a5058e0d345d480ef0e9203c444c930d1186251ca10831d0ec609a433a851f0aaa154c6728d03147e150c1ca868303fe264422283c907963144b1d419f802619dc35b80090902199c48b85512c222ea407782c7069a21aa0bcc151001a244c009865b0c4e03820a8c0a1001a054472e883f1c1505460b38681045e05440048d4f194203ac34083310cbe58a40cf8179135d067e34083312c52197c0048d4f01d62e840bcc17900361d241d2825082a31a041988815107e31fc0a881678ab2004a0a8ce070c722e8c64f851a81430034050849b02a200146c44151942a13fc05b40a1840a35c2006c167001a028410d8d708143003405080b702a203246c441518cfe1adc50a40a1801a059c0508d6f0d0208cc1b28d72814335d44198d6e801b028410d800c827b20e46e8400d801a059c6d840ad8f420e7a050c00d172e02b4050867f001a059c34080431b621adc6e888911b9902b60b3800d042e36c2050c00d00af374c4198dcc801b04f4006821504361a0402189950661003609e8151042e003433f80430d6e245a006c151042e003409e867f0ffe078c02180a1015a067c1df816500ae1e9435b83050576394a056c0ad042e010c33f86b7060a179c331800903c62624071832f0ee61f443f68339142637e412b819703f621fa12bcdf91ca6065c0b781cf096233c2056c217008619fc35b8c4a8143054400682170d0222443cf8cea80af16844d4400d827a054433f80e3065e1db4006842308520bd400986b71419003609e80e30eda0cbc0a882170cfe1264255837f001a0bd400986b7122e04f40a8849909560dfc19780e30eda085c00682f50026078c3ff80ad065a19fc35b83490ec6154402b8c4b2c62223443b80b11f0e15541f240578aa20b1c5098d9d0d021fd4448846b188a37dc18382ad016205bc23d8887111a222c403873b0a1e22fc45d892707220e3ca10831f05ca165c07480ed04d6015a006c0e30eda1ffc0f18393072a08f450d80a105aa095c0db800d079e1f0c414432d8aaa3392183d6310c6634fa17ac6ff0932078c265415182a204f2085c10b066104f609e80eb042e048212cc7d5173504f612c82f5043604f407e42f58d02086c38942d38c621482140c25f0425096607e82591066068c12f939f1a9e1cdc02480d1869a034212cc1a304be4e7c39b804904260fd406841f18e6e0ab20b3c167107a26540ba418f907631120bac04306ca03f209ec99501d5034616382ac819711dc12c407f809e1352019c5590065019e0ac93e2806701fc10d8ce90066019c03f8ae3102a3b1c1278215019612640ad80e3020608f44d6880f0a8a06cc1cb818e80ff00cc03f806719d20de4127842909563eec77a84490f764c9c472813d1d76574203fc07f19d1032e7638377049e4d14408832d0896186431087bb17ee4d8441386ff003d01fe033803303e208b41bb824f019611fc0689629114a05d4204874b12ca03c4373807f050257420f8c03300ce07c457182d30459099e310862904ce26f211fc1b30f9100ce1a7803283d7002c0bf403380662b8caf08066817f356c17a40339c22372411f842d083e019c01983071e3a326c0ad865700ce060c18c822d0cfe0cbc07186ff070e02fc3ed88e51022053c0f543878bfa47545ca8870860f565c019c2151936019c10a823f085a0c1c78e9629114a1d2c019841f074a19ec3b98387104619ac3e883a71be10ece3a887bd1da90e1e6c98e5706a606c45b38de51b263d6c1614307ac52019c11f8215019611fc47893571306197c216841f1e3a2294b19802300ce08541c38b670bfa1ab418343878cea) (ReplayFast.packedGroup 6 0x39ca05bce17105a386a054ce711cee20d470c40a586ba0d5c6a7402f800a00ba050c2591799021e0028bc280af00140438b868087001404340138166390a003c0d707ce1d540ee4005800a004c0038dcd107e36c2002c0070009007633a82450eee0322002c01d000a004c637804300ad001600980572692029400e8013000a0284054825f060a36ec31d85e70a3502a605280130142216c44a888900ae007405496310e8e3032054c0131a2902960098005172d007609e801380261a0400e80f080931bf4208401d8026012409080a500260124090801d034603f432d88130f4a097c1098463273e02a41b7826f0746105c0c48389043a225446883b502ca150c23f40a980262542024c01d0026068c07e865b10261e947be888b12a2234c1b783b10746062200ec013034603f40028049016e0344090801d014b085c070401d8026068c002804901fa034409081e104be084c1a682c708c6196c409939f0e9e1cdc1d0820103b6216c077848101d2225444c88b910ee230c17382eb01520c7411a80a50de2254423f80ed05b209c43b3818907160e3424384270282090c00e8055282903b600980050092068c12f8213069a21942aa8e2a81a3004c9cf825f0e6e0344109400988320022075cf4706f903a642d80ef09020a4a04cd30903e5006e03681ae8027004c340833100360d94002823280371a0400980050461004e009801b0087128c0ba401ba692004c10b816b000a245c0718763142a006c07d80430aa203ac182404388f60e2423281d92c6202c4163834d110e223430588bf117618543fc87fb01320c7c17280e501d203b411b826b036e090c0c581688037004c10b816b000a4ebc3bc85e70645004e0098747000a55da009c9130026001418285e70476199c2d9816b16c205947e980fb10da2832009c9130aa20904002891710b603bc24088991186387404c400988ba39ba002c0050012001c009813d00ae088402186b70cee3712009c00902f2004c0d180fd0442196c12d8121102606242328f7d02da1e941c4841b146d004e004801b02ce189c32d801282cf00240bc821b04b608840b3817d0c1e060a00dc009091a088400d819f02d619dc07d8f7d104e221c3e888d70d2216a20bcc951141a00241108178833f068c9d7801a831337ec4198df6830700146f4417d800a30ea0b3c0051929006e00285e1000a3982004c559003500163408009000a059c078812106e6122431f84ab0436105c00380e103f2015a0b3d349000b00240b3800502fa048402b863f031220cc0c18da4831305f40048121000a015c0b3863f1b42060e28c821b01c105f6004816702f2059c002800902d6285409e863f0a3216a209ec13d1b9905e627f804281d703ec0b5863f01d5059e0048167107e307400286630bce16cc6d84167908a00240b38c450c7e001400d8da11b9a097c23a901f0f9903ae2f380ea82cf001400486631b5e306c2f385b282c3050c0d341398272386a0a1c16d02e2305a075c19704710026110868101e203ac0028143114a197c2de868106ca09f4004801b03621c1421685e7032a11bc2d792068287088442240eba6920884075413f9a561dbc30f40bfabd602fa09cc5bd04a504de41c93a081ff191477340f586ba255a078c0eb15c5028e23b80a281a707940e6400587420012056c1610159033e38f818280a3078402840c786da208a008c801002103160628cc705c23fba062d25705f64a62060d269259a55c490940bb9c0e12f46ff40ab8e7e391200ec51f0039028e24284811ae901de9bf8362804b03fc69e4007800e00944be801a800f009406283a1000a1a042448ed9000e08ec4b78042800f0b2c2448ed906d60194003822b019e11541dc4025804a08ec01283a1000a03f403b8393092e099c6558139008501de01280fd00260e84002804302722034295402581ea196c40987bb273e1d241288167018203141d080050d0200940758231045a02ac09f87750146050c09b860912f2031c0d88076804b196c40987a507420014078939f102a1ff40608529018a1a04244837300ca12a4115871d01a6582c2aa87210c06024417680250b4a02ecac8816502a20aec66a40bb8362023c903921d2426427c27d80ba804b03041d0800506e601942548681018a08ac9cf855501221c74244865b102603c43a48251027e01240bc817d018a0384012818b088a1da205dc1e9213e07148d681f70786532405d417d850a1f949c441798a861ff423f83c3064e116c168832900ee031a078c815150e04fc07840c18742001434080c10662019450640c18ab21a0406283a1000a08c41158489018212aa0b5cc451072312a07dcdf7107237e2060d39f114a150c0f340a385a203ec29180c10145059e34e869f02d5054674381a105520a9412340078596001a05dd09f22ca02ec890410b80de0222062c0c5042e1a0410a810b01d503161d080052692068c02183a1000a130c0f187fd0cb6204c06285bd102a083c535412b9a1e04ac3c0878525d904ae97a878b25dd041e12a8f49196d033696a85c524250316062821b019a004c34b8042819b03140668779094612b2066c0cd01eb0e840029349034503361d080050cf2078c066865b0ffa147c5a986350eee1dc42ba84310e9e007a066c3a102260012064c1890ba9031606480430ab2)) (q (ReplayFast.packedGroup 6 0x8940cf41378242089c0cf4113843e067a083ccad0761040e73994d11bed03f6653882d194903d609b816481e7194401940e38abe00ca040c7fd0455008e0d380230102083407140bf978a02fc5d140e38d160912040c211004501e60b081431809008e0718022807337340b6820480531e243c191008047069c2ad8081035200a422b844f0aae19e40f18103043e082c344868b0aa6188c17985270a4a110401189f500724dbc0278f9901361c0c37d82bd276203ca01cc9f50b6e15344b2804d05d21c0c62840238102082c33c85530a4e11040d4802908ae069c34581e30d120bcc39185250432087c081855b0abe113c2ab84d10152204c9a28023276232f43ad82f906961c0c257810716ba105c03c803901fa03d40f98dfe8073044c01c81fc822717b40898e2f177630d4059822e8213193447d4103810200a408181a70abe19e410f820b0d160e142a986231e7e149c2928f148207069c2ad87210abe024401482cb043e1a2c1c18cd903f633444c08b6481eb37646118dfd1c4211cc06c40bf906a2f32040c1a701c60864ac2810901ca040c261821f0052115c227855703c61a242ad854b0d1623ec2ec895b01ea0b3c05f8813268a008c0da93b105ee1b8c37d96330742020407e8151055201041298039822600e44c0849d168e168c5dd41138bda39445dd83551b2102060898080817f069c10f80be822707ec020811303fb4a5c17e928a8227044c0de91cb09e2471a089d1fb09e247fa07ec1fd266e35a45ce8835175d03d616a873101e74d140544029834e19e4014862d0c62154c345820b17f500e67018039174500a60d3821f005202fe07180a88053069c33c86510052044c1a385530c46149434585d30e06008a040cbad1c3e30946ff80f51c4d00e660e87351c0d00a60d3823b04860b5c0f18b59132e0e8410f865108b6155c33c85bd0d16156cae68815268a3b1c05f953f077a0f04472874b0dc600e42a986232b0a149c312808101e61ea401480fd04aa091c95592a5257a499412b917e848f096495791d3048e4a8212cc4f12786241c9b4891f22d248a414c924484ab4acc12c92a881fb095407e8259231a49ac97087830636368212cc25922d625a48c2425980c6139c483890f26d222d448f922b2a3e496207ed19525ba03f403185fa84ab072412a91eb22be477c8e091e504af13ac14c42558392142c27884f723b500e610585d90f5200e4129c253038607248d491ab234a25a48d7425384a6479c8f191b712d24772129c1bb2426486490e91f109da56c201cc25323aa4acc92092b725524a8c3c184ed0071094e12991b523a2474c4b491d684a706f49019209241a091e3c1833a8487265c0d384370ca2155c33c868b2b9a4d143df81530eb6032410586a484832e8c20e8b9a8477069c0f1845b0cf208ec12081a70ca2155cb044241834e19e411d865103c600464099345002224ba11dc5f30efa0574ad4423986aa21920bac16f02e9069e02181a6846700cc0ed41a7834e021a118c82d178908be89a913309ee44ba116c83b1c8108ae3ff80a8844320d4626421d83e6389a10dd26b24e217148fa42138d664ac2107c5bf0b82488a104c6dd2ae5081e650883b194908166e68171186507fe2b7857703090556ae687b90ade19bc32893450ffa18d40aa87e50ef907f65d58d7b06a237f20fdc8ed03f64a2c27e928c83f713cc27a92968273094c09c8e0c83f320ec71441f3906a38aa0f8c8351b49039e3368485156a081a004c1930012039c16141ed9a9e355c4168d5483cf049c98381ec80af0dbc1bd8057038b0dbc0e2821f18d107161b781f106f6079c0f98375069208942ab8c01038a2e346c588cd111a156c43b8f871afd079e0f9837b06de0d2401381e7171e155c2ad8d81004e363405a8225180616247c341e78aae0dd4b0b95cd0dae1d6c29281f306f60dbc1a481f90952089406f855b0d16079c0fd8bf31aee2334443888d261a21dc79d8127037e070489e41fb890a01ec093887310ea4c344448f3b07d207ec4668bfe83f72fd46c28469099e07b46c181bd1dca28120fcd6172b9a1b5c3ad85250e5a2e043368485044a2cfc4668887261a08241f480e52c4a2efa0f9c37506de341a0f8c37506de341c112836f06f62e2c1b783490ab62ffc6be80b10f8a26920f3c3f701622fd20e2cb8d180202c468441b9837246c490581c5214106e60f391d90372435a0f3c1bf03764252006c1e7001a072c0e4908683cf426c90381c7234d02ae6508ca50e7a3222012c02503ce1d0405541e788f238fa0f2cbe90e7e30ba0c4c40b18b21cfc645415782ae321a0becbed0b0e30aa0b5c8ab2c2e05f40b58741031107760ca819718f1076e0178086813302cc3248098839b0d5427141a78066086c198414d829a16020d1c50d008a135a0d0c29f02150016002831880670014019419f800a1bca0c7c005069d06260028bc083070014735417d800a2ec20bcc0050be105d60028dbe82d700145ba4169800a35220b3c005181105960028e64828310740c9847706a203bc43c413d8662587405441219b62374441d8dcc81fb4b3405e925481f74d2405440f1831e312a076c557108d007e4008803003d03a624b893a814b029426f8e1681c31504af540d7800a3892068c00519d102de48d8ca4815302a405b883b1062) (q (ReplayFast.packedGroup 6 0x24c1499233214a00b491780d7010e00c49be85bd029615f42c19239079225945da80330ec100be0ac80470d6a006404e83bb052252da016c02b246a024c852829324661b4c016820f04ad00b60158505246900ae0d1812d005a2574015802e805b068c0168093214a0a4c91981df025a33fc35e853f246d00b637492308057024c85282932466077c264802d005606848d9402f90ba068c0968093214a0a4c91981df005e489c2648093214a0a4c91981c7039646cc916815900ce4e1cb0182150ac2076a017c093214a0a4c91981df0992016c0e3856d236605649c38561005d04b604990a5052648cc0ef8707025a145a130c11922cd068e383809305264294919851703bd04b604990a5052648cc0d1812d04af071c8d941a3a4721afc9188093214a0a4c91981df00ba1ba41528cfe834351dc891414b82f224dc130409383460a4c91985132462068491681c92366052c12b85bf0b82024c91d91ef283a26ca12bc2932466068c28992350a0e48bc91886e9276a068c289923524621ba412b895483430aec8d99231055a024c0d19231052e159c15d91b30082068491380690a2648d43748259121a2574283922f05264ed49194093852648cc2de85c101250aee0d18513246a48c43748507245e0a4ca919232855b068c283922f2462144c91a82932466098c15691b30b0a23dc47f893902f10ab60d1923104c60f5c14b85670a2648d437480410342489c03482a9a8f6096214bc14b034d024e04991ee84c70a4c91985bf0b820aa491d41a380860a4c9199231047248d4115922f10b2068c32a853b026a207c7bf8565052e098c10142978cde2ef2131c293246648c4115922f008a0a5c149826324650aa61fd91ee82cf07dc0b342a5a816255212bd3c104ad0a662f98042852f21a48f742938d16010a148c3f30775084e35682132552171495d42138b82084a144ccf3106233c2140c46106ba301a13fc46726c109f6472899c84e301140a1426f808a134c099c64d026509ae92a924f04564922134d285251a08ac94b4267a50608e494040cd819a4b02131c5c12461098627484c084b713a49e2417989d205e212cc4e909c9095e27493c281af13e406b425589f6035a129c4f701ad09462f480d6848f178c06b424389ea035a11dc4f301ad08e627880d6846713bc06b422f89da035a115c4eb01ad089e26e80d683f7136c06b41df89fa035a0dfc1fb037d04de375813682d71cdc0b54175885205d20a3c14703bd07e632b81f8800f038c00340d181a20942108c261042108762e8857a83471b4c0d14211ab9a08ca107c04f09aa08362ab8042803f007c2034209883e107466042058da601fa0f5c01703d5050619080270ef104ee2f680d680f7385c03d813b1b4205940a0855f178904ee9a4807b8152385c09d8165102a394403d85ed041904ee70b8dcd027639cc9a48da100122604102413b827608160718bc48277373423e8e1719624c34477813b083a0d7c72e81650cde19b41d387d1014a045c10485d280f7059420e8193102a39442d58c4504462f141028e7301ce01ec106c55b01ad08161028164841310740b281930bbe17dc06b807b01ce39cc102c7c702823682101d3450ef107ee107921d0b8a4bca043c5630ac2021a0dfd21b25ba170c9734029805206fc3bf8cd321f604648a841bfa1fa467408c9152805300a43c18789234204648aa418980f6035a0abc18902ad00360fd81bf001907f620f8b9683f700344e181bd038242320fcc7b9146500ce113803283e731fc41a8ca683ab20d46e941c59ca205bc62241bf8376070c0df90908307373420f8e1681e750dc10484d481a303cc32881da800300049b794630a762ef2021c043010e00cc068833081eb10e4a9940d181ea12340c180d10d32063a0c1c043029e021a07ac043010e00cc07a8182836b0f140da912505be452a0dac2dd05c249420d4c94102da07520a8c15101ad069e0218086833f12f406b419986aa0a220bac375049e3eea0b3c67d185105862b78f96818f58a445286d7086e124c32886730eb6054c40680c71046173470a410188c20402082c709087e041206bc1611c56035c0cf8dfe81af389c06b855701ae089461281611c56059c0ba8e29043e320c33696172b9a1b5c70f86490e2235f424480851a621d6c1ec872d0e6203941a181c519b105d60b0882d1c55059e5d6822701ad058606b81612abe058424c80d702ce10dc71441679076389a0b0c161184a059c71341619906035c111822502c237fa0b3c1751c3e320c06b81a7175a05840598dff004e38a475b888d10ee06640b341a781ae089c6ff81f9190611dc24d81751c3e035c0d38d31044610dc06d8c251c4e125c3248d7d06a6142c3e680d91b66205471141a79c4e035c0d381751c3e00840b341758aae035a0b3d3491af905860b08bac8203065c20e8100800b00140ba8166834f088c612416182c2035c713821d0e5607e20cfc819043905860b08d7d01ae389c10e87c703f105866ed80d7028208720a1c4d5176e134a09bd4412ae1044e324892511123bfc0b785e50ad610ec19288e2816f37440cf8dcd0242044c05b8137172e050c606882d1ba61234339846d1b823bfc4468877110e4c349a48d5d090203bc1aa88cf047234ec101889d1b660b140c593af0bee18bc2ea41438242) (ReplayFast.packedGroup 6 0x201c5e581892182061c1fc89ff28ca374401f837d17b6011c1d780170a92194c8e180dd0b3606120c3c2bb11aa44b2023c3a10da61b4493a927d075e470c02382bb1f09011e7df86d50da61b3c4ff94650cfa011c5ed81870a92567406e42c38d9e1b44021957301524d242af8288831f3eec0c742bd8752024a15dc52d05c634e2152d287251e08ac94c42a1a14e08cc91f411d85420474156868b05490ab634590c6823b55cc08e868b21ea3ebc04f42a18d1641fc8c282332319059611f8164852314549de427f9bf2375c41d8df684db381c729883b1ca108fe11f90e5045643ba11fc23b01ae4b220b2d2d325c608cc87c40dda4ea49dc115927880771a2c97b402d808600ec01682b70da61b3c3689573047e03749648165258908feab990e521c205963c694fc81bb1c5c36786d3007608ec06e868b259d037638b823b0da21b3c369802d007655cc3458fb3013f1e34738403b85261c5c01d80d704660a84935802d0daa493436782b7047e0d9c44f894f10864b84451896705be1b4497186bb0f1a201c3a286930a9e254c8c6403b805a0a8415b86d50da61b3c36887170d3a1a8435d803b215242e487790eb007a0d9c44f88a7129e25ac9b6829321ce160c2638529005e15a415d90ed0a9e41f4188826d12120f5c37a90f10fda1c8c2a693491b2100ee15082b70e2e08ac01d827f052642ea01dc03b005a0adc36a86cf0e2e227c04f90af21561a2c747897f02ca180c30087810b4e23ec2a490b0813f00b415b86cf0d7600f405e83670496237c16b8661011a43d41d090730086011c2af85570ce2027c06e959d13bd09fe38b82b7005a08ac01d894f0dee24240349451278202bc2de827f0c0217fc338829121063ad4759854b2b390a462a785491d0a3a0cace427f855a41fa01dc02d05420adc36a86cf0da21c5c15e803b052209fc87790bf220604bc19f93eb113e42144a794510a9e441a15ed08f2116422484a8069007a04bc19f889f20ea253ca28854f212d0a46148858b007600b415082b70daa1b3c85490b921d6020c1d782df113e253c4b582bb21da153c83e89090d2a201c3da42bb8f021c9c18986f10ed50a462c5803b005a0a8415b86d50d760a4426388f91206253c4278083214601a437b890928a241dc2a790b085231c5c1158529005e15a414882b70daa1a2c85542918a521c5c0178569045600b415082b70daa1b3c041889f129e1a2c11f90bb05be01a4a288291055b153c87b40af80d202ba016c6d505660adc369871700861a2c01682a9a18e0a96941823325150a5e5e28bcb0e7a20ec7014291a0fe42ec8558ffb21cd0a260188ba317160d4c5e2423f847e43ac11590f484ff494c11990b284d34ebc0544267a75e37da065c45d0195098e70b8d270e82380a130d2d1258e08ec871425784ae098411c824321e9098687581df25bd09663378f3f07bd095e87d92ed04764b92124c24921d643d411590e0849308fc967823b258908fe06b823325bd07960e592d682a7054c9a2417d82fa2fbc3a081e4842b09fc413420f986e05b405ccdc302de303a002c4d10dba1b1c6ad86e12736001405c820f21f642b487f83af100e1a24345881721e604ec6e1420f800a1a2c05c86c71ab600e43c490f5047243aa05cc0050312157c05c41db82762eea0e9c2510312074a0e5c25304564b920e0c0b124e506d6165848f26360fba0d1d293100e4a3a062c0c5047606d20d0c23b0456430a0bcc26904ce08bc129928a82d3123c1658efa829707dc00641198d1604ec08c412d9996106c661411f8512334208cc19f21b9038e071811d0692346c071823b023e442a071c3491a36027408d907d045641ea04ed06d20de08ac8384087810e46148c6822f2329021e043918304a6463a043c22b0472461a02ec05b229a4524115914280b7016c8a0822f228d016e11c8253227d00ce1ad83551a0d00c64c08d7106aa385a017c55f008500b6016823b0456430c36995c720d200bc365824d0a7e32ec1a587190d1a433c4ee85bf01c615a43be8e33187602cc5df402f805a08ec01590cb047608ac86195c720d21b4c53a90cd0dde4ccc38c90cf0dfa16fc85a824900d217ea016d0c501ae4a04369933301ae4a04016824d009e071c8e3402d81ae4a04ae3830b036a4a5453a8169252212ec40d8d568057024c852802b23de0a4c0e092328057024c85282932466071c0e591b3245a00ac018802e8057024c8529231005a48bc0159235052648cc2de85bf24761bec9b39239118e23fc4bd826303621fb43c987b3074208fc10b8400806348c40159235272e489c37b8093214a01741499233005a48bc06b8259120e242c9a18939118e05e491c857d079223c2017c2932466024c8529231005648d49cb92270dee0174016922f0062035c40f8f7f005e448c019852d246e1b3c02d808726fa16f412c890f10be15b2043d231005648d49cb92270dee024c852805d052648cc016922f01ae0f5c13183fb04b248ec483890b268624e447488c702f21f5c91c857d0f26528202dc093214a1bdc0ac805d0232459c105891d26ae16f41eb82a880673dfc40f8093214a00bc891815900b606b4019820b04c1016e918802b246a4e5c91386f70126429402e802d245e00c4149923301ae0f5c13183fb04b248ec483890b268623a4a1c825a8067)))) (q (q (ReplayFast.packedGroup 6 0x5243be86fb0fd20ba40fc824d2ae50526021866f28123e7c1808ed5197a1e6204cc0430cde026400695a9030904b619081b10fd6084a07dc0430cde03dc38d81170ba503de02181350ab6034a050c0a106e2483a079c3690581034e02184d90d1a03ca008c0fb0022034c0a44011808603ec069848f03c20b2c1b08121043204b40088f9f018601c44da82ff01ed0046021822301f6048406981e10596123c262821900221a341d98265059652f40a740118086194c0f08010825b010c07d848f0596194c0f0812d118a05ec008412d808603ec111812101a61ff40f082cb091e13140a581b507660994096814f850e09f2096c0430446052c090812c8297010c07d8223024210cc20882cb091e194c0a58b0d0f45052e0218f9f027f1a2c0a540fb824203ea09ac51702a104b610c94bc82570b2cada932c82534acc95c8059256904861128042823b1c84012871881fb0aa407e81a12501044e24b813e81fb0aa40d080d7218902be0ef928c814f03f46504019926a09e400c409f91020ac204cc57707bd020eae6934511ca1e5c4a6404980d2012438c40698e42009499940638a9e008a02bc8351789011e7a994d8808b0094390402b88fa0a2a00dc223003621640158091056e03740e481c3008a16048fc822b23f501168e3822b2389006e11186530ce2006c128869713e61b1c0bc401b8446006c0bc80452b7500ae111885925064a2c02382d701220adc15182af24f2497401586f700d200f436693bf113e253c9e094ed2912139c8fe83d70b7a537a00dd29722ea088c3388fcd03c205e494581350d8e1ba4031801b0b02167c10c91fd1f861524a6c80910d2e15c4095806f032a0c54633401b808a135436e929d26de00ac36391c904de09c42b986970432022c00d806f010647f492e889f032e5562023c0572506219c015803d008e088c46a8f9e808f45d4945806310ce00ac11a82230082550c46a94d9012244cc15b8095008e49e202bc22300ae0104039c55b2b75015e0948f9e808f497403691fd19224a2ca4486f7115a22cc29e890d0322139a01fc5e50c8a05bc2b5866903b2065424282951f261f7428e8895112e1f4c4448925110621440f7858f039e172408986c9006e08cc12d884b0f5d00ee104812c806721f433e81ae805b00b40e581e504724b12016d2cf25da08bc96f40258d9e1b54016803f0e521b3c01286d10daa00b401f8047034e155c36987170d16089406f8077228a453c115914a804b00ec01986d10daa00b401f8047034e155c36788110e2e01cc1a4837500ae05ac012821f02ae19b4046c18909c501ce0d388111f763bd411286b102d605f40c4816d08ca07b440380b1013e079a01dc0330da21b54016803f008e069c2ab86cf102200ec0398ef5044a037c4df81ec80e700ec01986d10daa00b401f8047034e155c36788110da61c5c34f869d0d420d2415a837500ae0dbc0b580250ef6120c0f68073011a085c01180df02fa1f9c058915b10364562046c0e502d6055c3368225038205f2039c21f02ae03bc8c980a7231500ee36886d5005a00fc02381a70d9e1c5c46492e9045600ea019c033007e1b4436a802d008e069c24686d30e2e1a2c0b282b50955011e0a7855f031d00ce01f95fd0a92153c3b1867b26921b443678811005a1b5436987170086155c2af8225043e00cc046804700e5023601686d30d9e1c5c95392ad04561a2c95a40338086087c11287ff1022011c039808d006616e45cb83ab075a494492591bb0456567492b40338086087c04c880b101200cc6d08ca11b9a03bc1d5916c80671c1c0198355015e1e446378bd7191225cc1d680b303e900ce02b8d5d1dea0eac019802a815f0d5407791792312464415a8233210102666d18e711c82312c0cc8ca480e7201c0558bcb1b4639c47208c4b1ba203bc3c68098808f08947dd8175056a1a2c06f8077049202740c4816a807f00b436786d10e2e00fc02195730abe02a49a4804700e60ad41c080af100e386408e81211cfa0e4c20a411d883e3862057c0430da21b4c3458164814f08cc84240738d9e1b4402195730abe155c023829701524d2401f802d0daa1b4c38b869d014e01cc3c680d507f2060a039c99f2692010c015811d26b601cc057411d8056010c33881d10a9e02be08e81a1047e068c3479280814f1b3c36880432ae6157c2ab8047052e02a4338803f005a1b5436987170546059c1eb8493275e074405787790a9e061c049823502420eac15e926125124a4c8bd8581007a52245cc9201116602ac0cd80a6830f1e340c14167808e00fc01686cf0da2010cab9855704fe1c1416d841d04c5011e36886cf0da61c5c02195730152011c15a93490abe010c144868b054902be1ea85810a61011e36986cf0d16092201fc717005a1b5436986cf0da2010cab9855f01524d2401f92a72486011c15a82a324f6499c06a82d713fe1a8c8c08ffb2559011e95390d704664ab201fc717005a1b5436982c3007e00ac91e82b5054100fe36786d1008655cc2ab855f052e02a49a48671005a1b543698717007e0ad414e838105ae062474d90d921a242dc40380bd113e4f04720852d20d60bc40238f0f042a16f405790d2808f43644038dd1075e059c846403f8086155c16186cf0da255cc054855f0ce21c5c040802d0daa1b4c93a927d1f7e) (q (ReplayFast.packedGroup 6 0x1a40ba8a50811f39544168e5280fb19240d44017802e1a5a022c02f0a520114066809d009a3b642558449090e01f40af80fd02c20604047830301c602cc9cc899117aa37dc5fe8193062642620c0c01f1e0e0edc2a9893d0019033604e83750e410276294802f01be1334047d07120d602740e4807f20cd01ce3f581bf019a023c039406d84a2015403692132432258c90e417d805e08a20bdc6c700eb0a6403a4123824638f20bbc01f0c6905c60478501192905ae20f8e02825731fc1a88c68822f486c12992108173045c017812b0b0204d203cc039017220ec03c416583ba379c0c98c92817302e41d08171041d035e84890930472423a062c0c502ca40bc06b900282cb077c12a8ffe818b3aac75382531d3d017e02f829304ad017e02f82930491017e106805f052629d4ae3802f26de0814aa8939b0312031439080690566294406181b9017e013428a40c5818a0c2c0b2405f841a0a4c12b824921ea43ac017939b00d2014c02f80c30b7e080a0a8c16b182102be057815082c3058407e41758df20472057c175047602ba0bad0c5047243220b0c78702bf057c130822b02c105ae0cb819317a5054694b90c704864a2a06ac0d5070205e20a1c14302a1059e90c9213045e4872066c0cd02ce16fc2e0921682cf14bc908416583122de203ac07500a627ca0b1c13b04a239220b0c23321ed057e970826101ae43b20aec35d06a62d320abc14923cd050e0a192b304564a920a1c22f028505567e7824a82a34aac9508253255104de3628136829f393c1ed83dd2441052e8f191dd045e479a0a4c1490456094c8f24149a3be08e48ed4143a54608e495041378f1204da0a0c8351c8504fe5e2883b1795020e03a8082827301d403485d2822f15bc08b413380d21762041c05302c1010e04180428037006c021412d855a010a08cc119008504ae7e18042823f04cc0214117aada010a063c0c7008504560a080428227050c02141098212010a086c155008503b60768042821710dc0214085810a010a07dc72b008503ce3e3804281d3063402140db8dda010a067cf9f0085030e3be8042815b3e6402140a1ab9a010a04cd6170085022606d8042804f009c02140758cde010a029c64d0085014610c8042809b087c021403b8d12010a00fc6870085007632980428033194402140178446010a008c0430ca6078410c82cb044604840038011002e00640eb801d1f3e030c00f848f0732116c31681630a8e010c79a8e9d038e1a2c7f4401f808610ac0d8813e803b010c00c801700220484111821903c25054219804d003e00ec00e401f80860b2c00f801903c2001c202804d0022088c09084330432005ca0a83210a8e084a026c043003e00440908019000e0b2c0f0804d091e0a1420289d70186022434293f5273a0144054404d8086007c00882230242086400c80070596078448086a920b60c9ca5e8303009a04aa00fc12103c2114c3ff844d00a500660218223003204840088007050600ec2158075002e08640f0868b003b0c84096801f04250066021800700ea088c0908011050610ac037821900323e7a00bc0430022001c09082230432194c00b8f9f118a042c00e828300ea10ac00cc68b0031007602180c30aee1a2c12c40178086001c00b800b00ea23c40ff85f307bd005e02180170cde00440038121044608640f080c3003a02249fa832b273a010c00e805312e20e6c18b828510c60614026827d0151022600882cb025605ec067405385960d84054401d85961c0c48080810809005e00880070242078400780170aee05dc0ac801d008619bc38185dc803b240404081b4803352f400640118086001c13d827906d209dc49a812104460b2c10c81e10e0a10b49a48019003a18ac316845b066e0fb42bb815f0af21fc4008401d8086086409083692692001c13b827b0ca600741748813015100760218223085a1c1400e81b10cde0a4c2e9401d803a010a00cc0432692001c13b8121085a1c1413d8279059608642238453015a0c5c02989d710ae0062029c04306d2088c10c8f9f01860e743f4801d802219bc34585d680230c8404c80a0800f010c0088121085a0a4c00e800703c20224029800c8113010c0448293000e00440908219036219bc0748181023d03a605681b102ba174a044c043002204842168293003a001c10c80f3004a022400681b1022602a2044c0430022048400381e100a702a4074801fac02045200ec043003a007c11195b6803f0074288804306d224d411182cb2b760cf40038121092e02a200ec01102421c14021822301f624d400e806d0ab6022a00ec01f17f6007c16580110112014c07d89350aee043400e4103a3be48540de92cc803f0044090842d003d01ce117921880a7125c7c6401f808603ec49a82230242004404480730086088c19082190362084c338865303c22d6c1a080530ee21ddc2a4801e81f7010c1118f5e8113010c11183691ebd001e02180070022088c1498089012e01b404580f78ab6010a044c0430112045c1ef40898086025c1118121085a1c143e38219064206c43f580a101320da40488089025a17e447889a71f3d02663f581b10132483c93f85cf06ba077204cc1b10272040c047835d23ed001e149804304460044090842d0e0a001c3e382190ca604b407b80fb055624d41b482b90132) (ReplayFast.packedGroup 6 0xbc02b9349171608345da80271796191c5e28121168e32643e8802116f200b45cb8941110e235c047886d173601343488b56805b00bc02b8121168e4d245c5820d176a2f140108b79004e2f2c2368c9901221f8c11e842307262efc12e83cf0f4a1f0c0168bba8123007c017805702422d1c9a48b8b041a2ed45e2802116f24ea4013808f049e10a41ba80f50e51023e0178b6480af00bc004cba3005e126c05f802f00ae2eec047849b102a2e5c0488b5701e603ec5c5828900122e6a048c02f011e015c5dd8815041a2ed45e2805906ca2de45a383590e8207f4082405781ee00bc0478057179a02741068bb5033e15f40ce9349171611d424d8289178a020c04485ff275e0e945cd824101b22d1c1b29629018e2d5c3a5800901a22e5a044c02f003e4d2494192cd07021e0c08580890132016496882ff045220841088a19000d015e0178056811f00bc09f408ba6360042042c06900cf019c0034083805e076a03cc21d036d01ce5cb8815177501be0178bc5105a2f2a036c01902a501ae14c808280cf0a6405c406184be034a02dc0530221016600c815a80ab014cb214017802e30ea024c25f0109010641a8272807b05ac6dd4039989605bc729403781e2307201ac0e31bed00b63db80fe804b00bc04880072a9a0adc151802d02ea00947db9614804b00b40038069041a04743538175006a00bc048802505460abc15b954d0522340c74b803704a2086c18a814f1acd00de00b820313a63edc6624035805e0244003954d074600b601782910122001c01282b7009200bc19082510122001c15182af056e55340d8802d2432484c8fe91f123ea07ec01e86cd006a22b49b4812f11be02f490f912105ae150c46a4035805e232c484830d108100b6017832104a2173c01b809301ba4a2c941925d0d9a107c01e8154800300ec09a80c30d964d14016813501861b2c02f94270aee15d40708015003e000467380350d964e1c02080390252048413487048083010464c93d70276023a020c13b04d900d61ea804127c500b609a80c3284e15d40708015003e00042ec8035005a01040338ce71a9a1084054804d084650bc10684d2808303b4067402d806a509c2bb862d0c4a005400f81350002030c01d82c9270e00b4090870b015100b609a86cb00be00e4016804101fa035a020c1350d96017c0e2878d015e12a403c40398072479c92a92f1075e02da01cc78900b200e48f44035826a030c06d402d8f12077c01c80d6802b00b400a823904863a9a016d02f1d5608ec80d4015a02e077c7514007852600541a4802f026a00b40038321173e0e8c4308035029206f408b82390456040a01ac02f026a001c1908b9f002a0d241d18861009a005c016814b02ce06ec0a8814302da10a463581931b4d001e128802f026a00d41488b9f005a052c0b380070376050c2138170800f00bc09a80350522059c016814b173e005411481bb032a050c14f8037084a057cb14809708fe022c07d85431e8602fc003812a806f06540cb8c7102ca0d741b84035802a01340178135006a21842618288806b0134017803b041a04d402889d300260172016c135002a00bca6c802d006a04d42c0825102ce065402894d900d6021c1a4812103ee017408d8bc506e22d440ae835902d22d2a01ac135005e53647a981eb102a00d40548a43045100d600a8135173e00bca6c806f005a09442c08349009a0fc421484ab091a01ca016c0170ef207ac40a8f52802b00bc0c28293026a01b41908061173e0a9c1288135005e5364037814d29e2050c058802d002a55c4060822f24d500b690c822f242500564a78955005e04d4a788143029a02c4a6c8015008200d402d8147005a1af401b86e9289500de09a802f29b201bc960813724d500d6459813529b201ac043806f00aa025401a92c124d600dc11b8191109100d604a88af286222b49b4822f24d2491c11b86c3006a14f49df819b05ae03e418680d4816304d4a6c806b010e01bc02a826b25ba4b3490e926d046a1b3401e893f115a22cc9a19369017a092c16b83a111e215f4263852911aa064402e809510910186017806d06420a4c09a818504a22e7ca7882a70536050c07580b1052221a410581b3010e0f5c03091dd045e478a030c1572582493493588a10dd6018450f4157845e1ba4113924724d20c3ca8d40eb826a4b7492a92cd02ae49b445081bb113e48744a7886929120f5c0d9406d852604d40c2802f29e2050c036804d052203ac058921d0376055a075c1c9029102c6058822f23c606ec90c40b1a42606ec8ee406d852604d40c2814d009a00bca6c8b9f06ea0a6c09084a701d607ac7a9805d102a14c43bc80b100d9061e41a8db102da30720c2c29302f105860f98ca082bf081c63f4013802638f45e280b31889004e0098077017e056c09f8ba2802701dc4c7883502be0224009822082bf08b405980f080fb38f403e8dcc816306540cb837118ae02c45e840fd8476479206fce41005e2ed407e81811c7a30b4325815f005e2ed40b08c990fa212340268c89030a337c0c3875d1a72037c03b835b0669061e43684ab1bbe10a423e81930e1e36ea0c2c02f176a30b41a4809f00ee0dd466f41818242057a0b0ce43105a39020afce3d045a380a07ec0f70311032e20f80ca81c737ec41a8dd6819b02cc4408ec0813b))) (q (ReplayFast.packedGroup 6 0x29400d806f269202a4002819d1976001a007c003000203dc2ff820d188a30b40a280770e8203ac365914e80030a4c000400b80c235c2004c0a9006e4d240184005824258a4054400181ee08340008069023a05d404e81390266189401180730c5a15dc0c580e500e2001409081ad01520584067806d001a00c40518e3501210016000813300d218940ba807300e204e42bb8023023a1c84106800500da05f443681ac800b01c404e81750e4201a406f80a9035a033c35c92bf012a0112000c20d0006000400280e9026900160008051000a00242a780950262025c09e4009841a000c363800100a200140438009030202a40af826d275e4d24047819f027627c46b381932425002600e820d114a58a404b80b10dae21a43ad801f0bb21bfc1224001800a0834001800900c6008c22c8549019e000436380e3010e01dc05c808b006e05e402c94f101c200d2000c1e3010204d4000803b033a05dc03c80a8801305f4002c009041a033c0908003001604d400084d1108e05cc39180d707a20012005c04d02422e7c06e80d500ba01dc1ba886d02f227c404580c10bb2021c38186ff012a024cb0a400982420834afe854f00122e7c06e80d500ba021c03b808b06ea05e2004c20d019e009c06f802b0242000c09a86cb108e017c06b873d0071000e07b80030ade0a6409c800900161ffc00795fc801703dc00180530532002405e8121009a08342b7813901862fec033801526de016c01082bf00160a3c0ac804f00ca05fa010c121009a337c6298ceb19e62f844168021013233c2010c2990ade01ac02a80210eb50026001829901ee15bc09c80810012003e14c856f0a922fec0338109005e0052004c0f700060a642b78139041a020400480530046030c5fd8067005e00540bb805b0a4e152c00595c925f6013c0be8ed5005206ac0af807b1bed002e14c856f015a047c04d800f00161f940d640098012008c033804b01a2044a004c54900ce09d40844003841a03dc00180cf005a009c09093490192037c015804d001201fc5eb805717fd002607b8003019e00b401393490192037c01595fd009a0484004809d04a21db402487570db2001a024c04901aa017a004c0ab0012015e33580c480930a4c8a78789229900ae0908c450056015a016c0f70006033c0088121005a36847398e3d188a01fc0248057809a3282024c08f016500b607b80030022033c0268017009231a46448bd7014e00b440a80c708ca31ba024c66b018a36246d28bff00ae20b468380211b45005e6cb8c951cc619b40624011819e01340088121007a02d400b8e330092015c6a2403d819e00f46448bd7014e015c0248c60807b09440678195007a313472180571aae012476c80d9082e222c44180d280af11a402b80c6807b0654244829501ce226420b88771db201dc03a8349095500460678ca11ce639740ca829504a2039c44a841711123b6409081231889000e05b803d269202a440a80030692029404c80a10ea21ee40d284af02c201f470b8e731b9a0c240088cea80fb029401f87871c360ccc668801197d600d2001c03d269202a440a80b701ee000c0088161019607546e6401181ee4d2405488150006014404f80cf04a2118400880c7008100460c1807c800700440b08051019e000a008cdb11c06386c24280850022349c06783e9010647cc03a40859c3612141f08c1c80c307c46d0403d81ee033c01880b7017e00f4028829300c2057c335808d1ae2368441d8da280c300c407b8815076601840fc8085019a058433580af011a35c2057c66b019602346ae403d806205f401b8059102a000c04f803d00ea01fc0a08e3c8007385c60e8e1b1c06061c001403d90ee23d443a88890062027c0578461051a00f4250409f8442311201bc03701be01fc04f8e19008639c205fc0b701ee0944018806f0037033c149812d017e006c03b913281d7091c0cf914081c7035402e40e1883a050a066c54514a100be2838598802700bc0094003819a000a023c02f008d0376017817a808b011400140438502000a00fc01f008503660878002813f027c00140d5805e274a046c08d0005034e0e98002806700bc01940d1805e52f2018c031000500a60148002819f062400140c9805e0452063cc07000503160e68002814b029400140c1803e032205fc02f11a901de0178076817b00bc00f89f28173263c00140b7805e0c8205ac02f0ef102ce3af80028163007c35240af9816000a04ac02f1a05024e01793dc81230494001408f81de000a045c11b0005020e05a800280ff02cc0014075824e000a039c01f0aa501be017838080af0d6c001403f86ba000a016c355000500ae001802f004e4d247388da11d6e03bc2408887261a0fa401582670ef1008600180990e6e012401380211b4a00b47608887197e4c344368cb11acd00b60b6816f1aba20546c840218332000a006c1e1011500262178d88800700bc004802f004208345da804d024200b402b864900de2d5c04c80a10e6e1e9436b803f177e03dc0398815053215bc03a8b9702722504083888717364c340868f3b000603140c584a900fe0032039c02f041a2ed40108bbb0106067c0b78593124624a49868915196214cc5cd807710da023a01fc02f004212141068bb50c923e4c01f807280af00bc5a3402d805e08c4010c02f179a) (q (ReplayFast.packedGroup 4 0x17fc106909f00661454838882900fe42440b78e2e801300140f4800701ee000c0008163019e17fc106800902fa003486e800f023202ec0218e50801f03dc001800102c6033c1068e3d1c06010401f8835025a390c02c806e801b00140f4820d01ee000c00085ff019e002400c817d02c60354023800d1c5e380c0b781012236004c6ef400d800a07a400380f7019e000c00085ff00fe03ac72880431c0d002e00281e9000e03dc106800b01aa013400281e9000e000c00080f70bfe08346478c8900fe03aa005c0f7019e000c106804d191e0464644400781ee000c0008163019e17fc10686cb0d8e211c0b9819d21223ebc01c4005800a001c5eb804d000630d407b820d185a067c622800102c6033c2ff8009183a067404f803f013a0222003c0f7000600040b185ff041a04840288c7f02c2057c6478ca1191200fc06d809d033e0222002c0f7000600040b180cf0bfe0834100866b032a00540908081000e001472880e9018a00346c840078006000407b8015032a19ac106800f01d2002c04e80068017000c10680f701d200042ff8121010208040b180cf001a00c4046800a801b00340d88025213d0056335820101ee033c1068c45018a2ffc9a4809f007a3072007c0f7000600040b18005001e2fba002c0f7000600040b1820d0242) (ReplayFast.packedGroup 1 0x1041a03dc00180b71cba03240268011019e005a001c003000203dc2ff800503d2001c004800b0402065401281e901ee000c0008163019e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39499 : (runProg 6 (evenMask 217) (s39499,get4 s39499 0) p39499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h76 h80 h94 h99 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39499 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3150 93) 109),Z6544,(R u1 Z3 1)⟩,⟨Z724,(R (R Z4179 u60 60) u124 124),Z7340,Z724⟩,⟨Z1402,Z5113,Z1402,Z1402⟩,⟨(R (R Z2293 u76 76) u124 124),Z5720,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩⟩,⟨⟨Z177,Z3433,Z6743,Z177⟩,⟨Z972,Z4403,(R Z7643 u99 99),Z972⟩,⟨(R u29 Z1567 29),Z5271,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z5956,Z2435,Z2435⟩⟩,⟨⟨Z334,Z3639,Z6874,Z334⟩,⟨Z1140,Z4672,Z1140,Z1140⟩,⟨(R Z1841 u40 40),Z5425,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2614 113),Z6114,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3854,Z7123,(R Z507 u76 76)⟩,⟨(R Z1251 u120 120),Z4817,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2144,Z5550,Z2144,Z2144⟩,⟨Z2844,Z6356,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3255,(R Z6584 u99 99),(R u65 Z30 65)⟩,⟨(R u80 Z817 80),Z4235,Z7381,(R u80 Z817 80)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5150,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),(R Z5770 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3489,Z6774,(R u65 Z232 65)⟩,⟨Z1024,Z4492,(R Z7688 u99 99),Z1024⟩,⟨(R Z1627 u16 16),(R (R (R Z5307 u60 60) u120 120) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2508 113),Z5992,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3679,Z6925,(R (R Z375 u16 16) u40 40)⟩,⟨Z1172,(R Z4714 u120 120),Z1172,Z1172⟩,⟨(R u109 Z1905 109),Z5458,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6156,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z551,Z3983,Z7163,Z551⟩,⟨Z1307,(R Z4855 u120 120),Z1307,Z1307⟩,⟨Z2172,(R (R (R Z5581 u60 60) u120 120) u124 124),Z2172,Z2172⟩,⟨(R u113 Z2939 113),Z6412,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,Z6654,(R u65 Z63 65)⟩,⟨Z883,(R Z4274 u20 20),Z7515,Z883⟩,⟨(R u29 Z1476 29),Z5185,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2334 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z277,Z3538,Z6818,Z277⟩,⟨Z1040,(R (R Z4544 u60 60) u124 124),(R Z7734 u99 99),Z1040⟩,⟨Z1734,(R Z5340 u20 20),Z1734,Z1734⟩,⟨(R u49 Z2525 49),Z6034,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3738,Z6994,(R u104 Z392 104)⟩,⟨Z1197,Z4755,Z1197,Z1197⟩,⟨(R u104 Z1963 104),Z5494,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2750,Z6208,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z574 12),Z4031,Z7221,(R u12 Z574 12)⟩,⟨Z1342,(R Z4894 u120 120),Z1342,Z1342⟩,⟨Z2198,(R (R Z5635 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2991,Z6452,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3361,Z6694,(R u1 Z100 1)⟩,⟨Z931,Z4332,Z7575,Z931⟩,⟨(R u29 Z1503 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R (R Z5860 u60 60) u124 124),Z2382,Z2382⟩⟩,⟨⟨Z298,Z3589,Z6843,Z298⟩,⟨Z1111,Z4595,(R Z7778 u99 99),Z1111⟩,⟨(R Z1787 u39 39),(R (R (R Z5400 u20 20) u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),(R Z6066 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3808,Z7056,(R u65 Z452 65)⟩,⟨(R Z1223 u20 20),(R Z4793 u20 20),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u104 Z2067 104),Z5523,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2786 u120 120),Z6256,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4136,Z7254,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1380,(R (R (R Z5085 u20 20) u60 60) u124 124),Z1380,Z1380⟩,⟨Z2243,(R Z5689 u120 120),Z2243,Z2243⟩,⟨Z3043,Z6494,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3170 64),Z6552,(R u1 Z18 1)⟩,⟨(R Z748 u16 16),Z4186,Z7347,(R Z748 u16 16)⟩,⟨Z1406,Z5122,Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R Z5739 u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z188 u76 76),Z3452,Z6750,(R Z188 u76 76)⟩,⟨Z984,(R (R Z4410 u60 60) u124 124),Z7649,Z984⟩,⟨(R u93 Z1581 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5964,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩⟩,⟨⟨(R u103 Z341 103),Z3645,Z6888,(R u103 Z341 103)⟩,⟨(R Z1146 u94 94),(R Z4694 u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1858,Z5429,Z1858,Z1858⟩,⟨(R Z2649 u60 60),Z6124,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z511 u76 76),Z3866,Z7132,(R Z511 u76 76)⟩,⟨(R u29 Z1255 29),(R Z4822 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2153,(R (R Z5556 u60 60) u124 124),Z2153,Z2153⟩,⟨(R u64 Z2851 64),(R Z6368 u99 99),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨Z35,(R Z3261 u128 128),(R Z6592 u99 99),Z35⟩,⟨(R u80 (R Z824 u76 76) 80),(R (R Z4243 u60 60) u124 124),Z7490,(R u80 (R Z824 u76 76) 80)⟩,⟨Z1450,Z5160,Z1450,Z1450⟩,⟨(R u109 Z2321 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z250,Z3496,(R Z6797 u99 99),Z250⟩,⟨Z1028,Z4516,(R Z7698 u99 99),Z1028⟩,⟨(R u80 Z1649 80),(R Z5313 u20 20),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2512 113),Z6004,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z380,Z3712,Z6956,Z380⟩,⟨Z1177,(R Z4719 u120 120),Z1177,Z1177⟩,⟨Z1924,Z5463,Z1924,Z1924⟩,⟨(R u49 Z2687 49),Z6178,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z557,Z3992,Z7178,Z557⟩,⟨Z1321,Z4862,Z1321,Z1321⟩,⟨Z2176,(R (R Z5595 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2953,Z6424,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3325,Z6662,(R u65 Z67 65)⟩,⟨(R Z906 u20 20),(R Z4295 u20 20),Z7525,(R Z906 u20 20)⟩,⟨(R u93 Z1490 93),(R Z5189 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z285,Z3546,Z6823,Z285⟩,⟨(R u29 Z1050 29),Z4551,(R Z7738 u99 99),(R u29 Z1050 29)⟩,⟨Z1749,(R (R (R Z5349 u20 20) u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z6040,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u80 Z396 80),Z3759,(R Z7003 u99 99),(R u80 Z396 80)⟩,⟨Z1201,(R Z4768 u20 20),Z1201,Z1201⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5500 u60 60) u124 124),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2768,Z6218,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4038 u60 60) u124 124),Z7231,(R u12 Z581 12)⟩,⟨Z1349,(R Z4900 u120 120),Z1349,Z1349⟩,⟨Z2211,(R (R Z5644 u60 60) u124 124),Z2211,Z2211⟩,⟨(R Z2995 u124 124),(R Z6460 u99 99),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,Z6719,(R u1 Z104 1)⟩,⟨Z936,Z4350,Z7590,Z936⟩,⟨(R u29 Z1508 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),(R Z5865 u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z303,Z3595,(R Z6850 u99 99),Z303⟩,⟨Z1118,(R (R Z4611 u60 60) u124 124),(R Z7788 u99 99),Z1118⟩,⟨Z1818,(R (R (R Z5409 u20 20) u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z6078,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z465,Z3816,Z7084,Z465⟩,⟨Z1228,Z4801,Z1228,Z1228⟩,⟨(R (R u104 Z2082 104) u120 120),Z5532,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z2805,Z6268,Z2805,Z2805⟩⟩,⟨⟨Z671,Z4147,Z7275,Z671⟩,⟨Z1384,Z5093,Z1384,Z1384⟩,⟨(R u12 Z2251 12),(R (R Z5695 u60 60) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3047 u124 124),Z6508,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3206 u94 94) u128 128),Z6560,(R u65 Z22 65)⟩,⟨(R u80 Z758 80),Z4194,(R Z7353 u99 99),(R u80 Z758 80)⟩,⟨Z1410,Z5132,Z1410,Z1410⟩,⟨(R u45 Z2304 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R Z192 u76 76),Z3458,Z6757,(R Z192 u76 76)⟩,⟨Z1016,Z4442,(R Z7656 u99 99),Z1016⟩,⟨(R u93 Z1591 93),Z5298,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2493 49),Z5976,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3654,Z6904,(R u103 Z345 103)⟩,⟨Z1154,(R (R Z4699 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u104 Z1862 104),Z5438,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6134 u99 99),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z516 12),Z3875,(R Z7140 u99 99),(R u12 Z516 12)⟩,⟨(R u29 Z1267 29),Z4828,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2159,(R (R Z5569 u60 60) u124 124),Z2159,Z2159⟩,⟨(R Z2863 u40 40),Z6384,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3268 64),Z6632,(R u1 Z39 1)⟩,⟨(R u80 (R Z828 u76 76) 80),Z4250,(R Z7503 u99 99),(R u80 (R Z828 u76 76) 80)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5173,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2325 109),Z5800,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z261,Z3503,Z6802,Z261⟩,⟨Z1032,Z4534,(R Z7703 u99 99),Z1032⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5320 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z6012,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3719,(R Z6973 u99 99),(R u80 Z384 80)⟩,⟨Z1184,(R (R Z4724 u60 60) u124 124),Z1184,Z1184⟩,⟨(R Z1946 u40 40),(R (R Z5470 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2714 113),Z6187,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4007,Z7183,(R Z561 u76 76)⟩,⟨Z1328,Z4871,Z1328,Z1328⟩,⟨Z2180,(R (R Z5605 u60 60) u124 124),Z2180,Z2180⟩,⟨(R Z2969 u60 60),Z6432,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3333,Z6676,(R u65 Z71 65)⟩,⟨Z921,(R (R (R Z4304 u20 20) u60 60) u124 124),(R Z7534 u99 99),Z921⟩,⟨(R u93 Z1494 93),(R Z5198 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z290,Z3564,Z6829,Z290⟩,⟨(R u93 Z1082 93),(R Z4576 u120 120),Z7750,(R u93 Z1082 93)⟩,⟨Z1759,(R (R (R Z5370 u20 20) u60 60) u124 124),Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z6052,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z3767,Z7022,Z406⟩,⟨Z1209,Z4773,Z1209,Z1209⟩,⟨(R u103 Z2019 103),(R Z5504 u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2778,Z6238,Z2778,Z2778⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4043,Z7238,(R (R u12 Z588 12) u16 16)⟩,⟨(R Z1356 u94 94),Z5061,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2231,(R (R Z5650 u60 60) u124 124),Z2231,Z2231⟩,⟨Z2999,Z6472,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3388,Z6724,(R u65 Z125 65)⟩,⟨(R Z959 u20 20),(R (R Z4358 u60 60) u124 124),Z7616,(R Z959 u20 20)⟩,⟨Z1553,Z5247,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z317,Z3615,(R Z6854 u99 99),Z317⟩,⟨Z1124,Z4620,Z7820,Z1124⟩,⟨Z1826,(R (R (R Z5415 u20 20) u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2588 49),Z6086,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3825,Z7108,(R u12 Z475 12)⟩,⟨Z1233,Z4806,Z1233,Z1233⟩,⟨(R u109 Z2115 109),(R (R Z5539 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2829 103),Z6276,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z694 u16 16),Z4162,Z7313,(R Z694 u16 16)⟩,⟨Z1391,Z5103,Z1391,Z1391⟩,⟨(R Z2263 u60 60),(R (R Z5699 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3051,Z6516,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,(R Z6576 u99 99),(R u65 Z26 65)⟩,⟨(R u80 Z807 80),Z4213,(R Z7363 u99 99),(R u80 Z807 80)⟩,⟨Z1414,Z5143,Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z218,Z3464,Z6766,Z218⟩,⟨Z1020,(R (R Z4459 u60 60) u124 124),Z7668,Z1020⟩,⟨(R u93 Z1595 93),(R Z5303 u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2499 49),Z5984,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z354,Z3672,(R Z6908 u99 99),Z354⟩,⟨Z1165,Z4708,Z1165,Z1165⟩,⟨(R u45 Z1879 45),Z5442,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6146,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z524,Z3882,Z7154,Z524⟩,⟨(R u93 Z1292 93),Z4839,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2165,(R Z5577 u120 120),Z2165,Z2165⟩,⟨(R u113 Z2927 113),Z6402,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3278 64),Z6640,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4257 u20 20),Z7509,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1470 29),(R Z5179 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z5809,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z268,Z3528,(R Z6809 u99 99),Z268⟩,⟨Z1036,(R Z4539 u120 120),Z7715,Z1036⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5330 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6020,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3729,Z6979,(R u104 (R u80 Z388 80) 104)⟩,⟨Z1192,Z4730,Z1192,Z1192⟩,⟨(R Z1950 u40 40),(R (R Z5478 u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2742,Z6196,Z2742,Z2742⟩⟩,⟨⟨(R u12 Z567 12),Z4012,Z7209,(R u12 Z567 12)⟩,⟨Z1335,(R Z4885 u120 120),Z1335,Z1335⟩,⟨Z2185,(R Z5621 u120 120),Z2185,Z2185⟩,⟨Z2978,Z6440,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,Z6682,(R u1 Z90 1)⟩,⟨Z925,Z4314,Z7548,Z925⟩,⟨(R u93 Z1498 93),Z5213,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z294,Z3574,Z6836,Z294⟩,⟨Z1096,Z4583,Z7760,Z1096⟩,⟨Z1763,(R (R (R Z5379 u20 20) u60 60) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z6058,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3795,Z7031,(R u65 Z434 65)⟩,⟨Z1216,(R Z4784 u20 20),Z1216,Z1216⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5508,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R Z2782 u120 120),Z6248,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4123,Z7243,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1362,(R Z5073 u20 20),Z1362,Z1362⟩,⟨(R Z2239 u99 99),(R Z5668 u120 120),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3025,Z6482,Z3025,Z3025⟩⟩⟩,⟨⟨⟨Z141,Z3399,Z6735,Z141⟩,⟨Z968,Z4379,Z7636,Z968⟩,⟨(R u29 Z1557 29),(R Z5254 u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z5875,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3632,Z6866,(R Z326 u39 39)⟩,⟨Z1131,(R (R Z4663 u60 60) u124 124),Z7825,Z1131⟩,⟨Z1833,Z5419,Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z6094,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z502,Z3843,Z7113,Z502⟩,⟨Z1241,(R (R Z4810 u60 60) u124 124),Z1241,Z1241⟩,⟨(R u109 Z2128 109),Z5545,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),Z6284,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4174 u120 120),Z7333,(R u80 Z710 80)⟩,⟨Z1395,Z5109,Z1395,Z1395⟩,⟨Z2279,(R (R Z5705 u60 60) u124 124),Z2279,Z2279⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6528,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 (R u93 Z3151 93) 109),Z6546,(R u1 Z4 1)⟩,⟨(R Z745 u16 16),(R (R Z4180 u60 60) u124 124),Z7343,(R Z745 u16 16)⟩,⟨Z1403,Z5114,Z1403,Z1403⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5722 u60 60) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩⟩,⟨⟨Z179,Z3434,Z6744,Z179⟩,⟨Z979,(R Z4406 u120 120),Z7645,Z979⟩,⟨(R u29 Z1568 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5958,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u103 Z335 103),Z3641,Z6875,(R u103 Z335 103)⟩,⟨(R Z1142 u94 94),(R (R Z4682 u60 60) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z1855 104),Z5426,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2616 113),Z6118,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3855,(R Z7128 u99 99),(R Z508 u76 76)⟩,⟨(R Z1252 u120 120),Z4819,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2150,Z5552,Z2150,Z2150⟩,⟨(R u64 Z2845 64),Z6358,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3258 u128 128),(R Z6586 u99 99),(R u65 Z31 65)⟩,⟨(R u80 Z818 80),(R Z4238 u120 120),Z7386,(R u80 Z818 80)⟩,⟨Z1440,(R Z5153 u120 120),Z1440,Z1440⟩,⟨(R u109 Z2318 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z244,Z3491,Z6793,Z244⟩,⟨Z1025,(R (R Z4502 u60 60) u124 124),Z7690,Z1025⟩,⟨Z1637,(R Z5308 u120 120),Z1637,Z1637⟩,⟨(R u113 Z2509 113),(R Z5994 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3707,Z6947,(R (R Z377 u16 16) u40 40)⟩,⟨Z1173,(R Z4715 u120 120),Z1173,Z1173⟩,⟨(R u109 Z1906 109),Z5459,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6160,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z554,(R Z3986 u20 20),Z7165,Z554⟩,⟨Z1309,(R (R Z4856 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2173,(R (R Z5584 u60 60) u124 124),Z2173,Z2173⟩,⟨Z2942,(R Z6414 u99 99),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,Z6656,(R u65 Z64 65)⟩,⟨Z900,(R Z4276 u20 20),Z7517,Z900⟩,⟨(R u29 Z1477 29),Z5186,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z281,Z3540,Z6819,Z281⟩,⟨Z1041,Z4546,(R Z7735 u99 99),Z1041⟩,⟨Z1735,(R Z5341 u20 20),Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z6035,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u80 Z393 80),Z3739,Z6995,(R u80 Z393 80)⟩,⟨Z1198,Z4758,Z1198,Z1198⟩,⟨(R u104 Z1966 104),(R Z5495 u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2754,Z6210,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z575 12),(R Z4034 u120 120),Z7227,(R u12 Z575 12)⟩,⟨Z1343,(R (R Z4895 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2199,Z5636,Z2199,Z2199⟩,⟨Z2992,Z6454,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3368,Z6696,(R u1 Z101 1)⟩,⟨Z932,Z4333,Z7581,Z932⟩,⟨(R u29 Z1505 29),Z5220,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R (R Z5861 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z299,Z3591,Z6844,Z299⟩,⟨Z1114,Z4604,(R Z7779 u99 99),Z1114⟩,⟨(R Z1788 u39 39),(R (R (R Z5405 u20 20) u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,(R Z6068 u99 99),Z2575,Z2575⟩⟩,⟨⟨Z455,Z3810,Z7057,Z455⟩,⟨(R Z1224 u20 20),(R (R Z4795 u20 20) u120 120),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u104 Z2069 104),Z5526,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2787,(R Z6258 u99 99),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4138,(R Z7258 u99 99),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1381,Z5088,Z1381,Z1381⟩,⟨Z2244,(R (R Z5690 u60 60) u124 124),Z2244,Z2244⟩,⟨Z3044,Z6496,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3171 64),Z6554,(R u65 Z19 65)⟩,⟨(R u80 Z755 80),Z4187,Z7348,(R u80 Z755 80)⟩,⟨Z1407,(R Z5123 u120 120),Z1407,Z1407⟩,⟨(R u45 Z2300 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3454,Z6751,(R Z189 u76 76)⟩,⟨Z985,(R (R Z4412 u60 60) u124 124),(R Z7653 u99 99),Z985⟩,⟨(R u93 Z1582 93),Z5283,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5966,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩⟩,⟨⟨(R u103 Z342 103),Z3647,(R Z6892 u99 99),(R u103 Z342 103)⟩,⟨(R Z1147 u94 94),(R Z4695 u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1859,Z5432,Z1859,Z1859⟩,⟨(R (R Z2650 u20 20) u60 60),Z6126,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z512,Z3868,Z7134,Z512⟩,⟨(R u29 Z1260 29),(R (R Z4823 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2156,Z5557,Z2156,Z2156⟩,⟨Z2853,Z6374,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3263,(R Z6594 u99 99),(R u1 Z36 1)⟩,⟨(R u80 (R Z825 u76 76) 80),(R (R Z4244 u60 60) u124 124),Z7494,(R u80 (R Z825 u76 76) 80)⟩,⟨(R Z1460 u76 76),(R Z5161 u120 120),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2322 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z251,Z3498,Z6799,Z251⟩,⟨Z1029,Z4519,(R Z7699 u99 99),Z1029⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5314 u20 20),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u113 Z2513 113),Z6006,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3715,Z6959,(R u80 Z381 80)⟩,⟨Z1179,(R Z4720 u120 120),Z1179,Z1179⟩,⟨Z1931,Z5464,Z1931,Z1931⟩,⟨Z2705,Z6182,Z2705,Z2705⟩⟩,⟨⟨Z558,Z3996,(R Z7179 u99 99),Z558⟩,⟨Z1322,(R Z4864 u120 120),Z1322,Z1322⟩,⟨Z2177,Z5601,Z2177,Z2177⟩,⟨Z2956,Z6426,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3326,Z6666,(R u65 Z68 65)⟩,⟨(R Z907 u20 20),(R (R Z4298 u20 20) u120 120),Z7526,(R Z907 u20 20)⟩,⟨(R u93 Z1491 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),(R Z5843 u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z287,Z3547,Z6824,Z287⟩,⟨(R u93 Z1070 93),Z4552,(R Z7739 u99 99),(R u93 Z1070 93)⟩,⟨Z1753,(R Z5352 u20 20),Z1753,Z1753⟩,⟨(R u49 Z2531 49),Z6046,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3761,(R Z7004 u99 99),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1203,Z4769,Z1203,Z1203⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5501,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2769,Z6222,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4039 u60 60) u124 124),Z7232,(R u12 Z585 12)⟩,⟨Z1353,(R (R Z4901 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2212,Z5646,Z2212,Z2212⟩,⟨(R Z2996 u124 124),Z6466,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3382,Z6720,(R u65 Z115 65)⟩,⟨Z954,Z4352,(R Z7598 u99 99),Z954⟩,⟨(R u29 Z1509 29),Z5241,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z305,Z3602,(R Z6851 u99 99),Z305⟩,⟨Z1119,(R (R Z4612 u60 60) u124 124),(R Z7789 u99 99),Z1119⟩,⟨Z1820,(R (R (R (R Z5412 u20 20) u60 60) u120 120) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2579 49),Z6080,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z466,Z3818,Z7088,Z466⟩,⟨Z1229,Z4802,Z1229,Z1229⟩,⟨(R u45 Z2084 45),Z5536,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2810 u39 39),Z6270,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z689,Z4152,Z7279,Z689⟩,⟨Z1385,Z5097,Z1385,Z1385⟩,⟨(R u12 Z2255 12),Z5696,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3048 u124 124),Z6510,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3207 u94 94) u128 128),Z6562,(R u65 Z23 65)⟩,⟨Z776,Z4203,Z7355,Z776⟩,⟨Z1411,Z5133,Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z5745,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z193 u76 76),Z3460,Z6758,(R Z193 u76 76)⟩,⟨Z1017,Z4452,(R Z7657 u99 99),Z1017⟩,⟨(R u93 Z1592 93),(R Z5299 u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2495 49),Z5978,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3656,Z6905,(R u103 Z346 103)⟩,⟨Z1155,(R (R Z4700 u60 60) u124 124),Z1155,Z1155⟩,⟨(R u104 Z1863 104),(R Z5439 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6136 u99 99),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z518 12),Z3879,(R Z7142 u99 99),(R u12 Z518 12)⟩,⟨(R u93 Z1281 93),Z4831,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2160,Z5572,Z2160,Z2160⟩,⟨Z2893,Z6386,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3272 64),Z6634,(R u1 Z40 1)⟩,⟨(R u80 (R Z829 u76 76) 80),(R Z4254 u20 20),Z7505,(R u80 (R Z829 u76 76) 80)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5174 u120 120),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2326 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z262,Z3505,Z6803,Z262⟩,⟨Z1033,Z4535,Z7712,Z1033⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5321 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6014,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z385,Z3721,Z6975,Z385⟩,⟨Z1187,(R (R Z4726 u60 60) u124 124),Z1187,Z1187⟩,⟨(R Z1947 u40 40),Z5474,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2720 113),Z6188,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4008,Z7203,(R Z562 u76 76)⟩,⟨Z1329,(R Z4872 u120 120),Z1329,Z1329⟩,⟨Z2182,(R (R Z5614 u60 60) u124 124),Z2182,Z2182⟩,⟨(R Z2970 u60 60),Z6434,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z87,Z3335,Z6678,Z87⟩,⟨Z922,(R Z4306 u20 20),(R Z7536 u99 99),Z922⟩,⟨(R u93 Z1495 93),(R (R (R Z5205 u20 20) u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z291,Z3566,(R Z6830 u99 99),Z291⟩,⟨(R u93 Z1083 93),(R (R Z4578 u60 60) u124 124),Z7751,(R u93 Z1083 93)⟩,⟨Z1760,(R Z5373 u20 20),Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z6054,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3773,Z7023,(R u1 Z408 1)⟩,⟨Z1210,Z4774,Z1210,Z1210⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5505 u120 120),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2779,Z6242,Z2779,Z2779⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4047,(R Z7239 u99 99),(R (R u12 Z590 12) u16 16)⟩,⟨(R Z1358 u94 94),Z5067,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2236 u99 99),(R (R Z5651 u60 60) u124 124),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3011,Z6474,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3392,Z6726,(R u65 Z126 65)⟩,⟨(R Z960 u20 20),(R (R Z4359 u60 60) u124 124),Z7625,(R Z960 u20 20)⟩,⟨(R u29 Z1554 29),Z5248,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z321,Z3616,Z6863,Z321⟩,⟨Z1125,Z4656,Z7821,Z1125⟩,⟨Z1827,(R (R (R Z5416 u20 20) u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2589 49),Z6088,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z478,Z3827,(R Z7109 u99 99),Z478⟩,⟨Z1235,Z4807,Z1235,Z1235⟩,⟨(R u109 Z2116 109),Z5540,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2830 103),Z6278,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z695 u16 16),Z4164,(R Z7323 u99 99),(R Z695 u16 16)⟩,⟨Z1392,Z5105,Z1392,Z1392⟩,⟨Z2269,Z5700,Z2269,Z2269⟩,⟨Z3105,Z6518,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3216 64),(R Z6578 u99 99),(R u65 Z27 65)⟩,⟨(R u80 Z811 80),Z4214,(R Z7364 u99 99),(R u80 Z811 80)⟩,⟨(R u12 Z1416 12),(R Z5144 u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2314 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3465,Z6768,(R u65 Z221 65)⟩,⟨Z1021,Z4462,Z7669,Z1021⟩,⟨Z1606,(R (R Z5304 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z5986,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z356,Z3674,Z6910,Z356⟩,⟨Z1167,(R (R (R Z4710 u60 60) u120 120) u124 124),Z1167,Z1167⟩,⟨(R u45 Z1880 45),Z5448,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6148,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z525,Z3885,Z7158,Z525⟩,⟨(R u93 Z1293 93),(R (R Z4846 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2166,(R (R Z5578 u60 60) u124 124),Z2166,Z2166⟩,⟨(R u113 Z2928 113),Z6404,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3279 64),Z6642,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4258 u20 20),Z7510,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1472 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),Z5810,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z269,Z3531,Z6811,Z269⟩,⟨Z1037,(R Z4540 u120 120),Z7716,Z1037⟩,⟨Z1712,(R Z5333 u20 20),Z1712,Z1712⟩,⟨Z2522,Z6022,Z2522,Z2522⟩⟩,⟨⟨(R u104 Z389 104),Z3733,Z6980,(R u104 Z389 104)⟩,⟨Z1193,Z4731,Z1193,Z1193⟩,⟨(R u104 Z1951 104),Z5479,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2743,(R Z6198 u99 99),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z568 12),Z4015,Z7210,(R u12 Z568 12)⟩,⟨Z1336,(R (R Z4886 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2187,(R (R Z5622 u60 60) u124 124),Z2187,Z2187⟩,⟨Z2979,Z6442,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,Z6683,(R u1 Z91 1)⟩,⟨Z926,Z4316,Z7559,Z926⟩,⟨(R (R u93 Z1499 93) u94 94),Z5215,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2363 109),Z5855,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z295,Z3575,(R Z6839 u99 99),Z295⟩,⟨Z1101,Z4584,Z7761,Z1101⟩,⟨Z1773,(R Z5385 u20 20),Z1773,Z1773⟩,⟨(R u113 Z2555 113),Z6060,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3797,Z7034,(R u65 Z440 65)⟩,⟨Z1217,(R Z4785 u20 20),Z1217,Z1217⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5516,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R Z2783 u120 120),Z6251,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4126 u20 20),(R Z7248 u99 99),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1368,(R Z5081 u20 20),Z1368,Z1368⟩,⟨(R Z2240 u99 99),(R (R Z5669 u60 60) u124 124),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3037,Z6484,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3401,Z6738,(R u12 Z159 12)⟩,⟨Z969,Z4384,Z7638,Z969⟩,⟨(R u29 Z1564 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5902,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z329,Z3633,Z6869,Z329⟩,⟨Z1133,(R (R Z4664 u60 60) u124 124),Z7835,Z1133⟩,⟨Z1834,Z5420,Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z6102,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z503,Z3847,Z7115,Z503⟩,⟨Z1244,Z4811,Z1244,Z1244⟩,⟨Z2133,(R Z5547 u120 120),Z2133,Z2133⟩,⟨(R Z2835 u120 120),Z6288,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4175 u120 120),(R Z7334 u99 99),(R u80 Z712 80)⟩,⟨Z1396,Z5110,Z1396,Z1396⟩,⟨(R Z2290 u76 76),(R (R Z5706 u60 60) u124 124),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6534 u99 99),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3158,Z6548,(R u1 Z8 1)⟩,⟨(R Z746 u16 16),Z4182,(R Z7344 u99 99),(R Z746 u16 16)⟩,⟨Z1404,Z5116,Z1404,Z1404⟩,⟨(R u45 Z2297 45),Z5732,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z183,Z3437,Z6745,Z183⟩,⟨Z980,(R Z4407 u120 120),Z7646,Z980⟩,⟨(R u29 Z1569 29),Z5279,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2468 80),Z5960,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u103 Z336 103),Z3642,Z6876,(R u103 Z336 103)⟩,⟨(R Z1143 u94 94),(R (R Z4683 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u104 Z1856 104),(R Z5427 u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2626 u99 99),Z6120,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z509 u76 76),Z3856,Z7130,(R Z509 u76 76)⟩,⟨(R Z1253 u120 120),Z4820,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2151,Z5553,Z2151,Z2151⟩,⟨Z2847,Z6362,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3259 u128 128),(R Z6588 u99 99),(R u65 Z32 65)⟩,⟨(R u80 Z819 80),(R Z4239 u120 120),Z7390,(R u80 Z819 80)⟩,⟨Z1441,(R (R Z5154 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u109 Z2319 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z247,Z3493,Z6794,Z247⟩,⟨Z1026,(R (R Z4503 u60 60) u124 124),Z7691,Z1026⟩,⟨(R u80 Z1638 80),(R (R Z5310 u60 60) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2510 113),(R Z5996 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3708,(R Z6950 u99 99),(R (R Z378 u16 16) u40 40)⟩,⟨Z1174,(R Z4716 u120 120),Z1174,Z1174⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5460 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2681,Z6164,Z2681,Z2681⟩⟩,⟨⟨Z555,(R Z3988 u20 20),Z7174,Z555⟩,⟨Z1315,Z4859,Z1315,Z1315⟩,⟨Z2174,(R (R Z5585 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2946,(R Z6416 u99 99),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,Z6658,(R u65 Z65 65)⟩,⟨Z901,(R Z4278 u20 20),Z7518,Z901⟩,⟨(R u29 Z1483 29),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2336 45),Z5816,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z282,Z3542,(R Z6820 u99 99),Z282⟩,⟨Z1042,Z4547,(R Z7736 u99 99),Z1042⟩,⟨Z1736,(R Z5345 u20 20),Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z6036,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3756,Z6996,(R u104 (R u80 Z394 80) 104)⟩,⟨Z1199,Z4761,Z1199,Z1199⟩,⟨Z1969,(R (R Z5496 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2756,Z6212,Z2756,Z2756⟩⟩,⟨⟨(R u12 Z579 12),(R Z4035 u120 120),Z7228,(R u12 Z579 12)⟩,⟨Z1347,(R (R (R Z4898 u60 60) u120 120) u124 124),Z1347,Z1347⟩,⟨Z2209,(R (R Z5640 u60 60) u124 124),Z2209,Z2209⟩,⟨(R Z2993 u124 124),Z6456,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3372,Z6704,(R u1 Z102 1)⟩,⟨Z933,Z4334,Z7582,Z933⟩,⟨(R u29 Z1506 29),Z5229,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z300,Z3593,Z6845,Z300⟩,⟨Z1116,(R Z4608 u120 120),(R Z7782 u99 99),Z1116⟩,⟨Z1789,(R Z5407 u20 20),Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z6074,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z459,Z3811,Z7061,Z459⟩,⟨(R Z1226 u20 20),(R (R (R Z4796 u20 20) u60 60) u124 124),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u104 Z2071 104),Z5527,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2796,(R Z6260 u99 99),Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4139,(R Z7259 u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1382,Z5089,Z1382,Z1382⟩,⟨(R u12 Z2246 12),Z5693,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3045,(R Z6498 u99 99),Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3183,Z6556,(R u65 Z20 65)⟩,⟨(R u80 Z756 80),Z4188,Z7349,(R u80 Z756 80)⟩,⟨Z1408,(R (R Z5124 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u45 Z2302 45),Z5742,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z190,Z3455,Z6753,Z190⟩,⟨Z986,Z4414,(R Z7654 u99 99),Z986⟩,⟨(R u93 Z1583 93),(R Z5294 u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z5968,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z343,Z3649,Z6894,Z343⟩,⟨Z1148,(R Z4696 u120 120),Z1148,Z1148⟩,⟨Z1860,Z5434,Z1860,Z1860⟩,⟨(R Z2651 u20 20),Z6128,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u12 Z513 12),Z3873,(R Z7138 u99 99),(R u12 Z513 12)⟩,⟨(R u29 Z1261 29),Z4824,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2157,Z5558,Z2157,Z2157⟩,⟨(R u64 Z2855 64),Z6378,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3266 64),(R Z6596 u99 99),(R u1 Z37 1)⟩,⟨(R u80 (R Z826 u76 76) 80),Z4246,Z7501,(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5162 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2323 109),Z5797,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z256,Z3500,Z6800,Z256⟩,⟨Z1030,Z4527,(R Z7700 u99 99),Z1030⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5317 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6008,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z382,Z3716,Z6971,Z382⟩,⟨Z1180,(R (R Z4722 u60 60) u124 124),Z1180,Z1180⟩,⟨Z1943,Z5466,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6184,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4003,Z7181,(R Z559 u76 76)⟩,⟨Z1323,(R (R Z4865 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2178,Z5603,Z2178,Z2178⟩,⟨Z2965,Z6428,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3327,Z6668,(R u65 Z69 65)⟩,⟨Z908,(R (R Z4300 u20 20) u120 120),(R Z7532 u99 99),Z908⟩,⟨(R u93 Z1492 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z288,Z3550,Z6825,Z288⟩,⟨(R u93 Z1076 93),Z4556,Z7748,(R u93 Z1076 93)⟩,⟨Z1754,(R (R (R Z5360 u20 20) u60 60) u124 124),Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z6048,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u104 Z398 104),Z3763,Z7016,(R u104 Z398 104)⟩,⟨Z1204,Z4770,Z1204,Z1204⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5502,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2770,Z6224,Z2770,Z2770⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4040 u60 60) u124 124),Z7233,(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1354 u94 94),(R (R Z4902 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2218,(R (R (R Z5647 u60 60) u120 120) u124 124),Z2218,Z2218⟩,⟨Z2997,Z6468,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3384,Z6721,(R u65 Z116 65)⟩,⟨(R Z957 u20 20),(R Z4354 u120 120),Z7612,(R Z957 u20 20)⟩,⟨(R u29 Z1510 29),(R Z5243 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2398 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z306,Z3613,(R Z6852 u99 99),Z306⟩,⟨Z1121,Z4615,Z7818,Z1121⟩,⟨Z1821,(R (R Z5413 u20 20) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2586 49),Z6082,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3823,Z7090,(R u12 Z471 12)⟩,⟨Z1230,Z4803,Z1230,Z1230⟩,⟨(R u45 Z2090 45),Z5537,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u103 Z2827 103),Z6272,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z692 u16 16),Z4155,Z7285,(R Z692 u16 16)⟩,⟨Z1388,(R Z5098 u120 120),Z1388,Z1388⟩,⟨(R u12 Z2257 12),Z5697,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3049 u124 124),Z6512,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3208 u94 94) u128 128),Z6564,(R u65 Z24 65)⟩,⟨(R u80 Z805 80),Z4207,Z7356,(R u80 Z805 80)⟩,⟨Z1412,(R (R Z5135 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z5746,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3462,Z6759,(R u1 Z195 1)⟩,⟨Z1018,(R Z4454 u120 120),(R Z7658 u99 99),Z1018⟩,⟨(R u93 Z1593 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2496 49),Z5980,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z347,Z3661,Z6906,Z347⟩,⟨Z1158,Z4704,Z1158,Z1158⟩,⟨Z1864,(R (R Z5440 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2664,Z6142,Z2664,Z2664⟩⟩,⟨⟨(R u12 Z519 12),Z3880,Z7152,(R u12 Z519 12)⟩,⟨(R u93 Z1286 93),(R Z4834 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,(R Z5573 u120 120),Z2161,Z2161⟩,⟨(R u49 Z2895 49),Z6390,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3273 64),Z6636,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4255 u20 20),Z7506,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1468 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),(R Z5807 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z263,Z3506,Z6806,Z263⟩,⟨Z1034,Z4536,Z7713,Z1034⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5322 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6016,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3724,Z6976,(R u104 Z386 104)⟩,⟨Z1190,(R (R Z4727 u60 60) u124 124),Z1190,Z1190⟩,⟨(R Z1948 u40 40),Z5476,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2731,Z6192,Z2731,Z2731⟩⟩,⟨⟨(R Z563 u76 76),Z4009,Z7204,(R Z563 u76 76)⟩,⟨Z1330,(R (R Z4873 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2183,Z5618,Z2183,Z2183⟩,⟨Z2971,Z6436,Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z88,Z3337,Z6680,Z88⟩,⟨Z923,(R Z4310 u20 20),Z7546,Z923⟩,⟨(R u93 Z1496 93),Z5209,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z292,Z3569,Z6832,Z292⟩,⟨Z1091,(R (R Z4579 u60 60) u124 124),Z7752,Z1091⟩,⟨Z1761,(R Z5375 u20 20),Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6055,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3793,Z7027,(R u1 Z421 1)⟩,⟨Z1211,Z4778,Z1211,Z1211⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5506 u60 60) u124 124),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2780,Z6244,Z2780,Z2780⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4048,Z7241,(R (R u12 Z591 12) u16 16)⟩,⟨(R Z1359 u94 94),(R Z5069 u120 120),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2237 u99 99),Z5658,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3018,Z6476,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3393,Z6731,(R u65 Z128 65)⟩,⟨Z962,(R (R Z4360 u60 60) u124 124),Z7633,Z962⟩,⟨(R u29 Z1555 29),Z5249,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5871 u120 120),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3617,Z6864,(R Z322 u39 39)⟩,⟨Z1127,(R Z4660 u120 120),Z7823,Z1127⟩,⟨Z1828,(R Z5417 u20 20),Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z6090,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z491,Z3829,Z7111,Z491⟩,⟨Z1238,Z4808,Z1238,Z1238⟩,⟨(R u109 Z2121 109),Z5541,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,Z6280,Z2831,Z2831⟩⟩,⟨⟨Z696,Z4171,Z7325,Z696⟩,⟨Z1393,Z5106,Z1393,Z1393⟩,⟨Z2270,Z5701,Z2270,Z2270⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6520,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3218 64),(R Z6580 u99 99),(R u65 Z28 65)⟩,⟨(R u80 Z812 80),Z4216,Z7377,(R u80 Z812 80)⟩,⟨(R u12 Z1419 12),(R (R Z5145 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2315 109),Z5754,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3467,(R Z6770 u99 99),(R u65 Z226 65)⟩,⟨Z1022,Z4471,Z7670,Z1022⟩,⟨(R u64 Z1621 64),Z5305,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2506 113),Z5988,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z359,Z3675,Z6912,Z359⟩,⟨Z1169,(R (R (R Z4711 u60 60) u120 120) u124 124),Z1169,Z1169⟩,⟨(R Z1894 u39 39),(R (R Z5451 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2677 u120 120),Z6150,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z531,Z3922,Z7159,Z531⟩,⟨(R u93 Z1299 93),Z4849,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,Z5579,Z2170,Z2170⟩,⟨(R u113 Z2933 113),Z6408,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3280 64),Z6644,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4260 u20 20),Z7512,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1473 29),(R Z5183 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z270,Z3533,Z6812,Z270⟩,⟨Z1038,(R (R Z4542 u60 60) u124 124),Z7719,Z1038⟩,⟨Z1723,(R Z5335 u20 20),Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z6024,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3735,Z6985,(R u80 Z390 80)⟩,⟨Z1195,Z4732,Z1195,Z1195⟩,⟨(R u104 Z1954 104),Z5480,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2748,(R Z6200 u99 99),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z569 12),Z4016,Z7212,(R u12 Z569 12)⟩,⟨Z1337,(R Z4890 u120 120),Z1337,Z1337⟩,⟨Z2189,Z5623,Z2189,Z2189⟩,⟨Z2989,Z6444,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,Z6684,(R u1 Z92 1)⟩,⟨Z927,Z4318,Z7571,Z927⟩,⟨(R u29 Z1501 29),Z5216,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z296,Z3578,Z6841,Z296⟩,⟨Z1107,Z4587,(R Z7776 u99 99),Z1107⟩,⟨Z1774,(R (R Z5386 u20 20) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2556 113),Z6062,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3799,Z7041,(R u65 Z446 65)⟩,⟨Z1221,(R Z4789 u20 20),Z1221,Z1221⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z5518 u60 60) u124 124),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R Z2784 u120 120),Z6252,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4130,Z7250,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1369,(R Z5083 u20 20),Z1369,Z1369⟩,⟨(R Z2241 u99 99),Z5673,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3038,Z6486,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3403,(R Z6739 u99 99),(R Z164 u20 20)⟩,⟨Z970,Z4388,Z7640,Z970⟩,⟨(R u29 Z1565 29),Z5263,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5939,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z332,Z3635,Z6870,Z332⟩,⟨Z1134,Z4667,Z7844,Z1134⟩,⟨Z1838,Z5422,Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z6104,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z504,Z3848,Z7121,Z504⟩,⟨Z1248,Z4815,Z1248,Z1248⟩,⟨Z2136,(R (R Z5548 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2841,Z6350,Z2841,Z2841⟩⟩,⟨⟨Z715,(R Z4176 u120 120),Z7336,Z715⟩,⟨Z1400,(R Z5111 u120 120),Z1400,Z1400⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5713 u120 120),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6536 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3169 64),Z6550,(R u1 Z11 1)⟩,⟨(R Z747 u16 16),Z4183,Z7346,(R Z747 u16 16)⟩,⟨Z1405,Z5120,Z1405,Z1405⟩,⟨(R u45 Z2298 45),(R (R Z5735 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z186,Z3451,Z6748,Z186⟩,⟨Z981,(R Z4408 u120 120),Z7647,Z981⟩,⟨(R u93 Z1580 93),(R Z5281 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5962,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩⟩,⟨⟨Z340,Z3644,Z6878,Z340⟩,⟨(R Z1145 u94 94),(R (R Z4684 u60 60) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u104 Z1857 104),(R (R Z5428 u60 60) u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2628,Z6122,Z2628,Z2628⟩⟩,⟨⟨Z510,Z3861,Z7131,Z510⟩,⟨Z1254,Z4821,Z1254,Z1254⟩,⟨Z2152,Z5554,Z2152,Z2152⟩,⟨(R u64 Z2849 64),(R Z6366 u99 99),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3260 u128 128),(R Z6590 u99 99),(R u65 Z34 65)⟩,⟨(R u80 Z823 80),(R (R Z4242 u60 60) u124 124),Z7489,(R u80 Z823 80)⟩,⟨Z1444,Z5158,Z1444,Z1444⟩,⟨(R u109 Z2320 109),(R (R (R Z5783 u60 60) u120 120) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z249,Z3495,Z6795,Z249⟩,⟨Z1027,(R (R Z4504 u60 60) u124 124),Z7692,Z1027⟩,⟨(R u80 Z1640 80),(R (R Z5311 u60 60) u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2511 113),Z6002,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3710,Z6952,(R (R Z379 u16 16) u40 40)⟩,⟨Z1175,(R Z4718 u120 120),Z1175,Z1175⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5461 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),Z6172,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z556,Z3990,Z7177,Z556⟩,⟨Z1316,Z4861,Z1316,Z1316⟩,⟨Z2175,Z5592,Z2175,Z2175⟩,⟨Z2952,Z6422,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,Z6660,(R u65 Z66 65)⟩,⟨(R Z904 u20 20),(R Z4293 u20 20),Z7524,(R Z904 u20 20)⟩,⟨(R u93 Z1489 93),(R Z5188 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),(R Z5839 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z283,Z3545,Z6822,Z283⟩,⟨(R u29 Z1044 29),Z4550,(R Z7737 u99 99),(R u29 Z1044 29)⟩,⟨Z1737,(R Z5347 u20 20),Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z6038,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u104 Z395 104),Z3758,(R Z7002 u99 99),(R u104 Z395 104)⟩,⟨Z1200,(R (R Z4765 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1975,(R Z5499 u120 120),Z1975,Z1975⟩,⟨Z2757,Z6214,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z580 12),(R Z4036 u120 120),(R Z7229 u99 99),(R u12 Z580 12)⟩,⟨Z1348,(R Z4899 u120 120),Z1348,Z1348⟩,⟨Z2210,(R Z5643 u120 120),Z2210,Z2210⟩,⟨(R Z2994 u124 124),(R Z6458 u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3373,Z6714,(R u1 Z103 1)⟩,⟨Z934,Z4336,Z7583,Z934⟩,⟨(R u29 Z1507 29),(R Z5231 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),(R Z5864 u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z302,Z3594,(R Z6849 u99 99),Z302⟩,⟨Z1117,(R (R Z4610 u60 60) u124 124),(R Z7785 u99 99),Z1117⟩,⟨(R Z1791 u39 39),(R (R Z5408 u20 20) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2577 49),Z6076,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3813,Z7083,(R u12 Z460 12)⟩,⟨(R Z1227 u20 20),Z4799,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u104 Z2074 104),(R (R Z5529 u60 60) u124 124),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2802,Z6266,Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4143,Z7272,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1383,Z5092,Z1383,Z1383⟩,⟨(R u12 Z2249 12),(R Z5694 u120 120),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3046 u124 124),(R Z6500 u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3201,Z6558,(R u65 Z21 65)⟩,⟨(R u80 Z757 80),(R Z4190 u20 20),Z7351,(R u80 Z757 80)⟩,⟨Z1409,Z5125,Z1409,Z1409⟩,⟨(R u45 Z2303 45),(R Z5743 u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z191 u76 76),Z3456,(R Z6755 u99 99),(R Z191 u76 76)⟩,⟨Z988,Z4418,(R Z7655 u99 99),Z988⟩,⟨(R u93 Z1590 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2492 49),Z5974,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3651,Z6897,(R u103 Z344 103)⟩,⟨Z1149,(R (R Z4698 u60 60) u124 124),Z1149,Z1149⟩,⟨(R u104 Z1861 104),Z5436,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6130,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z515 12),Z3874,(R Z7139 u99 99),(R u12 Z515 12)⟩,⟨(R u29 Z1266 29),Z4825,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2158,Z5567,Z2158,Z2158⟩,⟨(R u64 Z2858 64),Z6382,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3267 64),Z6630,(R u1 Z38 1)⟩,⟨(R u80 Z827 80),Z4247,Z7502,(R u80 Z827 80)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5163,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z258,Z3501,Z6801,Z258⟩,⟨Z1031,Z4531,(R Z7701 u99 99),Z1031⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5318 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6010,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3718,Z6972,(R u104 Z383 104)⟩,⟨Z1181,(R (R Z4723 u60 60) u124 124),Z1181,Z1181⟩,⟨(R Z1945 u40 40),Z5467,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2713 113),Z6186,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4006,Z7182,(R Z560 u76 76)⟩,⟨Z1327,Z4867,Z1327,Z1327⟩,⟨Z2179,(R Z5604 u120 120),Z2179,Z2179⟩,⟨(R Z2968 u60 60),Z6430,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,Z6674,(R u65 Z70 65)⟩,⟨Z920,(R (R (R Z4302 u20 20) u60 60) u124 124),(R Z7533 u99 99),Z920⟩,⟨(R u93 Z1493 93),(R Z5193 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z5846,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z289,Z3563,Z6827,Z289⟩,⟨(R u93 Z1077 93),Z4568,Z7749,(R u93 Z1077 93)⟩,⟨Z1756,(R Z5368 u20 20),Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6050,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z3765,Z7017,(R u104 (R u80 Z399 80) 104)⟩,⟨Z1205,Z4772,Z1205,Z1205⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2777,Z6228,Z2777,Z2777⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4042,Z7235,(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1355 u94 94),Z4903,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2225,(R Z5648 u120 120),Z2225,Z2225⟩,⟨(R Z2998 u124 124),Z6470,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3385,(R Z6722 u99 99),(R u65 Z117 65)⟩,⟨(R Z958 u20 20),(R Z4356 u120 120),Z7614,(R Z958 u20 20)⟩,⟨Z1526,(R (R Z5244 u60 60) u124 124),Z1526,Z1526⟩,⟨(R u109 Z2409 109),Z5868,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z308,Z3614,(R Z6853 u99 99),Z308⟩,⟨Z1122,Z4616,Z7819,Z1122⟩,⟨Z1822,(R (R Z5414 u20 20) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2587 49),Z6084,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3824,Z7100,(R u12 Z472 12)⟩,⟨Z1232,Z4804,Z1232,Z1232⟩,⟨(R u109 Z2110 109),(R Z5538 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,Z6274,Z2828,Z2828⟩⟩,⟨⟨(R Z693 u16 16),Z4156,Z7308,(R Z693 u16 16)⟩,⟨Z1390,(R (R Z5099 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u12 Z2260 12),(R Z5698 u120 120),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3050 u124 124),Z6514,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3209 u94 94),(R Z6574 u99 99),(R u65 Z25 65)⟩,⟨(R u80 Z806 80),Z4211,Z7360,(R u80 Z806 80)⟩,⟨Z1413,Z5141,Z1413,Z1413⟩,⟨(R u45 Z2312 45),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3463,Z6760,(R u1 Z207 1)⟩,⟨Z1019,(R (R Z4458 u60 60) u124 124),Z7667,Z1019⟩,⟨(R u93 Z1594 93),Z5302,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2498 49),Z5982,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z353,Z3671,Z6907,Z353⟩,⟨Z1160,Z4707,Z1160,Z1160⟩,⟨(R Z1868 u99 99),Z5441,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2670,Z6144,Z2670,Z2670⟩⟩,⟨⟨(R u12 Z522 12),Z3881,Z7153,(R u12 Z522 12)⟩,⟨(R u93 Z1287 93),(R (R Z4835 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2162,(R (R Z5574 u60 60) u124 124),Z2162,Z2162⟩,⟨(R u113 Z2921 113),Z6394,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3274 64),Z6638,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4256 u20 20),Z7507,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1469 29),Z5176,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,(R (R Z5808 u60 60) u124 124),Z2329,Z2329⟩⟩,⟨⟨Z267,Z3527,Z6807,Z267⟩,⟨Z1035,(R Z4538 u120 120),Z7714,Z1035⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5323 u20 20) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6018,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3726,Z6977,(R u80 Z387 80)⟩,⟨Z1191,(R (R Z4728 u60 60) u124 124),Z1191,Z1191⟩,⟨Z1949,(R Z5477 u120 120),Z1949,Z1949⟩,⟨Z2734,Z6194,Z2734,Z2734⟩⟩,⟨⟨Z564,Z4010,Z7208,Z564⟩,⟨Z1332,Z4874,Z1332,Z1332⟩,⟨Z2184,Z5620,Z2184,Z2184⟩,⟨(R Z2972 u60 60),Z6438,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,Z6681,(R u1 Z89 1)⟩,⟨Z924,(R Z4312 u20 20),Z7547,Z924⟩,⟨(R u93 Z1497 93),Z5210,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),(R Z5853 u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z293,Z3572,Z6834,Z293⟩,⟨Z1095,(R (R Z4580 u60 60) u124 124),Z7754,Z1095⟩,⟨Z1762,(R (R Z5378 u20 20) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z6056,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z429,Z3794,Z7029,Z429⟩,⟨Z1215,(R (R Z4781 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5507 u60 60) u124 124),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R Z2781 u120 120),Z6246,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z618,Z4122,Z7242,Z618⟩,⟨Z1360,(R (R Z5070 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2238,(R (R Z5660 u60 60) u124 124),Z2238,Z2238⟩,⟨(R Z3023 u60 60),Z6478,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3395,Z6734,(R Z139 u99 99)⟩,⟨Z967,Z4362,(R Z7634 u99 99),Z967⟩,⟨(R u29 Z1556 29),Z5253,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3620,Z6865,(R Z323 u39 39)⟩,⟨Z1128,(R (R Z4662 u60 60) u124 124),Z7824,Z1128⟩,⟨Z1832,Z5418,Z1832,Z1832⟩,⟨(R u49 Z2591 49),Z6092,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z492,Z3830,Z7112,Z492⟩,⟨Z1239,(R Z4809 u120 120),Z1239,Z1239⟩,⟨(R u109 Z2122 109),Z5542,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),Z6282,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z708 80),Z4172,Z7332,(R u80 Z708 80)⟩,⟨Z1394,Z5108,Z1394,Z1394⟩,⟨Z2273,(R (R (R Z5702 u60 60) u120 120) u124 124),Z2273,Z2273⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6524,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3237,(R Z6582 u99 99),(R u65 Z29 65)⟩,⟨(R u80 Z813 80),Z4228,Z7378,(R u80 Z813 80)⟩,⟨(R u12 Z1425 12),Z5147,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2316 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3488,Z6772,(R u65 Z227 65)⟩,⟨Z1023,Z4476,Z7680,Z1023⟩,⟨(R u64 Z1624 64),Z5306,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2507 113),Z5990,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z365,Z3677,Z6920,Z365⟩,⟨Z1170,(R (R (R Z4712 u60 60) u120 120) u124 124),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5457,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2678 u124 124),Z6154,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z550,Z3979,Z7160,Z550⟩,⟨Z1304,Z4853,Z1304,Z1304⟩,⟨Z2171,Z5580,Z2171,Z2171⟩,⟨(R u113 Z2934 113),Z6410,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3284 64),Z6648,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4265 u20 20),(R Z7513 u99 99),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1474 29),(R (R Z5184 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),(R Z5813 u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z276,Z3536,Z6815,Z276⟩,⟨Z1039,(R (R Z4543 u60 60) u124 124),Z7725,Z1039⟩,⟨Z1729,(R (R (R Z5337 u20 20) u60 60) u124 124),Z1729,Z1729⟩,⟨(R u49 Z2524 49),Z6030,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z391,Z3737,(R Z6992 u99 99),Z391⟩,⟨Z1196,Z4754,Z1196,Z1196⟩,⟨(R u104 Z1962 104),(R (R Z5491 u60 60) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2749,Z6206,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z573 12),Z4030,Z7215,(R u12 Z573 12)⟩,⟨Z1341,(R (R Z4891 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2197,Z5633,Z2197,Z2197⟩,⟨Z2990,Z6450,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3359,Z6692,(R u1 Z99 1)⟩,⟨Z930,Z4319,Z7572,Z930⟩,⟨(R u29 Z1502 29),(R Z5218 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),(R Z5859 u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z297,Z3585,Z6842,Z297⟩,⟨Z1108,Z4588,(R Z7777 u99 99),Z1108⟩,⟨(R Z1786 u39 39),(R (R (R Z5387 u20 20) u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),Z6064,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3800,Z7047,(R u65 Z447 65)⟩,⟨(R Z1222 u20 20),(R Z4792 u20 20),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5521,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2785,Z6254,Z2785,Z2785⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4132,Z7251,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1370,(R (R Z5084 u20 20) u120 120),Z1370,Z1370⟩,⟨Z2242,(R (R Z5677 u60 60) u124 124),Z2242,Z2242⟩,⟨Z3042,Z6488,Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z173,Z3432,Z6741,Z173⟩,⟨Z971,Z4401,Z7641,Z971⟩,⟨(R u29 Z1566 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z5954,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3637,Z6871,(R u103 Z333 103)⟩,⟨Z1137,Z4671,Z7846,Z1137⟩,⟨(R Z1840 u40 40),Z5424,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2612 113),Z6106,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3849,Z7122,(R Z506 u76 76)⟩,⟨(R Z1250 u120 120),Z4816,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2138,Z5549,Z2138,Z2138⟩,⟨(R u64 Z2842 64),Z6354,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4178 u60 60) u124 124),Z7337,(R Z722 u94 94)⟩,⟨Z1401,(R (R Z5112 u60 60) u124 124),Z1401,Z1401⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z5714 u60 60) u124 124),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6542,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39499 ok39499)
