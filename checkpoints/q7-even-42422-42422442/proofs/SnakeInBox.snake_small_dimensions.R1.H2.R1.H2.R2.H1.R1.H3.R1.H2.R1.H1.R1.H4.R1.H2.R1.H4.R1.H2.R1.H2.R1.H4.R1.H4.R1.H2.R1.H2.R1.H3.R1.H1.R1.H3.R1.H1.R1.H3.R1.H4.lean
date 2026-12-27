import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s36060 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 8707754992490189996044) (lf 57349)) (node (lf 1400875) (lf 918833290969448500) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 109964048269376) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 698140415546802196) (lf 16443613413) (lf 16443613413))) (node (node (lf 4899086345) (lf 3473723) (lf 96766955749396) (lf 4899086345)) (node (lf 1450033) (lf 1117009266760155220) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 9371810775139363586092) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1130504672680280102) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013723795) (lf 3277175) (lf 7305793448880598712356) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 954862082686615568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482325) (lf 9150593966940080570422) (lf 16443482325) (lf 16443482325)) (node (lf 132507124990184) (lf 1130534361642156102) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 319523) (lf 11677491246) (lf 135253084520516) (lf 319523)) (node (lf 2056383) (lf 9150404801462079504412) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 882790748243132424) (lf 8389402717) (lf 8389402717)) (node (lf 136905775308983) (lf 91268592222216) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1335443) (lf 3293453) (lf 7305586271203111387150) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 963877534855512118) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 138551887888456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1071941933398343700) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740152582149) (lf 3342661) (lf 129752305074196) (lf 24740152582149)) (node (lf 132503030849709) (lf 1144052854756982908) (lf 132503030849709) (lf 132503030849709)) (node (lf 61028197523471) (lf 8855256906177794457646) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 16845684774) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954862087519248530) (lf 3408255) (lf 107763280150566) (lf 954862087519248530)) (node (lf 101717107859607) (lf 1135012667535654928) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650899) (lf 9372062987713613070400) (lf 16577650899) (lf 16577650899)) (node (lf 68727329415253) (lf 1130537662727225452) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15369412773) (lf 14227767363) (lf 15369412773) (lf 15369412773)) (node (lf 4094009373) (lf 95669054717996) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1130485979237498892) (lf 16980353181) (lf 16980353181)) (node (lf 66528440393785) (lf 9002902895471056437256) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 6789194530728616263694) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 1116998271643877440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035945575395639430) (lf 17046683726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820872) (lf 1130511268676403222) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 774704907278172292) (lf 3424599) (lf 96767089967126) (lf 774704907278172292)) (node (lf 16308936883) (lf 12214255632) (lf 16308936883) (lf 16308936883)) (node (lf 7584096329) (lf 7822284277342989189172) (lf 7584096329) (lf 7584096329)) (node (lf 62129856700463) (lf 16845766704) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1543675913) (lf 112161125400592) (lf 8781532981377116962864) (lf 1543675913)) (node (lf 4362543159) (lf 138546787237904) (lf 4362543159) (lf 4362543159)) (node (lf 16711950549) (lf 9150539935839179931724) (lf 16711950549) (lf 16711950549)) (node (lf 139104933028021) (lf 6124949611188743929864) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282290311) (lf 16913031292) (lf 12282290311) (lf 12282290311)) (node (lf 4362592303) (lf 112161863598126) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 1130537656284774412) (lf 876647) (lf 876647)) (node (lf 2056315) (lf 7231790286609372577804) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764917767) (lf 3178801) (lf 130851414065166) (lf 4764917767)) (node (lf 97318524510351) (lf 954875284275494988) (lf 97318524510351) (lf 97318524510351)) (node (lf 13490512009) (lf 136355548954736) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803273) (lf 828752501791981604) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9346855575561) (lf 3342691) (lf 135249997512726) (lf 9346855575561)) (node (lf 101716973740181) (lf 918828887084204048) (lf 101716973740181) (lf 101716973740181)) (node (lf 8929188018558074372242) (lf 7896071254737473241142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144046262788374702) (lf 1130512371275055172) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10478164980977407000588) (lf 783715955829489692) (lf 127555697705016) (lf 10478164980977407000588)) (node (lf 16711688377) (lf 10469621788) (lf 16711688377) (lf 16711688377)) (node (lf 1810643) (lf 9372026971011221946454) (lf 1810643) (lf 1810643)) (node (lf 69827109511271) (lf 81372987424776) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 12416589989) (lf 900815593925050414) (lf 12416589989) (lf 12416589989)) (node (lf 1441187619047702576) (lf 123157382692916) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 828747553117241358) (lf 1990819) (lf 1990819)) (node (lf 1139548161054572732) (lf 9002749775282748817420) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 127552744914956) (lf 1106053)) (node (lf 11611234443) (lf 963877534721294388) (lf 11611234443) (lf 11611234443)) (node (lf 97926090784102505085681668) (lf 117660629778496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 747682760227078164) (lf 16443547813) (lf 16443547813))) (node (node (lf 109960357789828) (lf 3375425) (lf 101165002326036) (lf 109960357789828)) (node (lf 35737416622097) (lf 1144030864524427348) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306960629957) (lf 9150485875051465343020) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 1130512369261789222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 3539321) (lf 8707755005684329529380) (lf 1220629)) (node (lf 31339772698647) (lf 864791188308672528) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416725) (lf 9372080996614564446262) (lf 16443416725) (lf 16443416725)) (node (lf 132507124957360) (lf 1130538759688732742) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1368227) (lf 12886237248) (lf 127556637229126) (lf 1368227)) (node (lf 1400987) (lf 900805692616146972) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 1044920334828765192) (lf 6241820701) (lf 6241820701)) (node (lf 140204310323415) (lf 7231952413996934955016) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 872488965) (lf 3375385) (lf 6493992582353198022670) (lf 872488965)) (node (lf 130303739125901) (lf 1116999922186387510) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834058006599) (lf 117661435084876) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 1107970730417373204) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3293511) (lf 135249863294996) (lf 42334217805837)) (node (lf 12953460909) (lf 819740897712504848) (lf 12953460909) (lf 12953460909)) (node (lf 5302231057) (lf 8855301942174068244526) (lf 5302231057) (lf 5302231057)) (node (lf 139104127590573) (lf 891809493645049904) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838659603) (lf 3539327) (lf 127554489745446) (lf 5838659603)) (node (lf 105015642742935) (lf 1008916274136809488) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650887) (lf 8855355999663247949896) (lf 16577650887) (lf 16577650887)) (node (lf 66528305913909) (lf 1130537662861443182) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8412526040113556504708) (lf 15033172003) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559213) (lf 112161729380396) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 792718755963994124) (lf 6376054863) (lf 6376054863)) (node (lf 13872496543863466164280) (lf 8781713103371979554824) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 8781478919489890746382) (lf 11074183301)) (node (lf 61026184060967) (lf 918844288233209928) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 136353669906516) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044872) (lf 1130531059885998102) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7527046286980775231620) (lf 3440987) (lf 9076626829067826954262) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 638992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473472877428808) (lf 7822320306140008218676) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 69826438094895) (lf 1130512370469748792) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 153933104447496) (lf 123156241842192) (lf 108863462883376) (lf 153933104447496)) (node (lf 66524816023605) (lf 1144030862041055248) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354475983060) (lf 1080980466318344270) (lf 136354475983060) (lf 136354475983060)) (node (lf 139104664461525) (lf 76974940848136) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 127005875364007) (lf 810742501865848876) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341871) (lf 123156980039726) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 16845471756) (lf 1925349) (lf 1925349)) (node (lf 2072827) (lf 9076464693983683182604) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208302727) (lf 3277107) (lf 7305586274501646270484) (lf 11208302727)) (node (lf 131403384971431) (lf 1117004868713644108) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595131529) (lf 139654620758136) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 1130512369127571492) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1140973577) (lf 3309929) (lf 7305658340891777351716) (lf 1140973577)) (node (lf 103916265447589) (lf 1144008871808172048) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995510293) (lf 8855337975369133785142) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946281) (lf 1071964473856475204) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537312397) (lf 900809546141335580) (lf 134152767569976) (lf 10537312397)) (node (lf 516147) (lf 136349911810076) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 137998641618964) (lf 1827027) (lf 1827027)) (node (lf 69826975260759) (lf 8559964864919107715080) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15637880997) (lf 95668451000366) (lf 15637880997) (lf 15637880997)) (node (lf 12953575601) (lf 139650057355316) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 891797947900542990) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529118) (lf 6789194529629104635916) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 135249326424076) (lf 1597573)) (node (lf 8633859947400709554314) (lf 1116999922052169780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111747322053) (lf 139650862661696) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 1130504671472320532) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3506497) (lf 9076680871163843870740) (lf 13624254603)) (node (lf 62126769446957) (lf 1135024766928781398) (lf 62126769446957) (lf 62126769446957)) (node (lf 990904631520952460) (lf 1135001672419491884) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057873101) (lf 1071947981182058534) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5704491029) (lf 3391869) (lf 8707908128071660404772) (lf 5704491029)) (node (lf 65424633258023) (lf 1116992771199516688) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 7822338327135587500096) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 1071984265065775208) (lf 16443662547) (lf 16443662547))) (node (node (lf 10773132750418740527108) (lf 13422362691) (lf 129757942218856) (lf 10773132750418740527108)) (node (lf 1548349) (lf 9150503880653881835548) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1130537656016338952) (lf 15101305037) (lf 15101305037)) (node (lf 9372063017957968363734) (lf 101164197019656) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 8560027918612425900046) (lf 2483134469)) (node (lf 103915460010125) (lf 1144021519950659638) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217785703672605851654) (lf 138552156323916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 738675561106538518) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017453136398098436) (lf 3244369) (lf 8560027923010472411158) (lf 81000834017453136398098436)) (node (lf 1080969475564880044) (lf 85767141687312) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7584096335) (lf 9371846805035894243374) (lf 7584096335) (lf 7584096335)) (node (lf 9298240007368016167084) (lf 1130533260654116912) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782145171) (lf 548880) (lf 7305739412282139934768) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 954875276826345488) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 9298113886230101524552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 16846274670) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10846928735012479320070) (lf 16107044899) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12685058205) (lf 123156845821996) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 1130511268005314572) (lf 17114603743) (lf 17114603743)) (node (lf 16712130805) (lf 134149546344456) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1006706695) (lf 3375405) (lf 8781532962685419290638) (lf 1006706695)) (node (lf 34637770711055) (lf 1008916280780783688) (lf 34637770711055) (lf 34637770711055)) (node (lf 7047028805) (lf 131955757547606) (lf 7047028805) (lf 7047028805)) (node (lf 16175145191) (lf 1130537656955863062) (lf 16175145191) (lf 16175145191))) (node (node (lf 81605370723237347941498886) (lf 3440993) (lf 107762206408726) (lf 81605370723237347941498886)) (node (lf 64325255864357) (lf 16107044880) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473472743178256) (lf 7822338320538517733428) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 140203907735783) (lf 1071957876786708536) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269787) (lf 131954482479120) (lf 135251742343216) (lf 1269787)) (node (lf 12416639157) (lf 1144052852273938448) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 1117024657037197390) (lf 778333) (lf 778333)) (node (lf 9298276040563618513076) (lf 7305550239107557474312) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11208532105) (lf 94568939372588) (lf 11208532105) (lf 11208532105)) (node (lf 12819292335) (lf 139649654702126) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 698140415144149006) (lf 1925351) (lf 1925351)) (node (lf 2072701) (lf 7305586270103599759372) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355835527) (lf 3506485) (lf 7305649324896429572116) (lf 13355835527)) (node (lf 131403384938639) (lf 1144026466477916236) (lf 131403384938639) (lf 131403384938639)) (node (lf 7181279307) (lf 8855220876281263800364) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 1130537657895387172) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288473613) (lf 3195245) (lf 7231916400593078714404) (lf 3288473613)) (node (lf 134702591025301) (lf 918829986595848208) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 7896125297933001785398) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584194665) (lf 1107993270875504708) (lf 7584194665) (lf 7584194665))) (node (node (lf 8117414155484147122316) (lf 954852741669879836) (lf 9076689904751377694788) (lf 8117414155484147122316)) (node (lf 1564861) (lf 7379472334386467536924) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 698134917183275016) (lf 1728715) (lf 1728715)) (node (lf 140204444672243) (lf 7231862342004387381256) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15637815433) (lf 1080971124630487086) (lf 15637815433) (lf 15637815433)) (node (lf 869299194305118384) (lf 12214452278) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 1071941932995690510) (lf 7315693605) (lf 7315693605)) (node (lf 115457101795695841518534718) (lf 96766418878476) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 81373390077966) (lf 1597575)) (node (lf 59926672416805) (lf 864791194952532022) (lf 59926672416805) (lf 59926672416805)) (node (lf 125908377247941) (lf 117661166649416) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 1130512368053829652) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 108861583835156) (lf 7453250302387237781643)) (node (lf 11216124826914795126800) (lf 1135039058432458864) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5302214727) (lf 7084369475098456277038) (lf 5302214727) (lf 5302214727)) (node (lf 130307900154029) (lf 1107976778201088038) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626117) (lf 3506557) (lf 6789194543922755797030) (lf 99516339626117)) (node (lf 101717107957927) (lf 105558351282192) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672278) (lf 9298113881832055013440) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16309182643) (lf 1130538761970434152) (lf 16309182643) (lf 16309182643))) (node (node (lf 12148121765) (lf 1335374) (lf 134156257230956) (lf 12148121765)) (node (lf 8389140541) (lf 9298113862040845713436) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 698136016963354636) (lf 16980353237) (lf 16980353237)) (node (lf 9372063017957162926262) (lf 9002893888271801679880) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 90169483231246) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 954868685058244672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575462789314) (lf 15033172046) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 792718756635082774) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 3391829) (lf 6789194535126662774806) (lf 95118293049477)) (node (lf 7717953587) (lf 1144000075715018768) (lf 7717953587) (lf 7717953587)) (node (lf 5167980561) (lf 7379517383576880857140) (lf 5167980561) (lf 5167980561)) (node (lf 9298240007367613317292) (lf 1107982275759226928) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117659959222418) (lf 95668450738192) (lf 9002839867066505691184) (lf 117659959222418)) (node (lf 1515577) (lf 1144026463994478608) (lf 1515577) (lf 1515577)) (node (lf 15101255881) (lf 9372081006510169096264) (lf 15101255881) (lf 15101255881)) (node (lf 139104664576181) (lf 16846323828) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88859811120685952352403462) (lf 16643981379) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091037) (lf 139649520484396) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 1130533258238197772) (lf 1843423) (lf 1843423)) (node (lf 16712114409) (lf 9002650696090946486284) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1543626759) (lf 3408175) (lf 8781695092272004923406) (lf 1543626759)) (node (lf 91277957943850287122169894) (lf 1135017070347386952) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13490512069) (lf 131956428636256) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 10403102742) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95667109314694) (lf 3162467) (lf 127553416003606) (lf 95667109314694)) (node (lf 93089501971846011145191444) (lf 783720896249823248) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 9150593965840568942644) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 1130538758749208632) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269907) (lf 10469531676) (lf 9076680890955053170744) (lf 1269907)) (node (lf 16711622839) (lf 100066027552796) (lf 16711622839) (lf 16711622839)) (node (lf 778267) (lf 9150666041026793046100) (lf 778267) (lf 778267)) (node (lf 9298276040562678857908) (lf 6789068426640514777096) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15637815463) (lf 1116987276527599660) (lf 15637815463) (lf 15637815463)) (node (lf 1581121) (lf 112162266251316) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 747682759824424974) (lf 1990891) (lf 1990891)) (node (lf 114852565098911132447113276) (lf 6493992581253686394892) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 7305658332095684329492) (lf 7305658333200028598407)) (node (lf 8781442908838841073806) (lf 136352529055822) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 7084369473998944649260) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 16845668388) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 3482023) (lf 96768029491236) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 819754091852234768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416787) (lf 1135007169977630774) (lf 16443416787) (lf 16443416787)) (node (lf 132507192107241) (lf 1044943975603830854) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15033958556) (lf 1134996726765027356) (lf 127556503011396) (lf 15033958556)) (node (lf 2056381) (lf 7527082315773431414812) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 1130485978969063432) (lf 1663131) (lf 1663131)) (node (lf 140204444672215) (lf 6494001586253917896712) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1044931881714614408) (lf 819754099167117364) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 614467) (lf 131953610063926) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1130538755930636302) (lf 15906709733) (lf 15906709733)) (node (lf 1148555359906676926) (lf 8707691942095406694412) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 108861046964236) (lf 90117)) (node (lf 3154485291) (lf 918841538447507508) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 112163071557696) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1130485979774369812) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205138888510980100) (lf 3506491) (lf 7305739396888977145876) (lf 9740205138888510980100)) (node (lf 35737416622125) (lf 1117009268907638868) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871749) (lf 7527172396562072010796) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 882796796832153638) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161207443) (lf 3342711) (lf 8560172045895129923620) (lf 14161207443)) (node (lf 1499191) (lf 1116991671687872528) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 9150666024534118629430) (lf 14832803989) (lf 14832803989)) (node (lf 1085498367919587504) (lf 1098987171132375110) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 352291) (lf 12080930868) (lf 8707908146763358076998) (lf 352291)) (node (lf 1466539) (lf 9371765730346996776988) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 1130511267736879112) (lf 6510321693) (lf 6510321693)) (node (lf 140204310421719) (lf 6789194527430081380360) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1597587) (lf 3162383) (lf 9076473702282449567758) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 1008906383028650038) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412670170696942895236) (lf 139651399532616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 1130534358286712852) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 3162439) (lf 130851816718356) (lf 24740957921293)) (node (lf 12953460911) (lf 1144052856904466556) (lf 12953460911) (lf 12953460911)) (node (lf 5302231113) (lf 9150404811357684154414) (lf 5302231113) (lf 5302231113)) (node (lf 139104396091565) (lf 1130504673351368752) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087049461892) (lf 3441023) (lf 8560181054193896308774) (lf 954862087049461892)) (node (lf 135802102669479) (lf 1144019866924613648) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134423) (lf 9372081002112122585152) (lf 14430134423) (lf 14430134423)) (node (lf 68727329415221) (lf 15838961772) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15369281669) (lf 14362632278) (lf 15369281669) (lf 15369281669)) (node (lf 8389107757) (lf 100067101294636) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 738675560435449868) (lf 6510338135) (lf 6510338135)) (node (lf 66528440295481) (lf 108860778528776) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 9002803819577788989454) (lf 10000375941)) (node (lf 1433647) (lf 1135012670153392192) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 117661971955796) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044900) (lf 891797948437413910) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 918820095354028164) (lf 3490135) (lf 7231952421693516349462) (lf 918820095354028164)) (node (lf 12282388627) (lf 12885426192) (lf 12282388627) (lf 12282388627)) (node (lf 6510157841) (lf 9150449850652492824628) (lf 6510157841) (lf 6510157841)) (node (lf 69826438324271) (lf 882806692436803640) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3825393685) (lf 112163272884240) (lf 107763951239216) (lf 3825393685)) (node (lf 66524816023607) (lf 139646433083408) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711852233) (lf 9371900864724097204300) (lf 16711852233) (lf 16711852233)) (node (lf 136905641205973) (lf 6789032397843495747592) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15503646887) (lf 17046986878) (lf 15503646887) (lf 15503646887)) (node (lf 8523358271) (lf 11677581358) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 1107970729880502284) (lf 942183) (lf 942183)) (node (lf 1024123) (lf 7305577262904345001996) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4765048839) (lf 3211569) (lf 134149948997646) (lf 4765048839)) (node (lf 97318524477583) (lf 1008918479804039244) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147913) (lf 138554572243056) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712081641) (lf 1130504672546062372) (lf 16712081641) (lf 16712081641))) (node (node (lf 26939175854093) (lf 3178857) (lf 6494001601647080685604) (lf 26939175854093)) (node (lf 134702591025331) (lf 1080958476085461008) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 9150449851752004452406) (lf 1744981) (lf 1744981)) (node (lf 1144046262788341934) (lf 1044942876092203076) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10478164998020038606868) (lf 810737553593761820) (lf 9003074058645175894072) (lf 10478164998020038606868)) (node (lf 1116998273120780468) (lf 116558702215196) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810635) (lf 9298276037806919712880) (lf 1810635) (lf 1810635)) (node (lf 69827109511255) (lf 6124994647185017716744) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11879620745) (lf 900827139535339566) (lf 11879620745) (lf 11879620745)) (node (lf 1441187619047669808) (lf 131953475846196) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 1130504671069667342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139548160517701820) (lf 90169349013516) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 129751768203276) (lf 1138821)) (node (lf 15772000427) (lf 1008913530995081268) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 131954281152576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1130494775867523092) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3408193) (lf 7305793440084505690132) (lf 1006739467)) (node (lf 62126769446959) (lf 1008923977362178134) (lf 62126769446959) (lf 62126769446959)) (node (lf 121509793800333) (lf 9150503889449974857772) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630988) (lf 1044926383417786406) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1946329107) (lf 3187075) (lf 8781541981979301953572) (lf 1946329107)) (node (lf 65424767508519) (lf 918834384642424848) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 8855337980866691924032) (lf 121510330671253) (lf 121510330671253)) (node (lf 132506990739632) (lf 13288824902) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1400995) (lf 12885450816) (lf 129755660517446) (lf 1400995)) (node (lf 2056363) (lf 7822320292945868685340) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 1130531058946473992) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323383) (lf 7305739390291907379208) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1409359877) (lf 3408153) (lf 6789140487533087719438) (lf 1409359877)) (node (lf 97318390243469) (lf 1135007172595253302) (lf 97318390243469) (lf 97318390243469)) (node (lf 56630687899719) (lf 123158993305676) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577847527) (lf 1130538756333289492) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 3342663) (lf 6125057705276382412822) (lf 80999653353768227677749252)) (node (lf 16174686381) (lf 864776894657298448) (lf 16174686381) (lf 16174686381)) (node (lf 6510207049) (lf 9371810776238875213870) (lf 6510207049) (lf 6510207049)) (node (lf 130307497500845) (lf 1130512369932877872) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3691175943) (lf 89620666875920) (lf 130853024677926) (lf 3691175943)) (node (lf 135801968320663) (lf 1080973869248479248) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430036119) (lf 9298077857433082495048) (lf 14430036119) (lf 14430036119)) (node (lf 68727329300565) (lf 1108016360619688046) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1368103) (lf 15033720928) (lf 1368103) (lf 1368103)) (node (lf 12953559197) (lf 11543363628) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 828747552983023628) (lf 8523604055) (lf 8523604055)) (node (lf 1693419988264484920) (lf 9003074032256896827400) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 13221666949) (lf 3260711) (lf 9076626824669780443150) (lf 13221666949)) (node (lf 61026184060943) (lf 109962102161480) (lf 61026184060943) (lf 61026184060943)) (node (lf 7047028807) (lf 138552693194836) (lf 7047028807) (lf 7047028807)) (node (lf 13282196226605860028488) (lf 1130533258909286422) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 918828892453707908) (lf 3318163) (lf 101165136543766) (lf 918828892453707908)) (node (lf 1482805) (lf 14227767312) (lf 1482805) (lf 1482805)) (node (lf 12396644405983100600336) (lf 8265042163909842763828) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 110620845065368920025317422) (lf 1044936279022436408) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 153935386165268) (lf 123158389325840) (lf 127555160834096) (lf 153935386165268)) (node (lf 8120639541) (lf 1135039055815114768) (lf 8120639541) (lf 8120639541)) (node (lf 136353804878024) (lf 1135023662652096590) (lf 136353804878024) (lf 136353804878024)) (node (lf 139104664461493) (lf 6051171642093026263048) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8486322024707295297670) (lf 819749701120606252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575607) (lf 131953073193006) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 698139315632504846) (lf 1990885) (lf 1990885)) (node (lf 2089211) (lf 81373255860236) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13355786375) (lf 3375413) (lf 9002686729286012026900) (lf 13355786375)) (node (lf 131403384971407) (lf 1117004870861127756) (lf 131403384971407) (lf 131403384971407)) (node (lf 15638012041) (lf 139654889193596) (lf 15638012041) (lf 15638012041)) (node (lf 109412288176133265261412394) (lf 1044925283906158628) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3288473615) (lf 3342697) (lf 8560036937906308562980) (lf 3288473615)) (node (lf 103916265447573) (lf 819750793317302288) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 9150485880549023481910) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211049) (lf 1130534361507938372) (lf 7584211049) (lf 7584211049))) (node (node (lf 12684861589) (lf 900827138327379996) (lf 135252279214136) (lf 12684861589)) (node (lf 516139) (lf 138548935098396) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 96767426125872) (lf 1827019) (lf 1827019)) (node (lf 69826975162455) (lf 8707538817509052563464) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 15637717129) (lf 107214061289518) (lf 15637717129) (lf 15637717129)) (node (lf 12953559225) (lf 105565330604086) (lf 12953559225) (lf 12953559225)) (node (lf 7047258181) (lf 1130512367651176462) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902529086) (lf 7305703363693911605260) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 6051198666989325418510) (lf 1138823)) (node (lf 1417261) (lf 1135006073083625524) (lf 1417261) (lf 1417261)) (node (lf 125907840344261) (lf 112163608428616) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 882790749048438804) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3522881) (lf 107762072190996) (lf 11476787339)) (node (lf 62125695672337) (lf 1117015865977405536) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062962225558880396) (lf 8855446056262632734764) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873069) (lf 1130534359494672422) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5704687637) (lf 3416479) (lf 127554355527716) (lf 5704687637)) (node (lf 65424633159703) (lf 1135007169977434128) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1116998268757852224) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 1130534363923857512) (lf 16443662515) (lf 16443662515))) (node (node (lf 10773348923200854310916) (lf 13423370312) (lf 130857453863016) (lf 10773348923200854310916)) (node (lf 4362575925) (lf 9371864809538799108124) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 1130538755527983112) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957968363702) (lf 7305793433487435923464) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 8781388847497343172622) (lf 4630618117)) (node (lf 130304812884133) (lf 900827140743299136) (lf 130304812884133) (lf 130304812884133)) (node (lf 98531217821732469624815622) (lf 139651667968076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 747680004065943574) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 3293521) (lf 90170020102166) (lf 95118293049483)) (node (lf 1466419) (lf 954848888546885648) (lf 1466419) (lf 1466419)) (node (lf 6510206993) (lf 1116988373153202222) (lf 6510206993) (lf 6510206993)) (node (lf 8855504637150434525356) (lf 1071953478740197424) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145159) (lf 1597456) (lf 8560118009296671146032) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 1080976068271767568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101255893) (lf 9298122893429356281928) (lf 15101255893) (lf 15101255893)) (node (lf 136905641320661) (lf 1108019659154571380) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10847144912193109418018) (lf 16107462768) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16980091061) (lf 131952938975276) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 891797947766325260) (lf 17114587351) (lf 17114587351)) (node (lf 136905775554745) (lf 135249057988616) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1543577607) (lf 3391789) (lf 107761669537806) (lf 1543577607)) (node (lf 61027123585063) (lf 1080973872671359048) (lf 61027123585063) (lf 61027123585063)) (node (lf 4899512329) (lf 136353804124246) (lf 4899512329) (lf 4899512329)) (node (lf 16712016103) (lf 1107970730551590934) (lf 16712016103) (lf 16712016103))) (node (node (lf 9961593105863934074886) (lf 3490145) (lf 8560181045397803286550) (lf 9961593105863934074886)) (node (lf 64325255864341) (lf 16643981328) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 9371864822732938641460) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 1130534360702631992) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 237595) (lf 138549404860432) (lf 7305793459875714990136) (lf 237595)) (node (lf 136901614297269) (lf 94568469331996) (lf 136901614297269) (lf 136901614297269)) (node (lf 761939) (lf 1135039055815114830) (lf 761939) (lf 761939)) (node (lf 9298276040563618382004) (lf 8707502788712033533960) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15637733541) (lf 954857689941966892) (lf 15637733541) (lf 15637733541)) (node (lf 17114325175) (lf 100067638165556) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 675618017685717006) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347516) (lf 8707538819708075819020) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208417415) (lf 3522869) (lf 8560027921910960783380) (lf 11208417415)) (node (lf 131404458745999) (lf 116561319460942) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772262603) (lf 9371729710346070769708) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1107975678689460260) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288473609) (lf 3244397) (lf 7305703376888051138596) (lf 3288473609)) (node (lf 134702859460773) (lf 95662746484752) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308434414017740820) (lf 9371864823832450269238) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129722695729) (lf 1130538759554515012) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15101075613) (lf 954870333855924252) (lf 108864805060676) (lf 15101075613)) (node (lf 1548467) (lf 9150359765465805717532) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 639585915689353224) (lf 2056403) (lf 2056403)) (node (lf 136905775538391) (lf 7305649318299359805448) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15637880969) (lf 1135002774548742190) (lf 15637880969) (lf 15637880969)) (node (lf 1597507) (lf 116560447045686) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 1130534357884059662) (lf 7852564549) (lf 7852564549)) (node (lf 1148555360443678942) (lf 7231952416195958210572) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1204363) (lf 3326217) (lf 6051207674188580175886) (lf 1204363)) (node (lf 59926672416781) (lf 900827140072210486) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111747289221) (lf 123158724870216) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 1044920335634071572) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3227973) (lf 8707908119275567382548) (lf 1155085)) (node (lf 11216124835161333678096) (lf 1144046257687216240) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731143) (lf 7379517380278345973806) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091621) (lf 1130538757541249062) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136348821) (lf 3539325) (lf 7305703377987562766374) (lf 117110136348821)) (node (lf 135802102669491) (lf 954868679756480528) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104419007622332438) (lf 9150548936441364922432) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9224480056519836713138) (lf 15570526312) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11611185285) (lf 639043) (lf 135255768875116) (lf 11611185285)) (node (lf 4094074925) (lf 9150548916650155622428) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 1130481581190922252) (lf 14832803997) (lf 14832803997)) (node (lf 9372058511608756486326) (lf 107761266884616) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 6789149494732342476814) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 963875884313002048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 963880284776317062) (lf 16107044942) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642343) (lf 1130500273559961622) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479093893) (lf 3424597) (lf 7231916392896497319958) (lf 112710479093893)) (node (lf 92487031301390908245950482) (lf 11543085072) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7584096333) (lf 7527091336166825705524) (lf 7584096333) (lf 7584096333)) (node (lf 1957999) (lf 1130538758212337712) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 100066497314832) (lf 9076626843361478115376) (lf 963870385950048390)) (node (lf 35737953558581) (lf 116553870327824) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711950551) (lf 1008918473160114252) (lf 16711950551) (lf 16711950551)) (node (lf 134706483601589) (lf 16510050422) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282355879) (lf 16912449571) (lf 12282355879) (lf 12282355879)) (node (lf 9298023808193998979228) (lf 100067235512366) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843421) (lf 1071941932861472780) (lf 1843421) (lf 1843421)) (node (lf 16712114361) (lf 78074720927756) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 9003056021156922195982) (lf 2617368583)) (node (lf 91277957880799342247591950) (lf 1144024267454660680) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595147973) (lf 136354475212896) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145189) (lf 16845553686) (lf 16175145189) (lf 16175145189))) (node (node (lf 11678113930) (lf 3195235) (lf 129752439291926) (lf 11678113930)) (node (lf 93091568025198314593337364) (lf 810742494416699408) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 9372080995515052818484) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374758) (lf 12349300792) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1269899) (lf 13087506460) (lf 107764488110136) (lf 1269899)) (node (lf 12953526453) (lf 105563585773596) (lf 12953526453) (lf 12953526453)) (node (lf 614427) (lf 9298239993616737894484) (lf 614427) (lf 614427)) (node (lf 2023543) (lf 7231790284410349322248) (lf 2023543) (lf 2023543))) (node (node (lf 12416508041) (lf 1135001675037114412) (lf 12416508041) (lf 12416508041)) (node (lf 11806208975238779568176) (lf 12080234548) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 1130494775464869902) (lf 1925315) (lf 1925315)) (node (lf 139104664527037) (lf 6789140486433576091660) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1122313) (lf 3359035) (lf 9002758786880050085908) (lf 1122313)) (node (lf 8781505959783715651726) (lf 138551552344142) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7315497029) (lf 7527136367765052981292) (lf 7315497029) (lf 7315497029)) (node (lf 1941613) (lf 792724804284579878) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3277173) (lf 7305739405685070168100) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 864790088797028368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916693) (lf 8855401025763917086774) (lf 14295916693) (lf 14295916693)) (node (lf 132507192107185) (lf 1130531063107223622) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1835200) (lf 1135014318951071772) (lf 129755526299716) (lf 1835200)) (node (lf 1564851) (lf 810733700068573212) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1130494775062216712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204444672183) (lf 7305658325498614562824) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1044936279761125512) (lf 864790095440904244) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 680003) (lf 136351656640566) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 9529679886) (lf 16443580645) (lf 16443580645)) (node (lf 9408965512754617893054) (lf 9076626823570268815372) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 8707908114877520871436) (lf 90119)) (node (lf 3020251147) (lf 954862087988478004) (lf 3020251147) (lf 3020251147)) (node (lf 1613893) (lf 12885540928) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 738675560972320788) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490004103) (lf 3522875) (lf 8560117993903508357140) (lf 13490004103)) (node (lf 26941189365777) (lf 1135023665269669972) (lf 26941189365777) (lf 26941189365777)) (node (lf 112713566560397) (lf 900814488709169196) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 1130511269750145062) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161436819) (lf 3424633) (lf 107763145932836) (lf 14161436819)) (node (lf 31339772796967) (lf 1135006070465789968) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416773) (lf 9372026953419035902006) (lf 16443416773) (lf 16443416773)) (node (lf 1085498367919587504) (lf 1130537660177088582) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 417827) (lf 12215148598) (lf 9003056051943247773766) (lf 417827)) (node (lf 1466523) (lf 7527136358968959959068) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 891797947497889800) (lf 6241820749) (lf 6241820749)) (node (lf 140204310421687) (lf 7305703361494888349704) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 82472901722126) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 1080963977066709046) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172895966150788) (lf 13690847308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 1098963531162615828) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143965709) (lf 3211591) (lf 9076897043945958047764) (lf 42333143965709)) (node (lf 16174686383) (lf 10469212176) (lf 16174686383) (lf 16174686383)) (node (lf 6510207053) (lf 9371765740242601426990) (lf 6510207053) (lf 6510207053)) (node (lf 132507057627309) (lf 882802294390292528) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087519248516) (lf 3473791) (lf 108862791794726) (lf 954862087519248516)) (node (lf 135802102669463) (lf 918844280247222288) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038151) (lf 918844280381472840) (lf 14967038151) (lf 14967038151)) (node (lf 68727597867093) (lf 16846258284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99517413499013) (lf 14362001475) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107741) (lf 105564659515436) (lf 8389107741) (lf 8389107741)) (node (lf 6510338127) (lf 747682759690207244) (lf 6510338127) (lf 6510338127)) (node (lf 66528306077753) (lf 8707908112678497615880) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 96766553096206) (lf 11074117765)) (node (lf 26941189349415) (lf 1135014321366990912) (lf 26941189349415) (lf 26941189349415)) (node (lf 4899528773) (lf 123159530176596) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960349040712) (lf 1130512368188047382) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828891447050372) (lf 3539287) (lf 7305739397988488773654) (lf 918828891447050372)) (node (lf 16308953267) (lf 13422362640) (lf 16308953267) (lf 16308953267)) (node (lf 7583899665) (lf 9298023803242437673012) (lf 7583899665) (lf 7583899665)) (node (lf 61030076637231) (lf 1130511270958104632) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3825393673) (lf 13086867472) (lf 8707755012281399296048) (lf 3825393673)) (node (lf 8120639543) (lf 1117009263874179088) (lf 8120639543) (lf 8120639543)) (node (lf 16711950537) (lf 9150548943038434689100) (lf 16711950537) (lf 16711950537)) (node (lf 136905641205941) (lf 7305541231908302716936) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15503515783) (lf 17046683715) (lf 15503515783) (lf 15503515783)) (node (lf 4228309039) (lf 116559910174766) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 1130538755796418572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1040507) (lf 8559955859918876213260) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 135249460641806) (lf 9597689991)) (node (lf 131403519221927) (lf 1080976071694614604) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638012101) (lf 139654083887216) (lf 15638012101) (lf 15638012101)) (node (lf 16175145161) (lf 882795697320525860) (lf 16175145161) (lf 16175145161))) (node (node (lf 1140973581) (lf 3211625) (lf 6789149506826970382372) (lf 1140973581)) (node (lf 134702322573477) (lf 1116987273641295888) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 9371810780636921724982) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144045712696983726) (lf 1130531062973005892) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10478164998020038606860) (lf 819744752848519196) (lf 129754720993336) (lf 10478164998020038606860)) (node (lf 516157) (lf 117658213859356) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 9372063014101892137072) (lf 2056413) (lf 2056413)) (node (lf 69827109511223) (lf 7231799291609604079624) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15637815461) (lf 918829992434565166) (lf 15637815461) (lf 15637815461)) (node (lf 1441187618913452080) (lf 136351522422836) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876069) (lf 882790748645785614) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 6789149493632830849036) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 130851279847436) (lf 1204357)) (node (lf 11745452171) (lf 1080962877555081268) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 136352327729216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 792718756500865044) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722763) (lf 3440961) (lf 8560172037099036901396) (lf 9597722763)) (node (lf 62125695688721) (lf 1117010368419266646) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886822541) (lf 9371864818334892130348) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 1130531060959739942) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46731190509587) (lf 3219847) (lf 9002902910864219226148) (lf 46731190509587)) (node (lf 65424767508503) (lf 100060793061392) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 9150485886046581620800) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 16845946950) (lf 7986913395) (lf 7986913395))) (node (node (lf 1466531) (lf 13422362659) (lf 134153707094086) (lf 1466531)) (node (lf 2056347) (lf 918820091125661724) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 1130533257969762312) (lf 6241755165) (lf 6241755165)) (node (lf 140204310192311) (lf 8560117987306438590472) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 7231862345302922264590) (lf 2483101701)) (node (lf 130304007577765) (lf 1135014320695902262) (lf 130304007577765) (lf 130304007577765)) (node (lf 56630687948871) (lf 131955086458956) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 10403086356) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 3178833) (lf 6493992586751244533782) (lf 81000833945388945089052676)) (node (lf 132504104607917) (lf 900805692213133328) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583948873) (lf 8855337970971087274030) (lf 7583948873) (lf 7583948873)) (node (lf 139104127393965) (lf 1044931880975925296) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838659591) (lf 107212852920336) (lf 134151559610406) (lf 5838659591)) (node (lf 7010591510958326464662) (lf 1135017065582231568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650839) (lf 954873077803106376) (lf 16577650839) (lf 16577650839)) (node (lf 68727329169461) (lf 1130538762373087342) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30239724199943) (lf 15033172035) (lf 30239724199943) (lf 30239724199943)) (node (lf 16980123837) (lf 116559775957036) (lf 16980123837) (lf 16980123837)) (node (lf 8523604047) (lf 1130504670935449612) (lf 8523604047) (lf 8523604047)) (node (lf 1693419988130267192) (lf 129751499767816) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 101164599672846) (lf 13221798021)) (node (lf 25841409253391) (lf 109964249645128) (lf 25841409253391) (lf 25841409253391)) (node (lf 4899528713) (lf 139652204838996) (lf 4899528713) (lf 4899528713)) (node (lf 136905372803303) (lf 1071941933532561430) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 43433863553039) (lf 3375457) (lf 7305793441184017317910) (lf 43433863553039)) (node (lf 64324987412517) (lf 14362001424) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716463577138528272) (lf 8855337974269622157364) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 140203907735787) (lf 1130531062167699512) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 153935386165256) (lf 131948911812624) (lf 129754184122416) (lf 153935386165256)) (node (lf 8120705081) (lf 1135043453861691408) (lf 8120705081) (lf 8120705081)) (node (lf 136354475983048) (lf 1144030862041055310) (lf 136354475983048) (lf 136354475983048)) (node (lf 139104664330421) (lf 6789041405042750504968) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11879637157) (lf 864785697394393132) (lf 11879637157) (lf 11879637157)) (node (lf 12953575599) (lf 136351119769646) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 1130484879860072462) (lf 1876163) (lf 1876163)) (node (lf 2056435) (lf 6789077436038792790028) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 82473304375316) (lf 10134610055)) (node (lf 105015105872015) (lf 1135019267223158860) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044945627757707400) (lf 7084333445201925619756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 1071946881670430756) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175837705) (lf 3391851) (lf 91270471270436) (lf 26939175837705)) (node (lf 101716973625493) (lf 864786790262095888) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879364) (lf 9298059833138968330294) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856913457) (lf 1098986071620747332) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684861581) (lf 918841536836894748) (lf 8560181070686570725444) (lf 12684861581)) (node (lf 417835) (lf 139648446742556) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 138005084799003) (lf 2056415) (lf 2056415)) (node (lf 69826975031351) (lf 9002686722688942260232) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12416589961) (lf 954858789453594670) (lf 12416589961) (lf 12416589961)) (node (lf 12953559217) (lf 109963377180726) (lf 12953559217) (lf 12953559217)) (node (lf 7047258149) (lf 1044920335231418382) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902398014) (lf 9002803818478277361676) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 6789068429939049660430) (lf 1204359)) (node (lf 26941055131685) (lf 1144013272338382900) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713432342661) (lf 13422411848) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 1130511268542185492) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3547567) (lf 8560181044298291658772) (lf 13624270987)) (node (lf 62126769446929) (lf 1135030264486920288) (lf 62126769446929) (lf 62126769446929)) (node (lf 1062970472097464460) (lf 9372062976718496792620) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 1098969578946330662) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46732801187861) (lf 3441021) (lf 134151425392676) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1144014369366392848) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672326) (lf 1144019866924728384) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880275) (lf 1099005862830047336) (lf 16577880275) (lf 16577880275))) (node (node (lf 10773348927598900822020) (lf 13691543628) (lf 134155988795496) (lf 10773348927598900822020)) (node (lf 4362575917) (lf 1080949679992717340) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 10402988040) (lf 15101304989) (lf 15101304989)) (node (lf 9372063017957968232630) (lf 8560172030501967134728) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 9002749776382260445198) (lf 2483200005)) (node (lf 130303739076749) (lf 918839888039215168) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821735768159698950) (lf 14227767374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 747682760361295894) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093899) (lf 3342673) (lf 7305658333195195957270) (lf 112710479093899)) (node (lf 3691421747) (lf 1080949679992307728) (lf 3691421747) (lf 3691421747)) (node (lf 7583948817) (lf 1135002771931119662) (lf 7583948817) (lf 7583948817)) (node (lf 9298240007368015970476) (lf 1130534360165761072) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100065692762246) (lf 94568939094032) (lf 8707691961886615994416) (lf 100065692762246)) (node (lf 9076653869361651826838) (lf 1117004865827602448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430150857) (lf 9371909869724328706120) (lf 14430150857) (lf 14430150857)) (node (lf 136905641320629) (lf 1130538762775740532) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10847144907794593103878) (lf 16107044931) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12684992669) (lf 136350985551916) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 1130512367516958732) (lf 1843297) (lf 1843297)) (node (lf 16712130793) (lf 6051171644292049518604) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 9002902898769591320590) (lf 2617319431)) (node (lf 61026049777679) (lf 1117002669690388552) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259970569) (lf 138552827412566) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 1130538756467507222) (lf 15638257865) (lf 15638257865))) (node (node (lf 95667109314694) (lf 3514795) (lf 108861718052886) (lf 95667109314694)) (node (lf 33538661720085) (lf 16912449552) (lf 33538661720085) (lf 33538661720085)) (node (lf 7718215763) (lf 954862082686828596) (lf 7718215763) (lf 7718215763)) (node (lf 140203907735727) (lf 1130537659237564472) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 221203) (lf 139648916504592) (lf 8560172056890246201400) (lf 221203)) (node (lf 12953526455) (lf 95667980976156) (lf 12953526455) (lf 12953526455)) (node (lf 1007709) (lf 1144046255204073550) (lf 1007709) (lf 1007709)) (node (lf 9150688575524852891828) (lf 9002650693891923230728) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12416589991) (lf 1008900885470511148) (lf 12416589991) (lf 12416589991)) (node (lf 17114325167) (lf 105565196386356) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 1130485979371716622) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675216444) (lf 82472767504396) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 9002749779680795328532) (lf 13355901063)) (node (lf 7010555477762724118670) (lf 117660831105102) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 7379508371979579588652) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 11006148635) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035244958226898321416) (lf 3244399) (lf 8560081973902582349860) (lf 10035244958226898321416)) (node (lf 134702322458773) (lf 1080959575597105168) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509764628) (lf 1080963973643878454) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7584194609) (lf 13154607172) (lf 7584194609) (lf 7584194609))) (node (node (lf 1573020) (lf 1080953531236483100) (lf 9003056050843736145988) (lf 1573020)) (node (lf 1548459) (lf 9371720694350722990108) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 698136016694919176) (lf 1728667) (lf 1728667)) (node (lf 136905775538359) (lf 8707601867903835865096) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 828759099600830600) (lf 1144009973803499566) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 565315) (lf 117659958689846) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1098963530759962638) (lf 7852564517) (lf 7852564517)) (node (lf 1148555360443678910) (lf 7305739392490930634764) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335435) (lf 3195149) (lf 6124994650483552600078) (lf 1335435)) (node (lf 59926403915789) (lf 918834390481076278) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172896167502018) (lf 131954818023496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 1130531059751780372) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740152582155) (lf 3260741) (lf 9003056024455457079316) (lf 24740152582155)) (node (lf 11879702701) (lf 1135043456478969976) (lf 11879702701) (lf 11879702701)) (node (lf 5302181903) (lf 819750794927980590) (lf 5302181903) (lf 5302181903)) (node (lf 132507057823949) (lf 11140382747) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 810733704834072708) (lf 3359103) (lf 96768163708966) (lf 810733704834072708)) (node (lf 105015777091751) (lf 1080969471201902608) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248573974) (lf 9371909865326282195008) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007157) (lf 16846225512) (lf 2007157) (lf 2007157))) (node (node (lf 15369347237) (lf 1597518) (lf 135255903092846) (lf 15369347237)) (node (lf 4094074909) (lf 9371909845535072895004) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 698139315498287116) (lf 16980353229) (lf 16980353229)) (node (lf 2039929) (lf 8560181037701221892104) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 9076545759876487626766) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 1008911880586788928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1035937878814244998) (lf 16643981390) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642341) (lf 1130504671606538262) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552835717) (lf 3539285) (lf 7305703369191469744150) (lf 112711552835717)) (node (lf 12282405043) (lf 11677319184) (lf 12282405043) (lf 12282405043)) (node (lf 6510190609) (lf 7896026217641687826484) (lf 6510190609) (lf 6510190609)) (node (lf 69826572574799) (lf 11811553307) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117659959222406) (lf 105564055535632) (lf 101166881374256) (lf 117659959222406)) (node (lf 3825655861) (lf 131948912164880) (lf 3825655861) (lf 3825655861)) (node (lf 16711868617) (lf 1080976068271784012) (lf 16711868617) (lf 16711868617)) (node (lf 139104933028069) (lf 16846340214) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745419399) (lf 16912769148) (lf 11745419399) (lf 11745419399)) (node (lf 1564735) (lf 105564793733166) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1130534357749841932) (lf 843877) (lf 843877)) (node (lf 16712016057) (lf 6124985642184786214924) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 127552879132686) (lf 4764852231)) (node (lf 91277957943850287122169870) (lf 1144024269602144328) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 138553498501216) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016101) (lf 747687708499165220) (lf 16712016101) (lf 16712016101))) (node (node (lf 11678113926) (lf 3260771) (lf 130851950936086) (lf 11678113926)) (node (lf 93091568025198314593222676) (lf 864785690750451728) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 7379562420672666271798) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 16845832248) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1286173) (lf 774708756574732316) (lf 8781541992974418231352) (lf 1286173)) (node (lf 136902151184565) (lf 109961632350236) (lf 136902151184565) (lf 136902151184565)) (node (lf 104576584825608356753915930) (lf 8855446079352376918102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440377431) (lf 7305577260705321746440) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 15637880999) (lf 819750800632234030) (lf 15637880999) (lf 15637880999)) (node (lf 11806208975238779568176) (lf 116560312827956) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 792718756098211854) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703836) (lf 7305649320498383061004) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1140924423) (lf 3391803) (lf 91269397528596) (lf 1140924423)) (node (lf 8781505959783715618958) (lf 139648916504654) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5167947789) (lf 864785691690139692) (lf 5167947789) (lf 5167947789)) (node (lf 62129722712109) (lf 1130500274633703462) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 12013707411) (lf 3342709) (lf 8560118002699601379364) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 918833285130780688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 9298122883533751631926) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074417) (lf 1130533262130511942) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15033958556) (lf 11544059948) (lf 130855037943876) (lf 15033958556)) (node (lf 1564843) (lf 9297969746852769595420) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 792718755695558664) (lf 1810525) (lf 1810525)) (node (lf 136905775440087) (lf 8707610875103090622472) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1044936280432230536) (lf 900818892459933748) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1614019) (lf 138550679928886) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 10403037198) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 101164465455116) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 9076842996352382992396) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 954870335466537012) (lf 11745468587) (lf 11745468587)) (node (lf 46734412161093) (lf 116561118134336) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1130493676355878932) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004101) (lf 3350935) (lf 9002839851673342902292) (lf 13490004101)) (node (lf 62125695688749) (lf 1135023667417153620) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886871693) (lf 8855337969871575646252) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792429613) (lf 891803996086911014) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 8560181053094384680996) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 1144013269854748688) (lf 65424767508531) (lf 65424767508531)) (node (lf 14295802005) (lf 9298276005921082507318) (lf 14295802005) (lf 14295802005)) (node (lf 132507124990128) (lf 1107994370387132486) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1351843) (lf 12214362166) (lf 9076843028238220197958) (lf 1351843)) (node (lf 2056371) (lf 7527172387765978988572) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 1130512367248523272) (lf 8389369941) (lf 8389369941)) (node (lf 135805995245751) (lf 96766150443016) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1089541) (lf 3408145) (lf 6125057700878335901710) (lf 1089541)) (node (lf 130303739125925) (lf 1116992774085738550) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630279) (lf 116561923440716) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1130537656821645332) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217707533) (lf 3227975) (lf 134150351650836) (lf 42334217707533)) (node (lf 132504104607919) (lf 810733698323546128) (lf 132504104607919) (lf 132504104607919)) (node (lf 7583948877) (lf 864786791201767470) (lf 7583948877) (lf 7583948877)) (node (lf 139104127590605) (lf 1130511270421233712) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 3506559) (lf 8707908129171172032550) (lf 1237015)) (node (lf 100617327796375) (lf 109956397858832) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038103) (lf 7822338331533634011208) (lf 14967038103) (lf 14967038103)) (node (lf 68727597867061) (lf 1099009161364930670) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125906229502117) (lf 14362894422) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 109962706092076) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 1130494775330652172) (lf 8523620447) (lf 8523620447)) (node (lf 1693419988264583224) (lf 127552476479496) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 7305739393590442262542) (lf 13221601413)) (node (lf 26941189316623) (lf 918844280247222307) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259987013) (lf 131955623329876) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 1044920335768289302) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 918828892453707914) (lf 3359067) (lf 9002839852772854530070) (lf 918828892453707914)) (node (lf 16308920467) (lf 13690830864) (lf 16308920467) (lf 16308920467)) (node (lf 7584096273) (lf 7527172400960118521908) (lf 7584096273) (lf 7584096273)) (node (lf 69826438291503) (lf 891813891691561016) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3825377289) (lf 116561319460880) (lf 9002902917461288992816) (lf 3825377289)) (node (lf 4362543157) (lf 1135023662652096528) (lf 4362543157) (lf 4362543157)) (node (lf 123159665344712) (lf 9371909871923351961676) (lf 123159665344712) (lf 123159665344712)) (node (lf 136905641074869) (lf 8707493781512778776584) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100617059360903) (lf 783720904101576748) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341879) (lf 117659421818926) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 10403020812) (lf 1892581) (lf 1892581)) (node (lf 1007723) (lf 8707529812508821061644) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 7231799298206673846292) (lf 10134560903)) (node (lf 131403519221903) (lf 1080976073842098252) (lf 131403519221903) (lf 131403519221903)) (node (lf 13490495625) (lf 138555109113976) (lf 13490495625) (lf 13490495625)) (node (lf 16712016073) (lf 891802896575283236) (lf 16712016073) (lf 16712016073))) (node (node (lf 26939175854089) (lf 3228009) (lf 7231871364596804927524) (lf 26939175854089)) (node (lf 134702322573461) (lf 1135001672419213328) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327672045637) (lf 7896107283534492270646) (lf 64327672045637) (lf 64327672045637)) (node (lf 1974385) (lf 1130533261996294212) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663780156267462668) (lf 864780749122306076) (lf 130854232637496) (lf 85837127663780156267462668)) (node (lf 499763) (lf 131951865233436) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 9372081032898448162936) (lf 1810587) (lf 1810587)) (node (lf 66528440148023) (lf 7305586267904576503816) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12416491657) (lf 918841538044854318) (lf 12416491657) (lf 12416491657)) (node (lf 12953575609) (lf 138550545711156) (lf 12953575609) (lf 12953575609)) (node (lf 7315726437) (lf 1130511268139532302) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 91268860657676) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 134149814779916) (lf 1335429)) (node (lf 15772016811) (lf 1116991674574110772) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943859833552900) (lf 138551351017536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1130500273425743892) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3473729) (lf 9002893894868871446548) (lf 11476770955)) (node (lf 35737416605713) (lf 1135024764781297750) (lf 35737416605713) (lf 35737416605713)) (node (lf 1062970472097464516) (lf 1080958476085739564) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091627) (lf 1130533259983028262) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3557007381) (lf 3375485) (lf 108862657576996) (lf 3557007381)) (node (lf 30239992635415) (lf 954863182198259728) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 918839882334961728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 1130533264412213352) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351717) (lf 13423108168) (lf 135253218738246) (lf 1351717)) (node (lf 9224227824150015983770) (lf 7822338307344378200092) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 1130534357481406472) (lf 8389369885) (lf 8389369885)) (node (lf 135805189939383) (lf 9002839845076273135624) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 7305649321597894688782) (lf 4630585349)) (node (lf 130304007577741) (lf 1144014371850010678) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834057990151) (lf 136353133035596) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 16845537300) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 3211601) (lf 7305649325995941199894) (lf 81000834017446539126980612)) (node (lf 16174817457) (lf 918820090991050768) (lf 16174817457) (lf 16174817457)) (node (lf 5302198289) (lf 9150485876150976970798) (lf 5302198289) (lf 5302198289)) (node (lf 9298240007368016167116) (lf 1130531061630828592) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838921751) (lf 1335312) (lf 135251071254566) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 112155421147152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 1080973869248528456) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434528969722038816768052) (lf 15973179502) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 56628540203047) (lf 15033983072) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685058221) (lf 117659287601196) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 882790748511567884) (lf 15101321431) (lf 15101321431)) (node (lf 136905775554793) (lf 130851011411976) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1105927) (lf 3326247) (lf 7305793436785970806798) (lf 1105927)) (node (lf 61026049810471) (lf 963880284506996808) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259986953) (lf 123159664394326) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 1130534358420930582) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961448974183116652550) (lf 3408225) (lf 8560172038198548529174) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 15033171984) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473472877395984) (lf 9150485879449511854132) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 132507192090799) (lf 1130533261190987832) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 153935386148872) (lf 131952334995472) (lf 130853695766576) (lf 153935386148872)) (node (lf 106115288719541) (lf 1144050653250650128) (lf 106115288719541) (lf 106115288719541)) (node (lf 136354475966664) (lf 1008923970718318670) (lf 136354475966664) (lf 136354475966664)) (node (lf 9298276040563618513108) (lf 7231763262812585050120) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416508069) (lf 900814494413422636) (lf 12416508069) (lf 12416508069)) (node (lf 17114341567) (lf 138550143057966) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 675618011243266062) (lf 1876131) (lf 1876131)) (node (lf 2056427) (lf 7231799293808627335180) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 6125057704176870785044) (lf 11208351879)) (node (lf 131404458746023) (lf 1135019269370642508) (lf 131404458746023) (lf 131404458746023)) (node (lf 5302231115) (lf 783720898397323308) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1098968479434702884) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957193) (lf 3539307) (lf 6789194542823244169252) (lf 1140957193)) (node (lf 134702591025317) (lf 900815587817930768) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200348022960848916) (lf 9371846809433940754486) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7584210993) (lf 1130537660042870852) (lf 7584210993) (lf 7584210993))) (node (node (lf 14832345229) (lf 107212853329948) (lf 9002902928456405270596) (lf 14832345229)) (node (lf 94905178124558540946620442) (lf 7084324429206577840156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 2056219) (lf 1826971) (lf 1826971)) (node (lf 113038991888536552793096246) (lf 82472499068936) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15637881009) (lf 1080959579020197934) (lf 15637881009) (lf 15637881009)) (node (lf 12953526449) (lf 112162400469046) (lf 12953526449) (lf 12953526449)) (node (lf 7315693637) (lf 1130531059349127182) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544365527102) (lf 9076590794773249785868) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 8559955861018387841038) (lf 1335431)) (node (lf 26941055082509) (lf 1144021519816441908) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907571875973) (lf 116561655005256) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 891797948303196180) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3178821) (lf 9002902902068126203924) (lf 13624500363)) (node (lf 11215908654132681342992) (lf 1117024659922944112) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1062970472097415308) (lf 7379508373079091216430) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639725) (lf 1130537658029604902) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626131) (lf 3473789) (lf 135250937036836) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 918839882200645648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617996332616565440534) (lf 9150539929242110165056) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880243) (lf 1108013062084804712) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414894044026257412) (lf 13690830915) (lf 135255500439656) (lf 88255274414894044026257412)) (node (lf 4362575901) (lf 8855392004271011168284) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 16845438984) (lf 14832804045) (lf 14832804045)) (node (lf 9150697582724241866934) (lf 8707745983091911983112) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 9076536752677232869390) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 105564055650368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127007083520135) (lf 14362001486) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076870068535266164902) (lf 1130494776001740822) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835723) (lf 3375445) (lf 91269531746326) (lf 112711552835723)) (node (lf 3557187603) (lf 1116978477548142608) (lf 3557187603) (lf 3557187603)) (node (lf 7583932489) (lf 7084369478396991160372) (lf 7583932489) (lf 7583932489)) (node (lf 9298226494919463764140) (lf 1130537658700693552) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117657878806662) (lf 107213926793232) (lf 8781478938181588418608) (lf 117657878806662)) (node (lf 9076653868811560468630) (lf 1135019264605519888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711868629) (lf 9150666034429723279432) (lf 16711868629) (lf 16711868629)) (node (lf 139104664576213) (lf 16375832692) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10847144912192639614982) (lf 16644333688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16980091053) (lf 138550008840236) (lf 16980091053) (lf 16980091053)) (node (lf 193520556818524) (lf 1044920335097200652) (lf 193520556818524) (lf 193520556818524)) (node (lf 16712130745) (lf 6789041407241773760524) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 108861181181966) (lf 4764803079)) (node (lf 91276186993368266130636814) (lf 1117002671837872200) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7047028745) (lf 139652339056726) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803301) (lf 10066550806) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597698182) (lf 3539297) (lf 8707908120375079010326) (lf 9597698182)) (node (lf 64324987297813) (lf 17046683664) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 9298113875234985246772) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 1107986673805738040) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286299) (lf 10940022812) (lf 8707746009480191049784) (lf 1286299)) (node (lf 136902151184567) (lf 98966515908636) (lf 136902151184567) (lf 136902151184567)) (node (lf 778323) (lf 1144052852273938510) (lf 778323) (lf 778323)) (node (lf 9298262528114529304756) (lf 78074452492296) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11879637129) (lf 1080958479508570156) (lf 11879637129) (lf 11879637129)) (node (lf 1144019871287656622) (lf 109963242962996) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892515) (lf 738675560569667598) (lf 1892515) (lf 1892515)) (node (lf 14020088513050138345532) (lf 6125057699778824273932) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 90169885884436) (lf 13356032135)) (node (lf 8781505959783715651750) (lf 131954482479182) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1053954476615417994) (lf 7527082324569524437036) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772246187) (lf 11007123492) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 3285391) (lf 9002803831672416895012) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1144009971319816208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916741) (lf 1116992771199713334) (lf 14295916741) (lf 14295916741)) (node (lf 7584161841) (lf 16845930564) (lf 7584161841) (lf 7584161841))) (node (node (lf 1835164) (lf 1116982328255512604) (lf 9076843027138708570180) (lf 1835164)) (node (lf 1548443) (lf 7379508363183486566428) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 1130484879457419272) (lf 2056395) (lf 2056395)) (node (lf 140204444672231) (lf 90169080578056) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1044936280432230564) (lf 1144021519413788718) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 581699) (lf 123157516910646) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1107970730014720014) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443547838) (lf 8560117989505461846028) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597579) (lf 3244301) (lf 6789077437138304417806) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 954863187500105782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7822338331541218279556) (lf 136352864600136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 1130533258775068692) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888523) (lf 3293509) (lf 127553281785876) (lf 24740957888523)) (node (lf 106114751783085) (lf 1135043458626453624) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731087) (lf 7896026214343152943150) (lf 7449731087) (lf 7449731087)) (node (lf 132507057823917) (lf 11141341222) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954848892909928580) (lf 3383707) (lf 101166210285606) (lf 954848892909928580)) (node (lf 135802505339063) (lf 1116998268757737488) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134471) (lf 9298276011418640646208) (lf 14430134471) (lf 14430134471)) (node (lf 66528306159701) (lf 1130534364192292972) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12148056197) (lf 14228414548) (lf 135256305746036) (lf 12148056197)) (node (lf 8389107765) (lf 9372062967922403770396) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 698140415009931276) (lf 14832738461) (lf 14832738461)) (node (lf 66528440393833) (lf 8707754990291166740488) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 91268994875406) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1080969474624847936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486466154191170060422) (lf 16912449614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 882790749182656534) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552966797) (lf 3359063) (lf 8560081966206000955414) (lf 112711552966797)) (node (lf 12148170899) (lf 12080021520) (lf 12148170899) (lf 12148170899)) (node (lf 7583932433) (lf 9150404814656219037748) (lf 7583932433) (lf 7583932433)) (node (lf 69826572574767) (lf 11812429872) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870385950048390) (lf 109964249595920) (lf 7305793455477668479024) (lf 963870385950048390)) (node (lf 66524279136309) (lf 136347495546896) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101239497) (lf 1144026463994495052) (lf 15101239497) (lf 15101239497)) (node (lf 139104933028053) (lf 5239505895649074839560) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15503581351) (lf 16912449603) (lf 15503581351) (lf 15503581351)) (node (lf 4362592311) (lf 109962840309806) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 1098963530625744908) (lf 876645) (lf 876645)) (node (lf 1121531563521933496) (lf 6789068428839538032652) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617434119) (lf 3522863) (lf 129751902421006) (lf 2617434119)) (node (lf 97318524510375) (lf 112163272900684) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012103) (lf 139653010145376) (lf 15638012103) (lf 15638012103)) (node (lf 15638241481) (lf 792723704772952100) (lf 15638241481) (lf 15638241481))) (node (node (lf 95667109314694) (lf 3309923) (lf 134150485868566) (lf 95667109314694)) (node (lf 101716973740197) (lf 900814488306286608) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 864791189248278582) (lf 16309182611) (lf 16309182611)) (node (lf 1080995317913796782) (lf 891820488761327684) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10478020865789331144716) (lf 878296495806578716) (lf 108863999754296) (lf 10478020865789331144716)) (node (lf 16711622837) (lf 112160655638556) (lf 16711622837) (lf 16711622837)) (node (lf 1827037) (lf 9150666042126304673878) (lf 1827037) (lf 1827037)) (node (lf 66528440377399) (lf 8559955857719852957704) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 15637733513) (lf 864786796906020910) (lf 15637733513) (lf 15637733513)) (node (lf 1441187619047702584) (lf 117659824472116) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 1130500273023090702) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703804) (lf 8560027917512914272268) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1140924421) (lf 3440955) (lf 7305703368091958116372) (lf 1140924421)) (node (lf 8781505959233624260750) (lf 1008922877850550356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7315496973) (lf 8855301941074556616748) (lf 7315496973) (lf 7315496973)) (node (lf 68726792478765) (lf 828753601303609382) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 3252619) (lf 101166076067876) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 98961281417232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319253) (lf 9371909859828724056118) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507057856689) (lf 1071965573368102982) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 303139) (lf 11678277678) (lf 134153572876356) (lf 303139)) (node (lf 1564827) (lf 7896026204447548293148) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1130504670667014152) (lf 6510321749) (lf 6510321749)) (node (lf 136905775440055) (lf 9002758780282980319240) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1044936280432214152) (lf 900827139937992756) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1630403) (lf 139650191573046) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 16845488142) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 107761535320076) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p36060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c5e38786070bc54c563038505253946ce1fe91b2a5af010c0b492d6a6270c4c97f5311910e23ac321530f87de05d2986c61d0a2610ca985c8cb10310cd6318806b087d0cce199837b066949fe0bf927ea5ff060497f530983020c2c0db92af0c914c1e424882591fe2092982c52b087d4c0e006800902694c060048136a5ff185c02f81b6a5fb1c3c3d9879688730ffc21c430180e210f217ec30106e60bf297dc529087104f62b2855f07a61fda09cc13d002a04e23acc77b24b91d4e07d811c8d731d642e587528d6b1ae42e486b4a5f3164424b52f78f86162c05392790d12088447cc91710ab23e442a4d198e4e1ca468c52f58c2a191a979c60b03514bc6195832503ed13f627e857aa5df1c3c3a852ed8c0e1d42975c31f06360e3a974c3d106594b9e07d8136924b09743e28924a5cb221c47552e381f6048a970c11b05f54b7e33686b6a5bb023406a52db811a03123ccc70f0ea91e563ca85d30f31072e0c48633039549ce1e69272a5b324a4442c36f112a221243bc3171246241c43b52d7811a030a96ac15b02ae030a969c4d90e354b4604680d6a59f062c1048024a557015c95552cd861606da965c2430dbd4b2600b85e2a58f1884962c3f708614b0e1fb8063086523ee47b88faa5830af41c752bf86ee0e2411b52bd8096047a95dc1890c5e178a95cc6e110254ade081852309c14a662269298a56b091c5794b05a56a2c143928b00a56b1c9c3948b46907b020c41e92b3921a2052432c8ff10c94ac632281b5255f1b8447148b3919622ca953c90b10c14a6694c92a701054ab694888aca5570fdc21892a98106228c953c90b1025247648e891f116d4a961038274a54712cc69752a19daa0b3c71344ed89da4a7e48a88bb920e22ea94ec3fd08ce0104211529b8bc61f3438a857aa5330fdc0c08845114606dc3b3843299bb11943344911868a0d3466e43dd87820f72404c9111012233c2db4905922a1e9c405c80b12094a5e1cc87d2a52b0fd4205529390764a4648588a2a51f159c2bc8490832705fc0c947d38f861f4a946c06701114a2e13a86dea5131f0c1cf87d2a50f188c33452818f9a4a02942c3f50bd6114420552838dbe081c1c752818e2215ea93fc2cf0bda00d40ca527d8e9a1f82065c0fb023d031e063800b019549de93b85b68f1b1f2c2d9878d0fed49ee3e587710fed493e1e0924e8e931d2439b85e28fd31f143b187e8a4f30e8c34487d6a4ef0f8446988d511211f8e3e583cf0b621fdc31583ad0b261f8c3368124a4eb16c49385273840e0a7c13d52718f960f3c3fc526f8b3a1f8a092c7c90fc21f8c38786010bc50486090800d024949b6025841e9007006c00a80d69003001c4018800a4d719cc23b526780ea499a2b4c7cb0ee21fdc2b4871aa4d346ac466482d920e20b2933c3ff0a5e18c4220526587aa1fea931c5fd0839498637686110c91497e2f68192a4bb0f4c3fa525b8a12152292cc1370036035a92bc17b0b2a05d292ac2c5071d494e15e832ea49b493406a52518096048a927c39907c1493600d8136a4970ecc1db81a89723242c4714b7387ca2e440538b72a49303ec09d47fb8f961fea923c3fd030e013401252459be637c42bd5243a4762392920c60b009a108244fc8cb113d48fe09a923d8036035291dc90d107948e63878796a46f0b2c1b152358c4e48b2919c0fd071d48c607d884380920bd40914807900e210a04cc15b013148be04a80d688770ffc21d522d87fe10f2915c62d0c6a09da911c3ff244548a68fd8ddca44f035c00d8134a44b19b436d52238c6a10f2910c1890395487e0808134a43b03ec09a521b82ba05da90cc5d90ea1485e1ff8440a42b0ffc31a8440a427062431a81ca903f23fc40f48f391fe23ca908c70f0e9d21ce2c88490901f203c439520f8b2648361d9920b8f921f8a904c90d113122fe48f88bea40f20c446748539226214a902d1af119d230e46a88c2a4070a8c1f85201913e232c42051ff90de241c41947f58f961fd28fec899121a23928fdc15b01ad47e614a828b15dd47de393839f0fa947d633686b0a3e721bc4838914a3e3081c13b51ef8c4a19a28f6c2070d56067411c51eb8b8e1e4a8f4c5d30bb21b6a8f3c5c70b921b6a8f2c80d1231478e3158792a3870e848e151e1a356243a8ebc39d23ad477e19b838304fd47760c5818d071d46ee103823ca34b1f1435e91a4990f46ec595828f190d476e3e483b70d5a1f928dac7c32369476603680d6a3af1f0c2c787270fa947568db83dea3a7222c418c913106147468db83dca39f06648e6c3af046d21b6489886ca3971004201857aa393134c27851c789a614628e2c6830441470e2c786830fad470615e91bf840e0ebc1c751bd82a6163c0b151bb85220a5456f51b98f860d2439383dd0fa646de8d7888a9023204445f8518a36b163c3ea51b38c0e108a371c83b0dc3242c42240dd8dc2174437140db81b6004c06e48d992520f74449c80f1125217e407885e8fff1ffc46c85c4924b24943f751b184ba2496492885b91f2216a42bc91f10ad46be4898910a35b019406b51ab923e24728d4c09b0479469e1d78238a34b0f0c2d687ef19170f84572c91d123e2222406c80d106d209e4188913104d0f961f28c8b014a2b921f2c0a301522cd21f1c3e506ca0f8a8d1c473091d46861a083bf07c5) (ReplayFast.packedGroup 6 0x127c8855341a79e1884123930ca63347a43c85287a3ce4a1a98bc49d093640ca986c8ab109e06d2984c5b50f3a153297bd0f30dee441a94cc303027149f6839844b20e149e631a843ea4bf189c21f524d8c3e4a6291fc62b2631489e30b930889cb185c27251f78bce4e928f6c6172775471630c9340a3870e8c97b4cdd80da48fa48fc06d2499244e0369226921b0e8c8e2490b80a24eb2483c30b2709240602a934491ff0ff498b48f780c64db2477c3f7261923b6031938891c305fc92f48df8f8649e246ec7c924f91f8e3f192748fd316ac3f448d58bfa33720b1c15302c51f663e187d8832f05fc0cb419182fe06420cac17f032905960a9816482cf054c0b3415f82a6057a0b0c15302c110261fa8408881f0fd420741b9830206e20d8c181036110ce1fb8432836b06040da41b3830206ca3f5c7c50fd51fc63e287f08fdb1f143f648d3853a47b2465c7c3238522563e191f68fab1f0c3ea443587ee10d23ebc7c30fad1fbe3e287ee90f3225443c4839912a20e2443c8d511a5206e443881a900b232c40248a9919622a2410c8cb104121be483886e918f244c46347fd92261ff243fc91f10fd21d648f8874857723dc15d48c991ee2402458c8ff11612076486881c800f242c003466b91de19aa463c8ed0cd5171647085c49107237c2e2488191ba17122aec8c90ab921fe463855c86df220c1b7487d90fe0dba434c88106dd1ff643e836e857721a415d40078ffa001a402c805000d4f3e3108063279b127496253cb8c5a10e29c6c05d27194d260319348866b0ffc19a430187fe0c02979c18725e54b4e3e692d2a56f100c95b52c780c64b1a935c40124d549be3e4926ea4db0ff4936524b830e492a931c3fd24c5041e0ac81068e371f3438d4211831608423f9c7cb0fe51fde3e587f68ff31f2c3fc4477880211da0b8c15702e106a60c381a8883f0ff420f442587fa109233cc7cf0cf11f863e487e08fbf1f243ef47dd8f921f7221fc3ff087d0b260c682c889c3100c27047e58f921f928dac3a5236910861fe8420883b0ff420e53a18c624e82112c18b04491e361e9878ca42701dc909524187fa49028edc59d23b54f2602e8063204d4ee61c1837d065d090637386da836f185c0c093b9036d08ee11d837504814f1e22e922ca78b01ac91653c3803603029e0c06b277f18b491653698c264ee4989535588c20ffc2948334972319b435748458c2a21145c892f4a383180c9b448a387a2470241bc83706de2354441484f910e213a422c18107ee211445181b726aa10ca9dec51102754ac623a849491830c641c7489980ca0222274c00b01b113960c082490dda4ac2218d2af0c891036315866d0bc5102e01b83f7108e213c4868887113222ac205840d086610c427484e50b5211bc2ae88c10a314eee3d192cd27734abc323525980ce49629b1d31f0c8948e63d89238a5fb0c342898ce6a5f718c497d48b9922622e23d9c7b326c5142e319832325f913f628584fca76f0fd420653998f764e629dac181036d4dde0c0861726ed08963388224a7670ecc1c7534183024e3412a9340a7630384041444187fe11021ddc16d07754c760c0931ca75f141c2a5444180ee1102460c8c1120e23229d6c61726894eae0389216a75317ac30886ed0c894d8e387860726c5485603b9214a5cb206c9728644a74f4b9440d53a58de6191240cc8190532232c433530580ea4c129d1c4fb0af54e861ff80750a5e10fa9c2c0550c3e1e849c2539f82ba4e761ec817491e3243447848239216208a47ac8ff11e94a9e9538298a737037c1218298a6fb06049be53998a0a152a9a3c5fd268d23f6427872f110e23f29a3c507268d21ee48f887b06dd4d76313935ca72f0ebc17f534583024d129cac0830c420fdc40d8819110e232c455884d086604bc9a45393817e047a9c8c70f0f214e3e2fc866d0df21aca9c6c61909424b129c5c5d90dbd4e261849348a70f00f4044443d87fe189c231843ca70b4b3438689038ede240c427454f8a12153a9c1c3a9046d108e1fe8422a7034b14068c0d1104a229a9bfc5c90dbd4df60da829b254f4a9c422537b86ea09d29bcc03b01114dde18481b6a6d30ff40239368a6eb0d6c0ba53738a5a0c9409c52cd83024b329b8c16902e94c1631383ff08be4c129b7c5d50bae00929b6c3f706264c349a4932da65a22a29b5c3ff0bf2011c22d9369891a1082245c48b090a15ea9aec5fd26b909860b48043018508961308225012608429b3c7710bc54d9637c93589207221c48148db921a236c2e253638a1a0bc43aa536183020154966c61f25994d7e33686b2a6bb116c334535b87ea00bc20653598cda1b7a9abc6f90c461b7a9aac51126a70c0c09d534787fa4d1a9a8c6f90dbd4d3e98d86aea5674acc44c534d8302187c18981b6a697189c1ff845f08794d1e0259346a693060431081b6a68f11942115345848e06d29a1c24301bd4d06454932d03694cfe0b4933d8086032a988d311109d4cee00480190c0e1414211533982d24cde0048015266b141c08f5333a4122292998c50905e2048a997c7950f2e18ac93a532d91962132995c56b091d4ca6117848d01894c9e2f38646a64b18ac3cd93238bb21b92293c5270a4615ea990c647258a4c7e94888e2a63b09240da531b8bb21d3a98cc7930dae178a911c0772445)) (q (ReplayFast.packedGroup 6 0x302a12c2d1284950ae03a9234a85311e4a13c5f7252950962fa8194a7e717dc9f954238c3200a4077849b255550862398678a83f0af4198541d88864da2a0dc06d25a150660419417a57206d2a0ac45b084113a62748088a8271bdc2258644a81b11147da53f780b61b8c9a25363a6c64b129f8d29523fa19129f6c031042e064a9f5c037059e06529f4c05f06124ed29f3c52b27f9157645d855ca7bb00e4223819524864bd29edc5c724594f561d791baa7a748ec4728644a77722844038194a74b05a40bb53a380ca4de29bbc03f01114da62fb819324024eda9a9c37d047910f6035843ca683006c091532184ce036224bc26725b9124e2498563092d4c6637092f72692006c9a953098c42018c124849b26194bde31080630dc24d0c0da527d84e248e63179220a1f74fa445350398c2a2394471920925224a1425492c48a07140c9d1503185960482069c63301a5406e39885e281a70cac91c4059a07201640ef80d2845308a4809c67121f53f661e583f0915b00cc23e84cd115e22b4904929127e1034e06984431fb240c4233911300ba127430a92c52522238c80986f72035034602e938d0496034292bc2bd05ed43d61a0829a9fb33f6406950f1841e178a818c1d700b1406e87a90f10c2a4b1480d92912061443695692c48a1b1434212510784962bca881c6150bd64c82880c5d10d5d43f633a90fb811e0842877c3ab074e1d4a876c62b263143ae0ba925702e143a623d9284a1cf0f4c1c750e38b6a05da858c5930fb942be2da817aa15b019c973502f8c5a485a815c05f26ed3f6e2f5936880b3034c221805908c607c4876903921f23ed4887405980b2444a7dac05b2681016681c80d31f6a3f6c221805908c240ac87190e90dee1274856502b81a6110c30b90f9275a1bdc42686e11152238c9e7902a9fb740e40698fb508c2110c7ed902f21c643a437b849d00ba42b630a92c52522238c9f0846721cd40be2218617205e127497b90f3275a119c37091012063238c9f0502f80b64a6430b8443276a4f4c37092f711c640ae23393e12201406e37b90f89f6b034c22181ed1f6a406c81890eb21fa40ac2309106a0571274a04502982d2048280dd0391f6a034c87681ed21fe01642219377109a22a49e78fd988c2443a7dad0392166034c2218fb521da49f402d8fd925324ed2809d3e122093f6642688a9279e443a7dac46101a5133e2c8848e866b19b447f40d3a7de034c19a84cf203601a493c902f03be076c0eb9031205640a430a86f71fb22394473920911624de47da80f1114e40b402081432026141c2a3841f0b6a11e42684fd98c8a4f842f4902d262a40d2267c33503be4fbc0698335099e0164034927903b6075c887849d1fb203ac5934fd9a1ea43bc30a9379258a3f6445292912412238c45390f1262a43dc855c5e90f4a191a453c0332775133e858806924f242bc30a805d093a4b1494888e3114e22c40eb90ad01d61bdc26793090c910cd619a9038a0df0fc41b9832c866b0cd406993ef20de42aa872c5f3276d42ae0f990e5093a42ac876805d274a502487750e5a7f6443a837c1f1066940de60c812f17d90cd619a9038a06704bc21950278a0e108a19ad3fd01a60cd4813849d220e43a497b90f30c2e4eb437088e327c2191488085e9262a4432813d103164d3f6e857849d28190cd69fe80d327de07b48598059066a127488390e921f6185c9bb86e111c62b1407284b527ce3f7219ac1ed01a62c9c19a803b0112004c60c812f1fb605a481393d320de4392813d3f721f53f6e0ba82a901810cd607293eb1fba50247ed40d381a60cd4813806924f2077c9ed4335a7de034c80d833527f64fb49a3901303e6050c8154335a7b640c49ea806b066a4f7c30b9315206e40cc81a83130f3e1bac2f4931125fd034e06981df27b94fde0a19070a7bb034c0349279221e112c88953d786e20cda837c14320dd4cde0208fdf8bfa1082069cfdf03e243b4069910381d643e2069d3fd1fbe07c4887849d221e188406990f89fbf4ff48818fdf03da4f5c93e80eb01a61274887527d8c2e18848835103a1d2112c8754fdfa7fa440c98a804127de022499b8fdf27ba4fdc881933924f94cde9ee93f70612440c0729413266e2b02a09d3dd24fb050c93e5337802a141c99b812302d60af417c4fdf9fbe112c7ee541181d6034aa07c041281701ac04450ab80ba502c855540da156016c857940ba74a42b2a04c30927a5501e31287af2721501657f8b3f06922c62a01c5bd25295006458889a8c970a448d246498c9616f432453ff8a1a46ca9fec06b0875489e3d19226a7f701ac92f53f988ea0262734ce671cd215ea9fbd0b1089642ba8efc3d123bd4fd61c18336a7e711f494a53f1a52a16f496253ef80ce4a340068136a7db40bc222902ca7d703ac0728fd903ae3f5a9f4d1fd27c1440e881910708a244029f3c64527c2179c88091c122114f9630a92c4a75b016c9d653e38c2e06d2459c8b311d14f862f58644a7bf18b421f53dda1fa112c87d53dba062112c81753d98f3e190a9ebd0f3089643d29ead03108a240b2983d2ad099d034e02d8247036a4c1c06953d3a58e4f469969348a77711f494251038896111488153a58c42091c986d30d258d4e262f487a50c954e163018420a6db19743da87b90e36178a885d317205e) (q (ReplayFast.packedGroup 6 0x55bcaa28dd0ab0703cc373954d07fe56046d185ed005a55fc40a930b241248ec474819528b636940c495830c8a36bc308861308b236ecaba852927bd560e37386490f3a0b2c6d1802d0bda0ddc2b393b727524f8427187291b76183c3098dbf0cda55d409286b8aaff020c029957eab0355341ff815902b6061c01280491b3a0504abfd56f1b3d55360ac815b1b6655fc30a8057248e36bc017954d27c155fe6d18db3288b015ca22557d80c61392abdc08b01c6034625080d0aaf314a490b450b8a52142aabbd1fb1bc955d66e18e7328c24f4c02a80511e563a64aac8df69e77015c2194f2f9e6e3cec300870f1e5e3a7cab9c66d257555c61f88174aadf05642958136aadb17ac2f68ea5009a397aaafd55f0fc11cfe39f87e0aad70c2c4fc536f82b2056c9b755698ba21ada6e3cdc71d7d320e078847d15c12dc656f8b71014a320a6e3cdc71e45559e04580e3015d371e1bb8389047a371c10d85790ace125423f95669b0b11146c2556781e22b82aafc5fb2abd55968fd8decaac7120422a9294aac3110c22b93bf1df1517e6f4945f1d0d557e3dc8668aabb4a54aadd2b3010555660ad945eaaaf48ec43155559c7e3b0caa9c3212605554670b81471d8d553e0258e051cc305640a381411cc238c41908134aa9b4e9c041554b8496038c14c554981be4912aa3d5470496091c74855478af215bc2b385751bb20924922554582b6037aaa1ce83048e3792aa0c49d2a7554fe95c8082aa7b11fc23d8dae926f029449b553ba3f6366246ec59907662372a9cc0a902c954de348869d0bc554d62c091d50fad54ce1dc85a12a22482c3989526aa631f3c339857aaa5f062c0c48274aa5b0bd4a86552b841a09eaa94c3fd0802123aa93c69b0d1e178aa92c7390e96178aa91c5a7059a49a42db49258406033449255218ba6171c3aa4925850a0f243648924859b0f1c166551f817605c2a8ac2a52a2954761d080a302c9546e22984511f4d54667cd845722f1545e2cd873f2a2154560dd8278aa2719bc23b551187721f82a87d26b0af5537e2d094deaa130e541419508aa1b18240d4550b8ef209f62d987f684f309f41be8278aa13080c110550589a621fa65cc6d52a090cee19d8ccf068632e219dc349067633aaa83c5b12a0b0f543fc550395ca1fb2a80c593241546c636491b10fe153fe35d81ab079a09daa7ec85704ad53ee26e8106a9f30eb490554f7a74249e419754d1a9a22452a7ac3cb071d53ce2d99270a9430424a5054f18fc2482ca2ac60128aa1acaa77c58b0fad4b663e28765056a4b643f654ed8e2a1382a75c71728d1248e3d389230fd953a63bd87f6a9cf1afc3f554e5837609daa71c6090c0a1f92166c5a70599538610182870441537e1dc920aa9bb46aca5448df8b16237aa6bc85310da535aa6dc36905b5536633181fea9af08841b682daa9ab1d043f0535f8c024d7aa69c18f03f1534645d84f0a99f201444154cd8f0a1e2c349c69f0d26178aa53c5ab294d532e1e187eca95316b4a5454c99236520aa63c39f0e5a1f5228cc9270a312476269876309e224743f6549d876e5272a62c19905ed530e3148668a9831afc3f754bf857a0beaa5ec56b092952ee3018422a3a347443ea547b8b0e1e9ca3d87d4a97346dc3eb54b78ae21252a5ac3b72967164c3f051f3873e47cc3ea549d8b265272a58d1ab0fdd52be45e880f05b952b641c88bca957224c48454a98d7a1fbaa53c7630fd952961d2858f0cf61f5aa51c19905f1528638e82fa99cf1d94673549f8e4a1c9c664549d8d46482aa4dc76528fa1c94a40549987922efaa4bc62b0f2152563188438a9274a043aa54918d921fba6afc7650eda357aa47c10f02c547ce8f982daa91b24848d78894a9170bfca44c3830471521e1be8238a90b161c39287d4a9071c948da54818f4e248e405892289f313e42bd547f8eda1fb218bc12f062d51f61e382cd8eca1fb2111c2cd0445059e1cd8585015204540b3547b90162452493c8c3124d51e648a880b0f5951de23b857aa8eb08dc10586aea8e7142435c5471837609d285acc8f1a7a02a45ca4f7b80ea10ea7b1d0b51ef6018c0308f629ef742d47bd805f1ecd42d6029805500ae42d29fdc5f727d9118e23193faa8df03ec923546d8c4206d29d9c7550e9e0af49d9546ba7da03b441e546981fa0b22a33d441071d48f63ce8648827f01b491e813ea8cb01b409b5463825e4d22a30c02d01da20f4a24545f84e2037aa2ec61700aa4f8c9da82b5078a097442d8868a8b7185c2f686f70c89514e25a84bf28a551662d887f6a77f01c49df50e589d64392205c30308164ed2a2bc2cb032951562ec875484a3022c067424d8bda00b430b8051102a204c91d86e111c2065448593e3276a0ad41cd824d04a221ec4288220a717174c9c55453a52a4ccc96354398c1650e2a28c52b242d513e1c7944d8e260b22a25c047083d409e22c9026a89317b49f654478c160134212526b812249aaa22c615089e00b4972c5ed25c9510e108838ea88319d4108543f81fe1382a1ec5d90b921d529e9c5ed0c221bb49e993eca76300a402893b0a87714ac22c9278a873013421154378052184407786eb25cb4b9404154358a4a147c2bd543388f24a52a18c2ed023950be283926ca6c71844375849b26c54ffe02593fea63b186c98e542d8086) (ReplayFast.packedGroup 6 0x85c06f8083048620626d7cdaf1b6539de0ac815b2a9e491c56c4c859b2a03b46428db3089a3afc07980b108f2371c0cf809f0bf20ddc2b392ab0c1e1864310861d1b7636946e1866d0df20624357894502493216058847d1dea36540148ebf01e602c423c819f01da027c6e3838902b20ddc0ab815b248e08dc9c78c85216a1bbc25b8e6d1dfe015c95585bd28d5321623c938f02b6056492380f30bf215e42b785670aea32147348eff042e280c4318665247610749f685051cfd32160ad8159248e113464282171ced32163328c84816302c46ca42978bf23c0a058cdc71d7e067c076809f0bf215e41c4815906ee15bc2b3857502b603cc14b8443089a114c6d98edf268e491c70b82371cd2085c0588a031dfe3c0e33686f90c46557c3584a0382b61bbcaa58299268637a2058c02910c6207491d80b1021e064214bcebf01e6067c076809f052e280c6d94daf893636ea501c05702b2056c5018da3248e2b646d78083102a482494a85bd2a824aaa501c0571b8e17e475f838906ee063c016823701062054409881724124a4445894271b5e50ec6dd866d0df24e3c35895891b4a4f3ca9d42979d7e067c076809f1b8e15e41c483770ace00a414b818f24fa08dc50184911dbe4e3ca118ee894074e6c75f829706ee0e240c7823701e62b841fe83770712063c11b8ebf01e605640ad8a03126a009273fc5f51e05280e1bb8389031e08dc75f80f3082a2b7a14bcebf033e03b404f8dc70af20e241bb856f0ace15d414b82371cd2015c01480f30bf2508c0418e6d102619b437c938f2522564a14bd39b00523afc0798dc7033e03b404f857902b2159c0ad92470922280c0e981e91d0e3b1c02a8083102a204c40b881d0dc22194ab3931d052d280e0148ebf01e6015c95480570af2159c0ad8159248e12449cd80291d7e03cc0cf80ed013e371c73f80832846205440b881d10ca559c14bc1d3030e05640ad95490cda1be4311938f0dbe066c0cc8243004a280c14b8a490692199c53555498af20e242b7837f0ace15d40ad82772a9150ee377849b099939fe0e981e91cfe4f3c8fd8de0a7374e6c40992910dc2205475f8217042603cc6e3819f01da027c2fc943b2b0a508cac38e6d0cda1be49c795938d624a3cac48e5d279e5642ac4c3fd0c4605641bb856702b6062495d8025082a4fcc3345587a846482410980290af205642b785670aea056c9238491271e3ba494a85bd255612748fd9244ab0b085c109857902b2159c0ad8e67248e12449c78eff263a074c743543b9d7e067c076943b013d4e6e75f8217033e03b404f939b2877015c02a8e8703a6399a9cdcebf148f00a4204c0f30105043673681e91da1027e2bc815902ae159c0ad8db71b123be401480f3089a0fdc02b939b2876085c7358187248e12442368ee3170e291c524809f004a012470d810d102a020a086d20910020434204543b9b6e362477c80f32736015c22680290106205440e95672ac94e6e02b844d005205640ad847d1dc6491c7358217010651ac40b85bd10ca4aac24e84a7273637b2076c19f01da4d2c6c4958502b605641ff8189004a012c70d81412876391aac2cebf033e4d2c6c480ed1dc6056c0ac83ff031200940138db724fa39ac0248e1b039e051c765527d88a649f20bcc15702f14ae604192b92639560e2298e82aaff114c77440eda69603b29f9c7310fc1240601489011d06397493ed3fb24024fca480c02900aa020c40a881324761b8498e8e6d27f63ba2076c19f1d7e05640ad8db71b123a2cabf805501da00a423e84530106205440992090dc24a542de8901036a49f46f6558182b2055c0249430aaa7554c723557f9dc6491c0fc55799b4a3a44743957b1bb12c7613b954495b300a40178dae850f2b6490c8add050e2c7290cc28305162b8a57ac15702ed2bb690c86b095b32bd456c829115d955d61a982faaabf0ddc2b3955eaa9f00b40148da2aa9b0124a964a538dc224046f6483f88ae11446c0419f833e115c6ca419f9d7e3654079819f0dee5534ac08da30bda00b4abf930b11d2191430786132af255d20cfcebf1b2a20fc52986f7033d294e2bc856702b6056441f92470922371c30281872b060ffc0128a530cda066c359527d84865512529cebf1b2a20fc37b9588907f3afc6ca80f32b0e49f452986f7107d294e75f8d9501e6561c93e83ff2b0618e40ac815b0dee5614736861121f6399422c8a53004a553c0fc55859d7e1bdc6ca80f32b0e49f4ac19585102a48244538e6508b22caaac3c0290c2a015c95594612b25560e75f8d951b8e1b9c07995830052561c0cf927d0c2a51149559593893a56468fd8dd6a4fb18e42bc856f0ace15d4734946127a6015402880531dfe3a1c6f48e4324fa0c840ff558f9dbe5114732419f805203cc31c857902b2159c0ad9247092211b40cf8edf0c2a4aacabbc49d2aed067e0c3815902ae056c23e90fb14922e1c30a8025033e0124663810f1c2d561e6e38ebf1b2a560c31c95870e11563604f8006ab130ffc0ac815b030e491c01280492b12384cab781411c7d562e2ec86b6ab1356244729209114d56269d493e10c1e184cabc8f2aab0f1b9c079883f02b2056cac28815241239dc92388a71de9561601493b101060154029956f1c6a55646e8483f842e5124a30883f00a2014c43282990486)))) (q (q (ReplayFast.packedGroup 6 0x2479780291b3e05146428daa9e5f292c002804f015e0cd4037806d1e163cbc2268e8b272a391a819c6e1252240cc9a44f2f8ba63c8c373866d000a013c525856f06fe113c30a8083261623a437286450fee17a43878f36866b02bc19a8f0a894304942b7837f0fed0cd619a80af000a013c0048a4b1e36113c30a929900e64ec401480832556204c985929111d2128495380731ba21aec79744a1800a01cc2508e591e5f013c47781ab0c2a006479781cf1db53cbe79190ab1e5d4ec630a844f1b324ec4409929127994ec66cf93b12a9f05146d55299889e4a640148da91b323ed46d2529980f6001403c8615089e013c525808310261b8494884330a22553c94c8dd8aa9f292caa75299a5324d22aa7c615089e4fee24e92aa9ccf17ac94a49e9837a1b7a19ac0af000a013c525838906fe553c9a18083102a48ec4f48335037a09d24f4cef91d52067c4708e66866b001403d81f9038a292c027954f015e4d0c041881325220cd430a92ab13d237d4a228daf28c21bb46dd49e99e4619b436f86e7288a27a219ac00500f607e40e280731496013caa78f23015e4d0c04188132522205491d80171d5a39ac6db8ded1c8e4feca35957b11de3b8c2fa8f111e2e0cd478a5343889a115c77c4df59bae4e347364dafa6863aa46ee8ead1d66184440ec4a1255502be002807b00ee02bc0fc40cf9d163a449d48e82815f01ec002807703fa0dfc038838904ea01d45258ebf015e115c72395810282386a057c07100ee013c0578db71bda280c06740af80ee01c40579547157902be00b8f230cda181400c862d0bc601c403a8077009e1bdc0578dd91ba2366430b80290106204c98586e111d24c4c3228df70bd21c3c6fa40af80ee013c00493b1102a204c904881d0dc24eb46d280290116229c7418f230c0a00240ab8daf015e11e422c9240a763020c9d88c84aaf355e473d42658df60992ab0c15702b65582abbc04b24f934be3758d2e84cb18bc1329358aac308bc060555f86ee159c35a86b30c021f82aabc15902b6176c2ee8024a61f055c987554b8c561b7aaa4c03d023d033e9d8808b019e204a56dcadb01522bf2aa1c6e3032555061c4837702ae056c06180c7008a08e2a9dc449258950ee2828754a86f05640ad818900ee0092a18c5f7007220f641e8192a793099c06d48238af2055c2b3815b018e0304023848e819f208c06753c788ae185c9724af1848e2bc29cdc44d2ac14e06a009294a6fb179c32240df80de037a9bac58f074a1f5a9abc49b1d514d0e756844f1d514cd66f6844b1bd14c5e953849f093a3bfa95ac4570bda50da954c58f0fad223e42a888e9aeb127c6dd43e587ca2ada6b8cd7501ca03a46b84d759aea03bc6cc52a78af215bc2b38575248a126c6f4527d82b2055c99a50b582ae05d2781d4491cff555c14c4e77889a508a6e3c249254e4c726d7c2131afb4dd40d44c83a73a4df258ec49d15e5292e58e8a4b190603cc6b84c8582b2055c015954f28623672641c0f114952c76525800500ca03ac0788d98949700146d48a4b01ca377256fcbc7019a30da525c06501de35f24f5c0390bee4fec90092948163112c2288ede800b0014058837702ae0dfc0ed957093cf3b7c24d8ee8816347ec058481988ba4efa0cfc5790ade159c2ba8db3042e39a2058c3770712206411b80051d7e371c1bf827513ce02c4aa380ed033e085c50194491082227c4f588a72a8527ae078893513d5280e6f682471d15067e72e82471bad03b6336935681633afc4f3837f071209d40768377103208dc00281570162175c4e38961042e02a473389e5278e4a3a058cebf13ce03c41bf838904ea03b4002857902b2159c0ad89eb092202c40cf802493d705640ad83fd008200924f3c37f071209d407680051d7e36cc6d28d9901d6091c1ff815902b6067c49c8024833f15e42b3804109222bc457984a3010e2bba076cebf07120dfc8fd827501da36946cc80eb093a4ad2076c37f071247ec13a857901da0ddc40c8237000a3afc6e38567033e27ac24889e71406085c6414a0381e239749e48dd70c4212740458247270127ae1bf838904ea067c0ac815b0082009423389cf1496085c4f4c49d1bad067e0ac815b088a279c020936f004a17740cf93512a8e271c4f48217262d279e7328de51d06085c24e824718dd219e5928aad01522b7a0cfc377070a110c22594bb1cd6141428382171e2a386c17f82d7139106461c4837f163903b68fd85db06ee0e2440c82371b8e17342bc856707fa124435986e71d7e0dfc13a80ed0322551c9c7819f1d163a0c30a844b21f520660028ebf1b8e15e41c4815906fe159c0ad8187248e00fc248936f004a02c48fd827501da03c40c8954726b21b9c37c819f1d163764741844b093a0174456419f8c42091c6f2844521f637b20c8c9e713d611f424e8de481db36946cc849d048e27aa058c3ff1d7e36cc76f80f108fa250a055c621255500166ca8e77016203b46428005013e11f4aa08db2813f55dc76f40058162365473b8c85094e128c75f80f308f2067c076809f1b8e15e41c4815906ee15bc1bf85670aea056c1fe9247046e4e3c6d788191cd23bfc10b8a03093e218c4338de9103a48ec98580df0322020c13b8005031202ac012810f0096385a40cc5790ade159c2ba815b00ae126c24e8e6d248a) (ReplayFast.packedGroup 6 0x3dc00480d10006033c041805500a655bc71a40cf815e03dc0228043008e003c068800301364c2c47485bf019e01540a840cfa61623a440a920907fe3c8c73d8e83019e382437b866d0c5a43949f08e950c26180474c870f0bc505462f6881524760654470839b261623a440986e102a2516c9e393e31ad61bac101824d28b916fe7328e5f1cba17ac37b86170c8903de068800307fe02bc791815902b650dc07b8479091a16fc47a89e70106205440992090dc21ecc9428e651d06061c485802500e225324f3c15902b6013c02a8025030e397247ac00307fe50dc03d94d28b7f3c8c0ab815b01e603042df92010f6503de96a80ae81a3000c1ff80af00f63c8c013802f005a00aca1b80d108b24702068ce651c26181411a81a905da07f2001c0af1e46055c0ad80030cda03dc0688027005e00b401580f30dee23d42468c8491eb055c0ad80c9046a399470286030a0e1092068c8f501e6034440a8083009e279a068c6f701e63c8c2bc81570ade159c2ba815b241248ec6be8d2f250a11e40648213046a23840688e689afb03cc791857902ae15bc2b3857502b6180c246842501921414109823511c239a473780570c2a17a404193a7282534be791815702b63216ac78ab5846a030247ac009008e010c0228c8511ea11e455a92091cce3b7c73280f30dee5112642c0450086011c00485790ade159c2ba8213156a48ec4708e691cca03440739590956b279c0ac8815114a020c0738ab50c2a10cc28891fb026e372c0a08dd0956b47ec6f449e782b6015c02a805128bd23d60ab80c6866b044c0ca40d180ae020c98588e901a103de791815702b63aa402b861501ee0cd404188152616482491d88e90b7e1ecc064956d0c8a1b9caaf47b388f212349428ea48b7f3c8c109823511c2397a19ac15702b623d207bc0571e46055c0ad88f51e46055c0ad80f70186030423c848d042608d475292851cbe228440388e081ef18540ab8047008a55b47528e5f01ee031c10988e110762104948889f258a12a494a40f7808e3a94ab6861508f24a5444b903925224f8425a92c4800702bc03d8f23000603cc7548eb300ae03dc759815702b6030c060848d26ae11b43528d2e81ef55b49b14003815e05640ab8335031216fc00180f71dfe184437687b3275217ac47288e924124c2c9db808309c6013c0298e43026a0c847638147267a385a3d9cf2302b2056c76f83fd008e00943d9804f25c903de791815702b6015c30a92ab01062054985923b11d2126c07b80d11dd2279c24688e104260322068c61501a103de30a80471dd203462f5941280070624791815902b600040138003005e00b401589e70dda1ecc068894d00de00941fe958f1c2608d4a9680f71dd91ece2bc81570ade159c2ba815b1cd21ecc76f49e782ae056c77487b31cd925360ab815b1bca1ecc6eb45bf866a02bc791815702b616fc6d788f5804e23d22dfc06f23f50cd61c4837f04ee0cd402a85bf1d523acc8e280db1bb923d6017802d1d4a397c3d9c48d046a0322365c00923f516fe19a838906fe09dc05785bf1dfe15e42b785670aea3ed406d92448b7f185c02a8f2302ae056c12486ed263a13946e38849109a16fc2f5821311ea4c2c3658083004e032424689e6866b02bc03d8f231cf63a1c74880570dda511472e8605046a01140fe81a905de3a5407bc5e926c502be00280af066a01bc07b93430f66369474394231d211ece002833500de03dc0579343129a01b455a8ad9005200ac6d48db31b3e370c6dd8d9d2afa05142f48dab0f6636fa55ac617000a013c525808310261b849f18ab504923aa49ab92aa956b001402786171496020c40986e1276a0c0c948837f00da15bc77f8e4d11ee10cc0a28f2b0a223b443db87f90f292536002804f14963ab46db8e8b1e2200a495c40f7990a3c8c3368005066a01b403780af273603dc4a68ef91d16391c47b954b1e2d253619a939b000a013c0048a4b129a2134985808315b200a4015927d1b3925360578335190a4e6c07b8f230cda0014036806f26b2552c4a68e871c864c4c783494d800a0cd4036806f009e292c6e18e530052020c40992910dee38e44778eb881ef0014036806f009e090c07b8ef91d0e35f49f140f7800a013c52583f701ee36dc74580290c42506207bc005009e292c03d81571afa4f8c73d8da51c6a518437b80291cba253455a808303fa204c40b958110ca382414c80f72b1935f6002804f1496055c424884d10ca4c2c04180291b5205d437b83d905353216791866d000a0cd4036806f015e013c5258ed71e5e3c2c6428243089a001402780af066a01bc03686e71e16172c6be8db71b4a370c30a93e30e1e1b846df88e30bd219126bec6e7000a0cd403780af009e292c03d857902ae159c01480831026205c370886503f235f4248846d164a2ab405482991d5a4f8c73d4d7d94962b14002833500de002403d8f2302ae07f479994470d4a35f2799c53f15e93cbe002833500de005c00c807b1e46178c30281f89daf1b9c3158e531df236cc7438e431e0e00a422b953f2625394e6e180291ca611347458e4711ee3c5a729c60f089e5114041881326164a4447486490c8a4f843ce85e91dae38d49268e529daf23bc7398ef11e6605142828ed705de54826e1cdb71b3e36946e1844f11ed3216002833500da)) (q (ReplayFast.packedGroup 6 0xa404188130dc204340378e87263a3bfc33686f90c461282086ca4b07120dfc6f4810d1dfe4c5c13d910681ef02bc75f8005149602ac00c8f23000617e41c4837f286e01d4038941504ea07a407b954f1b3d03de07b8e83049b11f456340f7849a051471f80f71ba109367618de101ef11f457840aba51e11e400280170032292c75f80af1e46000c2fc838906fe03dc0558627286e01c413a8aef2a8e19b437c86dd0bc609349ae40ab800a013c525809f1d7e000c7918db30b7e00a40418813102e1b8445880aa81ef4a3c04f800308b63c2a055c04f1dfe1bbc98e84cd1d0e01bc98b409f8006027c014802b01562b649a38d9c81573c8c057809f005a00bc05580f71cc9128636d84a10d5d02ae79180af02ae056c55a409f813e02ac02b84271d7e02bc001881d03a6242c079808310264a446fa931700ae020c40a92091e46055c0ad92ab107e186410980c908f21234a138ee8921701bc968481d87120dfc13b80db103a109c07993172555027e0558ebf1e46000c2fc866d0df2188c48586af0d6211e42468213046a2534791848d0c461be433686df0486279c07981bd013d279e791848d01e6015c041943110263a0c370946c929b015c73280f30106205440992090dc24a542de92ab093a1b7c6eb824304e251b472e490b9e4602ac057890a813f015c04188152476109c0c994310b7a027c955490b82ae056c06186ad01811ece00c92c8894319b41bb8567094102ae0028f23000602ac086806f0c4619b437c80571496020c40986e10dbe090ca368e9e821b188c33686f907120dfc94586230df219b44f480048157015c525808310261b840028ebf000602ac3d98073121616f430c8dbb1c9a51ac0a2810c921715e42b785670aea4aac24d849d248902ae525800500de02ac24d80571496020c4099291000a01bc40e843300da1b8474894631c99207630c86211d211ece21395792a8e51b2055c0ab2556186474845bf802e00642fc866d0df2188c2f186690db609362b7837f24f50646791815702b6030c0608479042608d472f85f701cf4a549008192819f1ef411a81f4815f3afc00480050086009c00180af032209342df87b303ba554407381470012001402180271c42033c6e586191039039e7688de10c32039a41fc815102648ec94892c50b7a18640c98e6c8f6700249688004849b000c0c886290012001479185f90cda1be412641918f6602bc00480051e46000c2fc883f001200140238e831d0e11240138e91032218646ec80e781ce20723d9c0af0012001479180030bf216fc3d9883f8cda1be4311824d907e093247ac621261920fe336800f00220ddc2b384a10db51ece0d58027001206443d98de9261237c23d9c05501ce020c40986e125224c749e78efe8b7f00240028047066b114c2268ede85374c740da861f1e55093635780bd0d6102be0578002839717dc9f541518226044455340af80124d2a001c07b1e4602bc0018443238220fc00180af1e46110c8e084531dc5000e05780031d5a0544771802f049a3a2c14d8ef90396002419a862100aa020c3658a531025072e001824d1d1601540578ead02a23b8c017807b1e4603cc0e580831cd620543028235035248240fe82ed05de386c8728f148537000c1268e8b00aa02bc75681511dc600bc791815702b60a6c004807101e6072c6f680831cd62054409823524121b84064934508f2500a14dc3ff000602bc0ac815b053639ac285c187008a009214dc0af049a000c7458ead00aa0544771802f066a020c40a923b241217dc0e593b7032a010c0898e1a849b000c0578ead049a0ffca1b80770086386c19a814705363b2c0299552866b039cab2429b800602bc75681511dc609341ff9437008a39ac2fb80431c3601dc0178083102a482491d8335276d0936791815702b63be41268e6b046a0114060424d80ae054477181cb0012010c70d824d01ce4b446f6424d8bee015c0178f230106051c40a88131d96482491d9291276e43940ca84e31e2a0b2c30087bb0eaa1c3c78b88ef2aa5072e0a88ee30bee00bc0ab815b01e6020ca18881504264824a1980c882a33c8c02380f7891a4b52068c35502e9033e70680e71b95000e00180af01a203dc0048047008601140678151049a1bdc2df95590f6617ac47a93a927c219247368e210c261e740a38f2b1da20c8c0e582430a16226c4508865100e0a6c0ca83d9246d142e9d490e50a163c9a47ac00911ca23a4904923b26164edc0418053066a55bc7004335866a39823d9ce651c2617b477486110c8a239491d927f028255522dfc6f70012011c0a8804500860ffc79187b31cca384c6f285ed00a2020c40a930b247623a40ca864505ae184c3088eed1de216fc77447b38dee00240a8804500861ecc45092091036239404193e100a2014c3098dd11bee0cac98147b38dee1ecc40a808300a2014cab78dd08f6717ac9db923b0f6623a4985808300a2375c19a8dca8f6748ec2f593b709c63c8c9f086490c261e743d98e051c52065416587291c4a18043cc47b3a7c2184c9d4923b0bd64edc1ff8f2321ca0cd47368e731cde16fe336870f0c024aea126c0af01a203dc004804702a201140218e5f1d4a55b470692d11bba01440418815241248ec19a93b682a303cc07492d11bb9033e07b8009019e03cc0749228819f) (q (ReplayFast.packedGroup 6 0x39ac0e4832e9cd71dd43bf85e29cd3029c1104e6584ba215c4444e61833207fa72fc3af0542069c729c20704711b3e36786d30bc5393626294529c8f111481c48ad888a22b2086c44b0219390e30b937c9c7f0e64a9a4e3988964d8a71ac5f727b938a630a94129c4b114487d4e21888e440a6d7c7471b5d386e1e494c09a5f0a84697419f8bd2067a0c8c5f50321385e14492189c27015ca9d49258b5a2492706c39d291d38161d794a29bef00e49b44df5808e4ca23e3c05b268919ae3e3866a918f1f1c46342bb830a0aea6f8c3a11b75367e1e38d9e95e30ecc5784a53874a294a6f6c039284d37a6031946c9bcb161ca634de1806e4392069c52d01a5377602590269bb30ffc97d48ef80c223ba4a6c399237120fe302894c85cf0b9c41f450d8c0e14326ebc3ad2a0137462d095109b9711a499b4dc380ee49e26dfc04d25e510361e79271081a1fda6ddc58d2a7136de92091c1046d36ce0e0806503f136be15e811b2ae936ae1d2858f106246bc0b194a1236936a62c38111074a058a6d2c1bb25d1367e2d5947e9b331dd43bf95369b1316ac1e187632a06320a6bec5b107a61fda6bac395051e0f6a6b5c5892a3927a62c689e89a5f06fc36991f0990b168c2c185b699070d341f14311a3561fbc3f58559062221ea58ec5b724d21fb2579c3d128e12bc63a087de95df0e0c1b9819904712b661d7948929452ad61cc948494a7163c0b244fd809613f4a5d4a038d5a49ba4f4c0a502c9279e1ea86d50fe90c163bb936684af0efc141820307b60dbc1828256929b011411a81a88913120c244857a92031804ab948f587aa036a41fc0fd2899209602a93e28a1b012c286481d80ce4922285c12f17f512860ac815b0a1510c62948794853719b414bc62d0db50946300934e833f184c3cf864683230b5c0ca410d80c64d8a07bd2091ccd039e0f082fa816310c40da40af861206da04fc5f701cd000e086800300d6118407b4003821a02bc07b8191000602bc7918377070a01a4032809f04a23a1c6f493ad048e1bdc0758849158a219405882990c064c5494e91c10426067c28381a903ce0bea128c0651bfa02bc001809f089603ac562409f80ca3aa46ee844b093a3052001c09f1df2000c6c48ead015e0e241bf80f700d20194128933504ea280c0758b1c81ef4de400240af813e05640ad8443015e0434233819101ee3ab477c8251052e3a2c0c4802523f637b4075849d12890a5e1288fb52ac9094603480651d163ed46f64191801200ec00240f781ee3c8c0ab815b156a128207bc4a108863c8c1c481570ade0dfc2ba815b0182030c10984790d32064407b804f00d20194033825104ea552c29880590bda039c76f8e831f6a379207bc15702b6030c23c80c1042605649b780f7004a0a6c2f580e70dee25448fd829685371bdc4a891fb053503de8fd80f68b7f018c47a40e78072039a0c8ce5f1d4a00e40c840f7831203dc98b8998899b018c8e240af8006365405784a1810a0012057cf23007602ba22dc62100c61b8496581b484a3116c791815702b6030411a825088b715e42b785670aea3a447748eff281a4912128d54707120dfc13b8251052e0a6c067883b0dc24c740758dd8853703ac6f2429781d6375a086c0031b29033e01c85f7032502be0ab815b018202ae35280c2813f000c6ca837f06ee055c0f9957080073c8c1c4815906ee0dfc1c2857502b6000c0578ebf013e110c05580cf031218a422d810d052e0cd41fe91c1270a52ec9a38025149654dc282806f0e3609ec3da825103a6077412582f707e237849539404852f3c8c04f80ab0006033c75f837706fe074c0ee83f1053606f414b8a4b257e0a1a14bc443052d0a6e221829a88b7110c2df829b800a0a5e8e08334819f3c8c001809f088617e403d829b0df2188c2df82970cd2033c002429b813e02ac22d8ebf021a092414d445b889a3a1a14dcf23013e02ac1c4837f04ee110c19a91c11496094606d931715e504362268efe8157027c2218ebf015e000c791838906fe0ffc313943704a20014525804f00e209d408684392a8e15bc579845b06fe14a43fd8af70536212441280ab15e6055c30d86bd1905116e6ec849f1d210946128807125a1094679183ff015e50dc001838906fe09d4086809f0886000ca1583ff015e50dc75f954706fe0e2413a809f08863c8c8e083852b0655fc97d833708a6379471f8ef1093e0c4c64e40ab8af215bc2b385751b760944922409f813e02ac78540f787120dfc94540ab8156116c96883ff015e50dc07b805500a2376207bc37f07fe02bca1b838904ea3afc0ad815908b600940c395570156000c791936b0c4e4d4407b445b8156000c791936b07fe02bca1b8ebf0712055c1bf815b009e01d403880f304ea0434aa380f7046a07a4064847908b600bc04188151026482437092950b7a06d474f445b9c7e0514761410d8c4e4d9207bc0f301ee055c0ad8e6d1dd200b4a188083042620540649209285103de0ab815b0dde03dc10980c908f2043498e8849109a22c498584cd0106127c0178de4821b3974741802d2ab6509a07bcdc71cba50c474140ab9d7e02bc79180030bf20e241bf800514960064055810d286e01c4a0a80f704ea4afc9c7954712022bcc6ba8d98821b3afc04f8005149602ac027801700323c8c00185f91b66) (ReplayFast.packedGroup 6 0xc5a206c9270a290c461ca83e084b7199c0444259905a052a10fc747220506be1e994e882ab0bdc30482fa825701d409d40a182f605dc1d8815701421f2446e94df1ba218043a0873902560f3c8ee89af081a16cc2a4412b814205dc6e887390e82537c30085a111ba1f241d88157286e2f240958c931356316462f89af18b61afc0d7821f057a4ecc8098671042205c42f1801302a9087e62d8c5f17ee0d14a5141af87962fdc1a294e682ab070c9e6832f0f1e4b9a095c17707622f240508dd10e721d04a1b92e5176204ac15783f082570a14a6f83cb1356317c4d78c5b18562fdc3b29527014e0d14a4391c507d244ec82091e3226e44ec12a86332231028662e8bc9299e50dc9478177076209641e783f105021f2c12d815707463b7c62c90f10d06028415e9103043e311442a8587122e1f5a050cc590d0626a44d683a30f86080c1d8815705962fdc1e2825d10b2216c42f88530fb24a2c93e821f01360274050818f0bea0acc75c82fd032a21a4622883b1082156c0aa87210cd620140d787ff009e04ac307921d244238ca10fc2f9071e063c100821e84b33174a1b817707624a3c5d8825b07462f24142820318b2317c34186bf1dda0964428890f251653bc3eb4259a8da1f0c8d5885706221fac12c8bf70eb640e2776c6bf04060e8c3e1837b07960be45fb818f0622214493e425b98ba05dc1d8928f1dda0f3c1f88281299e1c74a1b83a31792080c62c90f10d063b7c3ec885904ba096c1e281ab17ee1e349e6891f20be418430091f48fb30ec442991af25161f64a77c09b0b0e3ae46224eeda51e50dc5d88bc918ba316462f8285040651b41d186830d7e3bb4487891710ae215412e80e5251546c62d691b0a9cf0fa489e54dd83ee07fc0349220a51f05dc1d894c9251d534e78a838ea51f2f24a67928f18bd533ea1b8bb0a9930abca3d54c7a4020882a60c60523e90c461e48857062152f61e183e0835f06bc0d694cea9471d948b391e322d5528604780c086db0f148d5887506da21eaa48c6292441523e3bd8330a91746dc1f054898b12044427a537f82224dfaa43c3e91fd151fe319879299270a341428c92a433486473d547b879e0fc2a38c6630e154e9641c93a481eb028c07a546d8792317a41bc153106d3d360778f4ca45302cc117922900494e4e3119392a8d71a8ca6f54638c661efa8e9d1d307bd5186103829d0471516e2c4945aa8bf01549da545d8b120e5ca2dc11102c5514e032806904e950de9b1817aa8671d943d35429875e0bd411a8170a6c70ebc154835b07e206641ad82a9075e4d8aa13c6a32847521c1f85335878a4cd2a0cd4df02ed505608891c8a8270f3414f83f0a6cb17542ed86da834b0ebc0d29364a81b0044011811ea80b02940b05403874a27a281dc3a52379407681d830d20394fae26d87730e6a3cba9f1c3c729b94f761ad83f0a79b0af419653c7810205329d8cf872102050486052c9874a163c96453a592361f62070c0e11f0d02ae0558236a72b19442f153938c4a1fea745c59b1d154e3e3128792a6ff0e948de88392991209e270857a81eb294c41380f4a6fb52b48e4536f8792529a9b5c8b923914da615e877b065d4d9e033813aa6cb00ec11b4ad9879a0fc20d3c1a715b14d8e1bd837d05ee4e948e7523980d248e29aec3d902f54d5e2d58e1a9cbf1a7c72f5351817208da75cc59b1d714d3e2c5847f0fad39b615e929911461f34736534b877e0d041ef5345857e0be29a1c3990fa94cf63a08dd0a66f1a8c57840e19fe2038482253358eca539a1b6c36d0fd539b615e88a307a21f3c736532983320aac11d530d8e8a068417e52fb8d4a08ea878cbc921e23162979c0db2089223e4479508a20f441c4f452e9a3960492972c6a124dd4b862d69490a5bb3a94494527b90620a3c93d52d58cc61c0a965c18d1e554b263eb92bfa3ca294a95cc55f29794aae1bd82f6a54f1f3c105838ea5330ebc0d3874505f14a3e4928c3886230c4412c528b98b224345d8527d8d06080c10f4f17817e3c5a93dc88b07c149e633182ab033207da1b6c36d049e0c52934d1af0fad49362c783a52432058a91bc72528f5046608c951ea45307dc03481fea43347948da520190aa20d28e2d2dd00124b6a0b7c16f017e543a8e1c3c1249e080ca7e8888a3731d3c17d4f27822e0464012456987a60af433085690eb21dec793878d0d9a1b4419783310f664aec0118136a20f474c1f04ec38b2e3b0a881c3b125c143ee3368238a1e31b0461c50e58b8e4dfa81cc1ab24a5409e097814a9f6b1abc02193929e670e0c1ba82f89e5f0b0438d456985821cd42b44f2b857e0092793c7450f7d3c5e2cf81709d5b1e2c7564f1588e611d41084f078ace15e441184949dff4774878838e9df3474c1f1436b851e0daa778c19903f13bb638e87d29dd319843844ee385820e3a76fcbc9019a30e276bc04708493b4600d813a9d971c542f14ec781ca3fc2761c411091d3afe049821085bf0b7c1c74eb9823605c236cc6d90bc53ace144924e9d5b1e142f14e698d1239a2754c3bf23a93a9644983de9d330ed405f823c86d70e6446f91c312360dac44983e09d2b0ebc0cc82ab29153a462b8848e9d170ebc08d80bf02e13a1e34094ee9d0706840ff4e7b8b1e5472739c2a50d9e1c0a737c8cb0b1e4794a8e4e6d8bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x57e2b12c2f927fe0bdab11c3a30fa9588600d811e82cb0e840b2561f86e20cc2934c39924d1474e8e98164abff17f4aff561d8c0e1092b0dc50505f558662d38ad6ac2f01cc97351a99b56294c1c191a8ac2b03ac070561387ae0e3a79fc0f301e23cfab08c075087d583e00980090181583631a85e29daf123476b560b87661f92a58d4b1119932061428c8098e70a241478c72ac130dec1b882f8ac0f006c00680c4ac0b03fc08f55fd830e57f2b01c5a10fc9580623683fd0826178a75cc3b11d7157fe0238422abfb062c11c54bd873252f2afdc67b000557e631a9536a637180498d86b6abef17ec2ff82f8abeb17f42114d1b8eca1db468d4af795d22bdc1418b22abe71d945bf55f19e8603c47c14b1d8b4e2c72413c2bf104d562e2e5958aabdf1a6c3508424904f0e1c1608826abdb0ec496582fb05f2061c79355ebabd62aeaaf3c1872bcd57ae5528df1158d57a60528b52938f271c49c82831269271e1478289138d55a62e395688a0304e408344f98a0213e2af3c18903e9470e14191c2aa7b54f479155e58c06107276bc6031dad578e1bd837105fd2d7e15f82fe85d3029c0518b5e85bf0ba416f50e78f960af487355d58c0e1d3aae8d5d12ba9578630b8e24abbf10fc2e984e0abbb01b403793cc96df02945b755db872a0e644ed55d98762055c795d1dd1e560e3aaebd1b707c557565d28bbd050a2b0aae9c5d30b8e1d3aa45c39929164d0a8eacab50732475246fd1af11bd5746ae88ba105122aeaae8c283051e2af28dcc2fb0e1e05560aa91b89da30e541cc8ae696130d14584474380263b42399c7330e8523661e188d9294d573e2ef85cd0ea936ee05486851b754d7e6e8935f29bd4aa62cc87490fc121ae1d28831235e294c954809b10d54e9639493a486330e3c18c8274a5d3055c974551187565442ae6c1c303f94ba62d092e8ab9718243a855c99ffa03bc7c840d5ab2a03542f144e980ca13a2a33c60503514d4600d82c328cd4c361af930c8337066c9a8520180164802765c00b0012035a3d9d1cb1d9615ea06ac7b3003e0352ae3c18d0042005c09b8336ab8b1aa439e87deab871c5c1644f17876a3c5a90fc073243d57060a190da8f031e0409b55bf875a55561e595548e7f0eb439f511d84aa4472adec39305b50816102809d04412536341894cab77012411b55b9845e0ac2adbc83f03fd56d61cc87d686db46ac1b6855928f956c63b995b0ab67136c2bd477d8ee61df434955b18efa54daad7c52d0f354a6e318929aab5b00fc94655ab82264722ad4c20307361ff2ad3c6a51d3156960fb92390e114c8e2e99322ab470cf416d534180164d0262ccc59096a30e2501c3b7140556860e78236817b066c05e53f3876e4fca42fc01d002e217aacfc6bb2b0956761db838eab37067411d55998c0e1d529cac65b2729565e11b866d0c0a1aba9d2c39d274a521aacac01d002e0352ac9c09508ed564600d801501b1563e239857aab1b1ca48e448718b2e15ec242850e90d719ec11d4555873a054c435887110f620342aa8e0ca3ff47fc7065403874a500a05ec0bd046d56261e7952eab0f1c6426e82c8ab0b0a740dd83d123e123e61e188f8ab07137c38d5581ab023e1c0778ff0ab0303c40798f4884b7096c0fa557f86c607daabdc295234955e62a18088aaeb1f34163838eaae3175c2ee86daaadf006c00680c2aadb006c06151f38e5a161c08991f2aacb0ea4a9a436d856a0db2883c397220d557e1cf8e86aab7521c8f28de4a37b0e948de5559868e474c70651bd924224a48de8ea4aaaf061c0c481f6aaab0d5c1f8473f8b321cfa9d2c1152749554e1d482a92a3921de0978876aaa30b0c198436d8f8a1d941b6554f87860d241ef55478d421f72a9fc8892356529aa8fc59d2a3d54ee332870aa9df07dca7781fcaa731c3c3c95535879a0a8ca97c36107e154b61d687e0aa3f1a9c937c73d0fb9406e2ce926f0fc21a54353901aaa3b0f2ca88c35507e1543e31385e2a403002406c4dbba9c248046dd487d90de21f2a80d50115e5542635d867b0e0554061c18da484b3096441951bd874a46f2a7ec3bf1ae9024e1358092a9df00fca8654e9a99e528a43bc3c70eda21dc6cf4aed8c022bb29dcc32704e94b4e162873325a5097e12f93b8a9cf19ec24954cf9072246c8eb54a38b1e3832a43c39d0b1204540b1546d877e0f7aa01d40323ca3a1aa31c3c7295146f641891af237a0b4c8da5441854e2b62a1bc5fb0ea14e968ff82da8e871d0c2f1528f8b1e0e949d28a52a517007400780c2a4fb011402182f68db30f0ca5440e781ce0bfa36bc6d70db147d62f68194a38b0e5411051a1a5a201c4032846ca26f002408f50f185f6012417c5039802600240625013803e00440604eed87661d342cc87e49dc7110c6f646718e4a51e2050c17b0ce20a8c0504edf893a4522338c67102f538ce30086b699270efc8d08765135316b4a814927878616b41ef8ae528f919c61ad8670922f17642e88796921b1804358490b8c9a518a47cd2dd0fdd19c6338817a90d30e8c1498683121a23e43e9427b84f6242c13b485f81ae54ba42dc06525a1216630286b0900b06fc13c47d98ba21ac2338c3a715b20282335c7cd1dc517d61d994d48127024ca2041198b3e0ec408c40a181420d6c0bd455b8e1e47ac3a743178ece) (ReplayFast.packedGroup 6 0x4fa4184931d0c1e06c49308f1280c3383c94886e103ce078c0e88381070e377c0d6832d00c24eb430b82411c7a37542408e5506164d240d98e45049211849df8e4e89031f2c9aa8e4500c637a4961931d048614449928e4e8483185c3e787cb00be4fa498981b5263a3b4c76c8243275101860e883870702079c0d6832d1c1e4a443e687cb1c6e0904b2e8e8900c223bc21992c51d3614443cd862b09363a4a120c03f00d6118404441ad83a2078c0f38e0f1bbe09044729209035a183c30b84812cb906b60e881e303ce383c6ef86e10f9a1f2c0d68743275a06d49da8243060620744738aeb8c62244e297879a91cf4a44370931d276a0c0c0da8243275a15dc3e6856d0aca1f2c2b988e70f3618ac66e924491cf14442198cdd1bd5207618181e7103a33746f1481d9c1e1b849668cdd1bf11d0e0d681d103c6079c7078ddf25220e041c393e71d1210cc288881d11ce0cbc3a148e78f9e0e2c1c087cb0c565954372481da71a49646ed474383a2207470581e703c6383c6ef824111ca482401f87432b5a119c7428037114e43a47338da71d1e11e411a80c4903314ac7bd4481870e0e040e881e726aa0cbc1ff87cf0f9a061c98485e31d0a182474b8de11c1614ac40e41ad835a4d540d681d103c6079c7078ddf0dc21f3c3e5848100c6239c40c891304924ea4780491383660c0c66e481987161f341c087cb048609dc0d9862b060656ba240c1d103ce06b400081e31c1e377c12088e524120e2c1c0881904ee18ac9848e851cce18ac9848e851d1201746ed80670f9e1f343e5818725a2035c36d8da7003e1b3c24086051d1d2066744805d01b6376a0d6c1d103c6079c7078ddf0dc206b440c88e71d1201746ed48e7a75a018c6f54819870e0e0440c41ad835a21961c3838103a2079c40cc32f122506b640c81d103c6079c7078ddf0482239c43286e107160e0413a81ad15d64eb46fc830b1bc52bae7408ddb0dee03ac87a41ad835a39f240cc387070207440f3832f0002078c7078ddf0dc21f3c1c587cb103209d45758e7d275a0924b298df29cfb1f3c3e58ddb0496594c7494aeb8366376c0758aea90330ffc1c3838103a2079c19781e31c1e377c12088e524121b843e7838b0f9a061c73e81b319ba09dc31688190bc63a1430290e91d1d594e31686e49cfb090c1c3838103a2079c1978cdc9bbf1b8473e8ea3205638ec6ef8ebb06164d2475593e788c24f9a6efc6e11d4640ac71d86e10f964d542968eab1bd24d241218303264a3ad426693191bbd383e0f381e303a207ac3e4889711c6594c7578e7d1d46185c8558eb70c12596475d93150f623a9c90885eb09c64edc28480371c1d596630b90ab1d6e1e8c32385eb262a3a9ab2bc6eb1d5618b475a5655a4b209d2b29c1eb03a2079c47182411e394ea631586e4a6131f3c3e6818707fa182c2f1526184861b92120c7cf0aee1f341c6856d0aca061c12083ff24c2182c94d85e30c1e595485596530f464c5479a52618f9e1f2c9308e811d8a185c9d493e11da61b9c14b526187fe1f3c2bb87cd071a15b42b2818726124a6c2f1860f0c5a595c7758ef30f464982b2bc5eb2752191c3d18f2ca7133c7c9d48ee6a6131814304861b0c2e3a3c74b86f32711186e8fb90ab1e4109063e787cb0c364c24b2e965904863b74b2d8e852cae4f843158240acb73c346f4884d11524b0c2888ef700c61f2c2f593e12c9647b4373879d21da3cf2b2cd65d0f96596c762965927c1597630a86171d11596e3e787cb2cb618ac36e86e727c23bdab2dcf3d0f961e8c32496598dce0372b2bce891d0a3a6c3d1964aa6131f3c3e6818707fa182c2f1860f0c564c247408e9b0f46594e37b8648a6134c2403196532cab3b6498a819f1da9594e85593151e6a1bdc91353099d9242acb29461ba6123b247448f010c364ea48558ee12ca74c5478253099e62185437693a90c8a17a477b9309262a3a5a2dfc2490b7d4e3694886e1275a3a4c9c68e88aca33bec77284491b154e062f585e91ddd17be23d85ef27021342b27c5cb09c1593610c819296970d74a204b37966e2d2c3448b32966f1a143418b36ac9717ac22392f4ac93188c31781f8aacf185c32354d580c2144c21a40b18c2e02c29dcc383277151b61d9859329a94fb61a1946ca40f044481d9207190946fe1e787f690930ebc8df92a70dbd208601882172ace212441085bd10824fb2424c7c72ace207c4245647859e0b44853564580aa020a961c6212585540e1e185ab2a0652f296ed2dd2995590e8f094caac830e9cb0483f0a26f005489b54238752508ab1fc681233158f61d687deac7716540b854e7919e20c48d78a5326ea026ca734877856a21dab1cc905268558de1cc82910d0652e4188563586961e9ab19c3ad25c958c61ea87f4ac5f189c21c562d8b4616daa68cde50e5a5342b15c3c916394da61a99368a80b1634a02456986a615a293cc35f24f157161db95c4a5c30f249704daf876236ba0c8c0350321560e163958290bb0e24001867b06ee08f212bc85d04ad21160318844a9e3164ca78531980da4c6248ec5ab1239535e1cd94d6a5b30f1c96c536d8ca64db2a7bc07529ed58a61d88f2725960bfa64cc3c71931474e1cb91d2aaeb0564aba41a78bf6069aa58c5a7296216dab08c52b2c21589e1e183c1077e3292afcc3ff0312)) (q (ReplayFast.packedGroup 6 0x79476682970c2e01543e78577071a15b42b2818707fa182c94d8ec90902239e81988e289034c243158ed30ada061c1fe85650f9e15dc1c6860b25363b240308d7f03ca3b3414b86170f9a1f244738ed50902066411695cb1d9e1e7499348e78bd20432240cdbf06f21f241c3954d0f6214148dc429788aa113c7628ec90c624c22129c061049e35fc7408e3d048207947668379070e4c4c37088e304a60a5c2218455089e3b1476488e71b7e586ca1c4297833e3b54aa681411c21094e12081e5049e3b347408e3d26261b8447188472412185c0308d7f055608b41158ecf1b5a212c76284810886113ca1c8ec90a0a0a5c76a8ed30f3e094a240c5e71d0238f498986e111c61d6c30b84810c8a0a5c464c6e91da5212e01485e72ac5093e12081e5049e212c4648c9e944314143a748c98482093c4258c9b1442232447e87a30c26212c9b086e111c6094c65048c98f46212c3738ca30c92110c22a8ef7287205144644ca391c61b849b08a209937093c120884b1d42326c02a8457244d32860a28e4a99371e8c30986e711fa326c7478e371d26179c651864711c64a444778ca09947113c650c2971d11326e37388fd0f46184c02a92cd0dc2238c0a28e4f1c964c9c22782971c8923f63e787c919350a5e3e787cb052d212e0f280611b1635ec6bc87a311fa328c6508d8f0c5a361c42588f699474c4c37088e300be1e8c30b8061244e190c22185eb0bd2360c6c88505287132863e787c90dce1ba46c68c9b845a216247ed3130dc2238c30b80610f9e1f343e581872612360c2f5964b0c86361c37383ff0bc618146c686e90db6363a127c24103ca0e1c1c0832d00c21f343e5824f11fa364c5bfc63116fd23f65108c9b0c6223f264dc05507fe1f3c3e687cb030e4c242f185e50c12326c64f8b7f1caa3cd43d280ae993f05147244c9b8f9a1f2c64d8b7f1e31326e3e687cb08aa3bcc5bfc5290f35093e12081e5070e0e041968061049e4c245bf96511936113c22a8ee0993701844258d8696ff3d8c3e687cb16fe326c6c58d7b1b26360c18487930bd61e740db4c9b828a2dfe3e687cb1c9239547228e412cba1e6c3c985110f3a10cc98f964a849f01841278d7b1443051471b424f80c2093c3158d9311fb051472a424f80c23d8c12081e5070e0e041968637049e0c2472d48c9828e141c701424f8c1e079403093b5109a22a41278511119239140a28d869193018421984431096113c7249651028650e42838e1c9097110c0308d8b1af2111c0a18d831aee141ca1c424f8c1e4ed437088e30b8e079403087cf0f921f2c3ca879d1e1a396c127829d054a1ac40a28d8b1b1e3634129c5e70dd2190a127c7cb0f2a1e7430793b50dc2238c0f2828100c2396c12786e704a605142258d8a84a7018432481451b15093e3e5824f088650241298ca1194a1af479842538f96212c68286c104a5212e3648252849f23241278253828a363a127c7cb04aa093c12988fd109633ba47ec6bf236233d2464cc9b10973c742278d9684830e1c1c0832d00c215b42b981fd035a090430786530ca2195431186270a623cf47b1838b070209dc1c3832d1096244c464876f11fa4bf471b48fd8f960c2c47b8cef19d223f435f8e4e92270e2c1c082770f963aac7448f010616092447e48c987160e0413b87cb119238dc749830d0a2623f467f86bf19f523263e592cd0616213445488c91c9e23f41248e3a91fb328c64f87631949232618587cb0a26535467f8cfb02861af49a38e2290970e2c1c08277070e0cb47518e811c7a3b2476983130a26244a3b7cf0d0e873bdc2248d968483061c1c38381065a01840fe85ff035a1f3c3e6856d0ae64c242f183ff0a621d0c3dc86670482212c4648f0d0ede11247208ec51dde144c483476f9afe35e4185851314411d0e2b6857307fe14c41c38381065a1dbc120884b0e8623266c98f0908923bca3a1c7cb0e860c2c1898e3c909735ec74484491d091dbe1ff838707020cb422184811d4215b42b983ff0a621f2c79e830b0e8728c45108763145112067408e3d1d9223dc76c42418ada15cc1ff8531070e0e0419687cb1436293c52e876d1db23a6c1848e54835b1f343e586250f6a1e4a030c1e700c212040d6824108864d543a194390a0e112c764876f1c891c8e284874e848306b424080610886079c0e882410e8615b42b98531007e0de41c3860b2872108498a84e30a0e0bec0d48f170e463b6472a81431c551c8e1bc838705f60e0419687231d0238f47648e110626144c65e810f16fd1c8eb2e87231c6e3a247058e97061a144c1698cbc8e471e8c18587231ca2380c72285e905a61c3447e93488e471e8c815884b11921c8c289876f82863862391c30b0f92050c67e8cbd0ede1c8c71349138492327a473c60b1bb9219676e881d8f463cf23a1c44b08a23b82240c1eb1e390906030806b08864dda0d9c7cf0f96594a0d6c061088656b2030c1eb00c206b40d98efa835b01840f58e0f0dc2079c76681d11d1a078c75781ad1c924a443e580630c4237a49a492c3263a1f1c1218303103a14449928f12836701840f58e0f0dc2079c76681d11d1a078c75781ad1c921f343e581b31bde091c02d87c703624b34307830312263c620d9c1eb03a2078c0f380611d5e383c3708ecd1d1a06b4724926710c906b63e787cb00be) (q (ReplayFast.packedGroup 6 0x4c4c720806d03664bdc77046479dd61f3c3e593a91de511c602681e1099a0e3476080dd11d24c2c017824581e6591206ed38100aa4c7430b93b50606209412186670c8a191c373879d01ba067c38f802f07ea2094146828b048a015498e8617276a0604b22881526164824733847126b51c7e3e687cb1de6478c77540dd8f96037479444718f921f2c39487250e3e220c23888c712424cd4691835b19b512062f587cd0f920bbc30487572b96138c3ce93b723fa559a1c6c04d03c23b0402a84cd0c2e01340f4931d09021bdc079838d05de0bb47948e230bd200ac3b7c645274e59121c6c055263a4eb46f9860b07fa185c9da83030f9e15dc1c6856d0aca1f2c0c3884b1e5a4a6c7808813148e36f441f8f1f1c86238c94892c3025e393c036876e9027204c985929111d24b0c32485110f3a1e52425c055263a4eb46f993090f9a1f243ad93130c6e393c038876f1b7a291c98588e9033e1924794879d2b951dbe02a883f011a3c7c9238e4301f623a4711930b0056020a240c4cd275a4c2441282430c2e01549da804d0f9a1f24315876f1096291c24088c90cce067c4738907107e23f46e049078f9a1f2479088fd8dee48f4ae548e78c161f3c3e482ef03323c846e0848d0d6d2326266804d0c2e01549da93ad261218ac3b788250486212c2409313148e0c0c3e588e325224b0c28887670eda0374464835f03320d6c64a82831a41232602681e903c2239c09f88c91b35239e6d088c9907e1c2a240c055148e0c0c6fc8dc50dee03cc041802b1c560bb441f919b1c86238c94892c30a2204bc2408e549097185c3e687c90f96204c985929111d24b0c06e86e70c9219143ce87670bd2212c79a476fa61218ac31693ad0f9a1f246f58f0926261bdc0798e450ede4c2c474819f0c923c143ce884b85de572a3b7c06d00aa291c0418db500560234a378e188ccf1bcc72144cd809a07a478e448180da4922127c7cd0f961e443c985110606102a120c80328c901360268f1d19363b74030837907020e1c0f282410ca6189432a8623065e093c1f8891119d60d0468644498ec63cf2127c38707020cbc0c385ff036a1dbca1c844d1d123c244898511120e239a120c1870bfe06d40f28c9b1dba09043e787cd2612178c7868381070e3bdc2248481065e093c266866714360c2c75044cd870e0e0419787cb1d420c2c5188a290ec6102a127c38b07021f2c75d8e9b099a212c332824f04ee3cb412485bf13ee1af44f8484b94ae0d1450d44cd9d363aec1c583810cc6199c12782771e5a09244f144818f6a1f343e5829688174f4496142978a5a1e420dac7cf0f9a0ffca87404d809a326a095c04504564b6a026c04d00c218e40fe8edd0482102c0958057089e06d401785eb2c96388447288e924124c2c94a84a9010506d622780570c2a3a1414b8ef3036a120432441b5889e015c30a87cb11c61b8494881b5276a10cc12183030a224c9477584cd027e379a14bd361255e212a095c40b009a018431c81fd1dba09040c3812b1d0a015414b93610dc2238c22b884b8c2e489c240d3270dce23f477342979dc21f343e58ef3194214bc31893a10bca1e6c2218303036d04ae2058edd048217ac22a8297090204ac90488e50c8e559cb2e92671d3504ae1208edd08160a5c24084550256328c4258e971bc2382a425c4550bd61f343e58055036e0c0c0a38aeb1c3104ae2f5802f08aa4a5423c935b09c6090476e840b052e12043e787c9009203ec4648055036e0c0c091811f0342066435b812b1dfa05a44258db4825714ac09548c981f601243e78577071a15b42b281871d123a6c1ff929b0342048a240c4550bd60e041c3875b0c260cbc32388e511c6482437093611d123a5c03a8de11c1614ac924429788aa17ac3e687c90c121204309864711ca238c90486e126b64d84271875705ea0a5a240c60908aa17ac3e785770f9a0e342b685650f92061c24083ff0bc64a6c307864711ca48249ad8ca309c60bd43ab448188aa17ac3e687c91d123c24ab388e524124d6c27188c88817013476e82410f9a1f243e581870f3a1e8c3d28f390c121d3cae584e305ea12042058ca108aa4d6c44b86e1194614b43ca87910606183c318945f1d11328e0a38e2a99431f3c2bb838d0ada15947798ee1193f0ffc94d44818bd63bda205c241009a1e7476e87a51e721f343e495cb05ea0a5c22780570f4618543ce81270f821f2c4328ef71c5e35bc296840b0f2901360268ea0852f051c705404d99360a5c984860b1dba09043e687c9090218ac296804d0a0a23263d8874e809b4c24307804d1192113c2668c9f2156238c98c81471b99327e0a38e26809b4c24307860b009a03ec2838425089e327c47190ab1e521bac73b8e431b8212347904c9f8dc24a449a492c7279e0c0c24d813b00da37ca240c2971936109c98480610c7207f476e86371e7a113c02b87cb23da489c2f385e90dce23f406e8f21053a55342404c9b80c2365a14bc2411e1a01d414b48e78a0a3c12464c1471c4512060a38e1e852f14ac22c843a84a71f243ce879f1daa1414ae9424f8f964d92120c0610f9a0e043e58387065a09040f2824f1afe3a047668e3d0c2e094c76c829709023b1446488e716fe3b22464c5eb0f9a1f2c9f086470dce1e7447e91e311923b3a473c61700aa239a240c0611afe) (ReplayFast.packedGroup 6 0x12cc4ce481388fa11ec96447c7a3ca4dd23e0c831235e40ec27591b48edf1c74084924c8e5f0e940ae8011003e1cbc524893f018602944f4883912364dd41fe847b1ffd1d863e585b123951cbe397871f0b2229442d28a4c8e5f163c1fe871f0b222944a7385b68e3f10041fe952909221a3633d809b2591199e22b85eb005e4a549598666863b0c74460468b8b8e174435945c18f8e1704346466780a203a422b80828c37015c016883c8c1717b432245c39dae14340b845bd87461a0c2c087d68abb11f44f5454f8be25932297c039276d13962c9952c899b127424d8df289033cc424d8f0c88e314d4a2341b384ce06ca237c61701e61bdc3b74323893e37aa129c7cf0f921be435741c58c5e1b9202ec05d093a039445641a3893a37fa0d0c05d093a4f9209fd0e923fa185437893e081a71f343e5863306461e4a03bcf1d0f3e3ce2030c7cd0f962dfa026c04d00ee110c911807701a601340e980611b0e115c77d40779936034c02681cf030e01dc304838d1d92068409f8ee08343061c02680770c120e3406981a11dfa074c77d81cd1d561bdc64d80f3039e3b2403087cf0f92101423681a308f211f435b82351b69068e2f5802f252a226c90488b111ca134432485b5028e1e742a78e18834301340e980d3030e01dc304838d1df6073475586f700c21f3c2bb87cd0aca19ec0d0848f08da3b8423d8a491a524aec38241a199360134069818700ee18241c681cf1d9204fe0a28e45028e3864282923080ef326c02681cf039a074c0c3813f0342068c31a838d2612179403b82530de219144729209038a3b140a28e4084a73abc7728e4901e600bc23d80532ab901de03b863528a1068e0d0867b027e326c069804d039e07340e98ec91df63aac30d88e52412051472281471c32068c77081c5805e43a20d1c5770aca141ca23933f0929068664d80d3009a073c0c381a10c164c241c681c3038a3b240a28e45028e487470c41a184a604fc64d804d039e07342378605034606847678ee71d623c8430d88e52412191c6f0814509c6387c9718e4a88df094c09f8c9b01a601340e781cd0f9e1f240c3838d1d923aac7828ee10dee42ac0178e2511ca36d4904928508f211c477e438d8f9e1f341ff960c84a7034c02681d30f9e1f340c38efb1e1e0ffc31a838c827f326c069804d039e07340e980610f9e1f340c3860f2612094c09f8efb1e1e0ffc1c6c6050bc504fe02681d3039a073c0698c9b0c1e4c24030818704a61f3c3e68613027e18142f183ff1e1904fe767919b028a04fc725425384a61bd43788eae84a715dc2b2867b091e183c3e787cd071a11ec1298e830bc60ffc2368a48871b3b147728ee10c263bcc0a28e410a5e1332129c5770aca19ec247860f0b7a1704017847b252a226c44e920911e623ec472868b08de184c324879d04a63c1479a85290719094e392872704a511be7668efb00ee0514a288e4884a7170c2de87cb0e5e334c6688cc70f3a1d8429a838d1e321e9476c413f8a5a1332069c0611b2e034c02681d31e39034e02681cd0f9e1f3422780d307fa182c98492bb0c66094c09f881d0c921bdc3758eb4827f094c02680d32612070c0df87cf0f9a182c1fe92bb089e185402b88e325224b1479d8511093612740a28df3027e393a129c04d01a64c2431987cf0f9a182c1fe92bb089e185402b81cf039a3a8c7698ed90dda094c32488e32522126c96240d3809a073c76e8481089e185402b804d0f82139401780d31ada051c0a28e5108de1e743d18f350a5a0e32069c04d0cce0bd4017844f0c2a015c3e08147028a35a470180d31c561e8c237d64b1c42239447192092522191c7338f3b0b0a134c278846f0b521572333c6090f9a1f24ae587570f3a138cb2591fd0c8d13962408eef028e051470a8e410a1248c2266c7cd0f9618cc195879a8903113c30a804d039e120476290ab11c64a4479d85111d8a051c0a28e152c2e3902240c04d039e113c02b802f090223a49858e4701050e363e687cb0719120630a90ab1db90e363198790809b013475040dd8f9a1f2c3db80dc809b01840268d9681bb18c42948790809b133402680dd108e48241c6871f099a037437088e30902113c02681e1071a3b04333884d2616015452386170f9e1f249c086450dce13940cf8dc110963c82272c4cd01ba1b844718481089e185c32286e725ea1e7402a804d03c20e3476084e50cce21349858a4711524b0c28887cb102621643ca862b06a24e2441f8dbc90b31f3c3e4919b1b8a212e11a885890271f3c3e586db049e3cb21c6c04d03c23b0402684cd01ba213498586e111c61204227838d00aa291c33384cd1026133402688e70bd238a2409ce290bd2370441f8f208e3f1f343e482ef0c121d5c2718ef70c8f17ac22a935a8903037437088e3109a4c2c2668617009a07841c684812612191c02a85e70bd23adc7828f2108ae291c22c91c11b81191e22b86450dee595a240c04d071a037437088e3109a4c2c4239209099a07849c084570c2e191424086f71d4d120630b864500aa00bc73384bf010511c611a86b681bb133422b80dc871b1f343e482ef0f76572a06ec4cd009a0e3406e8ef7005e120206ec04d03c213341c68ec101ba11c402a804d03c213341c68ec111d24c2c52388e3263a4eb441282431dd6379c6d8808d0c8e)))) (q (q (ReplayFast.packedGroup 6 0x16544a385cd0bbe239c52e8023118f14fc2a2874e8ec30f0c2ed871f103a26bc06485950d76239c46380230e3a1d8448791ab12da14e44c9476187321f4c9a1867b08f6161c4798a490a7e298238fc81d0b7226ba2f9c58709a6044ca6845db938220744d780c9080316e42f94023804625aa064c81d135e03242c8876111e61a941fe840120261242064c0c90e3e24b40648175103a26bc3b085db0b9a00441fe801f0b7616e4061897b0d6e54f48e5895f015224da4afc3fd1b7211ec6d8492d819205d440e89af0ec2004400f85bb0b72030c496895f12f70ab44d3495f92f6176c2e683fd0d6e257ca9e8689014e36e48e549a7803200148e583790716013411b40c9903a26bc2dc85bb0ec20064008801f0f9252748e580c906ee001437d920a92db1fbc2d589a68e3f25b438f8a6e94b316e48e547238e460bda4adc3390ba925461d3895a928708647f147618ec222b640e89ae8ec34d94456801108020ff42c888f30ec2124433d9561000522b64a18a67115a25424a1c94314be12fc4a24a5794ae29648cb87a122c129663cf87a522d5295e8b4919f0f46465222dc45b1076241a528c3c107c1293e1548e60948f546ca8c4a45874236ea518c04d07160de414f8238945b0eb41f84a29853e244250dc39924ed282e1d38a0a942f0f64857496f92de1c7c53d4a118cca02222cbc5970a1d282e1ae83f0941311ac3344a07a5560fc24ffc6a129bd27de2c4958c93e3521ca5684f093d70d1c1ef49e38b3221f635194f88aab08042aa42d990fa0b624cec6a31ca51b161e186c492e70ee40b8495b869e3f62338c6711569139e1d384e6927f16742fa4721857a0f4ca4746c5872654fcaa7461d873247422f9c7c902ae16848e545d595de3812273c2bd069e0bea201c39926950c8615e834f07960cb20dcc35f03320bf20cbc3c92961008e011801107fa065c8e5815706ee3bd43f08321023e06e4716432182ae0c8457a43f382ae256c38f89c08643239c29f893e837313ac543871f12e5065e1fe8ef7009a0de43e487cb070e175401180110bbe06e427184eb1c5e048c17c819706be1e4479e83210e4a2a8c3b18a9086431f2c2ef85d50f223cf41ff8f0d004600645468513026e396a0cbc1b909c6008c00883fd1dee13ac717812313c614441bc804d070e06e4271802300220ff477b84eb1c5e048c17c899d0be60ffc78687c90642110c2018a9f0e42139c79e861d032e22949618f3b1d42076c6cb419787fa3bdc0268e79007205fc3e485db0b9a0fcc904923b11b637b40cb867f08f2084c35b8f2489cf1f2c2ea85df06a21e4a201c53906f201341c384e3004600441fe8ef709d638bc09182f909ce1f243e585d50bbe1c9454a8aa308061d6c3c9834f148a0f0c58e44038f921f2c5518379009a0e1c17c8f3d0eca0d4451643218f9227c452c872514ad06e61fe8ef70be606e44ce8321088627c2190c3fd1dee013473c80390d8906e64f583fd1dee013473c80390be60de41c384030a1e06e416582f902360c8422186c5a77614ba190c7c9127e0ffc78683fd1dee111c3a181f31e3906e60dc83210a6a27c44ff43218f96285c50885d50bbe1e442248a088373013473c817f07fa3bdc2f983ff1e1a1f2c2ed85d507e6008c00c85df05a23b744fb84430a6a14bc3c88897113e3cf437092910c3a1c3447788831cb604ec19083031d42018c0dc92c704861b143728f3093ef1f244f88a590e4e295a4f5c04d1cf21f2c4f585430a6e278c4f88a5d149e27fc1688edd10ee0d6450d49f187fe3c341fe8019002202243a149e3809a0de41c389e293d701341bc8387133a281c4f1c35f05f126760268e790046004416582d7024638ba4b5c40108063cdc79c857a92970f4c9b44943896a129c4a1494782ae16543b0493f94b21c7c4b54933a3c22ad2489d14521e608747f54911879a4a92483c219019d23f6271840e91f7582492947038cc60a9438148f38b2254a238fc71f2436239e46383ff0802100c2dc85bb088a3c2c786857a918f0ff42dc85bb1dee3bd48e548c1888a3e8a44ec453089a45ca3e3c7c72075216615e83af298920f614a83e2830b006400880888307060c0c287fc90270a849ea47c1874e2d2a397c10920751c7e39783a50b1e1f044098859113a1c7c47388c08e3f163c1d2881310b2227441e871e90b314f42a285431516216453f489d902620f444e88c714fd2276409883d11e60e9429f889d123220344f4894a913b163c44a889c91e72a4c29f8a82907b204c41e83a50b1e4dfc546885989a6516c088884b906622ec277483d8a7214d4549937f14fd204e2c7881308f2129442588cf10b214f429a883d26fe29ca409c58f11fa233c47d88590a7a23ca3e0c72f10261f04460871f0b1e23ec46788fda35e4dd41fe883114a6026c33d849311fa0ff44188a53013646bc9ba867b0926250a47ec4b314bd23ee2db88590b4a14d453948c18a7e2304530471f94fe298c2cb871e8f83204c397858f2ab61f0446788e711e614f442c889c91e7239c2c7937f152616dc2d28a7890b321642db48e78a8a23049bf8a6a91930f0c1ef48c78022057400f88c101860ff44a38a61014a204c7ff48c18b221c7a456c4a914ed22764a580a1141521662d285a314e9212e1d28831235e4d3c529483d94d6129453c481d9266) (q (ReplayFast.packedGroup 6 0x3cea186c1ad009a02bc0fd41ad836e0c340d68f3c861b004476e804d1cf202bc6cb802d0f9e0e1c2b9830d0f723ce4a12883b0dc24d84750818926d90c360088edd11ce06dc12880af009a1f3c3e68379070e1c8c17c8ccf197e283c185830d1d42396c31496110bc63c342fe874284a33b743ce855b04a23cf43d087231e71156e3ce8edd009a1f341bc87c90f960e1c78e87a510ca3ce43c9855b0b8e20720dbc1b70c8e3c3431a80af1b2e3b740a296111cb5191e00881b7031202bc76e804d1cf21f3c1c587cd06f20e1c3238f1d0c52178c2fd85fd0bf257dc0ec8f390e863c94760823905a2086463a46479dba02bc6cb8647052d14be29781948c8f18540268e790bda02bc6cb844f036e018476e832b10ca4bd40a388e31c5e4a4407d8f3b0a2204da0dbc3031dba013473c80af1b2e00b41c087cb070e3a84197832d27423c349a488472476509479c852f0a5a0654a0385ed1e39018676e804d1cf202bc6cb802d07021f2c1c38061060606dc3238ea1065a04cc03a8f0d2692211c91d94251e72501c29791f51e39191e0e08060836f0e041c3832f00e60cc2030cedd015e365c0308073052d01860db8f3d0c8e01847864647836e3cf47508edd0f9e1f2c3108647109a37a49f482431cb601b46ff825527523cc2323cea10c4206dc79e8edd009a39e40578d97005a1f343e5889f0c8e3ce4a12883b0dc237a49f48e5b00da14b46ff879b04aa18ac79846478f921f2c3d8855b267609442718ef70c8e3c720dbcea1009e3b740268e79015e365c01692cd108e213491d88a9284a3ce4476806d00ea37fc78681b7279d23b676e80af1b2e0a5e0a28e5a836f4cec3a140af9dba0e041c380af11ce06dc14b87b503be0cba14bcedd015e239c0db81df0f9a0e043e58387065e0cb431282968e4701343e683790f920e1c39148e7809a39e43e687c905960b4479c87b9286d06de057804d06f21f343e48387036e239c391c5fb0e4650da473c2511e7a3b740268379070e3ce417c81df1d420cee3d0830b197d09463e687cb271d06de057804d1dba0de41c387b905f200443da8f3d0f9e0e1c2b981df26da55ac75040af8022013473c8edd036e3b043e683790f960e1c78e833b26aa3c34297825111ce1e743d88e3505f23bdc37b844b015e010466689fd1d42242c385879b2b624e12473cedd067614bc128804d0f9a0de43e487cb070e1e4c47385c72ba62076977850905ed14be0268e790f920b2c16882cf1e7238bc3d8947284a33c7419d93551e1a18540268e790bda06dc76087c9103a239c98a8ef70072111c0ca88412476227c472852f252a19148fb84e308f21b9c1288f2491cf3c7419d93551e1a3b740268379070e3ce417c87a50896333a40ec0111e3a0cec9aa8f0d009a39e40db8ec106f20e1c3ce87b11c6a0be477b86f70896010466689fd0e1636649c2433b9e3a013473c8edd036e0de41c083f1070e3cf4432833b0f7e4c5477b881d11ce0cc44768e351e1a18d4b0848ed809a39e416582cf1c5e00f428492e291cf4c5477b804d1cf23b041c587cd06f21f244768e2f007a142447382cb0eae048c30080fb1e4a08e472d8219061a0d1c63c48e7809a239c73c48ed809a39e416788e79c6a488c786481d809a06dc0fb433b809a06dc0fb80111e3a21941bc8381036e0fc476087cd24463c3419d86f7089632bc69b8d0d05061c2c3848c890d3e55ca19dc0111e3a013476e8ec106f20e041f887cd070e1bdc2258d371a1a1c2c38481bb0676240417c45cd81b637fa0dbc5cd03e23c740eb8ea1036e3b740268e7907020e1c9c38e2f24fe20ec370902b1cb64a3400680411dee111c78693550a560cbc09d45cd83e23c740eb8ea1036e3b740268e7906f20e1c00a800900d6019c7868e5b088e23b477b8847267648ec17c927f1c5e141c09141b7836e17340f88f1c8b9b185c0268e790bda3b743e683790f921f2c1c385cd1c5e0bdc93f883b24761b84472902b2156559c72d8f390f3a219429692ef0bbf171c3c845cd83563b741c08387007a4a3472d832d06122fb20dbc1d71d4102be0268e790bda1f343e593551e1a018c0868f310c56093c3ce81b7015e0c0cad78e5a82c304440b0448187060dd417b4401842e3c0a1ffc01109420012064c00d2601008e1478310802303241ff881d135e00440ab859511ce008c52685b90902472a011c81d135e00440ab8595080214fc2a285cd0bbe1d3c52c856d004525ae392858712390046008817492bf0f0c2d385811435251e1c989ea928b16c43f948c9872e232249bc3d30ff1176e1e585da925b0d3c92948f38b4e386a463d045223a453a456c3cd053e47c23b0c6630e111c7e157951c8bb70d3ca0f44cd855e0d84a6c43fda22e44543cf91128023004445643f3855e1c22191c3a128b506161e69202803f20243eb40118b7616e400840198896115c7c94011803e375c33d84e5075a1f240b980190022472c1c28185000647ec987853f0a8a55841fe940d2b9e251417b81e31ae1007e06481730032007c2dc80d707e6472c4b784cd01920ffc1918f0087fb03241ff9316830b06144c983ff07fa0cd46c28d80819320744d780c902e61d8440e89af019216540ab871f2396176c3e885cd07fe177c1fe80231dee3c3422288c714651d863b0871f0bb61f4440e89af0192) (ReplayFast.packedGroup 6 0x162408a89f0846700b402a95432769089e1138233071d209662c8948903b112c26492ad27c920561db93f32b8a482c34b82528fc718ac905866d02491e863bd8d7c8efb01c421d475f8cda18b4129475d8afe16da3a4c4150176124228bc399290a46dc20142f389a6168c28b4231808a08c4179950c8e871e5c87387908e67011c76b84250c0e1f92391c66f012211da008c0112bd91bce00896288ddb004496546d780223caa367c0112bb11a4e00892a88cff0044793466780221cca323c0110ef9190e008901a8c17004436b45e3802248a22e6c0111dfd17160088e6c8b7f0044756456d80225332182c0110609128600884a08acb0044ab9455d802224022adc0110d2514be00886ce88df0044739445b802239aa22ac0112a651126008952688170044a9b440980225492200c01126d90e36008923e87030044967430d80224aea169c0110e910a5e00887e2824b004409242538022178a012c011004909461d38a06849f112c98381a0848b03a49fd42158c2617a49ec41b78c42018c7268e470c1506ce2839250803f16042d3801e835b161ca6841ab8082107a0cfc0112bce4e52086c04d021a398c73882d31c0d043695082d105ae3842071cbf90d062ff206ec7cd0f92181c51040d391be222a057c6150c1501de317806184e21b92029c0531e1a02bc03b8f1d00c207cc2268d96815f01dc78e806101a6004403080531e1a01dc78e80af0f7a1f3c3e687cb01ba3cc431181ef1d82038c2f18a5b0a221f343e5879108922952071c623009a39e43e785fd0bf2196c77b845b1e49037600886bb035601dc78e80531e1a01843e7838b0f9a0e043e581ef1d8209dc12485bf13c232c435e93951959034e0ee8ea0815f01dc78e80531e1a01840268e7903ba07cc0f78ea11b2e3b04961802d1156206c122407780a63c3422580af1b2e018403b87b701a63a840268e790bda014c786824f0c563cc4abe81ed1d8102be03080770f6e034c75080531e1a013473c85ed089e093c315810d1e6101de0298f0d0c2a01840268e790ada1f242b98f3d015e365c0168057089e01dc72d85310a2623bc47b8d33114a22ac4548ea103aa48ec40d88e91d8251244708083033e182c10a886880ef014c78680af1b2e113c0268e79005a3cf430a85ed0c720fdc0bf87c90f96037475081b325ea182c3ce8077035a1b9c18180e32692102c7928847109e1d8c3ae923b0b8a34e433f88e08367113c02b804d1cf200b430a88e311d21b84948930b104a3cec9f280830a22033498c8dfe835b014c786844f009a39e401686150bda1f2c0d681b70ece06cc79d9293032506de205876319dd06ce109863900ee1e74227804d1cf200b430a85ed07ee05fc3e487670ebe3cec45288a92476236c47481950cfe182c1658f250dce2bb20d6c7c90f9634e43b28cec81c7013473c87cf0f9a1f24300890d0e9e084c27185051bee3bda06ec0531e1a018406e81d51d810376008844f0c2a013473c85ed0c721f3406e92f50c1601dc37686f31e62240479240dd889e013473c8057005a23a49858408815f3cf403080af01c6076c06e40e383da018206ec0531e1a3a8403380611d82037407182511ded038e033804d1cf217b431c93151e7201dc0cf884511ca03ec91d81ad1c5d03760298f0d088e037477b40af9e7a014c7868e5b015e3a8422588f6815f076c030405380c2014c0578f1d260a4d1c72d8e2f03e605046cb40af80a602bc79e8061009a39e431c85ed0c26038c0d98e2f035a48ec47284571b2e4c5403b81ed0c861bdc76041b380a615dc2b28ddd0a0e180c936849501c6115c6cb806b26f1038e0268e790bda014c0578f3d00c215dc2b280e31cb606cc0d68e2f1bba141c301926d092a4ce49bc81691b2e04840169456836720ec91d86e111ca4c4c0cf8ea11e720624303838c835b013473c80350f9a1f240ca819105963ce43dd92ec81c7014c0578f3d00c2013473c96110a56171c9cc8ddd1e7238bc0cf92430321014e0d68d9701c6013473c8ef70bee00e40d98ec101e606dc78e93051cb6014c0419431102a08649048f25252a11e403087bd0c4e1f3c3e485f90cd2077412986b70dce3a8479882131b8d06de0d68d9703663b0407980e3009a39e477b85f7007202bc79e861308de1bdc9f08ea111d2370c985852b0106014c72d41b3835a365c07181b71b9206b46cb80e3009a39e477b85f7007202bc79e806103aa07bc7508f1d0c3e0a5c23c866727e237fc37581b31e610a5e0578f3d00c20754750861f03de3c740718ef70f9e1f2414b847b1e4a08bcab486b72c22180472d80771fb50a5e0268e790bee00e43e4809f1a564fc410986e70d061ad479241b79dee15dc2b2809b01de11f42488b24835b038c0d681b71e3909460268e790aba4de46e441b780d601840268e7927824de40f68f311b924f4c76040e39dee01840268e7907160e040db8f1d08aa365c03593c11e624de46e493c50c6a3a840f68ec104ee1bb412485cd01c610020dbcef7035a114c6cb41ad83e6018206ec041251902be06e80619dba02bc6cb81b704a206b478e8061061a3c349d08296861b013473c85ed005a113c97a88e5247614ba030c04d1cf206b478e85ed036e09440308edd015e365c79e8613061a488c786844f25ea05140a388e31cb638bc94880fb277a))) (q (ReplayFast.packedGroup 6 0xdfc4ab897112860e649f6888d1016222c8d7877912ae0ce40c4800f002e06340c387af07620bfc38e93430f5a160431c80a103f214fc04447af92860e649f6888d105a222c41883bf0ef20ce40028189001e005c0c3817d12e60a3c73d853f011225a40fc8081278e18e43d78f7892e714fc4e784af13a125c62e785e1031a061c3a782ff076225c44ec89cb13b6145c4e94971851e3be44b88d6b12ca25dc4bc83bf23a925c64b88e7b1509258e2eb85cf0312003c00b8187011219a40fc495d876258ea4abc37f0ef200141b1437f86fe250e0028988926b0a14822437f8ef20d441bf89b6924b258c52d8a0486ff24941bf89c6924b00140ba8a5f0672173c2f08925140e1d44503818b031a061c4be8983137a1c9c1f18eb711160e3c8d7816d14de4a22492c3d307a225f44bf89c3106f24944cc47af8626092a3bcd5e714c6555a2bec5a112e5092e1ef94ab0f55059e0b38779126a0a444a74167927a28fc14989cc800b00141ad95e7000a298c4a14005800a0f344bf897d02ce260c1e58021002e04d41258285125d092e1e58985067a0f3c0c483e72232175caab90b922720c4c89d87af2a71059e0b3857d1379092635d88c70496092481f457d8afa16043e18005079a0f2c1e783bd0312061c4be8983138626144bf83a30b4e0ad41018837121e1f5c4ab87ef124256a473a82191d79255e3648998906f46ac43d87ef1d7a092474e457d8afa096c4d541678e3a15f46e8800506e21f842ce873f079a0f2c1e783bd12fa270c4c187c5073626544cf898512fe255c0b382b5040620da2bec97d13fa00144db871d09ca0f341e583cf077a0dc44d587e11ba215f42cc8a010b4e25744fc8765163925761cd872912e227b450f815312b9280650a8729151127f64f889bc93af1b9438349d594ca28024aec20325b100164eb89d512ba00144f8c9830e4e26da002c95d0b9e178400287c913aa1d4479c49d7800a1f244de49d586c200141bc83f092bb00141bc93dc92870d6caab40058316063400283ad142500164a1818b002e06341f580049287299c4a189fd13ae0e9c4ae89d904b6275425889d092bb276c1d385cf0bc21e744f8875112b927f6aab83a713b6173c2f086630ea227f44aec3a713920eac4ae8187249a45a488a81092c8d250e4a18a6694cb1c9c5344a6194c22a643428a6c94c31a243418a64800b0e3c0ab8a730009250e1d58a6114e6250a53aca2b0d0628924a1c18714ea250c7f88a75830e087410d90f894df29bc10e821b21ed29ce007801d018129be7f082191fd9299e0c5818d1427297c1c74a0f941e2a7450987291509283e5338a050e4a283a535c45127e1299e393872d1501298600191dd14c2298c1f5955694c7003c00b846b011129861f595e694232844aab4a5f801e005c00e81570182001252ec18b031a0ea4afe95fb071d28365068a970e4e2a62356c6ad076e57f210ac215255e4c4a055c3a9001e062c0c3801d055a02acafe4a5b821e25c2519c017004204da43bc8771305268e4ca8e8713651abe35795fc8ef30a3c14a89d686ff0f4442f425b9466173c007818b004217840c6877902e604742a0875704b60fbc1f683e906fe0e3c086c10d1305096e3bc83610312003c00b818704b6555a43bc9a314aa0e4c1a383df111246ac0c489c3136621dc2d59357130a532c4bf875b07a2571a16dc71d05b51de63bc8541133d2966970899894ab0f0c4e1477994aa003c01084e30246173c2f08a330eae260c4c489bd0e5a1de44e183c30cf11de60c4907b002e00843d08135130a41ac097831313461de485246798cf2379252ac1131305258e088811312c528ce5198a072a2e537c6e883b91306164c0078021024605cc0b88a4d133e262404d867b0e3a0ef41c9892f1366044c1a3829507b6222ca6b897d045e4202526c00f003a527497280c49467255c4978021001e04744c18a4d146629240c5818702ea29541d682a9046d295619c85dd0b9e06240ba8dd709ca1acc33182af29dd28ce52681871492280c52a8a330f92062c0c68175067a0eb4a7a898494ab028c4be4a4d949a043c8444a4d86c205d2524c00f003a0304501928a946736741678da294433744272817494370e74aac46799236224c4a3437f801e00840ab8a1b023a19e44c18021002e0dfc09a8edb0312061c51082cf1c620c2472e4a219c120c247004679930a0dfe1bf8189002e00840c686789437003c010818d030e0be417b8747023d2676150899c940f055c3e483b923b90cb62eb81890bc20634196833307a61e424fec9d913e3272439389da8f0318847124679865a1e04197456b86e20cb22b1c68f0ac61fe42af856b24160dd433c456386e20df490585630cf127ae2df925c89831e2445544ab89562cac2588b268957130c26084ab167927860dd925281c30384b0a8f3e9383029c0528b74935f2cdc5708ae30d022b9a4d3c4c7132712cc61d497b81422ca24b7c0130012030a4b6c58d014a474a4a4c6ad1d3124060a3814520d923de34488e087bb0a0c1ee47e38fc61fda476c7890f06094a474c3c3069a529c57288c891cf4d9c006928c91c30e64a5c83e091bf0e5c051927b02c91c4e1c787130fc1236e2d891be915716cc3f948698726163caac486587661f82426c5b10b261fdc3f187f886931c9c1a49638908b) (q (ReplayFast.packedGroup 6 0x167c3a441618b1205824e5c11513ed25d61bd93b892c30ea4a09492d879624b2390c3530e41068622581a08e47121c3914953809a39e2175c2eb02d60482448c33f2901178e05c85e284af224412b494f8f924ba218cc3d1063105be0ab816e929b0eb4a78482782b24d421c2c385104d2506148894c862f0d1418b4939868a409a495c3a31cd117161a985c4834f17e40d342df809a0b7a488c3cb2a21231e157952e90bf16cc47687f6876f16cc1d683cf076d1f8e162871a876f1f8c938428b879e542a124c2072b4d059e46385dd0bae0624140816705160ea4afe867b00061ebc1db81790d461b7449c959505020924830824722550ede1d482810316061c11b83b7017e05cc4ca892f097a26aa3d7c18b031a1f2c1e7838e876f0edc4f980ab12a60a3454c43b78502062c0c383a9046e026cafe867b2592258449580ab051a25d2145c167118e062c0c38281051657f411d91a7076e0ed404d89db273a290c4b3858f14a6556c41c8a3912362254520893d13961ebc51f428b82ce231c4c4885f077a0a2c14081870cf6062400780170d461a9448889f313ca0e642c587d71236224c1ef8339142207d2488c189001e005c0c382810512254c4a083990b161f5c488891b11260f7c19c808903e9217e42f828b851627bc4e5893885170a24145894e94031f24ace485f8cf61a8c352885f13ca0a244a0485f8502000c0c5818d10be0e3c1da939c933b0294964485f85021f2c02989f51222217c4f9491185020a244a9885f8732162c33287d72aae246c19c8ea4865b026c05f92c912cd059e42f88c70316061c140891102ba059c1968a4310d6233c4ce883912364dd433d91a713f6556ca748a391482096c29b8a3d190a28ea4cec58f0316061c5298e0d013647344fd432d831222b419680ab0f9655c20b3c7c9065a059a488c8c70312062c00b8187050226741d4891125a208da4cec85f118e062c0c38281127a259c1da8237017e28ca42fc85f118d059e0c383b7133a059a42fc28110be0a044f6939d076a57f40c58187046e02fc33d83d113fb26f44ca89850806162c934888a93db05e449749df87aa0e3a463c2810ef11bfe1af825a8d5b2974002437f933203344bf432d879a0a7c52e4179865a1f2446383b706fe47740bc82a914b90dfe37f88c7076e17742eb8189002e00840c3801d06fe0f9c1f483cd0796509c4f686ad2b2a1b74130813513be092452490dd0286428a4efc3cd12fd1bfe196837f079e1bfa4e5c295051a277a463c00f003a231c0608a0706fe0fa400248c786fe0cb44f683e90dff281c0bb437f82f60cb63e4859313fa28040ab83b9118e527452692e502e23744a6f89cb06fe1bfc50981ed140a005c2d792e70659284e0c4800f0042061c50e49cb94020ee446392e50b265274a6f8dd1149a05c45098a0702ae27f43e48189001e00840c389cb0b620dfc37f8a05143b4cc40fd49cb87b2175c2f083d70f26270c4e589b712fa26543b280a72021272e50e89cb051e029c1528ff0918f284c5008a0713fa231c4bbc9b307a20f544bb829507c622248d589c313c327844cc48c7940228dca6f8a1313fa281c1e98a270772164c2ee85d70dbe25dcaca83d9031229241b182f102e256e4463897e9493062488f9167209a09544bf4a37942627f45008a07077a26dc1a689b313860a541f18889235652a44cc48c78512231a513cdd11401287e1788362942728040b9898894034e744c4818b0f920eb40c68a4913da0fa41c7857909ca284c2c98a0105461244aca93151ae1284e5248a13055e27b2509d39d1492287c5098a32943f4e74524818d030e0ecc46e92e5143e0bdc5138a33946a12a451b4a2787de27b250fc00f0042047a509c9fd0b26173c2f086a1092650ec3ee49f587860f044fa4a058bba003c00b80210bc2007404485390a7e27e6270947682cf003c00e828113f2059c35680c2940317742e78dd705521aca4fed46d04b527e60c58187050227b40b383b7046d27b60c58187075a08dc00249e18db226ca4edd39d13f527660c483a907d23a8474f91dc93a706340c383af05ed25de1a68976849f127412749d1831a061c9cb484589a621124e7c35113c1271e17c876f05ed25e60c4835314660cca4bbc341144d25ce066904c92e316c465c496987323aa43ea49658b0e1c94b1c4679a40a58b21b4c67906d247ca4abc5cf0bc20d441ac87508b3b1674aa34943877e26123bcc92f0ef200141bf835f04b605ea3d7c189001e005c0c386632af207e21bfc77906fe255c4a187af000a05d408d8339136e0bc44c28dd1133e0efc8ea89bc8f5f26dc1bf898514be1ebc4ab83b3031a061c17f871d12861de419c8005001e00744b285a102e203144b487a70eb61d943e491dd0bba175c0bd89c30b620f543f992e50dbd25a697281668f4f1e9ca5583e292cb00140ba47af92861de44ab837f067200142eb800f0bc200744b887af153a276c515828f12ca05f40608979014614cc3cb8a8f0ece3fba4b2c7790672250c1bf87af1456276ca7e888d1016255c54e8971000a06240078017031a061c1d882ff0e3a1eb431c81f9011214fc0bd47af936e250c1cc895706fe1de419c818d030e1ebc4e5828f07c6222c4468831235e202c73d896507620bfc38e87d30f5a19ec53a86390e151ebe4a187790672) (ReplayFast.packedGroup 6 0x143af446f800a23b222dc00510291156002884c836b00140da4449800a1bca205c0052c01102600287b288030014349438d800a19fa1bfc005129d0cb60028666860b001464f42d3800a191a14bc0050c850976002860a84b700142f14253800a17120c6c0050b7d062e002856c831300141824187800a156a0bec0050a5d05e6002846e82cf001422d4125800a115208ec00508910436002840a8187001420440b1800a1002055c0050719027e00288fe80bf00141694025800a0a5a010c005024900760028252802f0014012400f80be4d32002c00502ee02c40c3818b0ef20ed411b8169000a059c00b802102f654747609081026a261486083e7028644f2002c9ed01621de4002800f02e602aa007c989001e096c00280b10ef24e741da897f2bfa19ec12e89bd02ce00748db810c803b56d494b858b13a9003e00280b10ef2062c0c391a70cf61a94007835113fa0d6c4c4400f831602c43bc91cf003a09844e94005831a02c43bc82130bae173c0c4800f004217840c38005023a030c0fa81f90cd2110c0bc8751013d05e60c481870162030c0fa8779000a04749ce8178818702c43bc8005023a4e7419680c302f30d6c0bc411d816217742e783b5017e1aba061c5cf0bc206343a880b1000a258c221832d0ef2084c0078021013f0074061939d023a11e42c8817907520f9cafe86ad091a15cc287809e800b02c43bc818b030e00148e78237076a4e7436e817c865b063405885d70b9e06240c38a0903ed063605887790bba173c0c58021031a061c12d86ff1c0a469c4e991cf0e8e3ed212ec9890b6202c43e587790316061c9ce8157076a16544bf95fd046e05a4502837f0b6202c42eb85cf0312062c2f0818d030e07d40fc83630df20bfc3f9874f0a661d0a0bcc93d02f2259c36e8a3f127a05e452189670162062c0c3825d2806473c8d38a350cf60cb236eca4304b626644fd409f8b9e17843a8800f004204740c38925141e41d404f908e800b02c40c5818727060012367c3b30ea90fb67fe847f22c905f69ce896681ab162c47040b181aa0a9405880d505462622058ca17016104361f194bd068e2852058c0d5104a02c415180d507aa1f2c4f689890bba173c007818b002e00749ce89850d9e1ac412d897d136626f42e785e10ea21a0c4f891988163209406a829d13da05f406a82430bba175c2e781890d6204340f681ef0dfe0fb402989531d423c946cb8f1d088617c402a80b10dd21b6c79843ed87da26244bb892e87db0974007818b002e0074367897d137a26244d989b7130629544a0410d93da05f412e81570b9e177435880d50bae003c0c580170bc206340c3801d106e04342e686cf02d605b412d875107da42248b490ff1ffa459416b821d13910fb64c4834d136d04361bc85cf0bba1ac4792895300a615dc12e8595031a061c4be8a61043a372424781690a8a037417b810c84bb4e744b389cd147e24f47378a4282fb0a8c06ac25d05520fb406a898f04ba27b4140817d127628645178a2b13ba289475987d31112288c8d588f282fb27b44c783ed0bba175c36e82810f5e209443b817d10ae27cc5508a990d7e0d048b3485792be28ec4aa417d87da263c3d789ed104a21dc4fa825d05020ce41f18889111646ac8d78857073238fc33d895f15363a1c538895702f921de4c78a3f098e24f242bc9f3154223cc54c47af93da263c06a825d05021f4c4c443ed90ae03544c7825d13da0a043e983ed01aa09741548a1887db0a044f6825d131e035442b87d31312005c01083ef07da1ebc4ec81351db60c2472c47d3937a4e744a1839907c2222c8d788770b16161c3e989791d16267a4bcc39913451f4e12d89f10fa6265433d8957817e28e243bc39907c2222c8d7939d11c2522c33d871d147205a405f89d104b6283474389d490af05ec154825c81ab0974154817b0606263c12e821313da06240c3897901aa0fbc0f6895706a207bc0ba8157076a26241bf8877225a3ec48ca91150bda215a43bca0f0a6621da42bc61704650dfe3e583d323b903564bc885702e626242f085cf0bba175c06a892f06fe26dc1a6904c90af17742eb85e10b9e03549ce898907d20fb442b837f125d25e612e825b06a60ebc0c6818705f214ec3d88978933353a4520498f855609724c2c157076a47724bfc0bf0d4a28e212ec92f0bc2173c2ee85d701aa09741f483ed06fe215e6fe8dff23b909764c489ed0502576c42b87e704b9215e52a83e1111246ac4e18a5912fd09764f6892f131226f44bf8281249e222442b83c10bc2175c1ec897d1386080c1bf899904ba12cc35d89ab0b621fe43f984af106e0f4c4c787b70a721e5a41bc83713da0a044f08985131128ee2598a7c930b0ef4aca89c307a624bc1bf95db07c2222442b897d12fe2614101825d0d760d0452449e187aa270a41bc98913c224bc4be883712fd27861de82a513da576c14083e1111246ac4f04a398316061c1da823e946f0674a304a338e1219b43854a2783fa00fc0fb432986520c9c1c74a1d8c5e09c49ac42ef85de20fa509c2c329f528462ec86b2940f171c21040af889e02ba2a7c54f043239fa122c44d04891dd63ba82c5066127de15091ba93df16043938905112927961dc960293b717ec2fc87dc91df23bc9998de08e930e8c14895d70fad089e02682268b3f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f441f865892f71dc412980c5050217346e885a110fa553432cc3ad2a6a25f2062c2530b9a1dc46e885a129f226941d6897b28820bbc153963310fa581c347817302ae1f24a8e808f87ce023c062803b075a54d415385490a9a196433281bf03f10f9e1f3835b289d26ae0c689e6934b094c2be85cd1ba205cc92d82530b9a1dc41d6897b079a231a4c3c0150012048a4bdc97b130d25f61d6951d06c2198cad284cc92f7173415787718b9a05cc3b88acc9283050484442978b420a5a3bbc01b01fa510a3b8c941134a3572356c17d0e0d173612985cd0d5a25ea0dbc0390bee06da2e6cc5112fa2b322b1c7ff11c50406080827483131b542b18cb90abe279c3bb8771031204749374189831258c2173c2c3066d02e605c8016852f26b41ea83b902ae1f2499e82971ba2537c398873d0d1609742e6875905ce0b24b03857c852f0ee46e8951f052e1cc44d549adab8a116c9f989ab84ba1ddcb1849a5896a353a4d1c77104b9268635486970039267e39481132b79266e68e8d1b19c126661e894e4932f35846af8cfa932325bc968498f8af61c642704987959a036c56f9044930b20c48d44967973657cc5ce493d927a315a4a4cd471a8a1d94678425384a6315218bc6630f7d094e129898512ce2b344a4898713222ebc18b8c5307320a3c188888b235e521461b8c43095e14fc60c4317862e2b324c5c5872b69094e566894912ce2614129898b131e4e7247cc5ad11f126563e69254931f26441248399131e0f8444491ab18a2315c36c8c3693172b344c3c97118a225f625a8c3684a7259c4a4898512fa2b341ec898702ea25f4129839918ae314c61b85ad069a22dc47c959f17e9094e4be8c2902ae162c150899118ae30dc2d686631316100c4a38bf504a62f7a4c3c991131e261a4c8c3c318ad25f64b8897d1599261e1cc83e1111646bc4c38c50931f0a54628497d92fa31424c5c889111646ac8d787ef2a1256d24c2c96712922f1c56683c1062e30dc2578c1918a614fc1a691d518850c5e2a28984800f0c5c0034883862e220a440c31711011ffe18b87fe90030c5c40049879d0e30a24bec4bf1851259e4a4896716ca261c2a2897c93134f0c09b4987959a261660c84af186d260eb07937893030a8c4bfc3552a3a0dcc6d2497d8a7e314c9bf8c4292f725ec6144877875221da4bdcacd095230da110c203050a08824bcc2ad28f525de13d95a092570a14101892a92cf25240b98c0892c703c47dd47058cca1c12124c2a10491257e05f92fa92b30a241e082031cca35d24abc35b149d25561a589ee8e8719ac3a1494f855a282a4a4cc4f12872b342598c369283131c628493d98a61d945fa493b975e0a145e349318bb6585c496492f868a526a2f1c1870bc524962d0887c91ff537c09286fb11e71ddc4a2413b875e066415e89c68203040409d48ed87860e5497082831915202640488948ebb5214902875c827701cc09d468d8d1a5182319c20707aa1b5415089e723e209ec38b8633030e27da462c35b030922de1cc947d15ca4fb243cc207053a252243bc2ad2aa9217e1cb934a8cb30eb420045998cb21c2a02fc59900be1f7242bc74709cd0cb619687bf0cae4b4c00e484d89b63cba425c2b5067e4e9241bc6cd0ac50da61a38368902b16ac47c420984160824a3b474d816a02ec00b47498d061d222cdc1c30039143e26b859b0a6a1d34776811b1d72470428744c1a9be3744347805f0da2130233cc5810cf2225218bc815062d209638e91da902b24c4259899a901f1d8cb1a47338daa5612286c3b90b421ccc2be804b0a1a109430189e48fcb1eec3f047d3808252ea18bc31713591d7e089875e8f670a7c4a847af83f60fbc0fc475f8e5213ca379d3930cd10c5e18b8991133612bc49844ed887210ec2e3800908410fee21c949507f5103620f841d00124f6a1fdc6d112890fe6023963a87ef16540ab85af1ba2537c300868f08de2514368811d01864a043918477268215f21fac295220d0d9e1ea8454862f14fc18b83f913420fd41fd85890222212ca2e431789da24c429c854507f20fec1fb840d137227144ac89a5137e0d341dc864708aa261c1de83d5025e1d9c4c0851b05122314449887907b60d9c18b46679126203ca6d83da881b15144dc83f9078614e44d283fb07ee16ac3b1840d294d13b62a2853f07f2268427689b887f324c41fc898b0de61d7c1d2853f1342199c3bcd4ad28b5199e2c783f507f6199a3afc025137d0fe63af898b137e1bcc4e283f90a7e26821fcc58f02a61f0c1fd83f91b5220bc43f85ad13351d7e4c5899b0ebe58cc25489968ebf266c25a89b48dff22fc45b46f382e62562374c3b908a91b760ae81748d5f58cc356d2e5077205d234ac34d11911a4e1a691d48cff0a5406a44ed87ea0fec392858709da2ad2333c11109dd191e1e984548c870e9c96044f389e6154c27a4233862608ca305c1692b76048a2f1c20706e60b0c11c89f7008a005a2f0c695003906b66f281ad1232155c443875c8bbb164c3dd87b70fc20dc4a2c45d7867a0d0466145cf8b261f922e2d6092799047e021956d023d16fe14e8af281bf09c404680de859b1604a4682cc8adb25ec66540d58d0203521dbc3b7021e044c5c543b796ee044466441b1848e016c0d84005800a0eda2adc00510bd14be00289ea891b) (ReplayFast.packedGroup 6 0xa1463f42cd990232aa14fc2951c2e0a3c638427d8416502a113c38d0af901160d48049008a15f2105c03b136506b60fb937703f902f610581ad0b6a26d42da90af035a0a7c1d483cd07e2082c57a8207017a05dc40180bf1d3209f41138236841742bc0d6829f075254740d6820b215e16d457a829f07520f341f88207059a397c16f866b12ed0b3645681ad041628ac85784710b6a05dc49282cc915b06b4ab290ae841742bc0d6829f0752547485785b526c642bc0d6820b0b6a2bd4ab283a9079a081c238880304fa277c50082cc841742bc0d685b515ea4d8c51492730c5e559414f83a9079a0fc41038a3f039e273410586db0f9616cc3fb89df02de22b20e3c207038d0b3656a82cd15ad1e260018a6f10b906b685781ad0f12278c26b82ad08e20ea42da89b9137e54744c249bf855a1f2c2d9927114e605dc34f819d02de08ea4dcc5370f11261656a8581137e2b5a177d1af05dd1e263c490af035a0ab423885b5130a25444e48177124a26e24e4d0af035a0ab44a78471266e274c1de93eb0f122b5ca5886bb144926162da817708e206b4857892513a61e24b0c85b7119e46bc4c249bf95a6548c56049b993a658642db88cd23562af456b962b25c2279458641a5807e06924c2c9e115a900460cc8e61034a07dc0348011016629320d2c03d090206923c4d0af035a16cc9388a730d3e0f3c3fb82ad0f9616d40ce823b139205da29ec9b90f7d12ee020842485df52944c241978d7e065a0d6c5b502ee16d485793630a7a29c41d482a92a3a11c417784bb140614d40d642ef82ae0ea43e585b3079e1fdc3fc878913ee13744fe41adac3206b417789be8a7b14f4538c471095528ee9208db7047127f60b789fc8467187c11949c5a12e42543d2908292ef05f413d877088e325dc51d85b508e226d6124817688e342bc1d48a3b12c20a7c1e685b512ee05dc4e28a29136a199453a8a7108e129d6103945303ce4b443b84a7180e24b444e681e72b0127166978207039e06f43b89461017255d40c34977938a42bc51d8961079a0a7c10383a90b6a234ca8e835b15ea05dc78b80bf1d32273434c804d044e156c5288976817b0ea414f8207017a234c1e69273145229c431781cf2aea082c00e427d92c20d6c1d4829f2a3a0f34ae1827d12ed22b61ad829f040e0ea438b95c32ade273411e81cf015622b2539c6cd0ab525064a090ca94bf1a94a9d49f78fee27dc3fc4a3ba15e0aa452f85b502ee036c05f83fe8f1f021c20ac41508d91e1e3c3878f147528e651c8bcc93b3196c00e447188da11c40fc44358c4210d22adc3cf0ab52726290816e8417082c87d4963879626522f1c9d901e603ac7ab43ff9392258c82241c7838e178c1ff838e816f081c05e820711a606f412e9575016d25de1e6829f040e0ea416491e912ee22b2538ca29037a02da537c67b2a81178e16281c90bc529b63948c4a94770c6c51d455f8abe4caa4fed35913f9136e26d848894d30254a894a678b9647aa532c1990902473a4fec9fd0dbd284e4c393868fc7136c3f14a09a4462822098c0b902d204c45094a099412298e31381fc8fc71e1c3f14a0983fa28240fa4a6183f259249104a5f897a12cc6124a5ba60625bc52d4a5d988203345e84a5baada04d252cc06f00ca07f252ac5c7220129460ac9232949f51d411d4a4d83323ccc8e74a498e1228cc3724a43819a30d2520d5912402048a11ec23d0c0a08da51fc5732b0e0e3a51ec0170172026251dd2a7003928e60668c3c946b0ad408795a2946358142454a2f980a03345de4a2b8b6632e2512c7090e0e19340c34a238ac23a4250cc2ab28e1032e98180ca942b0efc1e08c9c941f2b947594a0d85122942504c5ff0cd1276682280e91f0d26de58289d9168902de4db80b7002d05460a88ab3021e2c02502d439297608fa25dc4bb0962129459944bb967a12ec59749fd841608f24efc7cb040e277a4dfcb4d168a26fc58149fb869a2c224fbc7830f9627dc16492a708dd27de2e385cb0b920b2494149f5898e130c95149ef8ce6564a4f5c9ef0bae27ac671431d863a31224f7c5d713dd04ce0998131002d27ce1a28bea93e3066415591a693df0d341a38cbe93db0d0467b49eb869632da4f3c9e71986347c3968d1693cf34646628725198127963b28ad293c32b2c6f28abe93bb0ed40ab838f254e081c37249d9969a1cb458149d595962b0c5698ab515a906b65a48b0702262d445a481ad160d175e1a285d6936f26dc00b49d38b0215fc5a349d18492036a4e6c207053a08da4e4c0eb1d8d13f624884fd0929271e39284f0938b131c25984bd1a79270e1e183c9193126fe08981ac937b131c2598d549373171c3ab49b787024fe24dac4c3096612f4692419b840e0a740cd49b3807a15f24d6c123002e02cc2be49a589b61c6a4bec01b09ba51da005c00b024615f20cdc3b5033525ee2598c34817302cc05c46a98d521d5249dc2c314011dc610382a1046d19660c38a30863b1cb43928be4859b2afc56082cd15a50bbe56a8acb125e2b02062c31d132a05f413b408f818a0a0412987710b9a1684a7c868f1ba221f4b19817302ae0eb43e4951d1276510432c960705de023a32cc5cd04a619646e8817324b615f249dc2530b9a1dc406285a110fa24ec56646598ee2094c06282810b9a4cf42d094f912f6)) (q (ReplayFast.packedGroup 6 0x143c2a449439d1605da287c8dd0a1d1b0686083ef2195198663589fd18cd152628885b50a91151e3df86610a8d001600289428d7f1a743854537a8420072261c4c30d921b0463244c38d7e310205ec94b16cd00168578a8d000a02f429b43178e0e1c24326810c817b25ec54a84a5127e130c2d385b7119e46bcb15875b017a0d742d296230e3a0c5a54ac28b15ae29de2598c4092f7129449f89a68a6f129449f828b14ee130e29b8720800b42bc5468005151a1294b198a91134e130c3aecad30a6b12cc61e44c3817a16941d18581139216dc46691ab0eba25ec29a8a951592130c60a4a95a5c22b5c2578c228b4b2aec2598baa895712cc61f4005a1c6001405e84ab0b4912c6631819718d512ae258853509551afe35f8c3a8b4b2ecc2638aba8963143c258857f9876131c56444b1874616942588c610eba311a287cc63096230fa002c50f152a15fc0024a95988e131c5654005800a29de4e485b7119a46ac53b8c3b032e310253bd2e109623192188c31114ee4b845d545838b02160c5b549a7987e12cc56a497b92f62b2a4a5cb530b7a2daa390c5810afe312a194c9a704bf2b442588ac8835f1c840d7894b04be15bc19447f587a61b7c3fa4a93ac661292196c78d06592a461d3835b29912a3e1d992e4951b2af42598bc285931c641644a8ba92207d24a0c0a5014631da480c9011281289e0fb8a2728cd2a267b78f9102863d824cdc35b05f51da652e899a8e571d9c58a46878ec62e02200c3c90b0252c4361962b0ed21c7439594bf0212100215dc7630eda2c420c1c57729a5058e3b38d0881f30f243e282030742160c0a98c85296258ac00f88cd119e235c361876d0d0e21ec4188183057603e40b14a879a8e1d9c6794a7d8ec62c7253ad2a702cd0b6615a83c505b127861b993d6939701d409b49c78c56007211fd5e5047d067e00e819f2b9926ae19181110b124df24bcc5ab150d24ee2698514912319cc186405f8d4220dc972805f06e21b443fa86250e0115ae1b9856a897b0e8425e409faa420dc495c8493013e1fda2a9c10f0296154c12c47ed91221fb208ac1150e5252bc4e545538aa620a23c5c475002d09a61c78269066d14be1e889e0808b0ee42d094e3008911c6114944e827b20dc297813d0f1611c2499c65d033a07fa3c4c4d3138d19661e18933294d11562d4950486330d4417c427b8766115211ec2ad0f12081c1e683a9047a258c4c8827b06321b4c32c48f79bae1394398811d0c9a1a3c34d946d06c20abca77830d0ec11e1632b876f8d3e1c2a0c5c3d31afa1fe40c587850f161b344ec870a890306648e78a4d0ede1202479c18d1af92346765889891531ce408e4811902210e2260c6d111e50fde26083f68c670ea431947598b161d62442c11f04a108fea23823e90231df44084803900626b2441c20707a224ea408c62d244609e23bdd14308fa3fc23acc283078223da33ac3af14e9002ea6f869b28d6168441b83b902ae1f2c1e9852f1356002a12cc2591c19154e2a988108a5f20dc06185c70a5d097e1a7877b2aaa1d6412f867514f91daeb039039026d11c63c2818d023a11c22b4c56916f2044c5c74569821e0444668452f8da214ba277c5a7078e1db42778553163914660978bee89df367c09785188803134cb1688cf117213bc468882d119a22fc8d5962b25c21d6c3b5941f1106049c45482f31c26052215dc7c5079258ac44287690ed60aea12cc10f04b10e361d4897882e30e340b8400b8a5e1b444138401023a265487e800b04210d4e0978bea865b1dec3ac856906a61b34368832d0a8d2a1e097876d238d1d063a08af106a61a6c3478167062d089e270801b002a581c1134a8586ea0fc2541c72d2b550a4e0978bfc850f0a4c1434a8186a24f324d5c83713561a6c9054a7f86a252fa53ed54b0dbe18bc49645d58552175253dc34f24ad18ce31989de94f32bec1a58b1e8e8718ac3a14a7797720c445e840118e3a0042440c38306ea0bea15dc2bb110129d60cc89cc94e34b8caa8812294df29440914a6b87561c7a52fc12f158114663b685188f671ecc55f4a5d9a361d8c6714a3f8df6537a51ecd9f17764dbc5fd4a358ece2ffa512c12f0a161d8c5ff4a0196d227f63b1962a860f0c1c3fe420f93de083c23b4049809207e24fbc6030c0e58f24facbb30d12318a4f2c3d12581278e55280a91575193e369864e841f083c13b49e183764fd457941c7809a071a11ec2070ee2217411e804d0189274ea3c8894897b37c405494c684470e8c34487c31be202a44178835251e21ec42a8222800b168400244a5894a30942598ac6894b12f42528ac88ac7158c32249cf814e57a24e4c5a50b4e310230dcdab16d9113e2f6844f0c35270603981348cef19dc23b46858d021a145db464f8c9e1c224dfc9c1157202a457446778cee0e3a35ecbc30d7a2f424dcca5d15ad267e1c08a3c853f0d344cf4293853e0a4a4dac2ab14bd12ae4fa84aa852f0e7451a418983120a5a321c3cb0c85192e1ca864a864f0c9c90f49b3817a250a22ec45d281d16fe10385be930b0f444e74257872a095a4bbc5eb14d5096e11a825a827f111409f437f87720dfa492c3c1179922b61e08bca81870ecc06187e08fbf0ebc177431187820a0c188447187661d2c3ef43dd872a0f72149c47119520a4c6364471851a) (q (ReplayFast.packedGroup 6 0x38c5d144ef8b0e15fa259cf8301de3fa21eec88f07b912ae1da8381017208da18ec31d18cd12960028c588737161cb1b436f8872189c29e43118b42055c6e894df2a421c8c188436d956a4a7c3bb40a1800a0282194c33f06d90c46940811c85770aec395425fa8d2584a00fc08503f10016871836f000a16cc2558005942e001485783cd07560ca446385b5003e169c3ae41c98fca0cca00fc0050392007c85783cd0756231c12f85811392202463441c9803e0724549825f18d5072612f801f094a27fc691401f803e097c56b41c7840e0f444ca817d0542081c1e8899510fe07240e381870471007e12f89bc800b2a3487183290d9224d425983c9000a13bc2da85810b4a2f6c1cd85a7187a0c44a58801f0d7619ec46245a78b02169c40445b5865212948579633134d0c4619486c9126a13bc25985a70b6e235c44988cd2356097c1888c0489df0f2425989b3127e160453e89b30b6a13bc5f8817b10ee30f249fc4b30b6a05ec5498c3e926b1b2412f8a768d93097c56b83c9126a2b542c086c9296124d625289ff0651233e4d09460910f221c56547d792862b5233cc28f052a2eca29aca2f1585131e07f8122854f0d4c2e6425fa15e0a9c29a84c7054e097a29ac99315a10a9e1e790e30756231c54982a721c60e3415684a50d4a257c0f4870a854f0dbc15385b3054e12ae1b78abe854f438c29a8a2b011e0a9c36a84ab0b020e7cb1688cf235e1f5c33d87068957438c29a8a2b011e12ac49f453586de14d455f85b389662f6a29ad0e3079e19e42d987f70eb624d44a589550a69252e8718679079e16cc3fb875b126a319c4a5894392862f3a4a5c4a529e629cc34e80db069641341f7865b0e1524d656a895515a519e606d808f127e24d42598cb30cf232d249ac535069619e44a1904d09660fbc49a8c909287033461f493f95aa19e45694667868e199a482c629066523de5b78c7a8b07160c4b3472b8e562d3a364c6c91591231615792d4910f290c5e2488380ce04da43fc2a123e114f621c94950ba614f235fc65b0d7d1e261b9961e8e431c84690876719c91e1e36887088b07160c5cf87671705198660786c518cd130e261866117950f164e18cab078a3392376c6ed05ed13d62c384f48ed31f9c3b44115873a045211fd44b047d1dde2c387888e43144452e42cd98e60b321fbc9ff07ed1c4e2c4941487d7527447b42c98b0e2a0a138c159110500161658004820b041416440b784e202da1f3c3eb07cd03161e880c48c17182c09046c1863e1e1a35ec15912f91ab60ac87768d0f1f34389466189861af230dd63313ee107227ac72d1bca4a7c27a45bd878631021f2cb7307c9088e4df8b3882a7080c0a982228b474f8c48745998ec628d22c1c76d0d0d15fe4829622830715e40c145618cf6000c244454d8b42537c34780c28a9346e44c24547857a3692174c9cf05d22ea2287c4f7091105961d094c702c912c601681948803468c36d43a39f46144c7d9436f8b6a05ec16580f900090cb62438700860f1584a5b42f38f720bf2177d1972312144c86c42b392022a22146cedf2089087e327810d0b321ab20d7c1d105f1065e0de808500f104061c1810081f30e9c46240bd869a27b2002d0af151a001405e83a701f21c7c2da8197057a129449f835d074e14440d788571b5e24c42c1875b2c5a12c4b15861b119d06be2da8197057a0f2c252893f06ba0e9c28887212c5a12c446688cf1b5646ac0d7821f16da4d5c5b3421f857a0d7494c83cb074e055c78b92a702ce24c20d7d62d119e46bc2a481af18ca16f45dc41afac5a233c8d788cd23564d5c4d88bb30802588a0cbc3a70f960cb40d740f9894a42bc5468005017a24fc1ae83a70a2216d409c82f30a9a065c177828d043e0acc5ac8ba301f22ffa159c5812c5a221c46787c3078a13bc0978bb916da395c10183a31b560acc1b7421f86ba0e9c10f837b118d0bbe156894f06fa569c0bb428d8b0258b446791af0a2204e42da828d17462ffcb11962b0e3a1d6c2a3428d8b0258b446688bf119e1f0c2d183c509de04bc6268bb9238e395c865820307460c1a0cbc54d0b0258b446791af074e0a3428781970b7a2ee47458b6d05520bba2a6cbfd09de31aa287c28d0e4258b42588197119e313445c91af240e16f45b68bb91e2e02fc08491c90e3a0aa452642f3952202f41e78a0b0a2204e41ae85b505e61d1c0bb811b12020bf40f18a8885e7129405e893f079e282c4d382a90f86129449f87212c5a233c8d788cd117e144409c85a30a1e04bc72b854909a60bcc43f84990afd152662385bd1759143e5fc85bd174502f625285b50a92250c287834f057a129405e96330a920e9c28885b5152215342c1962d0cc2233c6d58a0116d915361a782bd07960e9c0ab8eb90236060c92b804d0c8608a4761854c8a1f12942a485b51286144409c84a5017a58cc548850f0d821604b1688cd235628f45ff8bb912962b5a360cbfd18ce2edc4a58ad48a1f2fec2778c68851b2fe42778c64817b152428785812c5a0a3415e83a7119e0d3c6d588dd235e1b0405e82bd0b02440c38e96230b490a362888139051a1b062528e8b21c50a362c0962d119e46bc1468c610b7a2ed2146c5812c5a233c8d7897b17662e8c55d812f068a0a34360497b8b7a2fe4568894b825e0d1414286c08a1f) (ReplayFast.packedGroup 6 0x3f04419851308f604fc416814900fe2c921cdc7310e7a1eeca4e946d14661c2c1868a268373219c5b8414b8fa219fc26085b1197214ec04787a1206e15042ca839917da0d041df8c13158a305c5df828907b6222c4468853117220b449582c902962e9c5eb8109143206e4a14866306be0aaca6e41898f422fb41a083bf0a761504047812f08aa0624201888d105a052c0848f17182e0e6c5d3418988aa1b9c3d08bed0a76023c097834107b204e461081890bba280c8fc82b12171115622a8c2113fe307222ac3990f8614ec04785410f422fb41a083bf0b6204e481b8c1d158a305c65c84c10b0e2efc21c8c1501b60a2406683db2042373c444849908a919fe3d08bed077e308460e8c130cfe2b12521cc2101aa304a51ec3ad0e3d283ea1c962492fb283c970487b8b5625f243ac6f72321034e1e180d2883f14cc20f47eb8fd6339c69a47eb8ec61d9c67747c5a62240aa194d15f088a456a18ac765078e1f1419f82b5235621d4194887b0fd60c5449a8685040253fa51ac7330dce1292515c3a714f51cbe2c7839707c2522c445871d10621cbc0dc4a1780e240ba460cbe31182358c3968d58940324d406687508ebb1d74142893493ef0c4c80f47338e6605ea2d0c097071d135e00985a10f92537c4ff868f207211dc2be84d70af51cce4fb873293fb028440449fba3fe0a5a4fbc891101258cc447c88f09521d4219ac361066a05da448c4a515a1158e2f5856281330834a95809904ea479c8f4889093eb35946af8d0282c71d8c0b149ed83fe530c0fa49a7934e114422590cc934b04bc5f845df8b96177a460c7270e52356a1d5c9a52b0604da19ac3ab0309088e10983350445219e10988c110ce028c5c349dd88fa229ca0084d093b319b4ab486e491ef273c47b80a3170926465f1810f132123064e78866913b22744608f9a939319444ec49c39386112c2229176938745c42289186937b1ae40908151136e429a3f0c4b9098a30b2354c9fb163e0d04588456982a2273c2b443818fc2482c34386a88473066411c8aef24fa0e02069c39501a60f7a4d9caf9097232ea2f0c6a70bc121661a88858935f43647d38141213d1aae35589ae9363186430a9192935f104c97c405180a21274886894f889a253a1c4c46127f900661c484510031269e8698445219d268e8ab847d1ff119863309240932750d4aef45198a3230a2303cffb08fa45622e7c6070b9d0e261c48453088a3e721c4cf95089a45b2104c389041126465f18113172d25f61a685538ec60f0c96e42598aa6154412c44d789ae1374091433186aa0cc2432c59310c9232e5958cad0512342a3b4d14d0de2452a390c7690e4234722d1c5a31195259ea36951702451f661a688d88a8f0d442a3468585461a1455e84b517851e0e15182a917420a8c3428173157a39bc5aa46cb8b8e1f62342c2a3055e2f2a2bad09f21b215be0a191608acf4284ae09164891f14f418e4411a24a42dc289912e880348942004335937e028c5c942778d0a2ea43418c30822b27d4616406f82b6056415186cb002e01c4032806f1b2a217452580030cf6159ca7c8115135e54ec13b865b084254f419a8b2484ef000c33d870a822b2174055c0030cf63c1a037c3cd07120a8c0ad81590d96005c037827700ca01c403680030cf60ddc0ab856f0aea583c4b7823911a6063c0cc81771bae259c1aa836103d21c2c08a853101561e0c8f441158672094c001867b0af2055c2b38d95091e4e6c72c9037025e142c2088bf316b204545e9497b825e2fe24b3c37715b125561c3804d05ed253e24e84ca929717f4301870a8d031a043e3493fa00e11f48bb48ab8872370c531446988d2010421145ef88a617ba2b6c8ab08710016002856c903b001440e424f800a093a2f7c0050bdd24d60028bc88997001426548ef800a34ea268c00509a1235e0028d00919b001462248c5800a306a447c005185521fe0028bf6902b001462d4809800a2b3a3f4c00519b11d760028bb0899300142644751800a30e2399c00518b91cae0028c5e8d93001466546c580ea019c23641c78cc211b2098c29d0262071cac285b7076a0ea40ba46c18b7215ea34fc69f155a1cac557469f8d3e2e1c2578b8c8d3f12e42548b888cc314fca2341c7853a04c41e8885d040e56140e3817d132a0ea469785b30e660b144ee8174838f1a7cacd4131853a16fc046875d02ae0ed409886c9146e071a098c75d0cc204c41ac85bf25a201b40328169056519861e883b5040e055c4ca829d2b0a16fc12e92d1033a28dc2fc8db2826316fca0d81bb07a22a0414e875d122204c412995850d761b04362866107260d1c40a8c33097e3192330cc112b0a1aec3308c0b181a300caaf91e10fd11b165ea8be907862f8c5f3867f17b11b065618abf15a61b1456b41318eba0f441da820702ae26540cd85bf011a0a74ac281bb02662a0496b813100ca479c5c8875104721b040f482b28d8301940388a5906aa1b040bd93b10a6614e411f8a47101203cc7b78fa31f363ec47b088ef1f65202659689b7164a58fc595475d932216fa395c4b909462ac2364c67b0d3e000c0e345b7840e565c8dd45b58bf22e422d9c7cd0f9e00722d2c5a50b4d116e2c9845a8b4f0f54a2c45a59346541a2c0c37126a515fe0028be08a7b14f45ee872517cd14f63938a6c81c7)))) (q (q (ReplayFast.packedGroup 6 0x307456280a3174e0ab429989510721052e09d8c2100222d740118a53013640ec08494a317ae2b147378ba706b60aa4532413b804600445ae813b17ae237460b811106462e9c5018c13280a2b1209dc02300222d741ce8e0d021e16340af8c13140606245d3402380462f5c462813b004a308c4c684e50e3a164c1d68833101622ec41791ab00222d742fa88dd183e305c088858909e252242ab84d501f22efca4c814b17da1c7c70d8c1c82971d9499a83450fe21ea436386c30ac504ee09d802317ae2a4460a8c1d096a2b1209dcc23118a052c299802318422f5c09d8c1f105e46ac4628c1907224dbc3c18950829704ec60f801116ba30849bf8c168277008c5eb88c5105e04ec41988bb117e0e9c610814b0a82305c0ec8ba701f22efc0c58c1d15221c7c611897917d907661ae81b985520664b20418b80222d741d2883510aa1a0ca70818981462b120a5c01116ba1c743a3814a8277094c29d88c48237076449640238276231441988bb031230840118c190592046a0c4c13b004620cc45d88c500222d74272873f0e3a30640a5c713182d04ee01188c51066307c09d8c21004a308c40584e50e3a203c60c413b9072246c00891d716b9008e0088b5d106621bc09d8bed0046307c14b88c50e3a1c9c2728c2080470a2c09d8bed004620bc8d58c1d1846518c60a413b918a14ec165801102760484462825f183e0d2c1aa9088827714cc46240238276231416d801116ba533c011413b8276008c3e88253004620cc45d82c9182d04ee462853b00222d7401188391236475c60f4023804628f46104023804604ec0228c208277008c5f682b500222d741ce82cb106621bc4628c1f067e212c09d825f046234c209dcc1f00462fb4462883310de20b40088b5d021e0a5c49c871d09ca14cc699402397da20cc437801116ba008c60f8727052d008e462883310de008c08dc541182d008e5f6801116ba1cb414b4005800a3002008c005180205cc4624005800a008c5624005800a2efc9ae8011183a001406d811b183e04ec1e0834d23aa2b1460b8c15051214cc06683fb20ae411424d895905562e9a09dcc1d273a06e44ff8c2082374e74008935d0312004460e80451842052c9ae40d58b62062a002c00518462b149ae8971183a008e25a8c148023308c002cac5002200141e18ba7182a26a40114011800a0f0c9ae83d9158a2e9c60a80230b5a22248d5801117da51f46cf8c1f0a761732008c3c3182a16b40088ac5000a2e9c011888923561fbc35d897d177e035460e875b07a2046c15281bb29ca0e0c10691d9066d046e06a95151839004613e8c20800b09f46108ac501aa04ec5ae8005183a3054124897d177d001609d8b5d02ae014c56283c3047200145f688a3057a0d4442c8e0502361c74008948b05122efa008c5870b16349a002c23902762d7406a8403068222248d58d9f000a30746098c1f0556162c331835f002225a211cc3b717ad04ee1db8ac502762fb41ed8c1f07d60efc17482ab0cc605741d7835f24f239842408069013655bc964867b04710fae09d8bed07b6307c1db80d507860f645f183af03321cbc1af828111961a3424043db87320f0c9ae83d9068622dc8ea89270b5617342998d2c82770f6c1db8ac5055604ec1f58c1f0cc60fd4174c2e9198d0fd6352870a87d704ec34a83c326ba0f64444888b235646bca5391b50b9a14cca4f43db876e03545f1813b86a204ea1dfc6a514310ede13e8c21158a0edc5df897d18290ede9cf8b5d06d2305c06a8c1d0786251c44591af26ba0924609858b112a0b6e2a08c1e84fb06e43578c1d01ab035413e8a0305b62e9a13ecac518420e64abd8c1481ab0f0c13e80d5052a290a06ac6e707862cb459283991d0e035448d91f9190e224c09883df06822fb213ed35d04fa307c1e18ac5069a0a541f18889235652a460a439b873221ea002c2cb000a0f0c1a691d507b217342998c1687231e743f581390f2a40dc870430da14e42a43cf909e85d30e5c4f4883111160f0c1fa8023141a163442f8bed14361b245f18c9718ea5274098427d85d20f0c13e8393068e0f7c44491ab0db23052174c04518390b6e3258c1484fb51b45eb425f82e60eda118c2db09c9084655389cf16f107264a08ada82cf0ba44f18ac680ff10ec009801513f1011603f86630e021f4437387330ec20a941f581670a8205d434787d10dce0114399949d28da1f240ab83b91ba223fc39883d7039215f49a0821104bd0726b03847082cf01fc35082310e0104964f081c8808b0e44186869b0d1e059c351874100fe0e6c02281250c9a0d640e1863703f6151413e439b87220fac0ba439182f60abcadf430d861a164ca0c430da9f2537c0ba42318c9a195c03f859d25ca1cc41ba8536827f00dc09f407f8fa21b9c03f873283732b1460a84a9182501fe03f86f90f7242c203fca210a82151429d949d28da164c39e87310f621eec9e5839b147e1bec0908dd724160dcc1b8807f0b9a06e40eb929d065e270c47382311306124a118c69f134e144c09789b3021e4254228908a837300646df81b880ff164c37d949d00fe36fc98a81b9a366107402384950ce60c340fd407f8b261bec9058391147e4f2ca4e807f2346124c18682312c1e4de40fd407f876e2d746eb8121293a17340dc80c702be3f1c7e48fc31f8a) (ReplayFast.packedGroup 6 0x280c0998c4681470884625829704062b2c14282430542301c466817316c6163c05181650cf61a0c62382af2a76020444380f484430a5c1018acb050a0a8460388cd004a375c626867b02e62d8c1d080a3097a08840b28c2710a21544b1991ab1c36311a14bc20d0542301c4668bc50d0a0f341878c4b0b260eb401284e51bae5474626871d0cf6180407c817317e6000c3aa8bdd16c60f1c15a82970aaa1a1a187c2a1180e2f141068acb119a1f440b980f916c6123c90c42a181a63124106c8cd159615142578c34818b03145654133897e309a069cacb0166311c062c4b5186902ce1a68acb119a02cc62685b112e22f141e0939d01a6222c0628c2713fe312c3e1839902662eb410180db110e25648e18dfb209a1aec3fe87f3126e4dcc5f9830f204904ce4e880bf05560ffa069cacb119a02cc6268971178a0a2464140c5959612a461a40b387b205d405982a5018902ce05980d3184d03160598c2713fe312c1cc80c5190622248d58d8918860d3461a88f9192616b435d8bf329960f440dd951513321d6c7658383041a04cc19b40d393fe312c1df8aca818b2b2c147828905422eb45e2824916c502ce56588cd08f202cc1478289175a2f14a4e813118962fcc1cc8343186902ce56583c3069a25b45b184791906222c8d780c51896034c2c588e1112a2eb430e867b17ba1c749948e9501660982062cc83111a202c445885315960f0c1a6896d16c6055c46687c9293a0ee45d694df1ba2029c33d869b0e3a0f748e28bc504020a9489e80c528662fca150cacb119a0a541478289188e2eb45e282a112e231321dfcbc512fa30d2150c397119a0a84a4e8c47159655ec61a42a198960f0c32483bf184e0a841408c4b07860f8448d91b526ea1c7433d895b12da2b2a1f0c893107223245298339013612021dfc2a10502191462583c3077e0f844908929112646f44648bdd06721f7a1dfc6a51896026c565828914a62f1441c8207077e246c4f8848f23690f863528493047630d4a1c85ad0fde1aec38242a18c8a312c2c7839907862b2c46f948b07c223845d68889111619ec8d5883114a630d404d92e10b5a2f143f782a110261aec3b0848e8c8b311c6258645052a2b2a324c86917b919161cc91a51869190638789c68aa71d0c3fc44438b56154a041c443010518fe22186408beb110c32244cb8886132a268c44309a117be22192948867110c21945dd88864b1225cc4430c91001625c8004895f12bc00244ad895a0012251c4a300091316262800488a7114c002445188a20012226c44d0009112e2258004888f111c0024445888a0012215c42b0009115e22b80048b9f18fc00245c18726199a05bc29d016d08464df8210873b48ac1ce40018896000213ec39504f9035615580d48717185c3e243438686249a104c38b04110146226805082030dec08041b7889606da166c2cd15ed06e61ad81b88b6b11444ee456381d2253a2acc02f0bdd155e37c85b4878b589c1e2453786f22552234c5fd08d1147643289fc84f709ec4fe43db87b6582a28dd46d13f909a61e88268816f0f5405b43e786aa0f9a080c975020106360c687f4841f025410744098b66102227cc3712965136e064875289af1734012825289ab44d43789132894b129426a90230612412a26ac30b13ed129680e903c862b482c36787dc853312944044023804615442ac87d5062a243a123c2190be2091c14c886310c223c437085c0899319dc2bd40818102001213bc96b0eee1c942c38365117624543ea411584ee045225bcef106c512ce1d88174844712cc07995f08423088c64641c983920842174c2e91e9a3eda061c59313b616e41dc8dd10f7212dc061845f0c4e19a42a6831108be189cb1d89872459126653c8329868e0d345814227966a0d3458b40c3896e37443dc94df0b26276c2dc87c9065214e4332865501861acca2a85d90cde089c2bd40c38b263744a6f89a125020ee424c859329be1a5c06184c88983290407043299ba21ee425b854b000a14340b9859313b616e426084d50416077c946808909ae1894328833306521f8435444d7a9be19a4351854d09ad135600284b70a1a2272264d34108ed130625b80050a1a07cc44e44b79ba2537c1dc85b90f92142427c84998e4658ea238ca3915a511b6a90922c88ab0d340a644298c6a18a41184421a7fa22aa203c58d13f5100e25b800487d74e142e7842087b7164c4fe4011a9be00421dbc60325390e7690a93ab04e903de21480048003132440e88af000203da1c8c94b08490d7e15d8acc867b1a7419e810c867f193c90b433d8b6656ca10dc91304363f7410c90008437085c10d91088647136c08642ff91ae0cf43f442e981d203947a142db81d603c47db42c989124e12160c94b08450a2e03a902e84fb0a3c46c425f934611ec7f942398c6208c62368019803200120ecc4070009062e0f183f0831314742ab851a82e316ac3b1892282bf0ec40b8414ba85a21c209dc4f71445008e1e387ec802348340904005800a2314011801116ba04ec61094a317ae40ec0848da9182e150460f814b1846294c04d83a5158a27a40518c13174e216446d815f0a8214cc997415f91b649d431583cf0f960e9c39d82c105fe0bec0f483ef07ea2174424414b8fce008c0088b5d027630846d48c1729462f5c52988c50296)) (q (ReplayFast.packedGroup 6 0x4b84564410f82ba2b1c0878689047a2aea087c15d0f8e57ac08787b282a72b1c2538ac8808b054c0228ad1158e083439f835d0212043c42b8abe841b0834560415382a605740a88809008a2b44563835d09ca1c741138acd0146211455f42278a7620220a9c04515a22b1c28d80a302220d72022c20d055e01144a88ac0808b089c022820d02ba2b1c0a8826102a62c3c57c8b1303b21cb427988bd1072528a0a9c2af28e220241578ac710ee0d5c3d080450cc628cc35b860503ee06ec55e8ad5157e2b5c55d83c902a509862a28808841b20242a0826104190d763408ad484c30444130835d074e138c181880902ba2b1c07c8407018a231c063837b0a8a283c0ec840f02ce3f02207d1370cc60abc9c381ad099a4884aa6890a880f098428d80f9157a0d741d384e302ba2b1c568840703720aa40cc8745110a293a203ca45157509861308abf080e1cb456a4407880e2b1a130c809158e1634272871d13f62afa113c541101100fe26888b30be900f68af803d1f46051c84c942f0d1500f68af803d2132050c86a8067251a4de401f80412006443c8b985f70396210444f8261044e138c23e840e84c301048b9845101e246240f89148807b00f49c3942f1132004c034917320ae0984892900308a246240f881eb08fa4524410910e844f11448c481eb03be089c59884a31675089e40484512312457c0ec822702e62abc08890990cbf44dc9c34227962e089c1a083470f6a1ee458588fb15f9197601d86f2847b08f44b0461f886a28e2223d16122b6111c8af4565a6be1ad218bc663062e1c2c34e8565144d17fe0918a71058629d22fdd217046117e603882308bab370c33744ff89fe50fa264c4bd09910dde7f480e5208101fe03f85d308710dd61bb837506e207e416f81fc8b2f16449584525898a0014616440f8072103a21ac943145e034e8ea80d2830b19240c242a18c3e0a821edc06308690e36292843884330e344db414b8e4e274a01dc14b0cb6197c01d809b985a0014568403b8cb6052c2fe865f0b8e2b4401d809b278a02047cd409b807617f432f809b2286069e0f8868a813700ec32f814b0cb62b4425785f90bfa124c2ff80eb01e645ec04d8c8f04323dc49d1902c8137052c32d8ad1050219742fc85fd1122197c2578d510926026c2ff85fb017e476c5ca8d53074a294c43588391056246ca4291d71a922f8c29981a706a2094c19c8cf5025e199a01dc65d0bf217f432d814b0cbe2b442578d51092617fc2fd85c70bca114c222803b01d6165c1ed8579278a462a2cbd10f278a0c047a543db813611e401c8219120e323c42080bf23b6227c5ca8d53081e4afca41403b8cbe1114229865d0bf217f432d814b15a212bc6a8849308f217fc2fd85c70bca0f6c01d90f903e23dca1edc453095e22449e28439244650ac2998d4907b607bc7c343db87b62f8c394834b1f1d0f6e1ed96091502354c67a87251f1e3dfc1848f6c807700e401d81ef03e23e2c23f82d1284a2f8c42083db113e354c392840e8077451c7c281f303be00ec9469131223642f4168830917c6171467a457988a63eb22afc763150d052e32f84ad08061314597865f098a1b0c25685fd0bf217ec32e8a230926052c58c84c5095a2cfc26284ad0c720d342af86711675157e9b885968297197c262865d095a17e42fe8809167e133c23a85790926288c2af86c300a617ec0b98ab129d24dfc57f8b3b06b617540a546c38cbe1314404865f095a13142fc85fb21622d02359c709142e08c227cc5b10b9e0f8c446880b0f561eb43ad871d09f21fda357c5870e911a8ea0b80828d3f3d7c2258f5c8d2f1a5c22984511f191a5e7c4845722a91a567c8845322b50bce22990ce813f1ef4179405f951e017c972859d0d4220dc04f468da92a4f2c7bd91de8d171a2c222844d1f351a2e7d1845322e516869e594950ff512f62d0857a862b174c2e3868b062911fe23f916f089a3e6223fc453097904ce099899684bf268c23f825e8d0f0d4435c45538aa61fda342c459083e10fa1cbc397072a2d4a341c11102262d5a33fcb99021e19de66b811116f9046e1a783a7057a57dc15791ef023519ce0f582fc8cdf0c849d0892c831303dc0c446678102053232bc809102a21fc4fe857f0e5628d4011c7650e4e0e7c01142ff86960bfa32ac70f2b31193637a88748c97081c1e888a314dd19261b8937a8c8b126c24e904887070e0c9da461d94024bca2a1c7bf0a861d5a2c7c1c1003d160648881768ab303cc37a85588aab001425788ee897b11147d04481915214721f0c8f30d9a24da1eec7090e160fd49e595e504610efe6e1823087431c5c3c842ada6aa0ab21c6c8c1052a279a099c9f502661d8c68243838dc20d0e47185f4861f020c9d385f4856b18444bb42ad9b860cca150c00f0626240a14bd2ad099508860b491368407002421141338ece27d208fc0c92c1e2622066c12f134a03345dd40c586ba0ab4505837b25320e343e083a913fa05cc2a285410b76283c062811f02661c240dc87350aca49e20b2c43f046104ce3dc87b50c9a0bec87881872c0a3cba08fc37b0b021c2c08f87b905f503161fa86a5234619344eb40a3919a0a8460380c5188e03d4625817316c6028c5d682a9041a3124a748bdd06b60664240825128461a9408f40f5919a028c5d68acb293a) (q (ReplayFast.packedGroup 6 0x8c04a853b0046025403681bd053a066c04c85410a8a370c044893308461a2a04cc06d012a0ed410381db039e07744e680bf004608fc2a283be812b01b40df81bd053a06ec0cd8173076a081c0ab89eb06c602c404a80990ae215cc1c7826d133e137408184df0f3602da04cc02302e60a74058806d03760d8c0df81bd033602643ca8a67086214cc29c842305fe09c204cc02306c627ac1da809902724874b1d8f17004614cc29c928d0a56512c17f82308133008c05b85af0a6214e40448a08812b008c058806d037605cc1b189eb037e06f414e83b5040e16540ab837b070e041419380cf14a20f2405c8099012a1b02067c023053a066c1da963b1e2e02e41638793016e14cc29c823d01120bfc34b40b78b9a04cc11b40b1804601b40dd83b502ae277c08280b12c76541c01185b10f9605ba058c0230162055c1da89df07aa16c41b387cb00da06f414e81bb040e2944a7580b90b6e4992058c02302ae0ed44ef85b100da06ec05b8f1729d6499203fc9b722d101b6067806d02e60ed4103829d016227ac1b1807f1e2e03f401183630a72086203fc02300da05cc058836313d60a74067807f024a14e429f85cd033a4dc4111419d8d7204e44db8a5f218d0496011806d02e602c41b189eb053a033c1da82070b2a055c09280bf1d32014c2dc84fd09061a52092c20701fb28ec34a40b1853a033c092825b0046081c0ce85450a7615041da8595017e3a64248860b0d3215c440880fd016208c212dc023040e04940ce8541130e14ec0b98545053a033c03f83b50d16497c21f83dd14aa4dc48dd4125804601b429d81390a8a150414e80cf1e2e096c3de83dd135e4ec4292812484b7008c29d821982720aca0cec0230a8a15041da823f009602fc50240cf804601fc036817303360a7406785450a72021429f846b06c6173409c81f7033a086412d934101ae09e212dc04d00fe1ae4036813902e617341b189eb076a081c10c812314a20f543ca82372b0605f4099421980460d8c4f583b52c7608d43858219217213544bd42198d72086486391630dea25ea067c023053a066c03f806d02e60ed4103821311320224946827904ea01ac12e8f171476096c13f83630f6e079c29d80590b9a0d641c080cf1076111437090d32246003c8c34381a19e45dc289916c86b31144225904f227e43340758a5e84ff3c5c2ba844b007909c64f5844684bb008c1ea837b002a066c0368173024606cc2a0853309f614244f583630f2a1c6c223803b02fa4a1a12dc1eb0aae518211eced7288e5182105c06b205d049637b8ad080ff01b40b9887900fe0d8c092823d0046082c1da81570a6614e40448015130e58ec061825b29bd08f6011817306c627ac1da8367293a173409c8795046e0a74099c795027204cc864913b06a60a544bd413382721c840998a25052a42e2092c02300da05cc03f836310f2055c0618124846f0aec52f90c8824b0a740fe407f824a01fc011845b0c5a545c21b819b100608f203fc023024a116c2e888792a2e1f242ca81570a7616e403f4125804621e4a8b850d29be52d41da85950fca15143dc82310416022400a898704b658ea036c023040e0f4411b887904ba545c22d850d00da082c765827f0c4618b4118406d8046097411b845b0efe545ca6f827107a20ed4103859512ce26b4b1d822f04ea01b4092425d804608dc13883d102ae081c1da8595033616fc12e8381004609c40cd85bf2b0a21e414e83b506ce52740ab820707a226541bb839d21da0ccc1f583a9076a0d621f5c1e90c46233a1acc06506b236ca1d4c3b5095607a40f38359804608c40e383ea84bb008c03694650a6626b211bc2371e2e04c204dc52501362b1a11fc0230a82151411f4237833608da0b2c0230f6a15140b24237846e0974011815707a20ed409888d30a8217fa14dc039283909761ac82378046055c10383d1076a26540989585033616fc14e8249017e234c12e91bb046e0a6c026864b0a7e14cc46893af0d150e7e29f802286ef14cc011417382e6008e0118808866b485411842ff807619a216dc65b0edd0b663288786853322cc31f4201a4be00247ef417b9f5a11348c54177888a1134225915b1f22458498a93470ce5008e0bb820100460b6432b817a804705ec14c82af00461b5438487510cca12ba16cc17b066a008a030c061144d008e0bd829900460abc30e402380461d72100c29914d605ea011c29902f60abc2c08022831f0b6c1bb40a18e12123411840238532008c0bd8177055e0ea4463837d2b4e54d433183612b121b9c39987d101421e1452487090ba618ac2a18554804721fc14c86e70e6605ec0508af5004618cc49a83a9055e51ec17f87c30afe0e7c44789b5010205dc06d8a011e2e257cad38109031e079c1008d7305b1008e43f80a10afe205439582990dce1ccc011817a880701c491743c9833606f400b42ff85fe15fa14bc2970bb90e9604a808d10e50d76157817486af0aac38542618c0612ea11ec29d1009026e201809a844f056c0ac8016841b11c48314153821e2414334410f807647ba022c10f10120e940228153041a2b043b28345246e14cc051420d95822b343f3879506be04bc09c90e082a70114569410f82a62b441578951008a2b4c55f91d712322034106810f157908361578951157e2b4c8eb890f2356) (ReplayFast.packedGroup 6 0x17cc5e9446388c61574222906688c71574834440f8a7243520a8c249047a0e2c0d6825b02e6197c252846300d207dca1c858d0ae6111ca3881510286164441f840e88c74de404480410ae6111c0a881430b22103e284845101e242fa0d6c06b08c6370c0d6438b839208f4124825b055e0a8c0f8838b02e6103c1c4858c871705cc124823d03e2096c32f8389062f129411e825b261a4a742b9844702861644156c451088a434a0e4c4a5079607249e681d712a1072611e81732aa6260c1e584a50eea0924156825b02420e2c837897f03a2077c03484e900b202240208573088e16340a182cf062e0724284438b82e6096c09084a5047a09241568281055e075c2ae838b05a215fa2c6c1210ae615764c884c502a11296124823d27de0924210823d02720f2c281868a88430924064823d04b657d42c6440f8492096c94e93150b96171c87287bf04de1e6a062c249047a096c2ca8663018a103c252842103fe07dc6e1857312964a72210c25b0b2a031420784a50ec2198c11e943908424f042b944a58b2619da207c7610cc651c4124823d04b60e9c4a88251141603e4986813928720dec17d87350f62157405088d10fae129458984af19f1031611e825b0242254407c80c5081d165611e8c6309e613145a045938596044c33f4421849208f4210823d0d1516462b981430a1d160656f8acc808b01145a74423884616022c6c25b287207ec0648139065646cc3df4423884605040a3844d2189108e2c0842302863da42258f668b031a7c2c0844d2129160622b869e84ab095422284512311140e4e58139058653da179c50308ae0bca2aad63310fa031a022cab7008a2d32276c2230aa511fe2aa847f089a3e9a23fc44b0aa9108e7c5844b1f1909568b9844b22f1058e35c847e816f058c05b423ba7be1c2210dc4130925003e007817a836b08ec10d8aba8277011c7ef95f50276122a014c00f00523e7c2258fa48053115c2269182801f15e42768255036a108c8bd85812446449c79188191bb2435c8cd800f108e48ec2c6825d0a3e0ddc0a0848b2872426c80291111bba00a42f285c7032a48b416589868b1b206486b82030a0e050484d4581881a45ea276d17b083f13b420f8009245a171c1bb841c836b3c3c77385fd036911b63718190884709547cb8fa5081b17f4b17923500120ddc211425588ae3e5c12a8377081a09541bb94391eea17b42958f6b0a52466c28f824904ba14446c68f2309163d1c91180311efa003c423923b032a0b2c1508fab267611b2150c79f054109566e18f7d0406096c2828fab0efa3d4c40c8dd927963dac8cd8fa906261e7c12a849f19ee1a346594203887610e42e382028357119c0d544cf80d6010426742d1a102109c0f881e303da41cc8428573262a010417e909d11320b4480b849d17b515fe84a81f120fd0e2e31c844b20fe41a483c81e303da15cc8389083262a17b44e2909705fa0e2c16884ad098a2bfa2b9c573089611448454573a12a1114846453b8a761b6a2abc5ad125d15568c484571f4515164f083628a87112c86c41c5aa024ea40e240bd817a344c1a28cde838b54040e2833285431c34150454188f6091a09ad5830fc604d2010c1bf004114fe31182fe8a770fac1fb938a8a731114868453380f6115c4d74011837e0042267ca07099d14962928451088a4612292d16f089645d2287d0cd0896433a284cfcf088a3f42281cf6508a23da227ec6eb0dee450227dc4af09462b1a1fcc37724c5049611183f9024913e660284b5181513ce25684af15a1139628b8ac089bb180490843a59f7203bc7aa4023874a008a26bc5970045135627c8022899f1a1401144cda41e008a1f0c3e10045030e0618022898f133c011445ba966008a21fc8f3004510c626b802281ab0354011441f883e008a203c66100451006355802287f71ba401143f98b4a008a0e3c1c700450fde2d3802287d7251401143dd87f6008a1e4c64700450d9e1b38022877f0fdc01143a9a8b2008a1cec95d00450e064b8802286b31e84011433591b6008a193c4e500450b7eb1d802285a735f4011429d9bae008a13fd49d004509d64a6802284e34cbc0114025804a008a137d275004509b6439802284bb16bc011425b8a82008a124c53b004508fe29c8022847b151401142238b62008a103c5bb0045073e2ca8022837f164c01141bd8b22008a0cdc64d0ed105e62dc802282cb126c30c8296826707e40fe82df1b7d04961ea865c820b143ca5d40fd8046164431180ed23461b7a067c0230b22188c20040b79ace1db468340a981522aaa058c7cf0f9238ca04cc57b0a06131a04ac023268e0fe4afa406d804601b41da8595033606ec0de809512e2092404c85af016202dca3f85d90f9a033c29986bd0245033e01187cd0bb216bc12483b50b2a58ec35e80b8816f198c1698773016d02c60118099012a527403681bd03360ed4299853b019e1ae4ac180b9024658ea04cc023012a092403683b501321dc40e981d10cc20cd204cc06d012a02640dd8139037a0ed405c8023293a0a7410380cf2aea02c413781df0e11033e0df818728c2074c05bca3702f102c626f82c70e3655d4083850904de1ae438186630f7656da04cc023049225c40df81bd053a06ec0cd83b5040e055c3ca879b0f9a1c5c1c7826f1dd2022451d8164812b))))) (q (q (q (ReplayFast.packedGroup 6 0x2ee07280e91e9101d6385835d0e160abc1ab8701104601e411f86d10d9a0e7c04d81cf29be4dc40b6819d0176021403a85cb087e086203ac085081601d415942fba04a050c80c40bb817602d40b694df205e1d3417d801d0816104c0f1860d0dda1ae217dc5cb09be0b1c21f8500833b0e0406d843104461f2c93596070af653b427082d307524a0438c83bd05f627ac0ce861f209901e6385807929be0d7203cc0790e160abc38083810f96026c155882321fa0d740b683a506c64bac16943a58e1601e404d8223073e1c0411f82ab06ba05b41579371070243f441181ed01b60ce41a8855302720ef41d290191eae050481243a58c3e0d62170c7cb06a20eec975407986721c2c11f82af05021c0436686bb04460e7c1c0809b0dce0aac0f081d503da1244a6f80db00f20b841f082d306a21d6c35c860d08b2125424783a508e2187c3d38ac2892b0e7c04d86b90702036c3738495091e0e943d38534874b0e9482d90551eaa511481a4495873e026c35c838101b611c418e8925074a2b0a170c1cf02ae0ce411187cb06c60ec41ce8a1f022e0b8424a83bd075253b4264449581b60d64051861f074a10ec3928c0f179e25645db4079839e08fc26b849308b2104c21f8363027201e40af449186ba1c2a240cc050952300a231c58b0b0a2d1a1b7c7d706de26e221dcc3d095230ba210cc330cb230c21cbcac315a6196456540a991ee2b1c0548adc871306f424a436faa0628ba1b0d1d51aad0d660518ad51586139456942f39586590c4ea4287832a490c2fa427d872e110a101c7950c561e441e89322835b06b427d80a482c3463c2268fb2814b080c124809b159209f46028c25187a0014052816126fe20cc61f88bb064e08fc38e8713186d09f65648c25000a096e1cf80a284070f6410181748493080c5b0423b89021332101c20304762b2211ecc05187e30f41e1834d23aa0ddc059423b847e0ab2101c173180a033c101808f159208ec61f827f175630f41a6827c84770e6443d8c3c84072b24612823d0009033e10180cf1876080c06784bf1591080e6168ac7096a30920a8c34d0d5d033e25384a915a1026e04d87bd047a09240678151040608ec143809b0f7a05448bc80cf049208f404d87bd0406062411dc1ed00d608ea101c09b0f7a054411e825482a3026c12d823d0f7a033c092815108fd04960f683b70e15033e11e8249024a033c12d820329760e2404d87bd05e6114c0a442f385e60924067838901361ef47d342f3847a092409280cf04b6080ca5d838901361ef4143c4510291080e11e8249001210ea067c0cf047a026c3de847e819f049404d87bd047a096c067412581361ef411e824904b604942748189040605220c4c45308a23e9a0a4cf9b08ae45e2092c09b0f7a08f423f81ed0336026c11e87bd08fe07b4029824904b605e412a80c5035601042e5808915a2226400a836107fe138485a848a819f1f4c12a40c588fe4a7412a409b8136092411e82f32c5e05240c4409fab1e007204dc249047a0bccb1787b5029203141ac85cd0cc6077c199809b06de129204dc14905e60d6411e86630f6a096c04f8a13018a09242e6962f0136118c0a18421088a426204dc14905e60d6411e866301361ed401d8125019e096c04f8a1303be07c4124962f018a234478b82790a360a1c2564125824a03f41f5409f85e60d6411e8653007607ac3dc809b037a052412d809f1e66582432f8157076219ac00e847302d2124228dc1430986428a287c68301450d66124823d05e658bc0a4868a85e70524062823d04920d641188dc30b9a2064179812f292a0ccc5f884af14bd1426088857286b309241c48358871725ec628409b8a120e2c11e824901360314a4a8dc3066614642e6800514bd142604d823d103113a61248388898b114486c438b847a092404d814907160e2417944ada17a111485d44a5a18a1114861409b86b208f4331809a8843108428991530286422a210d159028642421acc23d02920952156c00518490726156850e8313062434541ad89f634fc0028b4283130924064823d251905260a880c5047a092412d81ad0292173423f929d00824a342e385c90c06252c15287010dca0d640c489a50a8643520c4c0f7095e297c86a4149835a08f412d9439018a072498a87bf0eb6108417e9609021208f4020807b04921734044928d00d22a04211897b029220a445f81891875108e25684c5159110860d681c9047a0104946825b253a180c11e8041084202244c385750de2159a210c4f3187507260d68151047a11fa0d6c25b268e11a421082b282a3092412d823d0405031611e824904b6054410181ad018a129411e81c905e50e2e124823d2c5d0726062823d04b60724193851b0f721a5c0a18145062e3d6c2288f5e862f05cc09041c983920abc124823d04a60c5c1b7c97b098a297a18bc23d0492054412d85d506dd0546062823d0d1603142528151047a096ca1c80c5094a108c9ff817304a3048495e83a72689072606284a5047a096c0b981ad0392108c118812127fe50e4b2041c9818a06b411e82491b8607f20d6c249047a58bc06284a5047a1a2c0a8d3470565031611e824904b60e2c0b9865f035a031412881eb062d0316124823d071606b412d81730cbe072425281510f7211a4331832704a60314231812f0146) (ReplayFast.packedGroup 6 0x1213ec24901ee001213dd349265a0f6a137c46d26910986222849b093a41420bbc17722bd0966aff830684af2544981424b87fe2b42124c5cd2c66094a11ec4710ec626e211cc0232359072e0788ad083930f8c8db898a83572c8c58d8b1f16421c943b184ee83430d6c18b4061aad201820a6c4af000904ee2f684b0814b18043204075821e14fc1f540718c4e0bfa002c0a5188201c400282af04c21e7403a826f066a00942a58a731bb2252c548803b02761ae40d0852482770014157807104c21e7403a854b04de29cc4a583351bb205cc548803b024233542848b7a80e3001411c8a9117b6001411c83350eb60ddc0b9839f07ba10c4130834b00e2002c12c8b6080e3088c15783e106aa00ec4a584468017269461b4005980a001411c838100be09841a6817513fe036c0058dd907ba0b4c1f58377142a4f0412b8081086a3d5a005c23900be002c03d838101b609841a6800504461e74038813b0f1a0f842a5803b0832095209dc175000a27fc11c83810fae0e64130834d0f3a28541ef888d105a05344d2808f06ee187c12b400b84720e040ba805f04461f2c00583eb07520dc423f815701da1a2c9a3813b05bd002e11c838102ea00144ff8261069a017c111875b001618e434587ab268e17f44848f1707c2224c50a83e30496072c768400b80be11fa002cac9000a002c1cf82ac80e33d5c8269057089607cc82e4005814a34546878b1900be0012005c17504c21e741a6800b00be0e042a580db077e1e3450a8257010210d403881ab1ead002e130834d02ea02946a685bd06c2029413d8dd102ae09843ce823900160efc1ee80c30272023c2a589a50a0a072211ccc41014b1f9c130879d047a08e461b876311d2301415780a5187e53a45ed895102721e544d290e0814b098411e8239186e23a46029633014908e6564823d047209841bb823f01464dfc61f81752c660ab211ecb61047305cc11c4071839e08fc0298157047a1a2c7cd8189286a48d420185e31eae1bf40388434847b234411e81f303e24134075913c847b1e7412a8dd9278a4f04ae9870903da295a11ccc0504c2092411c808f0f3a08f2124c15d13fe092213dc05f188109e61aa81c484c3026c61e425796761a4c5a04239869a110c1cc8c3e8437017c372421984321134229904e84333d442228f4e84230df454240a9815208441a6827c80e3488c03882a504f1082629181368397072c63e828918dd072e1478285194d068639487271a9504f676b839f238101760ba823f08c2119c235839f013627ac24c813d0dce4624804917900ba03c482e914b054a075c520891f0ad60b7a09ec09b0932175c373813d01e2068425c87a30f4a072c30b8615224a075c8a441cb9c4a17d48c0917f0bca1e620d0c8e511c6482437088a722e6450c9a481d7224104f6801809b0bae27ac37386151ffe17ac2fa88e511c648ec3709291269206847f38fbb037607445208fe303963f2a024c08700910356ab4958b0f21017e04d805f00ea04f411f820906c6086433d8223126e1bec00183e10d360354169838104520b8210cc13d00ea026c11f820906c6017c11183e10702036c49b86fb05a61a743ad86010d3603541cf8219136e2b1c56184632ba2410c55f847106921f5a10cc0db07fd082602f82190df60fac3ad8223126e04f403a839f0136245c0ba821b0d7227ac1c0820884373744a90837e8433199409e807500be0e7c1c0809b0e12036c10c81f7144e07f441f86a501aa0984042823f13d604e48178431031e10ea10cc23f0cca0b64384813d073e0e0410d92212472261c10c421b8702036c09e807500be088c1cf809b07c20b4c34d86010eb6082424c821b0472279c8314239869a0d1c5f2421b88e20d34517420981b6413423887d700fe221c4b28a2e830f127c823413d847e01d402f8223073e0e0404d80db086204f434e86a50d420f8409c8359030e08241a080db0146086c3eb8bfd187e2f3c3b3812f0b52471c6e78dd3176e230c12b421b87da4752104c0db00f211c4812418780ea0e0404d8356827b081c09e805f05560b640c3867b000606641d7823f00ea088c04d820909da473c39193712502578a104c22306fa082438a83a8827b0e0406d807500be0e7c04d8239027a4c6c10d83eb05a60ea437d95e326e20ffc1ac421b80be08e409e9569073e026c98d958b047e01d43cb8351057a12cc17c413d847e10c41c080db0cca01d402f839f01361b9c0df823b04f604f41d9851d02ea1b4416c837b0272170c1f58631046207b417b816908760d5c10d80cd077510ee04d86e70d52297c10d42398cca08fc02f809b0c0a101c21d823b0da20b641f581e3047110ee11183e12b1655a496f879707d5102e06d83bb08e21f5c4438a2f0c3e0fb628b83c117750eee80f8519095226921d2c489084901e62858c5280eb2a440b9839f0a1e0e7c0b981210136009402f833509ba123c853405f8cca0e0403c807501b60e9402f82e908ce124c12f8bc112e6309210dd0c31f9a431402e901e80bf1c043858075055e1b341cf809b0776017c10d843f06b10eee1d2807500f20fb456343a58e160abc04d83a515860d3456943a580ea1c2c11f82af0446026c1d283e1043612041a6843a874b0e0406d8431055e026c09c8357833a0d065178353204906761a0834d17f5)) (q (ReplayFast.packedGroup 6 0x48d4b17800506023e041bb84af1eae127c7d786f90dfa15e42498f870442150415981e91eed00de31486230c4e18947c08faf1f460584189849b0a2609ea017c40d01362354144825d06ee0c8c12c85308053026c0008029005e1a2c038814d01361a2c03886e70c4e0e342298ef5006e128c91192352c5e37641809121002a0ddc28f9053093e45f437c86fd001e450c0a082472126441489b89871086073c4269531139100de345809b000a01c2017c44d005d00ce24f8004805f00049a3802f08f2026c029890101020504716909900e207740bc86e703de07a483e93b1006e41dc9df86f92032091c007402f9fbe498c00483770282497c84c402988a60524014942f0a6500a622981490136000401493af0a6500a678d847f00a609741bb85290a3e122ca1c9197091240248899223005244a42f8821d0465000600090d1005600bc00090d10066436422b844b1ede133c86a4033805e00048688dcb083e3dbc22690d4805f0004868802f006617f402190d5089a3dbc04d9347253a077c98a906d06ee42dc86f827d03e607ac08790cb02a642cc17e90e1059e0cea021c033005e000420690d0806f06f438381050906158400680090836264a019c02f0002434486c845708963dbca0790d4805f000401590d0800300bc000840508a6103c21e8f6e805f00dc7b7800108be435402190dd00ae00bc019823f080a011c24e9025009e43042ac80f321b62b3437c80ed143a10b412186a3216d013e37e826701f9011e02190dd00ae00cc23c8001080a001407e804721663b8c44b889b252222c42ee84cb0ac618840799025216e098c860404780ae00cc23c800103a642dc31081e5052e03cc860404380ae00cc23c8001093618640b28e1301e62294860920903ca3b8c859403788d60002019c0cf00021994023805480031314019805508c200cc86c90d50c2a033c37380011c4a3f52019c4c521b2101401980371faa09b407780f101ca11d47b790c1204a078c230806501b242cc86a8263036e42da01bc033098a08fc86c85eb00021bc437b86eb21b6430486e822f008641b401b8265216e393486a8a17041640940748f6e808705a41cf803f808658840604033806600fc0004033898a08fc23c90d9080a3f54249826d0066229c2da808308ea225c44d86eb2182207c45890dd04ca0e7c26590b70302016c027808d204a022c05680070216057489b906c811b01942fc405ba05e435424e9321204900fe86c86f721821bac86e86f121b61b9c262822f007e11e411f80a52c1e09948178497216e4354812862100b60232052d0d90de2436c37386eb21ba1bdc860822f007e121c26281bd08f219b42f584051cb2396c2cf80a50d622434a6090df216600e477188a1100e06440ca906d0596479c1118098814b436437890db0dce1bac86e86f7218208bc01f84790cda1a9c6e880a521c2184c13291a1216e409402d808d21aa18b429d848c811b127414b4001898a43642028001011a4684812824f08c24352046c4c521b23dbc02a802f08f24a14a0084d08003131486c840501fe11e411f80011ede08c401780e9204a285c15a90dc800303fc23c90d90bd6131423090d50002126c24e90dd204a037c032808d092e036485b90c1048638a49578de881ff131402a8461019e001486a849d10b64092041c6f701e216d202acf6f00aa020c7ea80f3218203a4812812b216617dc96b906d005e114c04d823f073e033c002814700be0abc25485cd0bde2284403819502260b546a08d430886344202acf6f005e114c2028ac708f6436c11f80cf000a1b9c07f90d9046217ac90a90b70c2e015418740ff88be1be486a849b21b9020e077824c80a3498c1bb8200808f011c26790d1098a07c4860935521c201ac9bc81f303be3f548658333216e03c423e830b1615011e86a840f0896372c86c403f8aca031a015c4671ede116486a805708ca43640238479005603bc07480f31faa4094860813d21b61bc440e849b27924372015c047082611642338465082a11e47b7803f20da00ac0bc90d500ae43641cf8e591cb601441d290db0de2134445a881b0105014623290d908b2435430a804708f2119c7b7805700a240940b290dd007e41b401580ff0106205c45884d10dee4304133959081ff15c423290d908b2435430a804708f2119c7b7805702ca43740bc8207073e08fc72c94ed09c243842e985d9250214ec86f86e70bd21e7c14c84d0808f119c7b7803f20da00ac0bc820708b2435402b846521b218541cf823f1cb2396c20390b30bda091471c902521ba27bc2bd804706825114227800d082e1b9c378821309c2284486d40479ede03bc0798fd52762011c13384252b22593a01fc45921aa119486c839f009600fc1a080ef01d23f5496b9024807f012c0bc839f1cb2396c01f80ef1faa05a4518403f88f2116486a805708ca436430a839f047e059402890dd204a03fc86d85e70de200fa07fc04b02f2081c04d8e591cb6120c244809901fe58141d8838529da036c87083f704d20d7a1a0c407084a42cc30194450de2436a18bc7790e250c1e002849d0936177c3ca87c90e1e0c1ca4b87550fb61c2482c8f11044a279406d43078e1e525ca03870085c30a24a7b918e85b304bc5f5838b052a297a156c70f04e10a3e2e6832704a50a2613e828589f6) (q (ReplayFast.packedGroup 6 0x94c14480b30d7e05cc04d814d006a554c38f835507962544055837306f200a4a7b811f0192030c05d81530482067c0fa81b502b61364195848905c208f410c4035806a03ca0a6c035029a03ca09ac35f01d5028600780350142028a05dc0811f0a03c47a2400f82ea00d400740b3806a0abc0ba800f801e028a054c2af0556026c05483e4808f065423f95ff0d15010604d86a10b3a2a3c38095210dc900d6020813502f6069c0c0817b026a0104328865b0166138c04d8207050a011c23980350e0e02ec0ba96330ab61b9407c848f02c502ee09a8285006a124c02080b303e607ac4c1942302e900d614286a50082194409a8181040e011c00284af1576121c37c847502f600a434580bb00ce07ac06b80352216085c801404782f2131c33d80468303138c07a417b89c6065209ac0290166138c02092632bea57fc06189c902ea0024006809b02f6064409b852d0d7204d2061c4730d220e22020c0b309c6030c0c08041297612420c0c00509f602cc27180c30302124c34e80c4830306044c14195805214ac07a40c389c6013ca1c847f24461ebc0ba80b389c602cc4ff80c31ba2537c30080c581ea00a429580c481a70d340694191855e095a031c1bf062900ce0318032831b05340c64189813609d2075c09b01d5040e0818208812b119404a411b8136046a061c1570185061e152821e830b026c156418185560fd20bdc0a10c3505de04d827082cb001461d415d8e2213fa06ec09b01b905360bc805f0f1a0f8432d83d30b42095407a894b055e003c0ba40a1855e0a7419387370a0a180434789c901420e7c38493c104a902ce0a68173016605740afcac307862b5a0aec00f02e6026c2a5878d06b102ce04d80b2824b4a3434540b3801e05cc56a80b31585003e00788190051003e1bb8289001e3e8c045d3ef0051016e5618ad3024a2b5a029c08b1819003e1bb805300b605e4040828900f6055c00284fb00521a2c06484f70a0e0b242458f17001e0e748018abb1b7e087488740b395a61a4c059415b854606ec0c24153aaa606a20a4c71d13562aea0a3c71d064d04ae5128000824b0e6c56a410b8d8a4b9a082c15b097903fe1d3899a80570e8c01540f58136152a079c13904b600a2075c79501fe01e407a8acd17ea0d148b583ef22a203ac07980f120ca3ecc42d901081eb1e5407f8079025e2ffc0b9812f16b204e408283270e3a00a41cf80f50b12044418b8365123904160b9812f16b22ff4a748bd3020a050c1ad916a820b2ff4a748bd3207620bc8d5936f01f22eea07fc139000103f625d8391288e0024530406b827201ac56640f783463c32076d15f0936459a06fc6a108b6083c94040d9847e0cfa05ec1cf02ae177c20440bba29e126c8a440ad839e055c380832d1bea10a4118833d0881029605280bb01de3d5a052c0bb1f7502365698bb50117319c1b58c2e8113073c0af4071891e418a035ca5f000101a61798ad680cb30bc2108c0280170e2c25a800a80b73dec0144017810e021400b405787a20b9a02acc2f0abe2522028cc3d0fb23102019d2910dc21884019404f83120522023c0030679010e0028645030e457201ec5ed050d00ce01993b4806f3ffc23d900a806704bc2194029806600a4000803703e207ac0ef81f3008e4e1c0358065008600f48b991432242414c310849d282100f62229149221e449401e90570bee00e41848479104206c480188470442482447e4047805200dc0f98033000210f40218143213211148494043a2be11148ad403780660004014825500d64e1c9bc80370286010c2288fff22b64f040f6870909fa072c8a14043806600a412a806b270e4de42ba9009278207b48c9870922961bbc0e54037a126114484f403584c20012019c0350052010422e8089113201a401981ed03e6010c01b81f303da010404480151132141c0d983b7024a0d6c0cd93710495010e01480412676022201bc037221e42648929057231a46240219148806f112c01b404388da4eb201bd19520ba44a4889909f2296064431093f6806700a4020808900d2117401a8001006e010c1bb846903ee0a04019844b0ade0b42021c0370052010404480691132117401a800100b24c54147812f0086406484c907d01ee10ac225941105a1010e0a1915f22d209bc88f4037a7fe00a4020808900d2005422e8035006e0ddcaa48123013605cc2e281770d5212bc05e403781364eba01ac0292872079c283802903d611740008575089600ce84c814322bd00be2798ac880530004014802f08ae11447cd863908fe026c019854b0a2214a47d99223245a3e0499d82a11f6100ce1bb8438805f00a400084570c7211fc31886350c5a014c6ca8faf1f023ecc22886eb1f3600bc10a8fb0805f171c2e9809b0a0a54843a7854b083a06fc2668483286900a600080291f4e00dc0148fa701360bfc01780351f4658bc0148fa7005e026c17f80351f460c040148fa701360bfc02186f91f5e00cc7ab404380523e9c017809b05fe00d47d180511f36003c23d8529008615b40d64043a77e1bf42f18ac6806b109c14483f90d1500be0148fa701360bfc3738d9500a606f4021868b1f464d1c2fe802f05120acc7b081e90a42097419181ef1eee15ec245817b1f0e1c1cac0803508e6153c23792608087026c0148fa705fe1b9c2068f9b2446) (ReplayFast.packedGroup 6 0x18b4519821a8063003c33281fd06ea0bb41ad90ea805b003c0c380112a761a84332839f0136121c23a84830462021400b95830d7203e40448174805705e400886bf001e54ec33d80030cca28cc1039149231200ac327802d0812121c2419003010645ca016c179001e00ac0c38011229254ec350867b0006081c01a839f00be026c8c7802d0d724a044c2848706be03c4801402da31e003c015866523120004008953b0d4200d4124839f00be026c8c6879f063a2614512402b801e19948c48001002254ec350803504921c241cf805f01361b9c013918f149218bcae98411042a4632013c00f00be026c0184011801e00442338459006a0abc2e682a5073e199402f809b0dce0004096802b0bbe00b47d18fa70c2a00cca2384251eee009c025803d1ec20b2c16b86551f6100ce00786651f4e3e8c04d805f0dce11e440e849b00623eba016c09b006a003c02f802b0bbe0abc2e68001025a004422c82a5073e19943738145008200b448091610096109423c881d01da00c69919496805b05e402080010282026c01a800f00be00ac2ef82af0b9a04a409680310022119c85a82a50556081c1cf866503aa07841a8831f0636014c01689af1e3a00ca029c179040e003c1cf907712a600ce02582eb0132060c212402d8282003c1cf86e702fe00b405785ed288a2394471923b100200cc0c9809d20fa40a47f3402b8002003c008846708b200d415785cd0cca1b9c177802b028a0104289916b03aa078420891170066238c0574041800205140a08031001e00442338459054a0abc1cf909922be012c1a88121024640a4ac880432bde537a018c00f0022119c22c8035055e1734332805f01361e5400082ef0056051451282af001e026c373918f22d618540f08363222e0b2c016803c80230abc0ba82a5002200c406d800f055e00d42e684930d4209b423a86fb00820e7408b8017008700d42e6800f00be026c052805a80830a9406d82ab055e026c01b8041014a1262020c005001e0e7c052800f00be026c0294037855e003c0f6846100ba010a018c011055e0a94155800f073e199402f809b006211cc048832d00821b94316862b0c5e574c118878f03da078c042801701821124199809f13d600da018c179002200d415790b5054a081c007839f0cca017c26386fb0d2208a434e86a10062174c3e69281081215ecac1871906ba05b40b480b500e20e3c00b83bd07ae02b4053833280630abc0ba81790022131c086809b0d3a003c1cf86a10e9e1a4401a82af216a0a94103866500be05b40b48071107e00c423095f9060a10dc0fd874d013e029e19c8036813f0ef417383c480e305e41c280e6806f001401a82af0b9a0a94155800f073e017c04d803700a72aec0d58abd11da2b5a01bc2a501b60abc007839f0136187c0384031854a036c04d8011001e1a8408686fb006a0abc2e682810cca017c11881d703da18dc021875b09320dbc17d401182f200d415785cd054a0aac103800f073e017c04d8011018e581c0b681690062075c0f681e3002e024401b831100a6027c19989eb081608da029c2a50556003c332805f2b16014a050c179070e263a01bc179070a0bda018c0110556031c0b48035055e173400786650dce00044d782b3025e07540f080310c2e4bfc42788eb0bea17ac2f69104806341f40a08f808023003c1cf86650dce00dc00080a10672051401882b31f4e3d247cd80111c4a1bec3088fae8063003c33286e703ae11840189003224a4624af09172806300040508143006a0abc2e6812d006e003c1cf866500623ffc8048fcb0bd638e400886fb201900c6007846103c6075c19c8035055e1734152839f0cca017c04d86e70152374451f805d13620b2c2a6800501b618dc8858307006200f2050c001006e00d415785cd001e199437380a103ae07b423080ab223e45848ad878122bd02861578281001e0e7c3328231084e02cc2be8dd10146042438e80a107c6029a059c00f0cca08c4097839f00be1b9c0548fff201202ec2f585f5054a183c30b823b016604840ea8fbd02823d0205dc2a511ca238c91d86e125fe02cc0ea81e11e823f5c0a0813b20623ef2059cf431fca050490981c31f7e08ec09040ab801e199437381d703da11847f28ff71fe63f347fa86210bd600cc1a140a7801e017c04d8c0d1822300c2d587630b0a24ec37f91c88143134c007805f0136222444588bf117213c42a885850a2a30bc3b18c32806f00d415282ab001e199402f809b006e035404f8053a6461c0201bc035055e17341558281001e0e7c332805f013600dc37d931b01460004032812d00a6028452b81e1014e07b41fe893f2022467495a8fb2814f003c02f809b144a1d8c04580a715ad014e157809b054a0aac6068bb5179a1d646334037801e014c01a82af0b9a0aac140839f00be026c0518065006e02840538ac302be1a4c56a40a1801e017c5dc8d891749014e15782ab01362ed40298ad2813f003c332805f01360354a4b87008117003c1cf86650136404480487a30f3e3ff4343900e806b08fc007c179013602cc00780a1050a06f435f803506ee022caa9871f06aa0f2c4a880ab06e60de435c87e3017615ac3c481c30a42027a05dc1bd0a5a149c19784730b35022e01a8377016600a429593030582049201ac08b02f2003c14280f50142)))) (q (q (ReplayFast.packedGroup 6 0x832008c0f70af500360bc81bd0006003c1cf8665000a0a2c90b832d0ba64adc2bd8f31093e37fa004c175001e08fc00782af2a7619941f9800d00060e7c04d813901920d544a895532a3a43bc35c8a27023e0dcc19580730c5e0eac08680090116000c09c955306aa003c33282af2a762544513832b2a3a0e7c04d800d0d720fcc317807306e60eac086811f123e017c1ff8044801b000c007823f02ea0abc1d6951d02710026007839f0cca026c1f285690619000e0018175006a003c00880130006003400480152ade006c02f809b06aa04d406b83fe801b000c00681751302000c0118174801b004c0078665002228cc00480032ade0e7c00683910e1200d402f809b2b2229240e2862b003e09fc0118026803f004c0078665002228cc384805f149218acac881c5002a00d481780050056094a001c179002200240078013001a005400d953b0cf6000c3328a33040e007c3e4827f0772581c16f808908ee026200fc01f006a023c00980150036003c332801114661c2402f809b000a035c81781c50065007e0b98053006a003c008953b0012004c00f9607046a1994384839f001a0e4401e91a100b20014230821302e64dc4047805f01360d4409886b9149218ac0169173231a4264275829a807b005400786650462592490b401f82e60044004800f073e004c0068391006a199400f86b30085007e04d81730026005400d808906c60ce401a808f0012003c008953b073e017c03d81db007a035400f80572b2100f60b9800f00be026c1da82df0212053c051848f00ca20ac2c2936a803f00d4047817300220024007839f002600341c8953b00be026c06a852f014657443bd80648027003c33280110e120e7ca9d8a330012004c00f8049007a015402d8351001e017c04d89d90dca54846e8405b801e017c0e240558026036a024c03d01a205d401e8009003e003c02480112a761994519870900be54744a883ad00c101260078665002228cc384805f04f205d200fc03d2aa605d401e800f002254ec332801f017208d42c7401f876a004416d803d001e199451987092a7600d41cf805f01360b7c024801f0082190431583a103320c62024c3b505be09fc01e95530026003c1cf81c100920d440ed8a41008501261da82df007a554c13f80130022003c1cf809b00aa1ae45208049031e01fa02ac00f0cca39840d2819909550126007809b00ba130424c401f876a003c332833306a2010416f883f003e02e2020c00f0cca0124091403d807a09fc0208053806a094c007809b073e014c000812f00f20d4c5fe80a3033a2592029c00f00be00d4129809b0255010601a827f04a6002400780112a7619ec02f809b02e603ac09a8055016e26742c1403d80260024008800f2a761994384805f13b2004c004800f0cca0044384953b073e1a6c07e803d242648e4118403d801e004c02f803d00460f5a013c027158e0d7c3548606804f00440048026807b05e400780112a761a6c3e480130cf6000c3328709040e00d41cf805f013600f40208173026a155419383ad01c20fc400b83e706b6025ca49404182f21f2433d8003001e19940ba8dd10772010451381f703fa1ce4172801709c20412020c3b91ba21f2404d836305c6287c1c790fd0af900f6004800f073e19940088709002654ec34d80fd0f9219ec0018a33040e00d404d8ebf13de1acc0508087071e492c1d983ad2afd004e0bc80090022003ca9d867b000619945198709040e017c04d864f002609cc5348077007a09fc11d869b023a037c5138409075a151201ec00f073e00d410380112a7619ec0018009002629a4050805f0cca1c24519807704e6026c01e83370262035201ec03504a6003c1cf800900be001404d80a30046019425483588047003c004809b006a001402f80eb026a12a402a401382f20044007864f001254ec33d80030cca28cc3848207006a026c011846101b24854009864903fa07e423b804d0c0a10242bd817d0a5e1c4422d958b145212da011c00f000a002401a805f0136008c13f813104a600ce3ca802b805a003c02f809b006a1e54004918f04a6003c02f809b00aa12a415d40238022008c297802b0066003c02f809b000228948c7402b802200140118009006a00aa019c1790022003c004953b0cf6000c1038035073e026c2e6828f04a60f3407c80b10fb618043aa8711289a1322015c02d011e2b34013c0c707fd008e0bc8011001e193c0048665146654ec01a805f01361e5406a898106fe05d2004c1790022003ca9d867b000619945198709040e00d44da86bf04920024213878f00560014013864f004600b40cb878b0811008e007866500be09cc04980770046119c099402782f2003c1cf802b006a017c33280110e124c8c270953b004e0014004842704920004016851300463cf42b04023801e19941188023002d00ae004800f002200d412486650e120014015862b0da65644016c0010a261274832402b82f200d412480050b520024213800f002254ec35086bf0cf6000c3328a330e12081c1cf805f013616cc00e8a4909be0b1c2bd8107090e00b43ad8795040626046d282eb14a209ac1ff8068801300440078665005600d4230953b049226d401980d9242a00240fc81fd28ce0d4401a800f0cca00443848a1708c200042f18a5e8067004400786650e12) (q (ReplayFast.packedGroup 6 0xec408c800f01ea119c04a8169022e09b423a8016812b0ec404a407d8026173409780a3004600545fe809d00fa0d340e4409586a2026c15e82f723720744199407981360ec408c800f02720af404a90ad012e0d448dc8155130a0b4c99195d100f2453a04ac3b10232003c09c809502d2025ca0d8072812f026c15e802d06a2152204ac2410009003e11f800f0a564a34345809508fd02368db80928047008c04b407b8b8222f4ac68051847e023a019c0591805008e04c802302ea004c50183b906ce00b403d83c907f60d341f1888d11ea20b482280330b02012404684548047026c009834d140601ec1f1888d105a00cc2e68d8900822ee41ca802300a1027e11f8080806708fc019800e80df01bcaa24033824e027a005c157039e1f3c2398032800b02940024003800a000c00540a182f20e9204fc6670009027600182d88133000c27c8004812f000c0674075800601d2049c83d0009024600182fe80c7000c031408d819a0012045d5c90009020604080048113000c0874083800627b203fc0030d9501f600180e280f7000c33c800480f3000c2614077800622b2039c5e3000901c6ac0800480db0ba4002406b82f221c2034c20500090196070800480c30dac002405f8006062202ec1792501016e072800480b312fc002405780061ac202ac0030d69014e03e8004809303a4002404581de0012021c00318c501060018c64807b000c5fc40378006302a01ac00317c500ce0bc857a8063000c5d9402f80062d9a016c003056100ae14a8004804712d4002401f800630b2009c0030026026c630401582720a9c0004013800a026c25a8c3c801b000c08a40058006033c564800507b2007c0068013002a00b455d802300062b4456a8151014500561ea802a8027000c5688005005a2aec148800d003e0f640098175069a0fec26a83d3002900b600f8a03000a00343e5809b07b2004c5648ad50046028c1ac937f06d22a9455f81571145004e009839f157a0f040698ad480570fec0ba401f8006007c017402780da02fc33a401f81362b4c04d8005047e2b3400f8abb073e0f640af8ad7072e0d3456a882502e1007e0018ad105220e5456987d915ad0016002801f1585008e001839f09e5007e0bc801f0f1a05cc9388335004a1f2c1e5809b06aa554c011839f137a0e9c15e80f92372209c0c192bd007e09b2011c3350eb6008a00fc09b15a6007c5668027073e05cc0518aa526fe2b545018149064d009e56b801f159a1d8c1e583550047000c04d80290a064fbc23f810f02c1007e11f8013800600ba002c00515862b5c0098015847e01aa009c06b066a00462968028801b026c56940059586026c569809b0fce04d40b98377001a280c0028aba801b0044554800d161d004656480a30aae2b52007c23f005100369bf8b128013000c27940058006026c5688aa515a62b2456085a30b5a0f1c1a2876515aa051c491400382f2001400680f90012003c152864f0cca28cca9d800300be026c0ba823f073a04e439180bd130900360078003002200340ba80050376003c152953b0cca0d54aa98a26801b0024002800f054a54ec001839f0cca026c006806d047e1ae409c80c9048206eca338649020207e497882df00ce0eac0c3876a801300141528003001e0e7c07d8009008206ec4e040098006003c0048351002308fc09c4009801e0e7c001933f000a0a94332823f215a585c01881fe800b0024002800d801e08fc001839f0cca09fc4ff850d07721dac009400580060024007823f019204e41cf8665001a001485680fb25ce05ac09189cb0d8a0af41a881c72c3a0be2002c01f001200340028015002205cc007823f0b9a000c48f839f01360e7435c8023014a07b402e848f22d1008e007805f0136057c5618329136e05c4046401f80120034002801502e6003c11f80030192247c1cf83ff07222b1c55e8abb15860a0c3bd40158006003c11f80c9073e199415583b50722004e08582de800b00340018009001e08fc064813902e60e7c332809b26e21dac15582db10b254ec38483910d7220fc36292f1026e040cac1848d000900460068003001e08fc48f866500be2b5c008876b0556178c033846102061c24002c1790006003c004823f123e001407b816e802300240b9800f00be2b5c006823f0006247c1ff801f014a1bec85681ed08ce30cc12f839d00b90036001800f001208fc48f817300be26d400682cd1372411400880c30026007c56b4013801e19940018009047e247c82e800502720c0c0b985cd00be1b9c14586fb0dca415c82f860f0c5e10bc2f38383207d00460bc800f0cca000c004823f123e41746ff817302ae0e7c02f93712032004414593230df6415c95b905f091604fc829401182f2073c0ab8003001e1994380832d027a15ec3628102801b05e40018009001e073c11f891f000a26d40b981570cca004c3808015003e121c09e86c502060034008401f801e19943848003001208fc48f80a500ce220c01b801b0111005655e8abb11da2b0a009c1790006002400781cf047e247c00289b502e617340ab839f00be026c145932301ee4adca4b95d10af654c414686e50df6574c009848508ce02941cb8ad48027000c004800f047e247c00289b502e65744146839f0cca026c3628493046204dc973816d03da078c5af8a57091e) (ReplayFast.packedGroup 5 0x59c00680551fa63d1c0a28ff88033026c00380f50a0e006404480751262002a00cc00701ea138c12a85d501e5004604d801105e208fc9ff82f506ee003c00e874b0106001c008823f27fe0ddc0078029019614ac08d8018803b026c00795d30122013a008c09b047e0ddc003801b002202240488629125a032c01440118026004452b401b86b6001a007c03d047e004c00b803d010a021c1138007001e0c9c00d801d0a7a429c003800f007a02140438227003600740b980170a1d007604d83a701fe29fc1ad888106f613b4005401b800e05cc00b800f215a00740909549074e006c15f800b05f20f3c0c5401d802e0684003401b857a06bc190400f807a08fc01e839f000e00740c283cb001e0e9c00d8321069e075c1f8401b800e007400783a7030a0f2c44180c900ce42b4192801b02b228ac29b86d703c60842007c09b2a42003a00ec09b000e0cd400a800b0796005c00e8883215a0b0c1aa832f03ae07445158a2d0d71007604d8017000e0cd400a800b0796176ca1e86b92a420a74300801d058a0cc200bc39f0079005611f803c801f026c35c943d075a0082005c0eb0026026c2cc893c80132f9c9bf8b56800f001c004839f08450026003839f0011001e00986dd0046028c0058007001e00540178043003e00b40ab83b10d26018415e83c300ee00c44ef8040802b004c1a68093111646bc55a80591861003e01b800b0065001e009800b0146008c36e853d000e303c5ad8bd51806044c27a85f300a20762003c013000e1614007801500862f9c015811300f6108a00ac013069a0da455a808d0069003e5ab836916d5002e05180230dba002c0078b5716d60da45ad400f8026008c005853d08f2028c0078007800e010c1b48034800f004c1a6802b0126108c445888d10a621b445c91af105a202c55a87ad13762f9c31d863d02261d7c14f839305ba053c15b82b91dc600e402988971142001c3ff8807032619f4034400f8026008c00580a3181e2f5401b85870be60d2c0a5808f047e173a005c0130146008c36e800b001e2dac5ad802f011a2ad2007c013002e3c5c0848119075e028c011800f0b9a009c00a813906da0a4c0004027802e02fc1d78119001e03d4005835101163ff402d846704724132005c09b0026005c1d780a300461b7419c834d00f2303c5ad8859057a046405f802702123814ae9800f0b9a03d40ae82770802002c0c68c10802f004c05180230dba005c5a98b6b16b60544017407980260d344f9403d884600260048164805b004c02180370a2e00f200bc023076204640078079000201f400b802d00e205a41a882b2805b151c016401780f2))) (q (ReplayFast.packedGroup 4 0x139c5158609069e14dc15e83a702e6003c14e8739045a006c00e864300da49f4a50401d801e1284036401b81360f2c112806f27650046003800d02e6003c19c8011003a007c1d3925700360a7411682b3026e047c15195910009007e009809b0696028c003800d02e62d5c004811105520a8c0df829d064e0eb4716805f0c021d5402e8f1512c50076009834b0146001c0068173001e00745ab8111013e3d8200ec339001a001c1d384e724ae182411f811b0189006e04d82bd000e0e9c0069257003346e40e6892c80230ce400383cb145a2544004c0130696028c003817300110036006801102420e7c00680110032136c0144019801a00441bb8120802305cc003400d800e05cc00d801100320e7c04d801f05ea001c008913725ce008c01f801d001a0094031800b272224c200ec01f05ea44dc011803f000e0e9c00892e701f20064010801c8047001c07c800f12ae554c1548a8a8043009414e87390bc2002c0e18320803b026c89b800f000e574c00e85fb03fe575495e80dd07d21764356401f800e03e41d380110032003c19381b9073e44dc01f92e7001a007400f84931e0e0e2426b804b01b615dc78a86d707d2019200fd137000e0c9c007807f0bf6012c12895770826581402680a0803b00ec232826d092611cc02b400d801e) (q (ReplayFast.packedGroup 3 0x340b9800112de4b440028a5b001e00241f782b280030014005823f0272000c000400b8016003c023400b800e0014006800f073e02041bb800b0f960cd40c281771b2a1c540354009801e01ca002c017000e0f2c006817300220024009834f1456577400c800f00090066115960e80270024051800d003e006c844800907de001a004c007079600641aa809b0026028c00d800d000e28b400486b90a7a421a00cc951000d0046003801912a20044003835500390066008800700320fbc00ec0a3003600340078f59008a01247df92d12029006e00381730d05006604d8011000e00341d3834f14560af400c8007001a) (ReplayFast.packedGroup 0 0x6800f00060acc0008007001e0fbc0384003800a005409c4001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36060 : (runProg 6 (evenMask 217) (s36060,get4 s36060 0) p36060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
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
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [12] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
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
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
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
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h40 h64 h72 h76 h79 h80 h84 h103 h108 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36060 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,Z7004,(R u1 Z3 1)⟩,⟨Z1042,Z4434,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5258 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6170,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3594,(R (R Z7237 u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1201,Z4662,Z1201,Z1201⟩,⟨Z1943,Z5463,Z1943,Z1943⟩,⟨Z2748,Z6408,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z446 65),Z3855,Z7522,(R u65 Z446 65)⟩,⟨Z1359,(R Z4831 u72 72),Z1359,Z1359⟩,⟨(R u108 Z2174 108),Z5699,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R Z2887 u104 104) u128 128),Z6588,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4199 u15 15) u79 79),(R (R Z7768 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1492 93),Z5135,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z5990,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3035,(R (R Z6817 u64 64) u128 128),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,Z7059,(R u65 Z31 65)⟩,⟨Z1119,Z4492,Z1119,Z1119⟩,⟨Z1761,(R (R Z5275 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z6218,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z259,Z3641,(R (R Z7286 u64 64) u128 128),Z259⟩,⟨Z1231,Z4730,Z1231,Z1231⟩,⟨Z1996,Z5528,Z1996,Z1996⟩,⟨Z2774,(R (R Z6448 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R Z508 u76 76),Z3882,(R (R Z7596 u64 64) u128 128),(R Z508 u76 76)⟩,⟨Z1394,(R Z4857 u72 72),Z1394,Z1394⟩,⟨(R u108 Z2218 108),Z5751,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2952,Z6680,Z2952,Z2952⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4227 u15 15) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1508 29),(R (R Z5208 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6040,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3056,Z6853,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,Z7107,(R u65 Z65 65)⟩,⟨Z1147,Z4542,Z1147,Z1147⟩,⟨(R Z1817 u103 103),(R (R (R Z5291 u15 15) u79 79) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2649,Z6256,Z2649,Z2649⟩⟩,⟨⟨(R Z294 u72 72),Z3719,(R (R Z7342 u64 64) u128 128),(R Z294 u72 72)⟩,⟨(R u93 Z1287 93),(R (R (R Z4772 u15 15) u72 72) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2047 40),Z5601,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2797,(R (R Z6492 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u12 Z567 12),(R Z4014 u72 72),Z7648,(R u12 Z567 12)⟩,⟨(R u12 Z1419 12),(R (R Z4881 u72 72) u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2280 108),Z5799,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2985,Z6718,Z2985,Z2985⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4248 u15 15) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1555 29),(R (R Z5226 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),Z6092,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3105,Z6907,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,(R (R Z7169 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1177,Z4596,Z1177,Z1177⟩,⟨(R u108 Z1853 108),(R (R Z5307 u15 15) u79 79),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2671,Z6358,Z2671,Z2671⟩⟩,⟨⟨Z354,Z3774,(R (R Z7397 u64 64) u128 128),Z354⟩,⟨Z1336,(R Z4804 u72 72),Z1336,Z1336⟩,⟨Z2133,Z5657,Z2133,Z2133⟩,⟨(R Z2837 u103 103),Z6536,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z693 u16 16),Z4134,(R (R Z7722 u64 64) u128 128),(R Z693 u16 16)⟩,⟨(R u84 Z1457 84),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2314 109),Z5859,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3004,(R (R Z6763 u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨(R u84 Z1026 84),Z4382,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5242 u15 15) u79 79),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z6126,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3207 u128 128),Z6956,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3331,(R (R Z7026 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z4448,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1734,(R (R Z5262 u15 15) u79 79),Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z6182,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3614,(R (R Z7247 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1209,Z4670,Z1209,Z1209⟩,⟨Z1967,Z5470,Z1967,Z1967⟩,⟨Z2754,Z6416,Z2754,Z2754⟩⟩,⟨⟨Z459,Z3864,Z7534,Z459⟩,⟨Z1368,(R Z4838 u72 72),Z1368,Z1368⟩,⟨(R u108 Z2178 108),Z5707,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z2891 u104 104) u128 128),Z6596,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4210 u15 15) u79 79),(R (R Z7786 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5149 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z6006,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3042,Z6829,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,Z7083,(R u1 Z36 1)⟩,⟨Z1131,Z4504,Z1131,Z1131⟩,⟨Z1770,(R (R Z5279 u15 15) u79 79),Z1770,Z1770⟩,⟨(R u113 Z2605 113),Z6226,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z3649,(R (R Z7292 u64 64) u128 128),Z267⟩,⟨(R u84 Z1238 84),(R Z4756 u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u40 Z2034 40),Z5538,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2778,Z6458,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z516 12),Z3886,(R (R Z7622 u64 64) u128 128),(R u12 Z516 12)⟩,⟨Z1403,(R Z4863 u72 72),Z1403,Z1403⟩,⟨(R u108 Z2223 108),Z5757,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2962,Z6692,Z2962,Z2962⟩⟩,⟨⟨Z934,(R (R Z4233 u15 15) u79 79),Z934,Z934⟩,⟨(R u93 Z1528 93),(R (R Z5213 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),Z6054,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3076 u44 44),Z6874,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,Z7124,(R u65 Z69 65)⟩,⟨Z1155,Z4556,Z1155,Z1155⟩,⟨Z1822,(R (R Z5295 u15 15) u79 79),Z1822,Z1822⟩,⟨(R Z2653 u20 20),Z6272,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z298,Z3737,Z7351,Z298⟩,⟨Z1304,(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),Z1304,Z1304⟩,⟨(R u40 Z2051 40),Z5610,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2807,Z6500,Z2807,Z2807⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4030 u72 72),(R (R Z7659 u64 64) u128 128),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1426,(R Z4888 u72 72),Z1426,Z1426⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5819 u103 103),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2989,(R (R Z6730 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z980,Z4318,Z980,Z980⟩,⟨(R u29 Z1568 29),(R (R Z5230 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6915,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3559,Z7179,(R u65 Z117 65)⟩,⟨Z1187,Z4610,Z1187,Z1187⟩,⟨Z1860,(R (R Z5311 u15 15) u79 79),Z1860,Z1860⟩,⟨Z2675,Z6368,Z2675,Z2675⟩⟩,⟨⟨(R u40 Z360 40),Z3799,Z7492,(R u40 Z360 40)⟩,⟨Z1344,(R Z4812 u72 72),Z1344,Z1344⟩,⟨Z2154,Z5668,Z2154,Z2154⟩,⟨Z2841,Z6554,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z708 80),Z4150,(R (R Z7731 u64 64) u128 128),(R u80 Z708 80)⟩,⟨(R u29 Z1473 29),(R (R Z5070 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z5886,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3011,Z6773,Z3011,Z3011⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4390 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u80 Z1640 80),(R (R Z5246 u15 15) u79 79),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2524 49),Z6134,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3232 u64 64),Z6971,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R (R Z7036 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1091,Z4460,Z1091,Z1091⟩,⟨Z1749,(R (R Z5267 u15 15) u79 79),Z1749,Z1749⟩,⟨(R u49 Z2576 49),Z6192,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3618,Z7255,(R u65 Z227 65)⟩,⟨Z1216,Z4688,Z1216,Z1216⟩,⟨(R Z1972 u104 104),(R Z5486 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2763,Z6434,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z472 12),Z3874,Z7552,(R u12 Z472 12)⟩,⟨Z1375,(R Z4846 u72 72),Z1375,Z1375⟩,⟨Z2189,Z5718,Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z6658,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4215 u15 15) u79 79),(R (R Z7836 u64 64) u128 128),(R Z904 u20 20)⟩,⟨Z1500,Z5162,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6020,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3046,(R (R Z6838 u64 64) u128 128),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,Z7089,(R u1 Z41 1)⟩,⟨Z1138,Z4512,Z1138,Z1138⟩,⟨Z1788,(R (R Z5283 u15 15) u79 79),Z1788,Z1788⟩,⟨(R u113 Z2615 113),Z6238,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z273,Z3691,Z7314,Z273⟩,⟨(R Z1251 u72 72),(R (R Z4760 u72 72) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u40 Z2038 40),Z5550,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2782,Z6476,Z2782,Z2782⟩⟩,⟨⟨Z554,(R (R (R Z3983 u15 15) u72 72) u79 79),Z7634,Z554⟩,⟨Z1409,(R Z4869 u72 72),Z1409,Z1409⟩,⟨Z2241,Z5772,Z2241,Z2241⟩,⟨Z2973,(R (R Z6700 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4237 u15 15) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1532 93),(R (R Z5217 u15 15) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),Z6064,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u108 Z3081 108),(R (R Z6882 u64 64) u128 128),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3527,Z7133,(R u1 Z89 1)⟩,⟨Z1165,Z4572,Z1165,Z1165⟩,⟨(R u40 Z1830 40),(R (R Z5299 u15 15) u79 79),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u84 Z2661 84),Z6284,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z323,Z3760,(R (R Z7361 u64 64) u128 128),Z323⟩,⟨Z1322,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1322,Z1322⟩,⟨(R u40 Z2056 40),Z5618,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2818,Z6518,Z2818,Z2818⟩⟩,⟨⟨Z618,(R Z4036 u72 72),(R (R Z7687 u64 64) u128 128),Z618⟩,⟨(R u84 Z1441 84),(R Z4903 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2297 45),(R Z5832 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2994,Z6739,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4338 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1590 93),(R (R Z5234 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6106,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3158,Z6923,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3569,Z7206,(R u65 Z127 65)⟩,⟨Z1193,Z4618,Z1193,Z1193⟩,⟨(R u45 Z1879 45),Z5427,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2714 113),Z6392,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u40 Z369 40),Z3811,Z7502,(R u40 Z369 40)⟩,⟨Z1349,(R Z4817 u72 72),Z1349,Z1349⟩,⟨(R Z2159 u44 44),Z5674,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u40 Z2852 40),Z6562,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z722,Z4162,Z7739,Z722⟩,⟨(R u93 Z1484 93),Z5092,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5954,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3026,Z6796,Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1034 84),Z4408,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1654 u128 128),(R (R (R Z5250 u15 15) u79 79) u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2529 49),Z6154,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3237,(R (R Z6981 u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R (R Z7052 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1108,Z4470,Z1108,Z1108⟩,⟨Z1755,(R (R Z5271 u15 15) u79 79),Z1755,Z1755⟩,⟨(R u49 Z2587 49),Z6200,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,Z3633,(R (R Z7264 u64 64) u128 128),Z244⟩,⟨(R Z1224 u20 20),Z4714,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z1978 40),Z5521,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2770,Z6442,Z2770,Z2770⟩⟩,⟨⟨Z502,Z3878,Z7567,Z502⟩,⟨Z1388,(R (R Z4851 u72 72) u103 103),Z1388,Z1388⟩,⟨(R Z2212 u44 44),Z5736,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2939 113),Z6668,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z920 84),(R (R (R Z4222 u15 15) u79 79) u103 103),(R (R Z7847 u64 64) u128 128),(R u84 Z920 84)⟩,⟨(R u29 Z1504 29),Z5176,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z6030,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3050,Z6845,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R (R Z7094 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1143,Z4526,Z1143,Z1143⟩,⟨(R Z1812 u103 103),(R (R (R Z5287 u15 15) u79 79) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,Z6246,Z2628,Z2628⟩⟩,⟨⟨Z290,Z3708,Z7332,Z290⟩,⟨(R u29 Z1261 29),(R Z4767 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u40 Z2043 40),Z5588,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2786,Z6486,Z2786,Z2786⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z3994 u72 72),Z7640,(R (R Z561 u76 76) u79 79)⟩,⟨Z1413,(R Z4875 u72 72),Z1413,Z1413⟩,⟨(R u108 Z2273 108),Z5788,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2979,(R (R Z6708 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z962,(R (R Z4243 u15 15) u79 79),Z962,Z962⟩,⟨(R u93 Z1536 93),(R (R Z5221 u15 15) u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6084,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u108 Z3092 108),Z6898,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3538,Z7159,(R u1 Z99 1)⟩,⟨Z1170,Z4584,Z1170,Z1170⟩,⟨(R u108 Z1846 108),(R (R Z5303 u15 15) u79 79),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2666,(R (R Z6290 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3765,(R (R Z7387 u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1328,(R Z4799 u72 72),Z1328,Z1328⟩,⟨(R u109 Z2115 109),Z5644,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,Z6528,Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4123 u15 15) u79 79),Z7695,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1448 84),(R (R Z5061 u15 15) u79 79),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2305 45),Z5847,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2998,Z6753,Z2998,Z2998⟩⟩,⟨⟨(R u84 Z1022 84),Z4358,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1606,(R (R Z5238 u15 15) u79 79),Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6118,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3183,Z6947,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z139,Z3579,Z7218,Z139⟩,⟨Z1197,(R Z4640 u103 103),Z1197,Z1197⟩,⟨Z1924,Z5443,Z1924,Z1924⟩,⟨Z2731,(R (R Z6400 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),Z3830,(R (R Z7511 u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1355,(R Z4826 u72 72),Z1355,Z1355⟩,⟨(R u108 Z2165 108),(R Z5685 u103 103),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2867,Z6578,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4182,(R (R Z7758 u64 64) u128 128),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1488 93),Z5118,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z5968,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3031,Z6806,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z1038 84),Z4422,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5254 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z6164,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3261 u128 128),Z6987,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R (R Z7008 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u29 Z1044 29),Z4436,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5259 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z6172,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3595,Z7239,(R Z164 u20 20)⟩,⟨Z1203,Z4664,Z1203,Z1203⟩,⟨Z1956,Z5464,Z1956,Z1956⟩,⟨Z2749,Z6410,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z447 65),Z3857,Z7525,(R u65 Z447 65)⟩,⟨Z1360,(R Z4835 u72 72),Z1360,Z1360⟩,⟨(R u108 Z2175 108),Z5702,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2888 u128 128),Z6590,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4202 u15 15) u79 79),Z7782,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1493 93),Z5137,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z5992,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3037,Z6818,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,Z7066,(R u65 Z32 65)⟩,⟨Z1120,Z4494,Z1120,Z1120⟩,⟨Z1762,(R (R Z5276 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u113 Z2602 113),Z6220,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z261,Z3642,(R (R Z7289 u64 64) u128 128),Z261⟩,⟨(R u84 Z1232 84),Z4732,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u40 Z2031 40),Z5529,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2775,Z6452,Z2775,Z2775⟩⟩,⟨⟨(R Z509 u76 76),Z3883,Z7599,(R Z509 u76 76)⟩,⟨Z1395,(R Z4858 u72 72),Z1395,Z1395⟩,⟨(R u108 Z2219 108),Z5752,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2953,(R (R Z6686 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4230 u15 15) u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1509 29),(R (R Z5210 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z6046,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3061,(R (R Z6855 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,Z7115,(R u65 Z66 65)⟩,⟨Z1148,Z4546,Z1148,Z1148⟩,⟨Z1818,(R (R Z5292 u15 15) u79 79),Z1818,Z1818⟩,⟨(R Z2650 u20 20),Z6258,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z295 u72 72),Z3722,Z7343,(R Z295 u72 72)⟩,⟨(R u93 Z1292 93),(R (R (R Z4773 u15 15) u72 72) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2048 40),Z5605,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2802,Z6494,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z568 12),(R Z4016 u72 72),(R (R Z7651 u64 64) u128 128),(R u12 Z568 12)⟩,⟨Z1420,(R (R Z4882 u72 72) u103 103),Z1420,Z1420⟩,⟨(R u108 Z2282 108),Z5801,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2986,Z6720,Z2986,Z2986⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4250 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1557 29),(R (R (R Z5227 u15 15) u79 79) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),Z6094,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6908,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,(R (R Z7171 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1180,Z4604,Z1180,Z1180⟩,⟨Z1854,(R (R Z5308 u15 15) u79 79),Z1854,Z1854⟩,⟨(R u84 Z2672 84),Z6360,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z356,Z3793,Z7489,Z356⟩,⟨Z1337,(R Z4809 u72 72),Z1337,Z1337⟩,⟨Z2136,Z5660,Z2136,Z2136⟩,⟨(R Z2838 u103 103),Z6546,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z694 u16 16),Z4138,Z7724,(R Z694 u16 16)⟩,⟨(R Z1462 u76 76),(R (R Z5066 u15 15) u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2315 109),Z5869,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3005,Z6766,Z3005,Z3005⟩⟩,⟨⟨(R u84 Z1027 84),Z4384,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5243 u15 15) u79 79),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6128,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3208 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R (R Z7030 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z4452,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1735,(R (R Z5264 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6184,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,Z7248,(R u1 Z195 1)⟩,⟨Z1210,Z4676,Z1210,Z1210⟩,⟨Z1968,Z5478,Z1968,Z1968⟩,⟨Z2755,Z6426,Z2755,Z2755⟩⟩,⟨⟨(R u12 Z460 12),Z3866,Z7535,(R u12 Z460 12)⟩,⟨Z1369,(R Z4840 u72 72),Z1369,Z1369⟩,⟨Z2180,Z5713,Z2180,Z2180⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z6598 u64 64) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4211 u15 15) u79 79),(R (R Z7790 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1497 93),Z5150,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z6008,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3043,Z6830,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3433,Z7084,(R u1 Z37 1)⟩,⟨Z1133,Z4506,Z1133,Z1133⟩,⟨Z1773,(R (R Z5280 u15 15) u79 79),Z1773,Z1773⟩,⟨(R u113 Z2612 113),Z6228,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z268,Z3651,Z7307,Z268⟩,⟨(R u84 Z1240 84),(R Z4757 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u40 Z2035 40),Z5541,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2779,Z6460,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z520 12),(R Z3978 u72 72),(R (R Z7629 u64 64) u128 128),(R u12 Z520 12)⟩,⟨Z1406,(R Z4864 u72 72),Z1406,Z1406⟩,⟨(R u108 Z2224 108),Z5759,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2963,Z6694,Z2963,Z2963⟩⟩,⟨⟨Z936,(R (R Z4234 u15 15) u79 79),Z936,Z936⟩,⟨(R u93 Z1529 93),(R (R (R Z5214 u15 15) u79 79) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z6058,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6875,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,Z7126,(R u65 Z70 65)⟩,⟨Z1158,(R Z4558 u103 103),Z1158,Z1158⟩,⟨(R u40 Z1824 40),(R (R Z5296 u15 15) u79 79),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2654 u20 20),Z6276,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z299 u72 72),Z3756,(R (R Z7352 u64 64) u128 128),(R Z299 u72 72)⟩,⟨Z1307,(R (R (R Z4777 u15 15) u72 72) u79 79),Z1307,Z1307⟩,⟨(R u40 Z2052 40),Z5612,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2810,Z6510,Z2810,Z2810⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4032 u72 72),(R (R Z7677 u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u12 Z1429 12),(R Z4899 u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u108 (R Z2292 u76 76) 108),(R Z5821 u103 103),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z2990,Z6734,Z2990,Z2990⟩⟩,⟨⟨Z988,Z4322,Z988,Z988⟩,⟨(R u93 Z1580 93),(R (R Z5231 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6102,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,Z7185,(R u65 Z118 65)⟩,⟨Z1190,Z4612,Z1190,Z1190⟩,⟨(R u108 Z1864 108),(R (R Z5312 u15 15) u79 79),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2705,Z6378,Z2705,Z2705⟩⟩,⟨⟨(R u40 Z363 40),Z3800,Z7495,(R u40 Z363 40)⟩,⟨Z1345,(R Z4814 u72 72),Z1345,Z1345⟩,⟨Z2156,Z5669,Z2156,Z2156⟩,⟨(R u40 Z2846 40),Z6556,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u80 Z709 80),Z4152,(R (R Z7732 u64 64) u128 128),(R u80 Z709 80)⟩,⟨(R u29 Z1474 29),(R (R Z5071 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z5907,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3016,Z6774,Z3016,Z3016⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4392 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u80 Z1644 80),(R (R Z5247 u15 15) u79 79),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2525 49),Z6136,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3233 u64 64),Z6973,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z7039,(R u65 Z24 65)⟩,⟨Z1095,Z4462,Z1095,Z1095⟩,⟨Z1750,(R (R Z5268 u15 15) u79 79),Z1750,Z1750⟩,⟨(R u49 Z2577 49),Z6194,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3619,(R (R Z7256 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1217,Z4700,Z1217,Z1217⟩,⟨(R Z1973 u104 104),Z5499,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2764,Z6436,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z475 12),Z3875,(R (R Z7556 u64 64) u128 128),(R u12 Z475 12)⟩,⟨Z1380,(R Z4847 u72 72),Z1380,Z1380⟩,⟨Z2209,(R Z5729 u103 103),Z2209,Z2209⟩,⟨(R u113 Z2928 113),Z6660,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4216 u15 15) u79 79),(R (R Z7839 u64 64) u128 128),(R Z906 u20 20)⟩,⟨(R u29 Z1501 29),Z5164,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6024,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3047,Z6839,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,Z7091,(R u1 Z42 1)⟩,⟨Z1139,Z4516,Z1139,Z1139⟩,⟨Z1789,(R (R Z5284 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6241,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,Z3694,(R (R Z7319 u64 64) u128 128),Z281⟩,⟨Z1254,(R Z4761 u72 72),Z1254,Z1254⟩,⟨(R u40 Z2039 40),(R Z5563 u103 103),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2783,Z6478,Z2783,Z2783⟩⟩,⟨⟨Z558,(R (R (R Z3984 u15 15) u72 72) u79 79),Z7637,Z558⟩,⟨Z1410,(R Z4872 u72 72),Z1410,Z1410⟩,⟨(R u108 Z2269 108),Z5777,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2975,Z6702,Z2975,Z2975⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4238 u15 15) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1533 93),(R (R Z5218 u15 15) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),Z6066,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3082,(R (R Z6883 u64 64) u128 128),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,(R (R Z7136 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1166,Z4574,Z1166,Z1166⟩,⟨(R u40 Z1831 40),(R (R Z5300 u15 15) u79 79),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u84 Z2663 84),Z6286,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z325 u15 15),Z3762,Z7364,(R Z325 u15 15)⟩,⟨Z1323,(R (R (R Z4781 u15 15) u72 72) u79 79),Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z5624,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2820,Z6520,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4042 u72 72),Z7688,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1443,(R (R Z5058 u15 15) u79 79),Z1443,Z1443⟩,⟨(R u45 Z2298 45),(R Z5833 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2995,Z6743,Z2995,Z2995⟩⟩,⟨⟨(R u84 Z1019 84),Z4342,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1592 93),(R (R Z5235 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),Z6107,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3180 u64 64),Z6927,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3570,Z7209,(R u65 Z128 65)⟩,⟨Z1194,(R Z4624 u103 103),Z1194,Z1194⟩,⟨(R u109 Z1905 109),Z5430,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z6394,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u40 Z372 40),Z3813,Z7503,(R u40 Z372 40)⟩,⟨Z1351,(R (R Z4818 u72 72) u103 103),Z1351,Z1351⟩,⟨(R Z2160 u44 44),Z5679,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2853,Z6564,Z2853,Z2853⟩⟩,⟨⟨(R u80 Z819 80),Z4164,(R (R Z7740 u64 64) u128 128),(R u80 Z819 80)⟩,⟨(R u93 Z1485 93),Z5099,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z5957,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3028,Z6797,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1035 84),Z4414,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1659,(R (R Z5251 u15 15) u79 79),Z1659,Z1659⟩,⟨(R u49 Z2530 49),Z6156,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3258 u128 128),Z6982,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3359,Z7054,(R u65 Z28 65)⟩,⟨Z1111,Z4476,Z1111,Z1111⟩,⟨Z1756,(R (R Z5272 u15 15) u79 79),Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z6210,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3635,Z7278,Z247⟩,⟨(R Z1226 u20 20),Z4718,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z1983 40),Z5522,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2771,Z6444,Z2771,Z2771⟩⟩,⟨⟨Z504,Z3879,Z7569,Z504⟩,⟨Z1390,(R Z4852 u72 72),Z1390,Z1390⟩,⟨(R Z2213 u44 44),Z5740,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2942,(R (R Z6670 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4223 u15 15) u79 79) u103 103),(R (R Z7848 u64 64) u128 128),(R u84 Z921 84)⟩,⟨(R u29 Z1505 29),Z5180,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6032,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3051,(R (R Z6847 u64 64) u128 128),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,Z7096,(R u65 Z62 65)⟩,⟨Z1144,Z4530,Z1144,Z1144⟩,⟨(R Z1813 u103 103),(R (R (R Z5288 u15 15) u79 79) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2633,Z6248,Z2633,Z2633⟩⟩,⟨⟨Z291,Z3710,Z7333,Z291⟩,⟨Z1278,(R (R (R Z4769 u15 15) u72 72) u79 79),Z1278,Z1278⟩,⟨(R u40 Z2044 40),Z5589,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2787,Z6488,Z2787,Z2787⟩⟩,⟨⟨(R Z562 u76 76),(R Z4002 u72 72),Z7641,(R Z562 u76 76)⟩,⟨Z1414,(R (R Z4876 u72 72) u103 103),Z1414,Z1414⟩,⟨(R u108 Z2274 108),(R Z5791 u103 103),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2982,(R (R Z6710 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4245 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1552,(R (R Z5223 u15 15) u79 79),Z1552,Z1552⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6086,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u108 Z3094 108),(R (R Z6900 u64 64) u128 128),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,Z7160,(R u1 Z100 1)⟩,⟨Z1171,Z4586,Z1171,Z1171⟩,⟨Z1847,(R (R Z5304 u15 15) u79 79),Z1847,Z1847⟩,⟨(R u84 Z2667 84),(R (R Z6292 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3767,(R (R Z7391 u64 64) u128 128),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1330,(R Z4800 u72 72),Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z5652,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2834 u103 103),(R (R Z6530 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4124 u15 15) u79 79),(R (R Z7696 u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1450 84),(R (R Z5062 u15 15) u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2310 45),Z5848,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2999,Z6754,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1023 84),Z4362,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1627 u16 16),(R (R (R Z5239 u15 15) u79 79) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2516 113),Z6120,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3202,Z6948,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z141,Z3589,Z7224,Z141⟩,⟨Z1198,(R Z4644 u103 103),Z1198,Z1198⟩,⟨(R u40 Z1936 40),Z5455,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2734,Z6402,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z3847,Z7513,(R u65 Z434 65)⟩,⟨Z1356,(R Z4827 u72 72),Z1356,Z1356⟩,⟨(R u108 Z2166 108),Z5694,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2870,Z6580,Z2870,Z2870⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4184,(R (R Z7762 u64 64) u128 128),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1489 93),(R Z5119 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5980,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3032,Z6809,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z1039 84),Z4426,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5255 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6165 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3263,Z6990,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,Z7022,(R u1 Z8 1)⟩,⟨(R u29 Z1050 29),Z4442,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1712,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6178,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3596,Z7242,(R u84 Z177 84)⟩,⟨Z1204,Z4666,Z1204,Z1204⟩,⟨Z1957,(R Z5465 u103 103),Z1957,Z1957⟩,⟨Z2750,Z6412,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z452 65),Z3860,(R (R Z7530 u64 64) u128 128),(R u65 Z452 65)⟩,⟨Z1362,(R Z4836 u72 72),Z1362,Z1362⟩,⟨(R u108 Z2176 108),Z5704,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2889 u104 104),Z6592,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4206 u15 15) u79 79),Z7784,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1494 93),Z5139,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z5994,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3038,Z6820,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R (R Z7067 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1125,Z4498,Z1125,Z1125⟩,⟨Z1763,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2603 113),Z6222,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z262,Z3644,Z7290,Z262⟩,⟨(R u84 Z1234 84),(R (R (R Z4751 u15 15) u72 72) u79 79),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u40 Z2032 40),Z5531,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2776,Z6454,Z2776,Z2776⟩⟩,⟨⟨(R Z511 u76 76),Z3884,(R (R Z7604 u64 64) u128 128),(R Z511 u76 76)⟩,⟨Z1396,(R Z4859 u72 72),Z1396,Z1396⟩,⟨(R u108 Z2220 108),(R Z5753 u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2958,(R (R Z6688 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z926,(R (R Z4231 u15 15) u79 79),Z926,Z926⟩,⟨(R u29 Z1510 29),(R (R Z5211 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2384 45),Z6050,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3067,Z6869,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,(R (R Z7117 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1149,Z4548,Z1149,Z1149⟩,⟨(R u40 Z1819 40),(R (R Z5293 u15 15) u79 79),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2651 u20 20),Z6260,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z296 u72 72),Z3724,Z7344,(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),(R (R (R Z4774 u15 15) u72 72) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2049 40),Z5606,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2803,Z6496,Z2803,Z2803⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4020 u72 72) u103 103),Z7655,(R u12 Z573 12)⟩,⟨(R u12 Z1423 12),(R Z4886 u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u108 Z2285 108),Z5804,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2987,Z6722,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4251 u15 15) u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u29 Z1564 29),(R (R Z5228 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z6096,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6911,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R (R Z7172 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1181,Z4606,Z1181,Z1181⟩,⟨(R u108 Z1858 108),(R (R Z5309 u15 15) u79 79),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2673 84),Z6362,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u40 Z357 40),Z3794,Z7490,(R u40 Z357 40)⟩,⟨Z1342,(R Z4810 u72 72),Z1342,Z1342⟩,⟨Z2145,Z5662,Z2145,Z2145⟩,⟨(R Z2839 u103 103),Z6548,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z695 u16 16),Z4142,(R (R Z7726 u64 64) u128 128),(R Z695 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5067 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),Z5870,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3006,Z6769,Z3006,Z3006⟩⟩,⟨⟨(R u84 Z1028 84),Z4386,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5244 u15 15) u79 79),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2522,Z6130,Z2522,Z2522⟩,⟨Z3209,Z6960,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R (R Z7033 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z4454,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1736,(R (R Z5265 u15 15) u79 79),Z1736,Z1736⟩,⟨Z2574,Z6186,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z221 65),Z3616,Z7251,(R u65 Z221 65)⟩,⟨Z1211,Z4684,Z1211,Z1211⟩,⟨Z1969,Z5480,Z1969,Z1969⟩,⟨Z2757,Z6428,Z2757,Z2757⟩⟩,⟨⟨Z466,Z3868,Z7536,Z466⟩,⟨Z1370,(R (R Z4841 u72 72) u103 103),Z1370,Z1370⟩,⟨Z2182,Z5714,Z2182,Z2182⟩,⟨(R u49 Z2895 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4213 u15 15) u79 79),(R (R Z7795 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1498 93),(R Z5157 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),Z6012,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3044,Z6833,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,Z7085,(R u1 Z38 1)⟩,⟨Z1134,Z4508,Z1134,Z1134⟩,⟨Z1782,(R (R Z5281 u15 15) u79 79),Z1782,Z1782⟩,⟨(R u113 Z2613 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z269,Z3689,Z7308,Z269⟩,⟨Z1242,(R Z4758 u72 72),Z1242,Z1242⟩,⟨(R u40 Z2036 40),Z5547,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2780,Z6470,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z521 12),(R Z3980 u72 72),(R (R Z7631 u64 64) u128 128),(R u12 Z521 12)⟩,⟨Z1407,(R Z4866 u72 72),Z1407,Z1407⟩,⟨(R u108 Z2225 108),(R Z5761 u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2965,Z6696,Z2965,Z2965⟩⟩,⟨⟨Z953,(R (R Z4235 u15 15) u79 79),Z953,Z953⟩,⟨(R u93 Z1530 93),(R (R Z5215 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2396 45),Z6060,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6877 u64 64) u128 128),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R (R Z7127 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1160,(R Z4560 u103 103),Z1160,Z1160⟩,⟨(R u40 Z1825 40),(R (R Z5297 u15 15) u79 79),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2659,Z6278,Z2659,Z2659⟩⟩,⟨⟨Z310,Z3758,Z7353,Z310⟩,⟨Z1316,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1316,Z1316⟩,⟨(R u40 Z2053 40),Z5613,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2815,Z6512,Z2815,Z2815⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4033 u72 72),(R (R Z7681 u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u12 Z1432 12),(R Z4901 u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5822 u103 103),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z2991,Z6737,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z1016 84),Z4326,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1581 93),(R (R Z5232 u15 15) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6104,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6921,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,(R (R Z7187 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1191,Z4614,Z1191,Z1191⟩,⟨(R Z1867 u104 104),Z5420,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2708 113),Z6386,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z365,Z3803,(R (R Z7500 u64 64) u128 128),Z365⟩,⟨Z1347,(R Z4815 u72 72),Z1347,Z1347⟩,⟨(R Z2157 u44 44),Z5670,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2847,Z6558,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z711 80),Z4156,Z7735,(R u80 Z711 80)⟩,⟨(R u29 Z1477 29),(R (R Z5072 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z5942,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3018,Z6776,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1032 84),Z4394,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u80 Z1646 80),(R (R Z5248 u15 15) u79 79),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2526 49),Z6146,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3234 u64 64),Z6979,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z7042,(R u65 Z25 65)⟩,⟨Z1096,Z4466,Z1096,Z1096⟩,⟨Z1751,(R (R (R Z5269 u15 15) u79 79) u103 103),Z1751,Z1751⟩,⟨(R u49 Z2578 49),Z6196,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,Z7259,(R u65 Z233 65)⟩,⟨Z1221,Z4704,Z1221,Z1221⟩,⟨(R Z1974 u104 104),Z5507,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2768,Z6438,Z2768,Z2768⟩⟩,⟨⟨Z478,Z3876,(R (R Z7565 u64 64) u128 128),Z478⟩,⟨Z1382,(R Z4848 u72 72),Z1382,Z1382⟩,⟨(R Z2210 u44 44),(R Z5731 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2933 113),Z6662,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4218 u15 15) u79 79),(R (R Z7841 u64 64) u128 128),(R Z907 u20 20)⟩,⟨(R u29 Z1502 29),(R Z5168 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3048,Z6842,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,Z7092,(R u1 Z43 1)⟩,⟨Z1140,Z4518,Z1140,Z1140⟩,⟨Z1791,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1791,Z1791⟩,⟨(R u113 Z2617 113),Z6242,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z282,Z3696,Z7323,Z282⟩,⟨(R u29 Z1255 29),(R Z4764 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2040 40),(R Z5564 u103 103),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2784,Z6480,Z2784,Z2784⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z3990 u72 72),Z7638,(R (R Z559 u76 76) u79 79)⟩,⟨Z1411,(R Z4873 u72 72),Z1411,Z1411⟩,⟨(R u108 Z2270 108),Z5778,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2976,Z6704,Z2976,Z2976⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4239 u15 15) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1534 93),(R (R Z5219 u15 15) u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z6068,Z2435,Z2435⟩,⟨(R u108 Z3086 108),Z6887,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,Z7142,(R u1 Z91 1)⟩,⟨Z1167,Z4578,Z1167,Z1167⟩,⟨Z1834,(R (R Z5301 u15 15) u79 79),Z1834,Z1834⟩,⟨(R u84 Z2664 84),Z6288,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3763,(R (R Z7369 u64 64) u128 128),(R (R Z347 u72 72) u79 79)⟩,⟨Z1324,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1324,Z1324⟩,⟨(R u45 Z2089 45),(R Z5625 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2822,Z6524,Z2822,Z2822⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4046 u72 72),Z7691,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1444 84),(R (R Z5059 u15 15) u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2300 45),(R Z5834 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2996,Z6745,Z2996,Z2996⟩⟩,⟨⟨(R u84 Z1020 84),Z4350,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1594 93),(R (R Z5236 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),Z6108,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3181 u64 64),(R (R Z6931 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z7212,(R u65 Z129 65)⟩,⟨Z1195,(R Z4628 u103 103),Z1195,Z1195⟩,⟨(R u109 Z1906 109),Z5433,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),(R (R Z6397 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3821,Z7506,(R Z374 u16 16)⟩,⟨Z1353,(R Z4822 u72 72),Z1353,Z1353⟩,⟨(R Z2162 u44 44),(R Z5683 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u40 Z2856 40),(R (R Z6566 u64 64) u128 128),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4174,Z7756,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1486 93),Z5101,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z5958,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3029,Z6801,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1036 84),Z4418,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5252 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z6158,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3259 u128 128),Z6983,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3373,Z7055,(R u65 Z29 65)⟩,⟨Z1114,Z4478,Z1114,Z1114⟩,⟨Z1759,(R (R Z5273 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u49 Z2589 49),Z6212,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z250,Z3637,Z7280,Z250⟩,⟨(R u84 Z1228 84),Z4722,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u40 Z1984 40),(R Z5524 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2772,(R (R Z6445 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R Z506 u76 76),Z3880,(R (R Z7577 u64 64) u128 128),(R Z506 u76 76)⟩,⟨Z1391,(R Z4855 u72 72),Z1391,Z1391⟩,⟨(R Z2214 u44 44),Z5742,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2946,(R (R Z6672 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4224 u15 15) u79 79) u103 103),(R (R Z7851 u64 64) u128 128),(R u84 Z922 84)⟩,⟨(R u29 Z1506 29),Z5182,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z6034,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3052,Z6850,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,Z7105,(R u65 Z63 65)⟩,⟨Z1145,Z4534,Z1145,Z1145⟩,⟨(R Z1814 u103 103),(R (R (R Z5289 u15 15) u79 79) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2639,Z6252,Z2639,Z2639⟩⟩,⟨⟨Z292,Z3715,Z7334,Z292⟩,⟨(R u93 Z1281 93),(R (R (R Z4770 u15 15) u72 72) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2045 40),Z5592,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2795,(R (R Z6489 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4006 u72 72),(R (R Z7642 u64 64) u128 128),(R (R Z563 u76 76) u79 79)⟩,⟨(R u12 Z1416 12),(R (R Z4879 u72 72) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2276 108),(R Z5792 u103 103),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2983,(R (R Z6712 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4246 u15 15) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1553,(R (R Z5224 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z6088,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u108 Z3098 108),Z6904,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R (R Z7162 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1172,Z4588,Z1172,Z1172⟩,⟨Z1848,(R (R Z5305 u15 15) u79 79),Z1848,Z1848⟩,⟨(R u84 Z2669 84),Z6350,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3771,(R (R Z7394 u64 64) u128 128),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1333,(R Z4802 u72 72),Z1333,Z1333⟩,⟨(R u109 Z2122 109),Z5653,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,(R (R Z6532 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨Z671,Z4130,Z7701,Z671⟩,⟨Z1452,(R (R Z5063 u15 15) u79 79),Z1452,Z1452⟩,⟨(R u45 Z2312 45),Z5853,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3002,Z6755,Z3002,Z3002⟩⟩,⟨⟨(R u84 Z1024 84),Z4374,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1628 u64 64),(R (R Z5240 u15 15) u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2517 113),Z6122,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3205 u128 128),Z6950,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3591,(R (R Z7226 u64 64) u128 128),(R u12 Z146 12)⟩,⟨Z1199,(R Z4646 u103 103),Z1199,Z1199⟩,⟨(R u40 Z1937 40),(R Z5456 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2738,Z6404,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z440 65),Z3849,Z7516,(R u65 Z440 65)⟩,⟨Z1357,(R Z4829 u72 72),Z1357,Z1357⟩,⟨Z2171,Z5696,Z2171,Z2171⟩,⟨Z2873,Z6584,Z2873,Z2873⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4194 u15 15) u79 79),(R (R Z7765 u64 64) u128 128),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1490 93),Z5125,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z5982,Z2329,Z2329⟩,⟨Z3033,Z6813,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1040 84),Z4430,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5256 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3317,(R (R Z6991 u64 64) u128 128),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3328,Z7025,(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z4444,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1723,(R (R Z5261 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z6180,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3613,Z7245,(R u84 Z183 84)⟩,⟨Z1205,Z4668,Z1205,Z1205⟩,⟨Z1960,Z5469,Z1960,Z1960⟩,⟨Z2752,Z6414,Z2752,Z2752⟩⟩,⟨⟨Z455,Z3861,Z7533,Z455⟩,⟨Z1364,(R Z4837 u72 72),Z1364,Z1364⟩,⟨(R u108 Z2177 108),Z5705,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z2890 u104 104) u128 128),Z6594,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4207 u15 15) u79 79),Z7785,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),Z5148,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z5996,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3041,(R (R Z6828 u64 64) u128 128),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z35,Z3393,Z7082,Z35⟩,⟨Z1128,Z4502,Z1128,Z1128⟩,⟨Z1765,(R (R Z5278 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6224,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z263,Z3645,(R (R Z7291 u64 64) u128 128),Z263⟩,⟨Z1236,(R Z4755 u72 72),Z1236,Z1236⟩,⟨(R u40 Z2033 40),(R Z5534 u103 103),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2777,Z6456,Z2777,Z2777⟩⟩,⟨⟨Z512,Z3885,Z7618,Z512⟩,⟨Z1400,(R (R Z4860 u72 72) u103 103),Z1400,Z1400⟩,⟨(R u108 Z2222 108),Z5754,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2959,Z6690,Z2959,Z2959⟩⟩,⟨⟨Z927,(R (R Z4232 u15 15) u79 79),Z927,Z927⟩,⟨(R u93 Z1527 93),(R (R Z5212 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z6052,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z6873 u64 64) u128 128),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z7119,(R u65 Z68 65)⟩,⟨Z1154,Z4553,Z1154,Z1154⟩,⟨Z1821,(R (R Z5294 u15 15) u79 79),Z1821,Z1821⟩,⟨(R Z2652 u20 20),Z6270,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z297 u72 72),Z3733,Z7350,(R Z297 u72 72)⟩,⟨(R u93 Z1299 93),(R (R (R Z4775 u15 15) u72 72) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2050 40),Z5608,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2805,Z6498,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z579 12),(R Z4024 u72 72),Z7657,(R u12 Z579 12)⟩,⟨(R u12 Z1425 12),(R Z4887 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5806,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2988,Z6726,Z2988,Z2988⟩⟩,⟨⟨Z979,Z4314,Z979,Z979⟩,⟨(R u29 Z1566 29),(R (R Z5229 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6912,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,Z7178,(R u65 Z116 65)⟩,⟨Z1184,Z4608,Z1184,Z1184⟩,⟨(R u108 Z1859 108),(R (R Z5310 u15 15) u79 79),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2674 84),Z6366,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z359,Z3795,Z7491,Z359⟩,⟨Z1343,(R Z4811 u72 72),Z1343,Z1343⟩,⟨Z2153,Z5666,Z2153,Z2153⟩,⟨Z2840,Z6552,Z2840,Z2840⟩⟩,⟨⟨Z696,Z4146,(R (R Z7729 u64 64) u128 128),Z696⟩,⟨(R u29 Z1469 29),(R (R Z5069 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z5872,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3009,Z6770,Z3009,Z3009⟩⟩,⟨⟨(R u84 Z1029 84),Z4388,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u80 Z1638 80),(R (R Z5245 u15 15) u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2523 49),Z6132,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R (R Z6970 u64 64) u128 128),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R (R Z7035 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),Z4458,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1737,(R (R Z5266 u15 15) u79 79),Z1737,Z1737⟩,⟨Z2575,Z6188,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z3617,Z7254,(R u65 Z226 65)⟩,⟨Z1215,Z4686,Z1215,Z1215⟩,⟨(R Z1971 u104 104),(R Z5484 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2762,Z6432,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z471 12),Z3873,(R (R Z7538 u64 64) u128 128),(R u12 Z471 12)⟩,⟨Z1374,(R Z4842 u72 72),Z1374,Z1374⟩,⟨Z2187,(R Z5717 u103 103),Z2187,Z2187⟩,⟨(R u113 Z2921 113),Z6656,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z883,(R (R Z4214 u15 15) u79 79),(R (R Z7796 u64 64) u128 128),Z883⟩,⟨(R u93 Z1499 93),Z5158,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),Z6016,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3045,Z6836,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,Z7086,(R u1 Z39 1)⟩,⟨Z1137,Z4510,Z1137,Z1137⟩,⟨Z1783,(R (R Z5282 u15 15) u79 79),Z1783,Z1783⟩,⟨(R u113 Z2614 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,Z3690,Z7311,Z270⟩,⟨(R u84 Z1245 84),(R Z4759 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u40 Z2037 40),Z5548,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2781,Z6472,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z3982 u15 15) u72 72) u79 79),(R (R Z7632 u64 64) u128 128),(R u12 Z522 12)⟩,⟨Z1408,(R (R Z4868 u72 72) u103 103),Z1408,Z1408⟩,⟨Z2235,(R Z5764 u103 103),Z2235,Z2235⟩,⟨Z2970,(R (R Z6698 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z954,(R (R Z4236 u15 15) u79 79),Z954,Z954⟩,⟨(R u93 Z1531 93),(R (R Z5216 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6062,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3080,(R (R Z6880 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z7128,Z88⟩,⟨Z1161,Z4568,Z1161,Z1161⟩,⟨Z1828,(R (R Z5298 u15 15) u79 79),Z1828,Z1828⟩,⟨Z2660,Z6280,Z2660,Z2660⟩⟩,⟨⟨(R Z321 u15 15),Z3759,Z7356,(R Z321 u15 15)⟩,⟨Z1321,(R (R (R Z4779 u15 15) u72 72) u79 79),Z1321,Z1321⟩,⟨(R u40 Z2055 40),Z5614,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2817,Z6516,Z2817,Z2817⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4034 u72 72),(R (R Z7684 u64 64) u128 128),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1440,(R Z4902 u72 72),Z1440,Z1440⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5823 u103 103),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z2993,Z6738,Z2993,Z2993⟩⟩,⟨⟨(R u84 Z1017 84),Z4330,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1583 93),(R (R Z5233 u15 15) u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),Z6105,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6922,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,Z7202,(R u65 Z126 65)⟩,⟨Z1192,Z4616,Z1192,Z1192⟩,⟨(R u45 Z1873 45),(R Z5423 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),Z6390,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3809,Z7501,(R u40 Z366 40)⟩,⟨Z1348,(R Z4816 u72 72),Z1348,Z1348⟩,⟨(R Z2158 u44 44),Z5671,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u40 Z2850 40),Z6560,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4160 u103 103),Z7738,(R u80 Z712 80)⟩,⟨(R u29 Z1483 29),Z5091,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),(R (R Z5950 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3023,(R (R Z6778 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u84 Z1033 84),Z4406,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u80 Z1649 80),(R (R Z5249 u15 15) u79 79),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2528 49),Z6148,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3235 u64 64),Z6980,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,Z7047,(R u65 Z26 65)⟩,⟨Z1107,Z4468,Z1107,Z1107⟩,⟨Z1754,(R (R Z5270 u15 15) u79 79),Z1754,Z1754⟩,⟨(R u49 Z2579 49),Z6198,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,Z7262,(R u65 Z239 65)⟩,⟨(R Z1222 u20 20),Z4710,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z1976 u104 104),Z5511,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2769,Z6440,Z2769,Z2769⟩⟩,⟨⟨Z491,Z3877,(R (R Z7566 u64 64) u128 128),Z491⟩,⟨Z1383,(R Z4850 u72 72),Z1383,Z1383⟩,⟨(R Z2211 u44 44),Z5735,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2934 113),Z6666,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z908,(R (R Z4219 u15 15) u79 79),(R (R Z7842 u64 64) u128 128),Z908⟩,⟨(R u29 Z1503 29),Z5174,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3049,Z6843,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,Z7093,(R u1 Z44 1)⟩,⟨Z1142,(R Z4522 u103 103),Z1142,Z1142⟩,⟨Z1801,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1801,Z1801⟩,⟨Z2626,Z6244,Z2626,Z2626⟩⟩,⟨⟨Z283,Z3707,(R (R Z7331 u64 64) u128 128),Z283⟩,⟨(R u29 Z1260 29),(R Z4765 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 Z2042 40),Z5587,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2785,Z6484,Z2785,Z2785⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z3992 u72 72),Z7639,(R (R Z560 u76 76) u79 79)⟩,⟨Z1412,(R Z4874 u72 72),Z1412,Z1412⟩,⟨(R u108 Z2271 108),Z5783,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2978,(R (R Z6706 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4242 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1535 93),(R (R Z5220 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6078,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u108 Z3088 108),Z6890,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R (R Z7144 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1169,Z4580,Z1169,Z1169⟩,⟨(R u40 Z1837 40),(R (R Z5302 u15 15) u79 79),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2665,(R (R Z6289 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3764,Z7383,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1327,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z5636,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,Z6526,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4122 u15 15) u79 79),Z7692,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1446,(R (R Z5060 u15 15) u79 79),Z1446,Z1446⟩,⟨(R u45 Z2302 45),(R Z5837 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2997,(R (R Z6747 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u84 Z1021 84),Z4354,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1604 u79 79),(R (R Z5237 u15 15) u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2514 113),Z6114,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3182 u64 64),Z6946,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R (R Z7214 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1196,(R Z4636 u103 103),Z1196,Z1196⟩,⟨(R Z1920 u103 103),Z5434,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2726 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,Z7509,(R u1 Z408 1)⟩,⟨Z1354,(R Z4825 u72 72),Z1354,Z1354⟩,⟨(R u108 Z2164 108),(R Z5684 u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u40 Z2859 40),(R (R Z6568 u64 64) u128 128),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4178,Z7757,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1487 93),Z5117,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z5964,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3030,(R (R Z6805 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1037 84),Z4420,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5253 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z6162,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3260 u128 128),Z6986,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3375,Z7057,(R u65 Z30 65)⟩,⟨Z1117,Z4486,Z1117,Z1117⟩,⟨Z1760,(R (R Z5274 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u49 Z2590 49),Z6216,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z255,Z3639,(R (R Z7282 u64 64) u128 128),Z255⟩,⟨Z1229,Z4724,Z1229,Z1229⟩,⟨(R u40 Z1987 40),Z5526,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2773,(R (R Z6446 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z507 u76 76),Z3881,(R (R Z7587 u64 64) u128 128),(R Z507 u76 76)⟩,⟨Z1393,(R Z4856 u72 72),Z1393,Z1393⟩,⟨(R u108 Z2217 108),Z5750,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2949,Z6676,Z2949,Z2949⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4226 u15 15) u79 79),(R (R Z7852 u64 64) u128 128),(R u84 Z923 84)⟩,⟨(R u29 Z1507 29),Z5191,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z6038,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3054,Z6851,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R (R Z7106 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1146,Z4538,Z1146,Z1146⟩,⟨Z1815,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1815,Z1815⟩,⟨Z2645,Z6254,Z2645,Z2645⟩⟩,⟨⟨Z293,Z3716,Z7337,Z293⟩,⟨(R u93 Z1286 93),(R (R (R Z4771 u15 15) u72 72) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2046 40),Z5595,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2796,(R (R Z6490 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R Z564 u79 79),(R Z4012 u72 72),Z7643,(R Z564 u79 79)⟩,⟨Z1417,(R (R Z4880 u72 72) u103 103),Z1417,Z1417⟩,⟨(R u108 Z2279 108),(R Z5795 u103 103),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2984,Z6713,Z2984,Z2984⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4247 u15 15) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1554 29),(R (R Z5225 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),Z6090,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3100 u128 128),Z6906,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3543,(R (R Z7166 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1175,(R Z4592 u103 103),Z1175,Z1175⟩,⟨(R u108 Z1852 108),(R (R Z5306 u15 15) u79 79),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u84 Z2670 84),Z6354,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3773,(R (R Z7396 u64 64) u128 128),(R (R Z352 u79 79) u103 103)⟩,⟨Z1335,(R Z4803 u72 72),Z1335,Z1335⟩,⟨(R u109 Z2128 109),(R Z5655 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2836 u103 103),Z6534,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z692 u16 16),Z4132,(R (R Z7704 u64 64) u128 128),(R Z692 u16 16)⟩,⟨(R u84 Z1454 84),(R (R Z5064 u15 15) u79 79),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2313 109),Z5857,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3003,Z6758,Z3003,Z3003⟩⟩,⟨⟨(R u84 Z1025 84),Z4378,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5241 u15 15) u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z6124,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3206 u128 128),Z6953,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3593,Z7229,(R u12 Z152 12)⟩,⟨Z1200,Z4656,Z1200,Z1200⟩,⟨(R u40 Z1940 40),Z5460,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2743,Z6406,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R (R Z7521 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1358,(R (R Z4830 u72 72) u103 103),Z1358,Z1358⟩,⟨Z2172,Z5697,Z2172,Z2172⟩,⟨Z2879,Z6586,Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4198 u15 15) u79 79),(R (R Z7767 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1491 93),Z5132,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z5988,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3034,Z6815,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1041 84),Z4432,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5257 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3318,(R (R Z7000 u64 64) u128 128),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36060 ok36060)
